#!/usr/bin/env python3
"""build.py [File ...] : builds the given files (High/Final, ...; without arguments High/Remarks, which imports High/Final) and all they import, in the order of the imports.
A file in Half/ or Noise/ fails at any message. A file in High/ may give linter warnings and axiom reports; it fails at an error, at sorry and at any axiom besides the three standard ones.
Before the build it scans all these sources, without their comments, for the words in WORDS and stops at a hit; --scan does only this.
A file is skipped when its .olean in .out was made from the same source, the same imports and the same Lean. Stops at the first failure; prints the slowest files.
LEAN_PACKAGE_DIR=folder with the packages of lake-manifest.json (default .lake/packages). JOBS=n files at a time (1)."""
import concurrent.futures as cf, glob, hashlib, os, re, shlex, subprocess, sys, time
os.chdir(os.path.dirname(os.path.abspath(__file__)))
OLD = ["-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"]  # the options of the earlier package, for Half and Noise
flags = lambda f: OLD if f.startswith(("Half/", "Noise/")) else ["-DElab.async=false"]
tool = open("lean-toolchain").read().strip()
LEAN = os.path.expanduser("~/.elan/toolchains/" + tool.replace("/", "--").replace(":", "---") + "/bin/lean")
packs = os.path.abspath(os.environ.get("LEAN_PACKAGE_DIR", ".lake/packages"))
if not glob.glob(packs + "/mathlib/.lake/build/lib/lean/Mathlib.olean"): sys.exit(f"FAIL: no compiled mathlib in {packs}")
path = ":".join([os.path.abspath(".out")] + sorted(d + ".lake/build/lib/lean" for d in glob.glob(packs + "/*/")))
base = tool + open("lake-manifest.json").read()
deps, stamp, order = {}, {}, []
WORDS = """sorry admit axiom native_decide opaque unsafe implemented_by extern csimp reduceBool ofReduceBool macro macro_rules elab elab_rules
syntax notation simproc run_cmd run_tac initialize""".split()
def scan(f):
    out, depth = [], 0
    for t in re.split(r"(/-|-/|--[^\n]*|\n)", open(f + ".lean").read()):
        if t == "/-": depth += 1
        elif t == "-/" and depth: depth -= 1
        elif t.startswith("--") and not depth and "-/" not in t: continue
        elif t == "\n" or not depth: out.append(t)
    code = "".join(out)
    if depth: return [f"{f}: comment not closed"]
    return [f"{f}: {m[0]}" for m in re.finditer(r"(?<![\w.])(?:" + "|".join(WORDS) + r")(?!\w)|set_option\s+debug|import\s+Lean\b", code)]
def visit(f):
    if f in stamp: return
    if not os.path.exists(f + ".lean"): sys.exit(f"FAIL: {f}.lean is missing")
    s = open(f + ".lean").read()
    deps[f] = [d.replace(".", "/") for d in re.findall(r"^import ((?:Half|Noise|High)\.[\w.]+|Challenge)\s*$", s, re.M)]
    for d in deps[f]: visit(d)
    stamp[f] = hashlib.sha256((base + " ".join(flags(f)) + s + "".join(stamp[d] for d in deps[f])).encode()).hexdigest(); order.append(f)
def read(p): return open(p).read() if os.path.exists(p) else ""
def unsound(log):
    axioms = re.findall(r"depends on axioms: \[(.*?)\]", log, re.S)
    return re.search(r"(?m)^(?:\S+:\d+:\d+: )?error\b|sorry", log) or any(set(re.split(r",\s*", a)) - {"propext", "Classical.choice", "Quot.sound"} for a in axioms)
def run(f):
    out = ".out/" + f; os.makedirs(os.path.dirname(out), exist_ok=True)
    for e in (".olean", ".stamp"):
        if os.path.exists(out + e): os.remove(out + e)
    clock = f"/usr/bin/time -l -o {out}.time " if sys.platform == "darwin" else ""
    cmd = f"cd {shlex.quote(os.getcwd())} && {clock}{LEAN} {' '.join(flags(f))} -o {out}.olean {f}.lean > {out}.log 2>&1"
    t = time.time()
    subprocess.run(["bash", "-c", cmd], env=dict(os.environ, LEAN_PATH=path), stdin=subprocess.DEVNULL)
    log = read(out + ".log")
    sec = re.search(r"([\d.]+) real", read(out + ".time")); sec = float(sec[1]) if sec else time.time() - t
    bad = not os.path.exists(out + ".olean") or (log.strip() if f.startswith(("Half/", "Noise/")) else unsound(log))
    if bad: return f, log or "no output and no .olean", sec
    open(out + ".stamp", "w").write(stamp[f]); return f, "", sec
targets = [a.removesuffix(".lean") for a in sys.argv[1:] if a != "--scan"] or ["High/Remarks"]
sys.setrecursionlimit(10000)
for f in targets: visit(f)
hits = [h for f in order for h in scan(f)]
if hits: sys.exit("FAIL: " + "; ".join(hits))
print(f"{len(order)} sources scanned, no hit", flush=True)
if "--scan" in sys.argv: sys.exit()
done = {f for f in order if read(f".out/{f}.stamp") == stamp[f] and os.path.exists(f".out/{f}.olean")}
print(f"{len(order)} files, {len(done)} already built", flush=True)
started, times, fails, last = set(done), [], [], time.time()
t0 = last
with cf.ThreadPoolExecutor(int(os.environ.get("JOBS", 1))) as ex:
    run_ = {}
    while len(done) < len(order):
        if not fails:
            for f in order:
                if f not in started and all(d in done for d in deps[f]): started.add(f); run_[ex.submit(run, f)] = f
        if not run_: break
        for r in cf.wait(run_, return_when=cf.FIRST_COMPLETED)[0]:
            del run_[r]; f, err, sec = r.result(); times.append((sec, f))
            if err: fails.append(f); print(f"== {f}\n{err[:4000]}", flush=True)
            else: done.add(f)
        if time.time() - last > 60: last = time.time(); print(f"{len(done)} of {len(order)} files, {last - t0:.0f} s", flush=True)
if times:
    print(f"built {len(times)} files in {time.time() - t0:.0f} s; their times add up to {sum(t for t, _ in times):.0f} s; slowest: " + ", ".join(f"{f} {t:.0f}" for t, f in sorted(times)[-5:][::-1]))
if fails: sys.exit("FAIL: " + " ".join(fails))
print(read(".out/High/Final.log") + read(".out/High/Remarks.log"))
