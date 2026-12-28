# Fourier weight of halfspaces up to high degrees: the Lean proof

[Challenge.lean](Challenge.lean) states the results from mathlib alone. `HighDegree.main` is Theorem 1.1 of the [paper](../paper/high.pdf), with one m₀ and one δ, any real weights in its first part, every threshold and either sign on ties. `HighDegree.fixed` is Theorem 1.2. [High/Final.lean](High/Final.lean) proves both (`HighDegree.verifiedMain`, `HighDegree.verifiedFixed`) and refutes the same statements with 3/π in place of 2/π. The constants m₀ and δ are not explicit.

[High/Remarks.lean](High/Remarks.lean) proves the remarks of the introduction: Corollary 1.3 (`tail_corollary`, `tail_asymptotic`), the values of H_0 to H_4 and that H_m increases to 1 (`H_values`, `H_mono`, `H_limit`), the limit for majorities (`majority_limit`), the summation by parts (1.2) (`abel`), that the comparison at all degrees gives Gopi's inequality (`stability_of_degrees`), and the noise stability at small weights (`stability_small`). Their names are relative to `Halfspace.Noise`.

| Folder | Content |
|---|---|
| `High/` | the proof of this paper. [claims.md](../claims.md) maps the paper to its declarations |
| `High/Rounding.lean` | generated from 37 modules `Noise/Round*.lean` of the package below, with the sequence of this paper in place of the old one. `adapt.py` documents the changes |
| `Half/`, `Noise/` | files of [halfspace-noise-stability](https://github.com/ShrishPremkrishna/halfspace-noise-stability) (commit fc1d8cf), unchanged. `shasum -a 256 -c unchanged.sha256` compares them |

## Check the proof

Use Bash, Python 3.10 or later, Git and [elan](https://github.com/leanprover/elan) in its default location. The toolchain and the manifest pin Lean and mathlib to v4.37.0-rc2. In this folder run

```bash
lake exe cache get
JOBS=1 python3 build.py
```

This first scans all sources, without their comments, for `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `unsafe`, `implemented_by`, `extern`, `csimp`, `reduceBool`, `ofReduceBool`, `macro`, `macro_rules`, `elab`, `elab_rules`, `syntax`, `notation`, `simproc`, `run_cmd`, `run_tac`, `initialize`, `set_option debug` and `import Lean`, and stops at a hit (`python3 build.py --scan` does only this). Then it compiles every Lean file here, except those already compiled from the same sources in `.out`. It stops at an error, at `sorry` and at an axiom report with an axiom other than `propext`, `Classical.choice` and `Quot.sound`, and prints the axiom reports of the final theorems.

On December 28, 2026 all 278 files (205 unchanged, 73 new with 16,728 lines) were compiled into a folder that was empty at the start, in several consecutive runs, one file at a time. The compile times add up to 34 minutes (1,492 s of CPU time) on an Apple M4 Pro under other load. No single compilation had a peak memory footprint above 1.2 GB or a peak resident size above 3.7 GB. [audit.txt](audit.txt) holds the 107 axiom reports printed on the way and, asked afterwards, those of `HighDegree.verifiedMain`, `HighDegree.verifiedFixed` and every theorem and lemma of `High/Remarks.lean`. They name only the three standard axioms.

[second-kernel.sh](second-kernel.sh) exports the proof, lets two proof checkers written independently of Lean's kernel read it, and lets one of them compare its statements with those of `Challenge.lean`.

On December 28, 2026 both accepted the proof of `HighDegree.verifiedMain` and `HighDegree.verifiedFixed` with everything they use, mathlib included. The remarks and the refutations with 3/π were not part of this export, which has 713,741,024 bytes (SHA-256 `d27990ac2ac3192018d99a327b1905260570b44e7ef6b8511c39029c46a827ee`). `con-leche` accepted 69,884 declarations in verified mode in 64 seconds and matched both statements with those of `Challenge.lean`. It refused the same proof for the statements with 3/π, because the first theorem has another type there. `nanoda` checked 72,237 declarations without a type error, with only the three standard axioms permitted. It also reported that it could not print the axioms, which concerns its output and not the check. Both programs came with Lean 4.37.0-rc2.
