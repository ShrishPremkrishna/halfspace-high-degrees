"""Check the paper: references, the claim index, the names in it, and some numbers. Python 3.10 or later, no other packages."""
from fractions import Fraction as Q
from itertools import product
from math import comb, pi, prod, sqrt
from pathlib import Path
import re

root = Path(__file__).resolve().parent
assert __debug__, "Run with assertions enabled"


def structure():
    order = re.findall(r"\\input\{(\w+)\}", (root/"paper/high.tex").read_text())
    src = "\n".join((root/f"paper/{x}.tex").read_text() for x in order)
    for ref, target in (("(?:eq)?ref", "label"), ("cite", "bibitem")):
        refs = {x.strip() for y in re.findall(r"\\"+ref+r"(?:\[[^\]]*\])?\{([^{}]*)\}", src) for x in y.split(",")}
        tags = re.findall(r"\\"+target+r"\{([^{}]*)\}", src)
        assert refs <= set(tags), refs-set(tags)
        assert len(tags) == len(set(tags))
        if ref == "cite":
            assert refs == set(tags), set(tags)-refs
    print("All references and citations have a target, and every source is cited.")


def names():
    """Look up the names of the claim index in the modules that its rows give."""
    count, bad = 0, []
    for line in (root/"claims.md").read_text().splitlines():
        cells = re.split(r"(?<!\\)\|", line)
        if len(cells) != 6 or cells[2].strip() in ("", "Lean") or set(cells[2].strip()) <= set("-"):
            continue
        files = [x.strip().replace(".", "/") for x in cells[3].split(",")]
        text = "\n".join((root/"lean"/(f if "/" in f or f == "Challenge" else "High/"+f)).with_suffix(".lean").read_text() for f in files)
        for name in re.findall(r"`([\w.₀-₉]+)[^`]*`", cells[2]):
            if not re.search(r"(?:theorem|lemma|def|structure)\s+(?:[\w.]+\.)?"+re.escape(name.split(".")[-1])+r"(?![\w.])", text):
                bad.append((name, files))
            count += 1
    assert not bad, bad
    print(count, "names of the claim index found in their modules.")


def H(m):
    return 2/pi*sum(comb(2*j, j)/4**j/(2*j+1) for j in range(m) if 2*j+1 <= m)


def weights(a, s, b=1):
    """Fourier weights by level of the sign of a.x - s with value b on ties, exactly."""
    n = len(a)
    f = {}
    for x in product((1, -1), repeat=n):
        z = sum(p*q for p, q in zip(a, x))-s
        f[x] = b if z == 0 else 1 if z > 0 else -1
    out = [Q(0)]*(n+1)
    for A in product((0, 1), repeat=n):
        c = sum(v*prod(x[i] for i in range(n) if A[i]) for x, v in f.items())
        out[sum(A)] += Q(c*c, 4**n)
    return out


def numbers():
    assert abs(H(1)-2/pi) < 1e-15 and H(2) == H(1) and abs(H(3)-7/(3*pi)) < 1e-15
    for m in range(1, 2002, 2):  # (3.1), and the asymptotics of Corollary 1.3
        assert 1-H(m) >= (2/pi)**1.5/sqrt(m+2)
    assert abs((1-H(2001))*sqrt(2001)/(2/pi)**1.5-1) < 1e-3
    for a, s, b in (((1, 1, 1), 0, 1), ((2, 1, 1, 1), 1, -1), ((3, 2, 2, 1, 1), 0, 1), ((1, 1, 1, 1, 1, 1), 2, 1)):
        w = weights(a, s, b)
        assert sum(w) == 1
        lift = weights((*a, -(s-b*.5)), 0)  # Lemma 2.1
        total = low = Q(0)
        for m in range(1, len(a)+1):
            total, low = sum(w[:m+1]), sum(lift[:m+1])
            assert low <= total and low > H(m)
        r = .7  # (1.2)
        left = sum(r**k*float(v) for k, v in enumerate(w))
        right = (1-r)*sum(r**m*float(sum(w[:m+1])) for m in range(200))
        assert abs(left-right) < 1e-12
    z = [1., 0.]  # (9.1), and the cancellation in Section 9
    for k in range(2, 40):
        z.append(-z[k-2]/k)
    fac = 1.
    for k in range(1, 30):
        gamma = 2/pi*fac/k*z[k-1]**2
        j = (k-1)//2
        assert abs(gamma-(2/pi*comb(2*j, j)/4**j/(2*j+1) if k % 2 else 0)) < 1e-12
        fac *= k
    print("Numbers in Sections 1, 2, 3 and 9 agree.")


structure()
names()
numbers()
