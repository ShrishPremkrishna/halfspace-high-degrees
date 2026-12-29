# Fourier weight of halfspaces up to high degrees

Shrish Premkrishna · December 28, 2026

[Paper (PDF)](paper/high.pdf) · [LaTeX source](paper/high.tex) · [Each statement and its Lean theorem](claims.md)

Lean's kernel checked both theorems. All 278 files were compiled from their sources in the release folder.

A halfspace is a function f(x) = sgn(a·x − s) on the cube {−1, 1}ⁿ, with one fixed sign, 1 or −1, on all ties a·x = s. Let C_m(f) be its Fourier weight on degrees 0 to m, and let H_m be the sum of the coefficients of r⁰, …, rᵐ in (2/π) arcsin r. For m ≥ 1 and majorities of odd order C_m is larger than H_m and tends to it (O'Donnell, *Analysis of Boolean Functions*, Section 5.3).

**Theorem 1.** There are an absolute m₀ and an absolute δ > 0 such that every halfspace, in every dimension, with any threshold and either sign on ties, satisfies
- C_m(f) > H_m for all m ≥ m₀,
- C_m(f) > H_m for all m ≥ 1, if |a| = 1 and all |aᵢ| ≤ δ.

**Theorem 2.** For each m ≥ 1 there is a δ_m > 0 such that C_m(f) > H_m if |a| = 1 and all |aᵢ| ≤ δ_m.

The second part of Theorem 1 takes the smallest δ_m for m ≤ m₀ and the first part for the other degrees.

**What it does not give.** The constants m₀ and δ are not explicit. It is not known whether C_m(f) ≥ H_m holds at every degree. For m = 1 the comparison is the theorem of [the paper on degrees 0 and 1](https://github.com/ShrishPremkrishna/halfspace-two-over-pi), and m = 2 follows because H₂ = H₁. For m = 3 it is the theorem of [the paper on degrees 0 to 3](https://github.com/ShrishPremkrishna/halfspaces-degree-three), and m = 4 follows because H₄ = H₃. The comparison at all degrees would imply [Gopi's conjecture](https://gopisivakanth.github.io/files/UndergraduateThesis_IITBombay.pdf) S_r(f) ≥ (2/π) arcsin r for all 0 ≤ r ≤ 1, by summation with the weights (1 − r)rᵐ. The conjecture itself is proved in [a separate paper](https://github.com/ShrishPremkrishna/halfspace-every-correlation). Whether it implies the comparison at all degrees is not clear.

**What it takes from others.** The conjecture and the reduction to signs without threshold are Gopi's. He proved the inequality for each halfspace in a neighborhood of r = 1 that depends on the halfspace (Corollary 5). O'Donnell suggests the same inequality for all halfspaces in the [arXiv edition](https://arxiv.org/abs/2105.10386) of *Analysis of Boolean Functions*, Section 5.5. Benjamini, Kalai and Schramm ([arXiv:math/9811157](https://arxiv.org/abs/math/9811157v2), Remark 3.7) expected that among weighted majorities on n bits equal weights have the largest weight above degree k, for every k > 1. By examples of Gopi this fails at k = 2 for every odd n ≥ 5. The theorems here compare with the limit of majorities. The formula for the probability of a change is due to Peres ([arXiv:math/0412377](https://arxiv.org/abs/math/0412377)), the treatment of large weights near equality follows Shmalo ([Zenodo](https://doi.org/10.5281/zenodo.24414132)), and the step from noise to a sharp cutoff is Karamata's method ([1930](https://doi.org/10.1007/BF01194636)). The structure of the proof and its last part are those of our paper on [noise stability near r = 1](https://github.com/ShrishPremkrishna/halfspace-noise-stability), which uses work of Ky and Dang, Eriksson, Szarek, and De, Diakonikolas and Servedio. Section 1.3 of the paper has the details.

**What is formal.** [lean/Challenge.lean](lean/Challenge.lean) states both theorems with mathlib alone. `HighDegree.verifiedMain` and `HighDegree.verifiedFixed` in [lean/High/Final.lean](lean/High/Final.lean) prove them, with the axioms `propext`, `Classical.choice` and `Quot.sound` and no others. [claims.md](claims.md) compares the statements of the paper with their Lean declarations, and [lean/README.md](lean/README.md) says how to check the proof. Corollary 1.3 of the paper and the step from all degrees to Gopi's inequality are proved in [lean/High/Remarks.lean](lean/High/Remarks.lean). The bounds for m = 1 and m = 3 and the proof of Gopi's conjecture are not part of this formal proof, and the two theorems do not depend on them.

AI systems (Anthropic Claude and OpenAI Codex) found the proofs, formalized them, searched the literature and wrote the paper. No person has checked it. The search was not exhaustive.

`make pdf` builds the paper with latexmk and pdfLaTeX. `make check` checks the references, looks up the names of the claim index in the Lean files and compares some numbers of Sections 1, 2, 3 and 9, in Python 3.10 or later without other packages. It does not repeat the proof.

The text is under [CC BY 4.0](LICENSE-PAPER.txt).
