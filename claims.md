# From the paper to the Lean statements

This index goes through the paper in order. It names for each statement of ours the Lean declaration that proves it and compares hypotheses and constants. Results of others and of earlier papers are marked as cited, and steps inside a proof as inside.

All 278 files were compiled from their sources in the release folder.

Names are relative to `Halfspace.Noise`, except those that begin with `Cutoff` or `HighDegree`. The column File gives the module: `Challenge` and the modules `Noise.*` are in the folder [lean](lean/README.md), all others in `lean/High`. `make check` looks up the names in these modules. [N], [P2], [P4], [P5], [Every] are the papers cited under these names in the source of the paper.

| Comparison | Meaning |
|---|---|
| equal | same statement |
| equal, given ... | the same, as an implication from the hypothesis named |
| Lean stronger | the difference is named |
| definition | the notion itself, not a claim |
| inside | a step within the proof of the declaration named |
| cited | a result of others or of an earlier paper |

## The theorems

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Theorem 1.1 | `HighDegree.main`, `main`, `HighDegree.verifiedMain` | Challenge, Final | equal. One m₀ and one δ for both parts. Part (i) for all real weights, part (ii) for \|a\| = 1 |
| Theorem 1.1(i) for \|a\| = 1 | `high` : `Cutoff.High`, `high_of_low` | Join, Low, Cutoff | equal |
| Theorem 1.1(ii) from (i) and Theorem 1.2 | `goal` : `Cutoff.Goal`, `goal_of_high_fixed` | Join, Reduction, Cutoff | equal |
| Theorem 1.2 | `HighDegree.fixed`, `fixed`, `Fix.fixed` : `Cutoff.Fixed` | Challenge, Final, FixGoal, Cutoff | equal |
| The same statements with 3/π are false | `reject_main`, `reject_fixed` | Final | not in the paper, a control of the statements |

## Section 1

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Halfspace with threshold s and value b on ties | `Cutoff.half` | Cutoff | definition |
| C_m, the weight on degrees 0 to m | `Cutoff.C` | Cutoff | definition |
| H_m = K Σ_{2j+1≤m} 4^{-j} binom(2j,j)/(2j+1) | `Cutoff.H` | Cutoff | definition |
| (2/π) arcsin r = Σ γ_k r^k, and H_m is the sum of γ_0 to γ_m | `gauss_series`, `H_gauss`, `arcsin_series` | Remarks | equal, for 0 ≤ r < 1. γ_k is `Fix.gauss` |
| H_0 to H_4; H_m increases to 1 | `H_values`, `H_mono`, `H_limit` | Remarks | equal |
| H_m is the limit of C_m for majorities on an odd number of bits | `majority_limit` | Remarks | equal, for every m ≥ 0 |
| W_k decreases in n for these majorities, and C_m > H_m for each of them | | | cited: O'Donnell, Corollary 5.21 and Theorem 5.22 |
| For every odd n ≥ 5 there are halfspaces with W_0 = W_2 = 0 and W_1 smaller than for majority on n bits | | | cited: Gopi, Section 3.2, the example for n = 5 and Theorem 11 for n > 5. His examples are odd functions, so W_0 = W_2 = 0 |
| Corollary 1.3 | `tail_corollary`, `tail_asymptotic` | Remarks | equal. The first has the bound, the infimum and that it is not attained, with one m₀. The second has the asymptotics of 1 − H_m |
| (1.2) | `abel`, `abel_sum` | Remarks | Lean stronger: for every real function on the cube, 0 ≤ r < 1. The second has the convergence of the sum |
| (1.1) at all m implies Gopi's inequality | `stability_of_degrees` | Remarks | equal, for each single halfspace and 0 ≤ r ≤ 1 |
| Gopi's conjecture for every halfspace | | | cited: [Every] |
| m = 0; H_2 = H_1; H_4 = H_3 | `H_values` | Remarks | H_0 = 0, H_1 = H_2 = 2/π and H_3 = H_4 = 7/(3π). C_0 ≥ 0, C_1 ≤ C_2 and C_3 ≤ C_4 hold by definition |
| The bounds for m = 1 and m = 3 | | | cited: [P4], [P5] |
| Theorem 1.1(ii) gives S_r > (2/π) arcsin r for 0 < r < 1 and small weights | `stability_small` | Remarks | equal, with one δ for all n, all halfspaces and all r |

## Section 2

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Lemma 2.1, the lift does not increase C_m | `lift_mass`, `lift_unit` | Reduction | equal |
| Ties are removed by a small change of s | `threshold_shift` | Noise.KernelThreshold | equal |
| Lemma 2.1, bound on the weights | `Fix.lift_small` | FixGoal | equal |
| H_{m+1} = H_m for odd m | `H_even` | Reduction | equal |
| Strict signs and odd degrees suffice, \|a\| = 1 | `high_of_odd` | Reduction | equal |
| Any real weights, a = 0 included | `half_scale`, `mass_zero`, `main` | Final | equal |

## Section 3

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Proposition 3.1(i) | `sharp_tail` | RigidMain | equal |
| Proposition 3.1(ii) | `strict_tail` | RigidFinal | equal |
| Corollary 3.2 | `rigidity` : `Rigidity` | RigidFinal, Skeleton | equal |
| (3.1) | `gauss_tail` | RigidGauss | equal |
| (3.2) | `mask_two_sided` | RigidNoise | equal |
| The mean of \|V\| as an integral | `flip_two_sided` | RigidNoise | inside `flip_two_sided` |
| (3.3) | `stab_two_sided` | RigidKernel | equal, with the constants 4 and 4200 |
| Lemma 3.3 | `step_poly` | RigidPoly | equal |
| Lemma 3.4 | `regular_tail` | RigidRegular | equal |
| (3.4) | `crude_tail` | RigidMain | equal, with the same constants |
| Parseval in the removed bits | `tail_head` | RigidHead | equal |
| Two cases for the rest | `split_tail` | RigidMain | equal, given a bound B for all strict halfspaces, as in the text |

## Section 4

| Paper | Lean | File | Comparison |
|---|---|---|---|
| The sequence (4.1) | `SharpSeq`, `extract_sharp` | Sharp, Skeleton | equal, given `Rigidity` |
| β = o(ℓ), (4.2) | `SharpSeq.beta_small`, `SharpSeq.small_mass` | Sharp | equal |
| (4.3) | `EndCut`, `SharpSeq.smooth`, `SharpSeq.res` | Noise.EndSpec, Sharp | definition |
| (4.4) | `res_moment`, `rest_small` | EdgeInt | equal |
| (4.5), divided by 2κ | `SharpSeq.decomp` | Sharp | equal |
| The function ψ | `Smoothing.cut` | Noise.SmoothCut | definition. It is the function of [N] |
| Proposition 4.1 | `Eq4Low` | Low | the statement, divided by 2κ. For its proof see Section 5 |
| Proposition 4.2 | `Eq5`, `mixed` | Sharp, Mixed | equal, given Proposition 6.1 (`eleven`), divided by κ. In Lean for every cutoff `EndCut` |
| Proposition 4.3 | `Eq6`, `transverse` | Sharp, Transverse | equal, given Proposition 6.1 (`eleven`), divided by 2κ. In Lean for every cutoff `EndCut` |
| Lemma 4.4, (4.6), (4.7) | `Circle.Hybrid`, `Circle.Hybrid.center`, `Circle.Hybrid.center_limit`, `Circle.Hybrid.separation` | Window, Boundary, Localization | equal, with c = 1/32: \|t² − T²\| ≤ 32 \|m − μ(t)\| |
| (4.8) | `Circle.loc_scalar`, `Circle.Hybrid.localize` | Localization | equal, in exponential form |

## Section 5

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Squared projections as double integrals, cube and normal variable | `cube_rep`, `cube_full`, `gauss_rep`, `gauss_full` | EqRep, EqGauss | equal |
| (5.1) | `telescope`, `comparison` | EqTele | equal, given that the integrals of the single bits converge, which the proof of `eq4_low` supplies |
| Lemma 5.1, first part | `H_gz`, `gc_close`, `target_le` | EqTarget | equal |
| Lemma 5.1, second part | `full_norm` | EqFull | equal |
| (5.4) | `Circle.contour`, `Circle.eventual_contour` | Contour, LightMass | equal |
| (5.3) | `Circle.Hybrid.coeff_envelope`, `step_error` | Envelope, EqErr | equal. The powers of 1 + \|t − T\| and 1 + \|u − T\| are written out |
| The formula for the tail in the proof of Lemma 5.2 | `Circle.tail_identity` | Parity | equal |
| Lemma 5.2, the limit | `Circle.Hybrid.local_coefficient`, `core_limit` | Boundary, EqBulk | equal |
| Lemma 5.3 | `bulk` | EqBulk | equal |
| Uniformity over a family | `pick` | EqSplit | the choice of one member for each index |
| Lemma 5.4 | `axis_bound`, `strip_part` | EqAxis, EqMain | equal |
| Lemma 5.5, the term without z | `plain_tail`, `c_part` | EqC | equal. In place of (5.5) Lean has the formulas for the poles 1 and −1 separately |
| Lemma 5.5, the double zero | `second_tail`, `second_part` | EqSecond | equal |
| Lemma 5.5, limits of the multipliers | `unif1`, `unif2`, `unif3` | EqSplit | equal |
| Lemma 5.5 | `near_bit` | EqBit | equal |
| Proposition 4.1 | `eq4_low_cut` : `Eq4Low`, from `eq4_low` | Join, EqMain, Low | equal, divided by 2κ |

## Section 6

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Proposition 6.1 | `Eq11`, `eleven` | Sharp, ElevenForm | equal. In Lean for every cutoff `EndCut` |
| Lemma 6.2 | `prod_concentration` | ElevenTilt | equal |
| (6.1), the parts of a fixed degree | `gen_poly`, `gen_one` | ElevenPoly | equal |
| Lemma 6.3 | `res_prod`, `window_mean` | ElevenCircle, ElevenFactor | equal |
| Lemma 6.3 as it is used, with 1, S and v·X | `window_prod` | ElevenCircle | equal |
| The contour | `edge_poly`, `circle_tail`, `edge_of_circle` | ElevenPoly, ElevenCircle, ElevenForm | equal |
| (6.4) | `absorb`, `near_one` | ElevenEdge | equal |
| The sine, regular case | `bit_phase`, `odd_near` | ElevenOdd | equal |
| The sine | `sine_circle` | ElevenEdge | equal |
| The cosine with a linear form | `insert_bit`, `form_circle` | ElevenForm | equal |

## Section 7

| Paper | Lean | File | Comparison |
|---|---|---|---|
| The crossing point of μ | `SharpSeq.top_spec`, `SharpSeq.top_limit` | EdgeInt | Lemma 4.4 for all indices and l = 0, with c = 1/32 |
| (7.1) | `edge_peak`, `peak_integral` | EdgeInt | equal, given Proposition 6.1 (`eleven`), as a pointwise bound and its integral |
| Proof of Proposition 4.2 | `mixed_index`, `mixed` | Mixed | equal, given Proposition 6.1 (`eleven`) |
| (7.2) | `test_index` | Transverse | inside `transverse_one` |
| The norm of the test | `gram_limit` | Transverse | equal |
| Duality | `energy_dual` | Transverse | equal |
| One test, two tests | `transverse_one`, `transverse` | Transverse | equal, given Proposition 6.1 (`eleven`) |

## Section 8

| Paper | Lean | File | Comparison |
|---|---|---|---|
| The first formula of (8.1) from Proposition 4.1 | `bounds_of_low` : `SharpBounds` | Low, Sharp | equal |
| Proposition 8.1 | `sharp_rounding` : `SharpRounding` | Rounding, Sharp | equal. The three estimates are assumed for all sequences (4.1), as in the text, and c₁ is one constant for all of them. `adapt.py` rewrites 37 modules of [N] for these sequences, with small changes in three proofs |

## Section 9

| Paper | Lean | File | Comparison |
|---|---|---|---|
| (9.1), γ_k | `Fix.gauss`, `Fix.co_gauss`, `Fix.gauss_odd`, `Fix.z0_rec` | FixLevel, FixGoal, FixHerm | equal |
| Proposition 9.1, k = 1 | `Fix.surplus` | FixGoal | cited: [P2]. Its Lean proof is part of the package of [N] |
| Proposition 9.1, odd k ≥ 3 | `Fix.level_low` | FixLevel | Lean has √W₁ ≥ κ as a hypothesis. `Fix.surplus` supplies it |
| Proposition 9.1, even k | `Fix.gauss_even`, `Fix.level_nonneg` | FixGoal | equal: γ_k = 0 |
| (9.2) | `Fix.level_test` | FixLevel | equal |
| The polynomial σ_k | `Fix.newton`, `Fix.Reg.moErr`, `Fix.Reg.norm_test` | FixNewton, FixLevel | equal |
| The moments | `Fix.Reg.cube`, `Fix.Reg.second` | FixCube, FixOdd | equal |
| The mean of f σ_k | `Fix.Reg.corr` | FixLevel | equal |
| C_m > H_m for strict signs without threshold | `Fix.mass_low`, `Fix.homogeneous` | FixGoal | equal |
| Γ_m(0) = H_m | `Fix.H_curve` | FixGoal | equal |
| Lemma 9.2 | `Fix.curve_mono`, `Fix.curve_abs`, `Fix.curve_gap` | FixGauss | equal |
| Lemma 9.3 | `Fix.mass_affine` | FixAffine | equal |
