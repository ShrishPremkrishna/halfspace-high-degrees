import High.Product

namespace Halfspace.Noise.Circle
open Real Finset
noncomputable section
variable {N : ℕ}

lemma mean_bounds {a : Fin N → ℝ} {I : Finset (Fin N)} {l : ℝ}
    (hl : 0 ≤ l) (hm : l + ∑ i ∈ I, a i^2 ≤ 1) (t : ℝ) :
    0 ≤ mean a I l t ∧ mean a I l t ≤ t^2 := by
  unfold mean
  refine ⟨by positivity, ?_⟩
  have h : ∑ i ∈ I, sin (a i*t)^2 ≤ ∑ i ∈ I, (a i*t)^2 :=
    sum_le_sum fun _ _ => sin_sq_le_sq
  simp only [mul_pow, ← sum_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_right hm (sq_nonneg t)]

lemma radius {s t : ℝ} (hs : |s| ≤ 1/2) (ht : 0 ≤ t) (hst : |s| * t ≤ 1) :
    1/2 ≤ exp s ∧ exp s ≤ 2 ∧ |exp s-1| * t ≤ 2 := by
  have h1 := abs_exp_sub_one_le (show |s| ≤ 1 by linarith)
  exact ⟨by linarith [(abs_le.mp hs).1, add_one_le_exp s],
    by linarith [(abs_le.mp h1).2], by linarith [mul_le_mul_of_nonneg_right h1 ht]⟩

lemma radius_cost {s t u θ μ v w : ℝ}
    (hs : |s| ≤ 1/2) (ht : 0 ≤ t) (hu : 0 ≤ u) (hst : |s| * t ≤ 1)
    (hμ : 0 ≤ μ) (hμt : μ ≤ t^2) (hv : v ≤ 1) (hw : 1/4 ≤ w) :
    (exp s-1)*μ + drift (exp s) t u*v - cost t u θ*w ≤
      s*μ + 6145 - ((t-u)^2+t*u*θ^2)/6144 := by
  have e : (exp s-1-s)*μ ≤ 1 := by
    have h := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (show |s| ≤ 1 by linarith))
    have b := pow_le_pow_left₀ (by positivity : 0 ≤ |s| * t) hst 2
    rw [mul_pow,sq_abs] at b
    linarith only [mul_le_mul_of_nonneg_right h hμ, mul_le_mul_of_nonneg_left hμt (sq_nonneg s), b]
  have f : drift (exp s) t u*v ≤ 2 * |t-u| :=
    (mul_le_of_le_one_right (by unfold drift; positivity) hv).trans
      (mul_le_mul_of_nonneg_right (radius hs ht hst).2.2 (abs_nonneg _))
  have g := mul_le_mul_of_nonneg_left hw (show 0 ≤ cost t u θ by unfold cost; positivity)
  have j := sq_nonneg (|t-u|-6144)
  rw [sub_sq, sq_abs] at j
  unfold cost at g ⊢
  linarith only [e,f,g,j,show 0 ≤ t*u*θ^2 by positivity]

/-- Equation (7) at all log radii s with |s|≤1/2, |s|t≤1, including
s = ±1/(2T). The sets need not partition the cube, so this tolerates
deletions as long as the remaining light variance is at least 1/4. -/
theorem contour {s θ t u p l : ℝ} (hs : |s| ≤ 1/2) (hst : |s| * t ≤ 1) (hθ : |θ| ≤ π)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hp : 0 ≤ p) (hl : p ≤ l)
    (a : Fin N → ℝ) (I L : Finset (Fin N))
    (light : ∀ i ∈ L, |a i| * t ≤ 1 ∧ |a i| * u ≤ 1)
    (hm : l + ∑ i ∈ I, a i^2 ≤ 1) (hw : 1/4 ≤ p + ∑ i ∈ I with i ∈ L, a i^2) :
    ‖Q a I p l t u (z (exp s) θ)‖ ≤
      exp (s*mean a I l t + 6145 - ((t-u)^2+t*u*θ^2)/6144) := by
  obtain ⟨hr,hr',_⟩ := radius hs ht hst
  obtain ⟨hμ,hμt⟩ := mean_bounds (hp.trans hl) hm t
  exact (product hr hr' hθ ht hu hp hl a I L light).trans
    (exp_le_exp.mpr (radius_cost hs ht hu hst hμ hμt hm hw))

#print axioms contour
end
end Halfspace.Noise.Circle
