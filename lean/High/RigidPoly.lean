import High.Sharp

/-! A polynomial above a step at e⁻² with zero at one. -/
namespace Halfspace.Noise
open Real Finset Polynomial
noncomputable section

theorem step_poly {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ q : ℝ[X], q.eval 1 = 0 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ q.eval x ∧
      (x ≤ exp (-2) → 1 ≤ q.eval x) ∧ q.eval x ≤ 1 + δ * (1 - x) ∧
      (exp (-2 * (1 - δ)) ≤ x → q.eval x ≤ δ * (1 - x)) := by
  set a := exp (-2) with ha
  set b := exp (-2 * (1 - δ)) with hb
  have hab : a < b := exp_lt_exp.mpr (by linarith)
  have hb1 : b < 1 := exp_lt_one_iff.mpr (by linarith)
  let g (x : ℝ) := max 0 (min 1 ((b - x) / (b - a)))
  let G (x : ℝ) := g x / max (1 - x) (1 - b)
  have hpos (x : ℝ) : 0 < max (1 - x) (1 - b) := lt_max_of_lt_right (by linarith)
  have hgc : Continuous g := by
    have h : Continuous fun x : ℝ => (b - x) / (b - a) := by fun_prop
    exact continuous_const.max (continuous_const.min h)
  have hG : Continuous G := by
    have h : Continuous fun x : ℝ => max (1 - x) (1 - b) := by
      have h1 : Continuous fun x : ℝ => 1 - x := by fun_prop
      exact h1.max continuous_const
    exact hgc.div h fun x => (hpos x).ne'
  have hg0 (x : ℝ) : 0 ≤ g x := le_max_left _ _
  have hg1 (x : ℝ) : g x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hga (x : ℝ) (h : x ≤ a) : g x = 1 := by
    have : 1 ≤ (b - x) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
    simp only [g, min_eq_left this, max_eq_right zero_le_one]
  have hgb (x : ℝ) (h : b ≤ x) : g x = 0 :=
    max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have hgG (x : ℝ) : (1 - x) * G x = g x := by
    simp only [G]
    rcases le_total x b with h | h
    · rw [max_eq_left (by linarith), mul_div_cancel₀ _ (by linarith)]
    · rw [hgb x h]; simp
  obtain ⟨r, hr⟩ := exists_polynomial_near_of_continuousOn 0 1 G hG.continuousOn (δ/2) (by positivity)
  refine ⟨(1 - X) * (r + C (δ/2)), by simp, fun x h0 h1 => ?_⟩
  have h2 := abs_lt.mp (hr x ⟨h0, h1⟩)
  have e : ((1 - X) * (r + C (δ/2))).eval x = (1 - x) * (r.eval x + δ/2) := by simp
  have h3 : g x ≤ (1 - x) * (r.eval x + δ/2) := by
    rw [← hgG]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : (1 - x) * (r.eval x + δ/2) ≤ g x + δ * (1 - x) := by
    rw [← hgG]; nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ G x + δ/2 - r.eval x by linarith)]
  rw [e]
  refine ⟨(hg0 x).trans h3, fun h => (hga x h).symm.trans_le h3, h4.trans (by linarith [hg1 x]), fun h => ?_⟩
  rw [hgb x h] at h4; linarith

#print axioms step_poly
end
end Halfspace.Noise
