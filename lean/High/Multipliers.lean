import High.Angular

/-! Bounds for the three multipliers used to select one parity of the tail. -/
namespace Halfspace.Noise.Circle
open Real
noncomputable section

def rad (v e : ℝ) := exp (shift v e)

lemma radial {v : ℝ} (hv : 1 ≤ v) (e : ℝ) :
    1/(4*v) ≤ |rad v e - 1| ∧ |rad v e - 1| ≤ 1/v := by
  have h : 0 < v := by linarith
  let s := shift v e
  have hs : |s| = 1/(2*v) := shift_abs h e
  have hl : |s| ≤ 1/2 := by rw [hs, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1 : |s| ≤ 1 := by linarith
  have h2 := abs_exp_sub_one_sub_id_le h1
  have h3 := abs_sub_abs_le_abs_sub s (exp s-1)
  rw [abs_sub_comm s (exp s-1)] at h3
  have h4 : s^2 ≤ |s| / 2 := by nlinarith [abs_nonneg s, sq_abs s]
  change 1/(4*v) ≤ |exp s-1| ∧ |exp s-1| ≤ 1/v
  rw [show 1/(4*v) = |s| / 2 by rw [hs]; ring, show 1/v = 2 * |s| by rw [hs]; ring]
  exact ⟨by linarith, abs_exp_sub_one_le h1⟩

lemma rad_ne {v : ℝ} (hv : 1 ≤ v) (e : ℝ) : rad v e ≠ 1 := by
  have h : 0 < v := by linarith
  exact sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le (by positivity) (radial hv e).1))

lemma pole_bound {v : ℝ} (hv : 1 ≤ v) (e θ : ℝ) {x : ℂ} (hx : ‖x‖ = 1) :
    ‖(z (rad v e) θ - x)⁻¹‖ ≤ 4*v := by
  have h : 0 < v := by linarith
  rw [norm_inv, inv_le_comm₀]
  · have f := abs_norm_sub_norm_le (z (rad v e) θ) x
    rw [hx,z_norm (show 0 ≤ rad v e from (exp_pos _).le)] at f
    simpa [one_div] using (radial hv e).1.trans f
  · apply norm_pos_iff.mpr
    intro he
    have hn := congrArg norm (sub_eq_zero.mp he)
    rw [hx,z_norm (show 0 ≤ rad v e from (exp_pos _).le)] at hn
    exact rad_ne hv e hn
  · positivity

lemma small_factor {v : ℝ} (hv : 1 ≤ v) (e θ : ℝ) :
    ‖z (rad v e) θ - 1‖ ≤ (1+|v*θ|)/v := by
  have h : 0 < v := by linarith
  let w := Complex.exp (θ * Complex.I)
  have hw : ‖w-1‖ ≤ |θ| := by
    unfold w; rw [mul_comm]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have h1 : z (rad v e) θ - 1 = ((rad v e : ℂ)-1)*w+(w-1) := by
    unfold z w; ring
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, show ‖w‖ = 1 from Complex.norm_exp_ofReal_mul_I θ, mul_one,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,
    Complex.ofReal_one,abs_mul,abs_of_pos h]
  exact (add_le_add (radial hv e).2 hw).trans_eq (by field_simp)

lemma other_pole {v : ℝ} (hv : 1 ≤ v) (e θ : ℝ) :
    ‖(z (rad v e) θ - (-1))⁻¹‖ ≤ 4*(1+|v*θ|) := by
  by_cases h : |θ| ≤ 1
  · have hcos : 0 ≤ cos θ := cos_nonneg_of_mem_Icc
      (abs_le.mp (h.trans (by linarith [pi_gt_three] : (1:ℝ) ≤ π/2)))
    have h1 : 1 ≤ ‖z (rad v e) θ - (-1)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.sub_re,z_re,Complex.neg_re,Complex.one_re]
      linarith [mul_nonneg (show 0 ≤ rad v e from (exp_pos _).le) hcos]
    rw [norm_inv]
    exact (inv_le_one_of_one_le₀ h1).trans (by linarith [abs_nonneg (v*θ)])
  · refine (pole_bound hv e θ (show ‖(-1:ℂ)‖ = 1 by simp)).trans ?_
    rw [abs_mul,abs_of_pos (by linarith : 0 < v)]
    nlinarith

lemma multiplier {v : ℝ} (hv : 1 ≤ v) (e θ : ℝ) :
    ‖(z (rad v e) θ - 1)/(z (rad v e) θ - (-1))‖ ≤ 16/v*(1+(v*θ)^4) := by
  rw [div_eq_mul_inv,norm_mul]
  refine (mul_le_mul (small_factor hv e θ) (other_pole hv e θ) (norm_nonneg _)
    (by have : 0 < v := (by linarith); positivity)).trans ?_
  have h : 0 < v := by linarith
  field_simp
  nlinarith [sq_nonneg (|v*θ|-1),sq_abs (v*θ),sq_nonneg ((v*θ)^2-1)]

#print axioms multiplier
end
end Halfspace.Noise.Circle
