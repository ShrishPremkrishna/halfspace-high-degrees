import High.Extract
import High.LightMass

/-! Integrated contour envelope with one power of T saved by angular
localization. The multiplier may grow quartically in the scaled angle. -/
namespace Halfspace.Noise.Circle
open Real Filter MeasureTheory
noncomputable section

def major (x : ℝ) := (1+x^4) * exp (-(1/393216)*x^2)
def angularMass := (2*π)⁻¹ * ∫ x : ℝ, major x

lemma major_nonneg (x : ℝ) : 0 ≤ major x := by unfold major; positivity

lemma major_int : Integrable major := by
  have h1 := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/393216)
  have h2 := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/393216)
    (by norm_num : (-1:ℝ) < (4:ℕ))
  simp only [Real.rpow_natCast] at h2
  unfold major
  simpa only [add_mul,one_mul] using (show Integrable (fun x : ℝ =>
    exp (-(1/393216)*x^2) + x^4*exp (-(1/393216)*x^2)) from h1.add h2)

lemma angular_nonneg : 0 ≤ angularMass :=
  mul_nonneg (by positivity) (integral_nonneg major_nonneg)

lemma angular {T R K : ℝ} (ht : 0 < T) (hr : 0 < R) (hk : 0 ≤ K)
    {F : ℂ → ℂ} {m : ℕ}
    (h : ∀ θ : ℝ, |θ| ≤ π → ‖F (z R θ)‖ / R^m ≤ K * major (T*θ)) :
    ‖capture R m F‖ ≤ angularMass * K / T := by
  have hl : -π ≤ π := by linarith [pi_pos]
  have b : ‖∫ θ : ℝ in -π..π, F (z R θ) / z R θ ^ m‖ ≤
      ∫ θ : ℝ in -π..π, K * major (T * θ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hl (Eventually.of_forall ?_) ?_
    · intro θ hθ
      rw [norm_div,norm_pow,z_norm hr.le]
      exact h θ (abs_le.mpr ⟨hθ.1.le,hθ.2⟩)
    · exact (show Continuous (fun θ => K * major (T * θ)) by unfold major; fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left major ht.ne',
    smul_eq_mul,intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hl ht.le)] at b
  rw [angle hr, norm_mul,norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos pi_pos, Complex.norm_two]
  refine le_trans (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral major_int (Eventually.of_forall
      major_nonneg)) (inv_nonneg.mpr ht.le)) hk)) (by positivity)) ?_
  unfold angularMass; exact le_of_eq (by ring)

def T (t u : ℝ) := 1+t+u
def shift (T e : ℝ) := if 0 ≤ e then 1/(2*T) else -(1/(2*T))
def E (t u e : ℝ) := exp (6146 - (t-u)^2/12288 - |e|/(2*T t u))

lemma shift_abs {v : ℝ} (hv : 0 < v) (e : ℝ) : |shift v e| = 1/(2*v) := by
  unfold shift; split <;> simp [abs_of_pos hv]

lemma shift_mul (v e : ℝ) : shift v e * e = |e|/(2*v) := by
  unfold shift
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (lt_of_not_ge h)]; ring

lemma shift_bounds {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (e : ℝ) :
    |shift (T t u) e| ≤ 1/2 ∧ |shift (T t u) e| * t ≤ 1 := by
  have h : 0 < T t u := by unfold T; positivity
  rw [shift_abs h, div_le_div_iff₀ (by positivity) (by norm_num),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  unfold T; constructor <;> linarith

lemma angular_loss {t u θ : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hθ : |θ| ≤ π) :
    (t-u)^2/12288 + (T t u*θ)^2/393216 ≤ 1 + ((t-u)^2+t*u*θ^2)/6144 := by
  have h : θ^2 ≤ 16 := by
    have h' := pow_le_pow_left₀ (abs_nonneg θ) (hθ.trans pi_lt_four.le) 2
    rwa [sq_abs,show (4:ℝ)^2 = 16 by norm_num] at h'
  have e : (T t u*θ)^2 ≤ 32+32*(t-u)^2+8*t*u*θ^2 := by
    unfold T
    linarith only [h, mul_le_mul_of_nonneg_right h (sq_nonneg (t-u)),
      mul_nonneg (sq_nonneg (1-(t+u))) (sq_nonneg θ)]
  linarith only [e,show 0 ≤ t*u*θ^2 by positivity]

lemma localized {t u θ μ : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hθ : |θ| ≤ π) (m : ℕ) :
    let s := shift (T t u) (m-μ)
    exp (s*μ + 6145 - ((t-u)^2+t*u*θ^2)/6144) / (exp s)^m ≤
      E t u (m-μ) * exp (-(1/393216)*(T t u*θ)^2) := by
  intro s
  rw [← Real.exp_natCast_mul,← Real.exp_sub,E,← Real.exp_add,exp_le_exp]
  have h : s * (m-μ) = |(m:ℝ)-μ|/(2*T t u) := shift_mul _ _
  linarith only [h, angular_loss ht hu hθ]

variable {n : ℕ → ℕ} (s : SharpSeq n)

theorem extract_bound :
    ∀ᶠ j in atTop, ∀ (I : Finset (Fin (n j))) (p l t u : ℝ),
    0 ≤ p → p ≤ l → 1-3*s.h j^2 ≤ p + ∑ i ∈ I, s.a j i ^ 2 →
    l + ∑ i ∈ I, s.a j i ^ 2 ≤ 1 →
    0 ≤ t → 0 ≤ u → s.b j*t ≤ 1/2 → s.b j*u ≤ 1/2 →
    ∀ m : ℕ, ∀ (F : ℂ → ℂ) (K : ℝ), 0 ≤ K →
      let e := (m:ℝ)-mean (s.a j) I l t
      let R := exp (shift (T t u) e)
      (∀ θ : ℝ, |θ| ≤ π → ‖F (z R θ)‖ ≤ K * (1+(T t u*θ)^4)) →
      ‖capture R m (fun w => F w * Q (s.a j) I p l t u w)‖ ≤
        angularMass * (K * E t u e) / T t u := by
  filter_upwards [eventual_contour s] with j h I p l t u hp hl h0 h1 ht hu hb hb' m F K hk e R hF
  refine angular (by unfold T; positivity) (exp_pos _) (by unfold E; positivity) ?_
  intro θ hθ
  have hq := h I p l t u _ θ hp hl h0 h1 ht hu hb hb'
    (shift_bounds ht hu e).1 (shift_bounds ht hu e).2 hθ
  have hg := (div_le_div_of_nonneg_right hq (pow_nonneg (show 0 ≤ R from (exp_pos _).le) m)).trans
    (localized ht hu hθ m)
  rw [norm_mul, mul_div_assoc]
  refine le_trans (mul_le_mul (hF _ hθ) hg (by positivity) (by positivity)) ?_
  unfold major e
  exact le_of_eq (by ring)

#print axioms extract_bound
end
end Halfspace.Noise.Circle
