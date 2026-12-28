import Noise.EndTests
import Noise.EndConcentration

/-! Concentration of a linear form under any product weight that is not too
biased on the light bits. No tilted measure is needed. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

lemma light_sine {a : Fin n → ℝ} {c u : ℝ} (hc : 0 < c) (hm : 1 / 2 ≤ endMass a (2 * c))
    (hu : |u| * (2 * c) ≤ 1) :
    u ^ 2 / 8 ≤ ∑ i, if |a i| ≤ 2 * c then sin (u * a i) ^ 2 else 0 := by
  let a' (i : Fin n) := if |a i| ≤ 2 * c then a i else 0
  have h : 1 / 2 ≤ endMass a' (2 * c) := by
    refine hm.trans_eq ?_
    rw [endMass, endMass, sum_filter, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : |a i| ≤ 2 * c
    · simp [a', h]
    · simp [a', h]
  refine (end_sine_mass a' h hu).trans_eq (sum_congr rfl fun i _ => ?_)
  by_cases h : |a i| ≤ 2 * c <;> simp [a', h]

/-- One bit with weights p at + and q at -. -/
lemma bit_norm {p q : ℝ} (y : ℝ) :
    ‖((p:ℂ) * Complex.exp (y * Complex.I) + q * Complex.exp (-(y * Complex.I))) / 2‖ ^ 2 =
      ((p + q) / 2) ^ 2 - p * q * sin y ^ 2 := by
  have e : ((p:ℂ) * Complex.exp (y * Complex.I) + q * Complex.exp (-(y * Complex.I))) / 2 =
      (((p + q) / 2 * cos y : ℝ) : ℂ) + (((p - q) / 2 * sin y : ℝ) : ℂ) * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [e, Complex.norm_add_mul_I, sq_sqrt (by positivity)]
  linear_combination ((p + q) / 2) ^ 2 * sin_sq_add_cos_sq y

theorem prod_concentration (a : Fin n → ℝ) {c : ℝ} (hc : 0 < c) (hm : 1 / 2 ≤ endMass a (2 * c))
    (h : Fin n → Bool → ℝ) (h0 : ∀ i b, 0 ≤ h i b)
    (hl : ∀ i, |a i| ≤ 2 * c → |h i true - h i false| ≤ 9 / 10 * (h i true + h i false)) :
    Ex (fun x => (∏ i, h i (x i)) / (1 + |lin a x / c| ^ 2)) ≤
      80 * √(π / 2) * c * ∏ i, (h i true + h i false) / 2 := by
  set P := ∏ i, (h i true + h i false) / 2 with hP
  have hP0 : 0 ≤ P := prod_nonneg fun i _ => by linarith [h0 i true, h0 i false]
  let w (x : Cube n) := (∏ i, h i (x i)) / 2 ^ n
  have hw (x : Cube n) : 0 ≤ w x := div_nonneg (prod_nonneg fun i _ => h0 i _) (by positivity)
  have key (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ∑ x, w x * cos (t * (lin a x / c / 2)) ≤ P * exp (-((1 / (20 * c)) ^ 2 / 2) * t ^ 2) := by
    set u := t / (2 * c) with hu
    have hu1 : |u| * (2 * c) ≤ 1 := by
      rw [hu, abs_of_nonneg (div_nonneg ht.1 (by positivity)), div_mul_cancel₀ _ (by positivity)]
      exact ht.2
    let Z : ℂ := ∏ i, ((h i true : ℂ) * Complex.exp ((u * a i : ℝ) * Complex.I) +
      h i false * Complex.exp (-((u * a i : ℝ) * Complex.I))) / 2
    have e : ((∑ x, w x * cos (t * (lin a x / c / 2)) : ℝ)) = Z.re := by
      have k := sum_prod (R := ℂ) (n := n) fun i b =>
        (h i b : ℂ) * Complex.exp ((u * a i * sg b : ℝ) * Complex.I)
      have k2 : Z = ∏ i, ((h i true : ℂ) * Complex.exp ((u * a i * sg true : ℝ) * Complex.I) +
          h i false * Complex.exp ((u * a i * sg false : ℝ) * Complex.I)) / 2 := by
        refine prod_congr rfl fun i _ => ?_
        simp [sg]
      rw [k2, ← k, show (2:ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re,
        Complex.re_sum, sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [prod_mul_distrib, ← Complex.exp_sum, ← Complex.ofReal_prod, Complex.re_ofReal_mul,
        ← sum_mul, ← Complex.ofReal_sum, Complex.exp_ofReal_mul_I_re]
      simp only [w]
      rw [show ∑ i, u * a i * sg (x i) = t * (lin a x / c / 2) by
        rw [lin, hu]; simp only [mul_assoc, ← mul_sum]; field_simp]
      ring
    rw [e]
    refine (Complex.re_le_norm _).trans (le_of_sq_le_sq ?_ (by positivity))
    have hb (i : Fin n) : ‖((h i true : ℂ) * Complex.exp ((u * a i : ℝ) * Complex.I) +
        h i false * Complex.exp (-((u * a i : ℝ) * Complex.I))) / 2‖ ^ 2 ≤
        ((h i true + h i false) / 2) ^ 2 *
          exp (-(19 / 100 * if |a i| ≤ 2 * c then sin (u * a i) ^ 2 else 0)) := by
      rw [bit_norm]
      have p0 := mul_nonneg (h0 i true) (h0 i false)
      have s0 := sq_nonneg (sin (u * a i))
      split_ifs with hi
      · have k := pow_le_pow_left₀ (abs_nonneg _) (hl i hi) 2
        rw [sq_abs] at k
        have k1 : 19 / 100 * ((h i true + h i false) / 2) ^ 2 ≤ h i true * h i false := by nlinarith
        have k2 := mul_le_mul_of_nonneg_right k1 s0
        have k3 := mul_le_mul_of_nonneg_left (add_one_le_exp (-(19 / 100 * sin (u * a i) ^ 2)))
          (sq_nonneg ((h i true + h i false) / 2))
        linarith
      · simp only [mul_zero, neg_zero, exp_zero, mul_one]
        linarith [mul_nonneg p0 s0]
    rw [norm_prod, ← prod_pow]
    refine (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hb i).trans ?_
    rw [prod_mul_distrib, prod_pow, ← exp_sum, sum_neg_distrib, ← mul_sum, mul_pow, ← exp_natCast_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (sq_nonneg _)
    have k := light_sine hc hm hu1
    have k2 : u ^ 2 = t ^ 2 / (4 * c ^ 2) := by rw [hu]; field_simp; ring
    have k3 : ((2:ℕ):ℝ) * (-((1 / (20 * c)) ^ 2 / 2) * t ^ 2) = -(u ^ 2 / 100) := by
      rw [k2]; push_cast; field_simp; ring
    rw [k3]
    linarith [sq_nonneg u]
  have hh := end_concentration w (fun x => lin a x / c) hw hP0 (by positivity : 0 < 20 * c) key
  have e : Ex (fun x => (∏ i, h i (x i)) / (1 + |lin a x / c| ^ 2)) =
      ∑ x, w x / (1 + |lin a x / c| ^ 2) := by
    rw [Ex, sum_div]; exact sum_congr rfl fun x _ => by simp only [w]; ring
  rw [e]
  exact hh.trans_eq (by ring)

#print axioms prod_concentration
end
end Halfspace.Noise
