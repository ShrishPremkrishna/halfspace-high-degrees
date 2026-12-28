import High.Sharp
import Noise.NearMain

/-! The disagreement of a halfspace at small noise from both sides. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory
noncomputable section
variable {n : ℕ}

/-- mask_bound from both sides. The library proves the upper half. -/
theorem mask_two_sided (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s) {d : ℝ}
    (hd : 0 < d) (hd' : d ^ 2 ≤ 1) :
    |(1 - stab (1 - 2 * d ^ 2) (fun x => Real.sign (lin a x - s))) / 2 -
      d * dot (affineChow a s) (maskDir a d)| ≤ d ^ 2 := by
  rw [end_disagreement a s d hs, mul_div_cancel_left₀ _ two_ne_zero, parseval, sum_sets]
  have h0 : coeff (meanSign a d) ∅ = 0 := by
    rw [coeff_mean]; exact sum_eq_zero fun I _ => by rw [coeff_mask_empty, mul_zero]
  have h1 : ∑ i, coeff (fun x => Real.sign (lin a x - s)) {i} * coeff (meanSign a d) {i} =
      d * dot (affineChow a s) (maskDir a d) := by
    rw [dot, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_single, maskDir, affineChow]; field_simp
  rw [h0, mul_zero, zero_add, h1, add_sub_cancel_left]
  set t := univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card)
  have h2 := sum_mul_sq_le_sq_mul_sq t (coeff fun x => Real.sign (lin a x - s))
    (coeff (meanSign a d))
  have h3 := mean_tail a hd' 2 t (fun A hA => (mem_filter.mp hA).2)
  have h4 : ∑ A ∈ t, coeff (fun x => Real.sign (lin a x - s)) A ^ 2 ≤ 1 :=
    (sum_le_univ_sum_of_nonneg fun A => sq_nonneg _).trans
      (energy_le_one _ fun x => abs_sign_le _)
  refine abs_le_of_sq_le_sq (h2.trans ?_) (sq_nonneg d)
  calc
    _ ≤ 1 * (d ^ 2) ^ 2 := mul_le_mul h4 h3 (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- maskDir_test is an equality when the test is the direction itself. -/
theorem maskDir_self (a : Fin n → ℝ) {d : ℝ} (hd : 0 < d) :
    dot a (maskDir a d) = sparseMean a d abs / d := by
  rw [eq_div_iff hd.ne']
  have h (I : Cube n) : Ex (fun x => maskSign a I x * lin (maskVec a I) x) =
      ∑ i, a i * coeff (maskSign a I) {i} := by
    rw [Ex_mul_lin]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_single]
    cases hi : I i
    · rw [← coeff_single, coeff_mask_zero a I (mem_singleton_self i) hi]; simp [maskVec, hi]
    · simp [maskVec, hi]
  have e : dot a (maskDir a d) * d =
      ∑ I, maskWeight d I * Ex (fun x => maskSign a I x * lin (maskVec a I) x) := by
    simp only [h, mul_sum]
    rw [sum_comm, dot, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [maskDir, mul_assoc, div_mul_cancel₀ _ hd.ne', coeff_mean, mul_sum]
    exact sum_congr rfl fun I _ => by ring
  rw [e, sparseMean]
  refine sum_congr rfl fun I _ => congrArg _ (Ex_congr fun x => ?_)
  rw [maskSign]
  rcases lt_trichotomy (lin (maskVec a I) x) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · rw [h]; simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

/-- The characteristic function of a flipped sum, in the frequency of the weights. -/
def flipCF (a : Fin n → ℝ) (d t : ℝ) := ∏ i, (1 - d ^ 2 * (1 - cos (t * a i)))

theorem flip_moment (a : Fin n → ℝ) {d : ℝ} (hd : 0 < d) :
    sparseMean a d abs = 2 / π * ∫ t in Set.Ioi (0:ℝ), (1 - flipCF a d t) / t ^ 2 := by
  have h := (sparse_moment a hd).2
  have h1 := integral_comp_mul_left_Ioi (fun t => (1 - flipCF a d t) / t ^ 2) 0 (inv_pos.mpr hd)
  rw [mul_zero, inv_inv, smul_eq_mul] at h1
  have h2 : ∀ z : ℝ, (1 - flipCF a d (d⁻¹ * z)) / (d⁻¹ * z) ^ 2 =
      d ^ 2 * ((1 - sparseCF a d z) / z ^ 2) := by
    intro z
    have e : flipCF a d (d⁻¹ * z) = sparseCF a d z :=
      prod_congr rfl fun i _ => by rw [show d⁻¹ * z * a i = z * a i / d by ring]
    rw [e]
    by_cases hz : z = 0
    · simp [hz]
    · field_simp
  simp only [h2, integral_const_mul] at h1
  rw [div_eq_iff hd.ne'] at h
  rw [h]
  have h3 : d * ∫ z in Set.Ioi (0:ℝ), (1 - sparseCF a d z) / z ^ 2 =
      ∫ t in Set.Ioi (0:ℝ), (1 - flipCF a d t) / t ^ 2 := by
    apply mul_left_cancel₀ hd.ne'
    rw [← h1]; ring
  rw [← h3]; ring

/-- Step 2: the disagreement of a regular halfspace, from both sides. -/
theorem flip_two_sided (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) (s : ℝ)
    (hs : ∀ x, lin a x ≠ s) {h : ℝ} (hp : 0 < h) (hu : h ≤ 1 / 2) (hl : ∀ i, |a i| ≤ h)
    {d : ℝ} (hd : 0 < d) (hd' : d ^ 2 ≤ 1) :
    |(1 - stab (1 - 2 * d ^ 2) (fun x => Real.sign (lin a x - s))) / 2 -
      radialSlope s * (2 / π * ∫ t in Set.Ioi (0:ℝ), (1 - flipCF a d t) / t ^ 2)| ≤
        d ^ 2 + 4200 * h * d := by
  have h1 := mask_two_sided a s hs hd hd'
  have h2 := affine_chow_bound a s ha hp hu hl
  have h3 := (sqrt_le_sqrt (maskDir_norm a hd hd')).trans_eq sqrt_one
  have h4 := abs_dot_le (affineChow a s - radialSlope s • a) (maskDir a d)
  have h5 := h4.trans (mul_le_mul h2 h3 (sqrt_nonneg _) (by positivity))
  rw [dot_sub_left, dot_smul_left, maskDir_self a hd, flip_moment a hd, mul_one] at h5
  set X := 2 / π * ∫ t in Set.Ioi (0:ℝ), (1 - flipCF a d t) / t ^ 2
  have h6 := mul_le_mul_of_nonneg_left h5 hd.le
  rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, mul_sub,
    show d * (radialSlope s * (X / d)) = radialSlope s * X by field_simp] at h6
  calc
    _ = |((1 - stab (1 - 2 * d ^ 2) (fun x => Real.sign (lin a x - s))) / 2 -
      d * dot (affineChow a s) (maskDir a d)) + (d * dot (affineChow a s) (maskDir a d) -
        radialSlope s * X)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

#print axioms flip_two_sided
end
end Halfspace.Noise
