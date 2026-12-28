import High.RigidKernel
import High.RigidHead
import High.RigidPoly

/-! The tail of a halfspace with small weights, any threshold. -/
namespace Halfspace.Noise
open Real Finset MeasureTheory Polynomial
noncomputable section
variable {n : ℕ}

/-- A frequency that sees (1-δ) m of energy lies beyond the Gaussian root, by the loss. -/
lemma seen_large (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {m : ℝ} (hm : 0 < m) {δ t : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (h : (1 - δ) * m ≤ seen a t) :
    (1 - δ) * m * (1 + endLoss a (√m)⁻¹ / 200) ≤ t ^ 2 / 4 := by
  have h1 := h.trans (seen_le a ha t)
  have h2 : m / 2 ≤ t ^ 2 / 4 := by nlinarith
  have h3 (i : Fin n) : m / 200 * (a i ^ 2 * min 1 (a i ^ 2 / (√m)⁻¹ ^ 2)) +
      sin (t * a i / 2) ^ 2 ≤ t ^ 2 / 4 * a i ^ 2 := by
    have k := R4_lower (2 * (t * a i / 2))
    rw [R4, cos_two_mul, cos_sq'] at k
    set x := t * a i / 2 with hx
    set y := a i ^ 2 with hy
    have e : x ^ 2 = t ^ 2 / 4 * y := by rw [hx, hy]; ring
    have hy0 : 0 ≤ y := sq_nonneg _
    have k1 : m / 2 * y ≤ x ^ 2 := by rw [e]; exact mul_le_mul_of_nonneg_right h2 hy0
    have e1 : y / (√m)⁻¹ ^ 2 = m * y := by rw [inv_pow, sq_sqrt hm.le]; field_simp
    rw [e1, ← e]
    have k2 : m / 4 * (y * min 1 (m * y)) ≤ min (x ^ 2) (x ^ 4) := by
      have hmy : 0 ≤ m * y := by positivity
      have k3 := min_le_left (1:ℝ) (m * y)
      have k4 := min_le_right (1:ℝ) (m * y)
      refine le_min ?_ ?_
      · nlinarith [mul_le_mul_of_nonneg_left k3 hmy]
      · have : (m / 2 * y) ^ 2 ≤ (x ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) k1 2
        nlinarith [mul_le_mul_of_nonneg_left k4 hmy]
    have k5 : 4 * min (x ^ 2) (x ^ 4) ≤ min ((2 * x) ^ 2) ((2 * x) ^ 4) := by
      refine le_min ?_ ?_
      · linarith [min_le_left (x ^ 2) (x ^ 4), show (2 * x) ^ 2 = 4 * x ^ 2 by ring]
      · linarith [min_le_right (x ^ 2) (x ^ 4), show (2 * x) ^ 4 = 16 * x ^ 4 by ring,
          show 0 ≤ x ^ 4 by positivity]
    nlinarith
  have h4 := sum_le_sum fun i (_ : i ∈ univ) => h3 i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ha, mul_one] at h4
  change m / 200 * endLoss a (√m)⁻¹ + seen a t ≤ _ at h4
  have h5 : 0 ≤ endLoss a (√m)⁻¹ := sum_nonneg fun i _ => by positivity
  nlinarith [mul_nonneg (mul_nonneg hδ hm.le) h5]

/-- The polynomial test turns the tail into a combination of stabilities. -/
lemma tail_poly (f : Cube n → ℝ) {m : ℕ} (hm : 0 < m) (q : ℝ[X]) (h1 : q.eval 1 = 0)
    (h0 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ q.eval x) (hq : ∀ x : ℝ, 0 ≤ x → x ≤ exp (-2) → 1 ≤ q.eval x) :
    tail m f ≤ ∑ j ∈ range (q.natDegree + 1),
      -q.coeff j * (1 - stab (exp (-2 * ((j:ℝ) / m))) f) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have e : ∑ j ∈ range (q.natDegree + 1), -q.coeff j * (1 - stab (exp (-2 * ((j:ℝ) / m))) f) =
      ∑ A, coeff f A ^ 2 * q.eval (exp (-2 * ((A.card:ℝ) / m))) := by
    rw [eval_eq_sum_range] at h1
    simp only [one_pow, mul_one] at h1
    have e1 : ∑ j ∈ range (q.natDegree + 1), -q.coeff j * (1 - stab (exp (-2 * ((j:ℝ) / m))) f) =
        ∑ j ∈ range (q.natDegree + 1), q.coeff j * stab (exp (-2 * ((j:ℝ) / m))) f := by
      rw [← sub_eq_zero, ← sum_sub_distrib]
      rw [← neg_eq_zero, ← sum_neg_distrib, ← h1]
      exact sum_congr rfl fun j _ => by ring
    rw [e1]
    simp only [eval_eq_sum_range, stab, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => sum_congr rfl fun j _ => ?_
    rw [← exp_natCast_mul, ← exp_natCast_mul,
      show (A.card:ℝ) * (-2 * ((j:ℝ) / m)) = (j:ℝ) * (-2 * ((A.card:ℝ) / m)) by ring]
    ring
  rw [e]
  have h2 (A : Finset (Fin n)) : exp (-2 * ((A.card:ℝ) / m)) ≤ 1 := by
    rw [exp_le_one_iff]; nlinarith [show 0 ≤ (A.card:ℝ) / m by positivity]
  calc
    _ ≤ ∑ A : Finset (Fin n) with m < A.card, coeff f A ^ 2 * q.eval (exp (-2 * ((A.card:ℝ) / m))) := by
      refine sum_le_sum fun A hA => le_mul_of_one_le_right (sq_nonneg _) (hq _ (exp_pos _).le ?_)
      have : (m:ℝ) ≤ A.card := by exact_mod_cast (mem_filter.mp hA).2.le
      have := (one_le_div hm').mpr this
      exact exp_le_exp.mpr (by linarith)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ =>
      mul_nonneg (sq_nonneg _) (h0 _ (exp_pos _).le (h2 A))

/-- The combination of kernels is the integral of the polynomial. -/
lemma poly_kernel (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {m : ℕ} (q : ℝ[X]) (h1 : q.eval 1 = 0) :
    IntegrableOn (fun t => q.eval (exp (-2 * (seen a t / m))) / t ^ 2) (Set.Ioi 0) ∧
    ∑ j ∈ range (q.natDegree + 1), -q.coeff j * ker a ((j:ℝ) / m) =
      ∫ t in Set.Ioi (0:ℝ), q.eval (exp (-2 * (seen a t / m))) / t ^ 2 := by
  have hi (j : ℕ) := ((ker_integrable a ha (show 0 ≤ (j:ℝ) / m by positivity)).1).const_mul (-q.coeff j)
  have e : (fun t => q.eval (exp (-2 * (seen a t / m))) / t ^ 2) = fun t =>
      ∑ j ∈ range (q.natDegree + 1), -q.coeff j * ((1 - exp (-2 * ((j:ℝ) / m) * seen a t)) / t ^ 2) := by
    funext t
    rw [eval_eq_sum_range] at h1
    simp only [one_pow, mul_one] at h1
    rw [eval_eq_sum_range, ← sub_zero (∑ j ∈ range (q.natDegree + 1), q.coeff j * _), ← h1,
      ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [← exp_natCast_mul, show (j:ℝ) * (-2 * (seen a t / m)) = -2 * ((j:ℝ) / m) * seen a t by ring]
    ring
  rw [e]
  refine ⟨integrable_finsetSum _ fun j _ => hi j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hi j]
  exact sum_congr rfl fun j _ => by rw [integral_const_mul, ker]

/-- The integral of the polynomial is that of the step, up to δ. -/
lemma poly_integral (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {m : ℕ} (hm : 0 < m) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (q : ℝ[X]) (h1 : q.eval 1 = 0)
    (hq : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → q.eval x ≤ 1 + δ * (1 - x) ∧
      (exp (-2 * (1 - δ)) ≤ x → q.eval x ≤ δ * (1 - x))) :
    √(m:ℝ) * ∫ t in Set.Ioi (0:ℝ), q.eval (exp (-2 * (seen a t / m))) / t ^ 2 ≤
      1 / (2 * √(1 + endLoss a (√(m:ℝ))⁻¹ / 200)) + 2 * δ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hs := sqrt_pos.mpr hm'
  have hss := sq_sqrt hm'.le
  set L := 1 + endLoss a (√(m:ℝ))⁻¹ / 200 with hL
  have hL1 : 1 ≤ L := by
    have : 0 ≤ endLoss a (√(m:ℝ))⁻¹ := sum_nonneg fun i _ => by positivity
    rw [hL]; linarith
  have hLs := sqrt_pos.mpr (show 0 < L by linarith)
  have hδs := sqrt_pos.mpr (show 0 < 1 - δ by linarith)
  set T := 2 * (√(1 - δ) * √(m:ℝ) * √L) with hT
  have hT0 : 0 < T := by positivity
  have hT2 : T ^ 2 / 4 = (1 - δ) * m * L := by
    rw [hT, mul_pow, mul_pow, mul_pow, hss, sq_sqrt (by linarith), sq_sqrt (by linarith)]; ring
  have k := ker_integrable a ha (show 0 ≤ 1 / (m:ℝ) by positivity)
  have hi : IntegrableOn (fun t => (Set.Ici T).indicator (fun t => 1 / t ^ 2) t) (Set.Ioi 0) := by
    have hi0 : IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Set.Ici T) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr (inv_sq_integrable hT0)
    exact ((integrable_indicator_iff measurableSet_Ici).mpr hi0).integrableOn
  have h2 : ∫ t in Set.Ioi (0:ℝ), q.eval (exp (-2 * (seen a t / m))) / t ^ 2 ≤
      ∫ t in Set.Ioi (0:ℝ), ((Set.Ici T).indicator (fun t => 1 / t ^ 2) t +
        δ * ((1 - exp (-2 * (1 / (m:ℝ)) * seen a t)) / t ^ 2)) := by
    refine setIntegral_mono_on (poly_kernel a ha q h1).1 (hi.add (k.1.const_mul δ)) measurableSet_Ioi ?_
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have h3 : exp (-2 * (seen a t / m)) ≤ 1 := by
      rw [exp_le_one_iff]; nlinarith [div_nonneg (seen_nonneg a t) hm'.le]
    obtain ⟨h4, h5⟩ := hq _ (exp_pos _).le h3
    rw [show -2 * (1 / (m:ℝ)) * seen a t = -2 * (seen a t / m) by ring]
    set E := exp (-2 * (seen a t / m))
    rw [← mul_div_assoc]
    by_cases h6 : T ≤ t
    · rw [Set.indicator_of_mem (show t ∈ Set.Ici T from h6), ← add_div]
      gcongr
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ici T from h6), zero_add]
      gcongr
      refine h5 (exp_le_exp.mpr ?_)
      have h7 : seen a t ≤ (1 - δ) * m := by
        by_contra h
        have h8 := seen_large a ha hm' hδ.le hδ' (not_le.mp h).le
        rw [← hL, ← hT2] at h8
        have h9 : T ^ 2 ≤ t ^ 2 := by linarith
        exact h6 ((pow_le_pow_iff_left₀ hT0.le ht0.le two_ne_zero).mp h9)
      have := (div_le_iff₀ hm').mpr h7
      linarith
  have h3 : ∫ t in Set.Ioi (0:ℝ), (Set.Ici T).indicator (fun t => 1 / t ^ 2) t = 1 / T := by
    rw [setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr
      (show Set.Ici T ⊆ Set.Ioi 0 from fun t ht => hT0.trans_le ht), integral_Ici_eq_integral_Ioi]
    exact inv_sq_int hT0
  rw [integral_add hi (k.1.const_mul δ), h3, integral_const_mul] at h2
  have h4 := k.2 _ hs
  have h5 : √(m:ℝ) * (1 / (m:ℝ) / 2 * √(m:ℝ) + 1 / √(m:ℝ)) = 3 / 2 := by
    field_simp; rw [hss]; ring
  have h6 : √(m:ℝ) * (1 / T) ≤ 1 / (2 * √L) + δ / 2 := by
    have k1 : 1 / √(1 - δ) ≤ 1 + δ := by
      rw [div_le_iff₀ hδs]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, sq_sqrt (by linarith)]
      nlinarith [mul_nonneg hδ.le (show 0 ≤ 1 - δ - δ ^ 2 by nlinarith)]
    have k2 : √(m:ℝ) * (1 / T) = 1 / √(1 - δ) * (1 / (2 * √L)) := by rw [hT]; field_simp
    have k3 : 1 / (2 * √L) ≤ 1 / 2 := by
      gcongr; linarith [one_le_sqrt.mpr hL1]
    rw [k2]
    calc
      _ ≤ (1 + δ) * (1 / (2 * √L)) := by gcongr
      _ ≤ _ := by nlinarith
  calc
    _ ≤ √(m:ℝ) * (1 / T + δ * ker a (1 / m)) := mul_le_mul_of_nonneg_left h2 hs.le
    _ = √(m:ℝ) * (1 / T) + δ * (√(m:ℝ) * ker a (1 / m)) := by ring
    _ ≤ 1 / (2 * √L) + δ / 2 + δ * (3 / 2) := by
      rw [← h5]; gcongr
    _ = _ := by ring

/-- Step 5. Uniform in the dimension, the weights and the threshold. -/
theorem regular_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, ∀ {n : ℕ} (a : Fin n → ℝ) (s : ℝ),
      ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ τ) → (∀ x, lin a x ≠ s) →
      √(m:ℝ) * tail m (fun x => Real.sign (lin a x - s)) ≤
        radialSlope s * (2 / π) / √(1 + endLoss a (√(m:ℝ))⁻¹ / 200) + ε := by
  set δ := min (1 / 2) (ε / 8) with hδd
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 8 := min_le_right _ _
  obtain ⟨q, h1, hq⟩ := step_poly hδ hδ'
  set D := ∑ j ∈ range (q.natDegree + 1), |q.coeff j| * (8400 * ((j:ℝ) + 1)) with hD
  have hD0 : 0 ≤ D := sum_nonneg fun j _ => by positivity
  set τ := min (1 / 2) (ε / (4 * (D + 1))) with hτd
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτD : D * τ ≤ ε / 4 := by
    have h := min_le_right (1 / 2) (ε / (4 * (D + 1)))
    rw [← hτd, le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / τ) ^ 2)
  refine ⟨τ, hτ, min_le_left _ _, N + 1, by omega, ?_⟩
  intro m hm n a s ha hl hs
  have hm0 : 0 < m := by omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have hr := sqrt_pos.mpr hm'
  have hmτ : 1 / √(m:ℝ) ≤ τ := by
    have h : 1 / τ ≤ √(m:ℝ) := by
      refine le_sqrt_of_sq_le (hN.le.trans ?_)
      exact_mod_cast (by omega : N ≤ m)
    rw [div_le_iff₀ hτ] at h
    rw [div_le_iff₀ hr]; linarith
  have h2 := tail_poly (fun x => Real.sign (lin a x - s)) hm0 q h1 (fun x a b => (hq x a b).1)
    (fun x h0 h => (hq x h0 (h.trans (exp_le_one_iff.mpr (by norm_num)))).2.1 h)
  have h3 := poly_integral a ha hm0 hδ hδ' q h1 fun x a b => (hq x a b).2.2
  have h4 (j : ℕ) : √(m:ℝ) * (-q.coeff j * (1 - stab (exp (-2 * ((j:ℝ) / m)))
      (fun x => Real.sign (lin a x - s)))) ≤
      √(m:ℝ) * (2 * (radialSlope s * (2 / π)) * (-q.coeff j * ker a ((j:ℝ) / m))) +
        |q.coeff j| * (8400 * ((j:ℝ) + 1)) * (2 * τ) := by
    have k := stab_two_sided a ha s hs hτ (min_le_left _ _) hl (show 0 ≤ (j:ℝ) / m by positivity)
    set X := 1 - stab (exp (-2 * ((j:ℝ) / m))) (fun x => Real.sign (lin a x - s))
    set Y := radialSlope s * (2 / π * ker a ((j:ℝ) / m)) with hY
    have k1 : √(m:ℝ) * (4 * ((j:ℝ) / m) + 4200 * τ * √((j:ℝ) / m)) ≤ 4200 * ((j:ℝ) + 1) * (2 * τ) := by
      have e1 : √(m:ℝ) * (4 * ((j:ℝ) / m)) = 4 * j * (1 / √(m:ℝ)) := by
        field_simp; rw [sq_sqrt hm'.le]; ring
      have e2 : √(m:ℝ) * (4200 * τ * √((j:ℝ) / m)) = 4200 * τ * √(j:ℝ) := by
        rw [sqrt_div (by positivity)]; field_simp
      have e3 : √(j:ℝ) ≤ (j:ℝ) + 1 := by
        rw [sqrt_le_iff]
        have : (0:ℝ) ≤ j := by positivity
        constructor <;> nlinarith
      rw [mul_add, e1, e2]
      have e4 : 4 * (j:ℝ) * (1 / √(m:ℝ)) ≤ 4 * j * τ := by gcongr
      have e5 : 4200 * τ * √(j:ℝ) ≤ 4200 * τ * ((j:ℝ) + 1) := by gcongr
      nlinarith [mul_nonneg (show (0:ℝ) ≤ j by positivity) hτ.le]
    have k2 : -q.coeff j * (X - 2 * Y) ≤ |q.coeff j| *
        (2 * (4 * ((j:ℝ) / m) + 4200 * τ * √((j:ℝ) / m))) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg, show X - 2 * Y = 2 * (X / 2 - Y) by ring, abs_mul, abs_two]
      gcongr
    have k3 := mul_le_mul_of_nonneg_left k2 hr.le
    have k4 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 2 * |q.coeff j| by positivity)
    have k5 : √(m:ℝ) * (2 * (radialSlope s * (2 / π)) * (-q.coeff j * ker a ((j:ℝ) / m))) =
        √(m:ℝ) * (-q.coeff j * (2 * Y)) := by rw [hY]; ring
    rw [k5]
    linarith
  have h5 := mul_le_mul_of_nonneg_left h2 hr.le
  rw [mul_sum] at h5
  have h6 := h5.trans (sum_le_sum fun j _ => h4 j)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, ← hD, (poly_kernel a ha q h1).2] at h6
  set I := ∫ t in Set.Ioi (0:ℝ), q.eval (exp (-2 * (seen a t / m))) / t ^ 2
  have h7 := radialSlope_bounds s
  have h8 := two_div_pi_bounds
  have h9 : 0 ≤ radialSlope s * (2 / π) := mul_nonneg h7.1.le (by linarith [h8.1])
  have h10 : radialSlope s * (2 / π) ≤ 1 := by nlinarith [h7.1, h7.2, h8.1, h8.2]
  set P := radialSlope s * (2 / π)
  set R := √(1 + endLoss a (√(m:ℝ))⁻¹ / 200)
  calc
    _ ≤ 2 * P * (√(m:ℝ) * I) + D * (2 * τ) := by linarith
    _ ≤ 2 * P * (1 / (2 * R) + 2 * δ) + D * (2 * τ) := by gcongr
    _ = P / R + (4 * (P * δ) + 2 * (D * τ)) := by field_simp; ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h10 hδ.le]

#print axioms regular_tail
end
end Halfspace.Noise
