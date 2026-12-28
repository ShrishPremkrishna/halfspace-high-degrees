import High.RigidMain

/-! The equality case and the proposition Rigidity of Skeleton.lean. -/
namespace Halfspace.Noise
open Real Finset Filter Topology
noncomputable section
variable {n : ℕ}

lemma head_split (H : Finset (Fin n)) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    dot (onHead H a) (onHead H a) = 1 - dot (offHead H a) (offHead H a) := by
  rw [← ha, dot, dot, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ H <;> simp [onHead, offHead, h, sq]

/-- The loss of the whole is at most the head plus twice the loss of the scaled rest. -/
lemma loss_rest (H : Finset (Fin n)) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {m k S : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hmk : m ≤ 2 * k) (hS : 0 < S) (hS1 : S ≤ 1) :
    endLoss a (√m)⁻¹ ≤ 1 - dot (offHead H a) (offHead H a) +
      2 * endLoss (S⁻¹ • offHead H a) (√k)⁻¹ := by
  rw [← head_split H a ha, dot_self_eq, endLoss, endLoss, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have e1 (y : ℝ) {p : ℝ} (hp : 0 < p) : y / (√p)⁻¹ ^ 2 = p * y := by
    rw [inv_pow, sq_sqrt hp.le]; field_simp
  rw [e1 _ hm, e1 _ hk]
  set y := a i ^ 2 with hy
  have hy0 : 0 ≤ y := sq_nonneg _
  by_cases h : i ∈ H
  · have e2 : onHead H a i ^ 2 = y := by simp [onHead, h, hy]
    have e3 : (S⁻¹ • offHead H a) i = 0 := by simp [offHead, h]
    rw [e2, e3]
    have := mul_le_of_le_one_right hy0 (min_le_left 1 (m * y))
    simpa using this
  · have e2 : onHead H a i = 0 := by simp [onHead, h]
    have e3 : (S⁻¹ • offHead H a) i ^ 2 = (S⁻¹) ^ 2 * y := by simp [offHead, h, hy, mul_pow]
    rw [e2, e3]
    have hs : 1 ≤ (S⁻¹) ^ 2 := one_le_pow₀ ((one_le_inv₀ hS).mpr hS1)
    set z := (S⁻¹) ^ 2 * y
    have hz : y ≤ z := le_mul_of_one_le_left hy0 hs
    have hz0 : 0 ≤ z := hy0.trans hz
    have k1 : min 1 (m * y) ≤ 2 * min 1 (k * z) := by
      have k2 : k * y ≤ k * z := mul_le_mul_of_nonneg_left hz hk.le
      have k3 : m * y ≤ 2 * k * y := mul_le_mul_of_nonneg_right hmk hy0
      rcases min_cases 1 (k * z) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · linarith [min_le_left 1 (m * y)]
      · linarith [min_le_right 1 (m * y)]
    have k4 : 0 ≤ min 1 (m * y) := le_min zero_le_one (by positivity)
    calc
      _ ≤ z * (2 * min 1 (k * z)) := mul_le_mul hz k1 k4 hz0
      _ = _ := by ring

/-- A head of positive weight lowers the mean slope. -/
lemma slope_loss (h : Fin n → ℝ) (hh : dot h h ≤ 1) {S : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) :
    Ex (fun y => radialSlope ((0 - lin h y) / S)) ≤ k0 * (1 - dot h h / 8) := by
  have k1 (y : Cube n) : radialSlope ((0 - lin h y) / S) ≤
      k0 * (1 - 1 / 2 * lin h y ^ 2 + 1 / 8 * lin h y ^ 4) := by
    unfold radialSlope
    refine mul_le_mul_of_nonneg_left ?_ k0_pos.le
    have k2 : lin h y ^ 2 ≤ ((0 - lin h y) / S) ^ 2 := by
      rw [div_pow, zero_sub, neg_sq, le_div_iff₀ (by positivity)]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hS.le hS1)
    have k3 := exp_neg_le (show 0 ≤ lin h y ^ 2 / 2 by positivity)
    refine (exp_le_exp.mpr (show -((0 - lin h y) / S) ^ 2 / 2 ≤ -(lin h y ^ 2 / 2) by
      linarith)).trans (k3.trans_eq (by ring))
  refine (Ex_mono k1).trans ?_
  rw [Ex_mul_left, Ex_add, Ex_sub, Ex_const, Ex_mul_left, Ex_mul_left, Ex_sq, Ex_four]
  refine mul_le_mul_of_nonneg_left ?_ k0_pos.le
  have k4 : 0 ≤ ∑ i, h i ^ 4 := sum_nonneg fun i _ => by positivity
  nlinarith [dot_self_nonneg h, mul_nonneg (dot_self_nonneg h) (sub_nonneg.mpr hh)]

/-- A loss of ε₀ lowers the sharp constant by a fixed factor. -/
theorem strict_tail {ε₀ : ℝ} (h0 : 0 < ε₀) (h1 : ε₀ ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ {n : ℕ} (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 →
      (∀ x, lin a x ≠ 0) → ε₀ ≤ endLoss a (√(m:ℝ))⁻¹ →
      √(m:ℝ) * tail m (fun x => Real.sign (lin a x)) ≤ k0 * (2 / π) * θ := by
  set K := k0 * (2 / π) with hKd
  have hp : 0 < 2 / π := by positivity
  have hK : 0 < K := mul_pos k0_pos hp
  have hr : 1 < √(1 + ε₀ / 800) := by
    rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one (by linarith)
  have hr0 : 0 < √(1 + ε₀ / 800) := by linarith
  set θ₀ := max (1 / √(1 + ε₀ / 800)) (1 - ε₀ / 16) with hθ
  have t0 : 0 < θ₀ := lt_max_of_lt_left (by positivity)
  have t1 : θ₀ < 1 := max_lt ((div_lt_one hr0).mpr hr) (by linarith)
  have t2 : 1 / 2 ≤ θ₀ := le_trans (by linarith) (le_max_right _ _)
  set ε := K * (1 - θ₀) / 4 with hε
  have hε0 : 0 < ε := div_pos (mul_pos hK (by linarith)) (by norm_num)
  obtain ⟨m₀, h⟩ := split_tail (by positivity) (sharp_tail hε0) hε0
  refine ⟨(1 + θ₀) / 2, by linarith, by linarith, m₀ + 1, fun m hm n a ha hs hl => ?_⟩
  have hfin : K * θ₀ + 2 * ε = K * ((1 + θ₀) / 2) := by rw [hε]; ring
  rw [← hfin]
  have h2 := h m (by omega) a 0 ha hs
  simp only [sub_zero] at h2
  rcases h2 with k | ⟨H, hH, hS, k⟩
  · nlinarith
  refine k.trans (add_le_add ?_ (by linarith))
  set S := √(dot (offHead H a) (offHead H a)) with hSd
  have hS2 : S ^ 2 = dot (offHead H a) (offHead H a) := sq_sqrt (dot_self_nonneg _)
  have hon := head_split H a ha
  have hS1 : S ^ 2 ≤ 1 := by rw [hS2]; linarith [dot_self_nonneg (onHead H a)]
  have hS1' : S ≤ 1 := by nlinarith
  set l := endLoss (S⁻¹ • offHead H a) (√((m - H.card : ℕ):ℝ))⁻¹ with hld
  have hl0 : 0 ≤ l := sum_nonneg fun i _ => by positivity
  have hl1 : 1 ≤ √(1 + l / 200) := one_le_sqrt.mpr (by linarith [div_nonneg hl0 (show (0:ℝ) ≤ 200 by norm_num)])
  by_cases hbig : 1 - ε₀ / 2 ≤ S ^ 2
  · -- the rest carries the loss
    have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hk : (0:ℝ) < ((m - H.card : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < m - H.card)
    have hmk : (m:ℝ) ≤ 2 * ((m - H.card : ℕ):ℝ) := by
      exact_mod_cast (by omega : m ≤ 2 * (m - H.card))
    have k1 := loss_rest H a ha hm' hk hmk hS hS1'
    rw [← hS2, ← hld] at k1
    have k2 : ε₀ / 4 ≤ l := by linarith
    have k3 : √(1 + ε₀ / 800) ≤ √(1 + l / 200) := sqrt_le_sqrt (by linarith)
    refine (Ex_mono (G := fun _ => K * θ₀) fun y => ?_).trans_eq (Ex_const _)
    calc
      _ ≤ K / √(1 + ε₀ / 800) := by
        rw [hKd]; gcongr; exact slope_le _
      _ = K * (1 / √(1 + ε₀ / 800)) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · -- the head has weight
    have k1 := slope_loss (onHead H a) (by rw [hon, ← hS2]; linarith [sq_nonneg S]) hS hS1'
    rw [hon, ← hS2] at k1
    calc
      _ ≤ Ex (fun y => radialSlope ((0 - lin (onHead H a) y) / S) * (2 / π)) := by
        refine Ex_mono fun y => div_le_self ?_ hl1
        exact mul_nonneg (radialSlope_bounds _).1.le hp.le
      _ = Ex (fun y => radialSlope ((0 - lin (onHead H a) y) / S)) * (2 / π) := Ex_mul_right _ _
      _ ≤ k0 * (1 - ε₀ / 16) * (2 / π) := by
        refine mul_le_mul_of_nonneg_right (k1.trans ?_) hp.le
        exact mul_le_mul_of_nonneg_left (by linarith [not_le.mp hbig]) k0_pos.le
      _ = K * (1 - ε₀ / 16) := by rw [hKd]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The rigidity statement in the form needed by high_of_estimates. -/
theorem rigidity : Rigidity := by
  intro n M a hM hodd hunit hstrict hfail
  have hpos (j : ℕ) : 0 ≤ endLoss (a j) (√(M j : ℝ))⁻¹ := sum_nonneg fun i _ => by positivity
  have hK : 0 < k0 * (2 / π) := mul_pos k0_pos (by positivity)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨θ, h0, h1, m₀, h⟩ := strict_tail (lt_min hε one_pos) (min_le_right ε 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 - θ))
  filter_upwards [hM.eventually_ge_atTop (m₀ + N + 1)] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpos j)]
  by_contra hcon
  have k1 := h (M j) (by omega) (a j) (hunit j) (hstrict j) ((min_le_left _ _).trans (not_lt.mp hcon))
  have hm : (0:ℝ) < M j := by exact_mod_cast (hodd j).pos
  rw [tail_eq _ _ fun x => sign_sq (hstrict j x)] at k1
  have k2 := gauss_tail (hodd j)
  have k3 : k0 * (2 / π) / √((M j:ℝ) + 2) ≤
      1 - cMass (M j) (fun x => Real.sign (lin (a j) x)) := k2.trans (by linarith [hfail j])
  have k4 := (mul_le_mul_of_nonneg_left k3 (sqrt_nonneg (M j:ℝ))).trans k1
  have k5 : θ < √(M j:ℝ) / √((M j:ℝ) + 2) := by
    rw [← sqrt_div hm.le]
    refine lt_sqrt_of_sq_lt ?_
    rw [lt_div_iff₀ (by positivity)]
    have k6 : 2 / (1 - θ) < M j := hN.trans_le (by exact_mod_cast (by omega : N ≤ M j))
    rw [div_lt_iff₀ (by linarith)] at k6
    nlinarith [mul_pos h0 (sub_pos.mpr h1)]
  have k7 := mul_lt_mul_of_pos_left k5 hK
  have e : √(M j:ℝ) * (k0 * (2 / π) / √((M j:ℝ) + 2)) =
      k0 * (2 / π) * (√(M j:ℝ) / √((M j:ℝ) + 2)) := by ring
  linarith

/-- What is left for High once rigidity is proven. -/
theorem high_of_section_two (q : EndCut) (smooth : Eq4 q) (edge : Eq11 q)
    (mixed : Eq11 q → Eq5 q) (transverse : Eq11 q → Eq6 q) : Cutoff.High :=
  high_of_estimates rigidity q smooth edge mixed transverse

#print axioms strict_tail
#print axioms rigidity
#print axioms high_of_section_two
end
end Halfspace.Noise
