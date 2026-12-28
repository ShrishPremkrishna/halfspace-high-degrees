import High.Join
import Challenge
import Noise.NearWalsh

/-! The independent statements, their proofs, and the refutation of the altered ones. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

lemma H_eq (m : ℕ) : HighDegree.H (2/π) m = Cutoff.H m := rfl
lemma C_eq (m : ℕ) (f : Cube n → ℝ) : HighDegree.C m f = cMass m f := rfl
lemma half_eq (a : Fin n → ℝ) (s b : ℝ) : HighDegree.half a s b = Cutoff.half a s b := rfl

lemma half_sq (a : Fin n → ℝ) {s b : ℝ} (hb : b = 1 ∨ b = -1) (x : Cube n) :
    HighDegree.half a s b x ^ 2 = 1 := by
  unfold HighDegree.half
  split_ifs with h
  · rcases hb with rfl|rfl <;> norm_num
  · rcases lt_or_gt_of_ne (sub_ne_zero.mpr h) with h|h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [Real.sign_of_pos h]; norm_num

lemma mass_le_one (m : ℕ) (a : Fin n → ℝ) {s b : ℝ} (hb : b = 1 ∨ b = -1) :
    HighDegree.C m (HighDegree.half a s b) ≤ 1 := by
  rw [C_eq]
  let f : Cube n → ℝ := HighDegree.half a s b
  have h : ∑ A : Finset (Fin n), coeff f A ^ 2 = 1 := by
    have h := parseval f f
    have e : Ex (fun x => f x * f x) = 1 := by
      rw [Ex_congr (G := fun _ => 1) fun x => by rw [← pow_two]; exact half_sq a hb x]
      simp [Ex]
    rw [e] at h
    rw [h]; exact sum_congr rfl fun _ _ => pow_two _
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

lemma half_scale (a : Fin n → ℝ) (s b : ℝ) {c : ℝ} (hc : 0 < c) :
    HighDegree.half (fun i => c * a i) (c*s) b = HighDegree.half a s b := by
  funext x
  have e : ∑ i, c * a i * (if x i then (1:ℝ) else -1) = c * ∑ i, a i * (if x i then (1:ℝ) else -1) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  unfold HighDegree.half
  rw [e]
  by_cases h : ∑ i, a i * (if x i then (1:ℝ) else -1) = s
  · rw [h]; simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h (mul_left_cancel₀ hc.ne' h'), ← mul_sub]
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr h) with h|h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hc h)]
    · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hc h)]

/-- Without weights the function is constant and has weight one in degree zero. -/
lemma mass_zero (m : ℕ) {s b : ℝ} (hb : b = 1 ∨ b = -1) :
    1 ≤ HighDegree.C m (HighDegree.half (fun _ : Fin n => (0:ℝ)) s b) := by
  let f : Cube n → ℝ := HighDegree.half (fun _ : Fin n => (0:ℝ)) s b
  let v := f fun _ => true
  have hv : v^2 = 1 := half_sq _ hb _
  have hf (x : Cube n) : f x = v := by simp [f, v, HighDegree.half]
  have he : coeff f ∅ = v := by
    unfold coeff
    rw [Ex_congr (G := fun _ => v) fun x => by rw [hf x]; simp [walsh]]
    simp [Ex]
  rw [C_eq]
  have h := single_le_sum (s := ({A : Finset (Fin n) | A.card ≤ m} : Finset _))
    (f := fun A => coeff f A ^ 2) (fun _ _ => sq_nonneg _)
    (show ∅ ∈ ({A : Finset (Fin n) | A.card ≤ m} : Finset _) by simp)
  simp only [he, hv] at h
  exact h

lemma one_sum : ∑ i : Fin 1, (fun _ => (1:ℝ)) i ^ 2 = 1 := by simp

/-- The full theorem, as stated in Challenge.lean. -/
theorem main : HighDegree.main := by
  obtain ⟨m₀, δ, hd, h⟩ := goal
  refine ⟨max m₀ 1, δ, hd, fun n a s b hb => ⟨fun m hm => ?_, fun ha hs m hm => ?_⟩⟩
  swap
  · exact h n a ha s b hb m hm (.inr hs)
  have hm0 := (le_max_left _ _).trans hm
  have hm1 := (le_max_right _ _).trans hm
  rcases (sum_nonneg fun i _ => sq_nonneg (a i) : 0 ≤ ∑ i, a i ^ 2).eq_or_lt with h0|h0
  · have ha : a = fun _ => 0 := by
      funext i
      exact pow_eq_zero_iff two_ne_zero |>.mp
        ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (a i)).mp h0.symm i (mem_univ i))
    have h1 := h 1 (fun _ => 1) one_sum 0 1 (.inl rfl) m hm1 (.inl hm0)
    rw [ha]
    exact (h1.trans_le (mass_le_one m _ (.inl rfl))).trans_le (mass_zero m hb)
  · have hr := sqrt_pos.mpr h0
    have hc : 0 < (√(∑ i, a i ^ 2))⁻¹ := inv_pos.mpr hr
    rw [← half_scale a s b hc]
    refine h n _ ?_ _ b hb m hm1 (.inl hm0)
    simp only [mul_pow]
    rw [← mul_sum, inv_pow, sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']

/-- The theorem for each fixed degree, as stated in Challenge.lean. -/
theorem fixed : HighDegree.fixed := by
  intro m hm
  obtain ⟨δ, hd, h⟩ := Fix.fixed m hm
  exact ⟨δ, hd, fun n a s b hb ha hs => h n a ha hs s b hb⟩

lemma three_large {m : ℕ} (hm : 3 ≤ m) : 1 < HighDegree.H (3/π) m := by
  have h : (7/6:ℝ) ≤ ∑ j ∈ range (m+1) with 2*j+1 ≤ m,
      ((2*j).choose j : ℝ) / (4^j * (2*(j:ℝ)+1)) := by
    have hs : ({0,1} : Finset ℕ) ⊆ {j ∈ range (m+1) | 2*j+1 ≤ m} := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      simp only [mem_filter, mem_range]
      omega
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun j _ _ => by positivity)
    rw [sum_pair zero_ne_one]; norm_num
  calc (1:ℝ) < 3/π*(7/6) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ pi_pos]; linarith [pi_lt_d2]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem reject_main : ¬ HighDegree.mainThree := by
  rintro ⟨m₀, δ, -, h⟩
  have h1 := (h 1 (fun _ => 1) 0 1 (.inl rfl)).1 (max m₀ 3) (le_max_left _ _)
  exact absurd (h1.trans_le (mass_le_one _ _ (.inl rfl))) (three_large (le_max_right _ _)).not_gt

theorem reject_fixed : ¬ HighDegree.fixedThree := by
  intro h
  obtain ⟨δ, hd, h⟩ := h 3 (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (1/δ^2)
  have hk0 : (0:ℝ) < k := lt_trans (by positivity) hk
  have hr : 0 < √(k:ℝ) := sqrt_pos.mpr hk0
  have h1 := h k (fun _ => (√(k:ℝ))⁻¹) 0 1 (.inl rfl)
    (by simp only [inv_pow, sq_sqrt hk0.le, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ hk0.ne')
    (fun _ => by
      rw [abs_of_pos (inv_pos.mpr hr)]
      refine inv_le_of_inv_le₀ hd (le_sqrt_of_sq_le ?_)
      rw [inv_pow, ← one_div]; exact hk.le)
  exact absurd (h1.trans_le (mass_le_one _ _ (.inl rfl))) (three_large le_rfl).not_gt

end

theorem _root_.HighDegree.verifiedMain : HighDegree.main := main
theorem _root_.HighDegree.verifiedFixed : HighDegree.fixed := fixed

#print axioms high
#print axioms Fix.fixed
#print axioms goal
#print axioms main
#print axioms fixed
#print axioms reject_main
#print axioms reject_fixed
#print axioms HighDegree.verifiedMain
#print axioms HighDegree.verifiedFixed
end Halfspace.Noise
