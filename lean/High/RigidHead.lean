import High.Sharp
import Noise.NearHead

/-! The tail above a cutoff, and its passage to the bits outside a head. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

def tail (m : ℕ) (f : Cube n → ℝ) :=
  ∑ A : Finset (Fin n) with m < A.card, coeff f A ^ 2

lemma tail_nonneg (m : ℕ) (f : Cube n → ℝ) : 0 ≤ tail m f := sum_nonneg fun _ _ => sq_nonneg _

lemma energy_one (f : Cube n → ℝ) (hf : ∀ x, f x ^ 2 = 1) : ∑ A, coeff f A ^ 2 = 1 := by
  have h := parseval f f
  simp only [← sq, hf] at h
  rw [← h]; exact Ex_const _

lemma tail_eq (m : ℕ) (f : Cube n → ℝ) (hf : ∀ x, f x ^ 2 = 1) : tail m f = 1 - cMass m f := by
  have h := sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin n)))
    (fun A => A.card ≤ m) (fun A => coeff f A ^ 2)
  simp only [not_le, energy_one f hf] at h
  unfold tail cMass
  linarith

lemma sign_sq {z : ℝ} (hz : z ≠ 0) : Real.sign z ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [Real.sign_of_neg h]; norm_num
  · rw [Real.sign_of_pos h]; norm_num

lemma walsh_mix (H A : Finset (Fin n)) (x y : Cube n) :
    walsh (A \ H) x * walsh (A ∩ H) y = walsh A (headMix H x y) := by
  unfold walsh
  rw [← prod_inter_mul_prod_sdiff A H, mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [headMix, (mem_inter.mp hi).2]
  · exact prod_congr rfl fun i hi => by simp [headMix, (mem_sdiff.mp hi).2]

/-- Parseval in the head: fixing k bits costs at most k degrees. -/
theorem tail_head (H : Finset (Fin n)) (m : ℕ) (f : Cube n → ℝ) (hH : H.card ≤ m) :
    tail m f ≤ Ex fun y => tail (m - H.card) fun x => f (headMix H x y) := by
  let φ (B : Finset (Fin n)) (y : Cube n) := coeff (fun x => f (headMix H x y)) B
  have h1 (A : Finset (Fin n)) : coeff f A = coeff (φ (A \ H)) (A ∩ H) := by
    simp only [coeff, φ]
    rw [← mix_mean H]
    refine Ex_congr fun y => ?_
    rw [← Ex_mul_right]
    exact Ex_congr fun x => by rw [mul_assoc, walsh_mix]
  have h2 : (Ex fun y => tail (m - H.card) fun x => f (headMix H x y)) =
      ∑ p ∈ (univ.filter fun B : Finset (Fin n) => m - H.card < B.card) ×ˢ
        (univ : Finset (Finset (Fin n))), coeff (φ p.1) p.2 ^ 2 := by
    rw [sum_product]
    simp only [tail]
    rw [Ex_sum]
    refine sum_congr rfl fun B _ => ?_
    have h := parseval (φ B) (φ B)
    simp only [← sq] at h
    exact h
  rw [h2, tail]
  calc
    _ = ∑ A : Finset (Fin n) with m < A.card, coeff (φ (A \ H)) (A ∩ H) ^ 2 :=
      sum_congr rfl fun A _ => by rw [h1]
    _ = ∑ p ∈ (univ.filter fun A : Finset (Fin n) => m < A.card).image
        (fun A => (A \ H, A ∩ H)), coeff (φ p.1) p.2 ^ 2 := by
      rw [sum_image]
      intro A _ B _ h
      simp only [Prod.mk.injEq] at h
      rw [← sdiff_union_inter A H, ← sdiff_union_inter B H, h.1, h.2]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
      intro p hp
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hp
      have h3 := (mem_filter.mp hA).2
      have h4 := card_sdiff_add_card_inter A H
      have h5 := card_le_card (inter_subset_right : A ∩ H ⊆ H)
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
      omega

/-- The rest of a halfspace after its head has been fixed. -/
lemma head_sign (H : Finset (Fin n)) (a : Fin n → ℝ) (s : ℝ) (x y : Cube n) :
    lin a (headMix H x y) - s = lin (offHead H a) x - (s - lin (onHead H a) y) := by
  conv_lhs => rw [← head_add H a]
  rw [lin_add, lin_mix_on, lin_mix_off]; ring

#print axioms tail_head
end
end Halfspace.Noise
