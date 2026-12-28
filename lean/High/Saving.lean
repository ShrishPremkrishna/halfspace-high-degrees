import High.Sharp
import Noise.SmoothSaving

/-! Convert (4) alone into both lower bounds needed at resonances. -/
namespace Halfspace.Noise
open Real Finset Filter Topology
noncomputable section
namespace SharpSeq
variable {n : ℕ → ℕ} (s : SharpSeq n)

theorem endJ_light (m : ℕ) (z : ℝ) :
    (z ^ 4 / 24 - √(s.ell m) * z ^ 6 / 720) * s.L m / s.d m ^ 2 ≤
      endJ (s.a m) (s.d m) z := by
  have hd := s.d_pos m
  rw [endJ]
  let c := z ^ 4 / 24 - √(s.ell m) * z ^ 6 / 720
  calc
    _ = s.d m ^ 2 * ∑ i ∈ s.light m, c * s.a m i ^ 4 / s.d m ^ 4 := by
      rw [← sum_div, ← mul_sum, SharpSeq.L]
      change c * _ / _ = _
      field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ((sum_le_sum ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => R4_nonneg _))) (sq_nonneg _)
      intro i hi
      have h := (mem_filter.mp hi).2
      have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, s.lightCut_sq] at h'
      exact Smoothing.light_bit hd h' z

lemma saving (m : ℕ) : (2/π/800) * s.scale m ≤ s.mainTerm m := by
  have e := mul_le_mul_of_nonneg_left (endJ_lower (s.a m) (s.d_pos m) (by norm_num : (1:ℝ) ≤ 2))
    (mul_nonneg (by positivity : (0:ℝ) ≤ 2/π) (s.d_pos m).le)
  unfold mainTerm scale ell
  linarith only [e]

lemma light_bound (m : ℕ) : (2/π) * s.L m / (12 * s.d m) -
    (2/π/90 * √(s.ell m)) * s.scale m ≤ s.mainTerm m := by
  have hd := s.d_pos m
  have h := s.L_le m
  rw [s.b_sq] at h
  have e := mul_le_mul_of_nonneg_left (s.endJ_light m 2)
    (mul_nonneg (by positivity : (0:ℝ) ≤ 2/π) hd.le)
  have h' := mul_le_mul_of_nonneg_left h (sqrt_nonneg (s.ell m))
  unfold mainTerm scale
  field_simp at e ⊢
  linarith only [e,h']

end SharpSeq

lemma bounds_of_expansion {q : EndCut} (h : Eq4 q) : SharpBounds q := by
  have near {n : ℕ → ℕ} (s : SharpSeq n) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ m in atTop, s.mainTerm m - ε * s.scale m ≤ s.gain q m := by
    filter_upwards [(h s).eventually (le_mem_nhds (neg_lt_zero.mpr hε))] with m hm
    rw [le_div_iff₀ (s.scale_pos m)] at hm
    linarith
  constructor
  · refine ⟨2/π/800, by positivity, ?_⟩
    intro n s ε hε
    filter_upwards [near s hε] with m hm
    linarith only [hm, s.saving m]
  · intro n s ε hε
    have ht : Tendsto (fun m => 2/π/90 * √(s.ell m)) atTop (𝓝 0) := by
      simpa using s.ell_zero.sqrt.const_mul (2/π/90)
    filter_upwards [near s (half_pos hε), ht.eventually_le_const (half_pos hε)] with m hm he
    linarith only [hm, s.light_bound m, mul_le_mul_of_nonneg_right he (s.scale_pos m).le]

#print axioms bounds_of_expansion
end
end Halfspace.Noise
