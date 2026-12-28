import High.Contour

/-! Uniform use of (7) on the support, allowing any three deletions.
Only total variance of the remaining factors matters. -/
namespace Halfspace.Noise.Circle
open Real Finset Filter Topology
noncomputable section
variable {n : ℕ → ℕ} (s : SharpSeq n)

def lights (j : ℕ) := univ.filter (fun i => |s.a j i| ≤ 2 * s.b j)

lemma light_freq {j : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : s.b j*t ≤ 1/2)
    {i : Fin (n j)} (hi : i ∈ lights s j) : |s.a j i| * t ≤ 1 := by
  linarith only [h,mul_le_mul_of_nonneg_right (mem_filter.mp hi).2 ht]

lemma subset_light (j : ℕ) (I : Finset (Fin (n j))) :
    (∑ i ∈ I, s.a j i ^ 2) - (∑ i ∈ I with i ∈ lights s j, s.a j i ^ 2) ≤
      1 - endMass (s.a j) (2 * s.b j) := by
  let f := fun i => s.a j i ^ 2
  let P := fun i => i ∈ lights s j
  have E := sum_filter_add_sum_filter_not I P f
  have U := sum_filter_add_sum_filter_not univ P f
  have A : ∑ i ∈ I with ¬ P i, f i ≤ ∑ i with ¬ P i, f i := by
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _)) fun _ _ _ => sq_nonneg _
  have B : univ.filter P = lights s j := by ext i; simp [P]
  rw [B, show ∑ i, f i = 1 from s.unit j] at U
  change (∑ i ∈ I, f i) - (∑ i ∈ I with P i, f i) ≤ 1 - ∑ i ∈ lights s j, f i
  linarith only [E,U,A]

lemma retained :
    ∀ᶠ j in atTop, ∀ (I : Finset (Fin (n j))) (p : ℝ),
      1-3*s.h j^2 ≤ p + ∑ i ∈ I, s.a j i ^ 2 →
      1/4 ≤ p + ∑ i ∈ I with i ∈ lights s j, s.a j i ^ 2 := by
  have eh : Tendsto (fun j => s.h j ^ 2) atTop (𝓝 0) := by simpa using s.h_zero.pow 2
  filter_upwards [eh.eventually_le_const (by norm_num : (0:ℝ) < 1/12),
    s.ell_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with j hh he I p hm
  linarith only [hh, he, hm, s.small_mass j, subset_light s j I]

theorem eventual_contour :
    ∀ᶠ j in atTop, ∀ (I : Finset (Fin (n j))) (p l t u v θ : ℝ),
    0 ≤ p → p ≤ l → 1-3*s.h j^2 ≤ p + ∑ i ∈ I, s.a j i ^ 2 →
    l + ∑ i ∈ I, s.a j i ^ 2 ≤ 1 →
    0 ≤ t → 0 ≤ u → s.b j*t ≤ 1/2 → s.b j*u ≤ 1/2 →
    |v| ≤ 1/2 → |v| * t ≤ 1 → |θ| ≤ π →
    ‖Q (s.a j) I p l t u (z (exp v) θ)‖ ≤
      exp (v*mean (s.a j) I l t + 6145 - ((t-u)^2+t*u*θ^2)/6144) := by
  filter_upwards [retained s] with j h I p l t u v θ hp hl hm hm' ht hu hb hb' hv hv' hθ
  exact contour hv hv' hθ ht hu hp hl (s.a j) I (lights s j)
    (fun _ hi => ⟨light_freq s ht hb hi,light_freq s hu hb' hi⟩) hm' (h I p hm)

#print axioms eventual_contour
end
end Halfspace.Noise.Circle
