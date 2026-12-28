import High.Reduction
import High.Saving
import High.Rounding

namespace Halfspace.Noise
open Real Finset Filter Topology
noncomputable section

/-- The only consequence of rigidity required here. The inequality
C ≤ H implies scaled tail at least the Gaussian tail along the sequence. -/
def Rigidity : Prop :=
  ∀ (n M : ℕ → ℕ) (a : ∀ j, Fin (n j) → ℝ), Tendsto M atTop atTop →
    (∀ j, Odd (M j)) → (∀ j, ∑ i, a j i ^ 2 = 1) → (∀ j x, lin (a j) x ≠ 0) →
    (∀ j, cMass (M j) (fun x => Real.sign (lin (a j) x)) ≤ Cutoff.H (M j)) →
      Tendsto (fun j => endLoss (a j) (√(M j : ℝ))⁻¹) atTop (𝓝 0)

lemma max_bound {N : ℕ} (a : Fin N → ℝ) {d : ℝ} (hd : 0 < d) (i : Fin N) :
    |a i| ≤ d + √(endLoss a d) := by
  rcases le_or_gt |a i| d with h|h
  · exact h.trans (le_add_of_nonneg_right (sqrt_nonneg _))
  refine le_trans ?_ (le_add_of_nonneg_left hd.le)
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  have hi : d ^ 2 ≤ a i ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ hd.le h.le 2
  have e := single_le_sum (f := fun j => a j ^ 2 * min 1 (a j ^ 2 / d ^ 2))
    (fun _ _ => by positivity) (mem_univ i)
  rw [min_eq_left ((one_le_div (by positivity)).mpr hi), mul_one] at e
  exact e

theorem extract_sharp (rigid : Rigidity) (hf : ¬ OddHigh) :
    ∃ n, Nonempty (SharpSeq n) := by
  unfold OddHigh at hf
  push Not at hf
  choose M hm ho n a hu hs hfail using hf
  have ht : Tendsto M atTop atTop := tendsto_atTop_mono hm tendsto_id
  let d := fun j => (√(M j : ℝ))⁻¹
  have hd : ∀ j, 0 < d j := by
    intro j
    have hp : 0 < M j := (ho j).pos
    unfold d; positivity
  have hz : Tendsto d atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)).inv_tendsto_atTop
  have he := rigid n M a ht ho hu hs hfail
  refine ⟨n, ⟨{
    a := a, M := M, odd := ho, grows := ht
    h := fun j => d j + √(endLoss (a j) (d j))
    d := d, mesh := fun _ => rfl, unit := hu, strict := hs
    h_pos := fun j => add_pos_of_pos_of_nonneg (hd j) (sqrt_nonneg _)
    le := fun j => max_bound _ (hd j)
    h_zero := ?_, d_pos := hd, d_zero := hz
    loss_pos := fun j => endLoss_pos (hu j) (hd j)
    loss_zero := he, fail := hfail }⟩⟩
  simpa only [sqrt_zero,add_zero] using hz.add he.sqrt

/-- No placeholder axioms. This theorem is conditional on the stated estimates. -/
theorem high_of_estimates (rigid : Rigidity) (q : EndCut) (smooth : Eq4 q)
    (edge : Eq11 q) (mixed : Eq11 q → Eq5 q) (transverse : Eq11 q → Eq6 q) :
    Cutoff.High := by
  apply high_of_odd
  by_contra hf
  obtain ⟨n,⟨s⟩⟩ := extract_sharp rigid hf
  exact sharp_rounding q (bounds_of_expansion smooth) (mixed edge) (transverse edge) s

#print axioms high_of_estimates
end
end Halfspace.Noise
