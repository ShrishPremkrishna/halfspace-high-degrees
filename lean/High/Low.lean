import High.Skeleton

/-! The rounding argument uses the expansion (4) from below only. This is the
weaker statement, for one cutoff function, and the skeleton closed with it. -/
namespace Halfspace.Noise
open Real Finset Filter Topology
noncomputable section

/-- The lower half of (4): gain ≥ main term − o(d ℓ). -/
def Eq4Low (q : EndCut) : Prop :=
  ∀ {n : ℕ → ℕ} (s : SharpSeq n), s.Lower (s.gain q) s.mainTerm

theorem Eq4.low {q : EndCut} (h : Eq4 q) : Eq4Low q := by
  intro n s ε hε
  filter_upwards [(h s).eventually (le_mem_nhds (neg_lt_zero.mpr hε))] with m hm
  rw [le_div_iff₀ (s.scale_pos m)] at hm
  linarith

theorem bounds_of_low {q : EndCut} (h : Eq4Low q) : SharpBounds q := by
  constructor
  · refine ⟨2/π/800, by positivity, ?_⟩
    intro n s ε hε
    filter_upwards [h s ε hε] with m hm
    linarith only [hm, s.saving m]
  · intro n s ε hε
    have ht : Tendsto (fun m => 2/π/90 * √(s.ell m)) atTop (𝓝 0) := by
      simpa using s.ell_zero.sqrt.const_mul (2/π/90)
    filter_upwards [h s (ε/2) (half_pos hε), ht.eventually_le_const (half_pos hε)] with m hm he
    linarith only [hm, s.light_bound m, mul_le_mul_of_nonneg_right he (s.scale_pos m).le]

/-- The skeleton with only the lower half of (4), for any one cutoff function. -/
theorem high_of_low (rigid : Rigidity) (q : EndCut) (smooth : Eq4Low q)
    (edge : Eq11 q) (mixed : Eq11 q → Eq5 q) (transverse : Eq11 q → Eq6 q) :
    Cutoff.High := by
  apply high_of_odd
  by_contra hf
  obtain ⟨n,⟨s⟩⟩ := extract_sharp rigid hf
  exact sharp_rounding q (bounds_of_low smooth) (mixed edge) (transverse edge) s

#print axioms high_of_low
end
end Halfspace.Noise
