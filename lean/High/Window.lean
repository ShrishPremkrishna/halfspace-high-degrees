import High.LocalPhase

namespace Halfspace.Noise
open Real Finset Filter Topology
noncomputable section
variable {n : ℕ → ℕ} {s : SharpSeq n}

lemma SharpSeq.mesh_sq (s : SharpSeq n) (j : ℕ) : s.d j^2 * s.M j = (1:ℝ) := by
  have h : 0 < (s.M j:ℝ) := by exact_mod_cast (s.odd j).pos
  rw [s.mesh,inv_pow,sq_sqrt h.le,inv_mul_cancel₀ h.ne']

lemma SharpSeq.beta_zero (s : SharpSeq n) : Tendsto s.β atTop (𝓝 0) := by
  have h := s.beta_small.mul s.ell_zero
  rw [zero_mul] at h
  exact h.congr fun j => div_mul_cancel₀ _ (s.ell_pos j).ne'

namespace Circle
/-- A mixed product, allowing up to three deletions and a Poisson interpolation
between no restoration and full restoration of a deleted coordinate. -/
structure Hybrid (s : SharpSeq n) where
  I : ∀ j, Finset (Fin (n j))
  p : ℕ → ℝ
  l : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ p j
  order : ∀ j, p j ≤ l j
  lower : ∀ j, 1-3*s.h j^2 ≤ variance (s.a j) (I j) (p j)
  upper : ∀ j, variance (s.a j) (I j) (l j) ≤ 1

namespace Hybrid
variable (g : Hybrid s)
def V (j : ℕ) := variance (s.a j) (g.I j) (g.p j)
def W (j : ℕ) := middle (s.a j) (g.I j) (g.l j)
def μ (j : ℕ) := mean (s.a j) (g.I j) (g.l j)
def kernel (j : ℕ) := Q (s.a j) (g.I j) (g.p j) (g.l j)

lemma weight (j : ℕ) : 0 ≤ g.l j := (g.nonneg j).trans (g.order j)

lemma variance_limit : Tendsto g.V atTop (𝓝 1) := by
  have h : Tendsto (fun j => 1 - 3*s.h j^2) atTop (𝓝 1) := by
    simpa using ((s.h_zero.pow 2).const_mul 3).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds g.lower ?_
  exact fun j => (add_le_add (g.order j) le_rfl).trans (g.upper j)

/-- All fixed offsets from a moving boundary with normalized location tending
to one lie in the support window used in the contour estimates. -/
lemma inside {t : ℕ → ℝ} (ht : Tendsto (fun j => s.d j * t j) atTop (𝓝 1)) :
    ∀ᶠ j in atTop, 0 ≤ t j ∧ |s.d j*t j| ≤ 2 ∧ s.b j*t j ≤ 1/2 := by
  have hb : Tendsto (fun j => s.b j*t j) atTop (𝓝 0) := by
    have e := ht.mul s.ell_zero.sqrt
    rw [sqrt_zero, mul_zero] at e
    exact e.congr fun j => by unfold SharpSeq.b; ring
  filter_upwards [ht.eventually (le_mem_nhds zero_lt_one),
    ht.eventually_le_const (by norm_num : (1:ℝ) < 2),
    hb.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with j h0 h2 h3
  exact ⟨nonneg_of_mul_nonneg_right h0 (s.d_pos j), by rwa [abs_of_nonneg h0], h3⟩

lemma centered {t u : ℕ → ℝ} {δ y : ℝ}
    (ht : Tendsto (fun j => s.d j * t j) atTop (𝓝 1))
    (hu : Tendsto (fun j => s.d j * u j) atTop (𝓝 1))
    (hδ : ∀ j, t j - u j = δ)
    (hw : Tendsto (fun j => s.d j * (g.W j (t j) (u j) - s.M j)) atTop (𝓝 y)) (x : ℝ) :
    Tendsto (fun j => g.kernel j (t j) (u j) (z 1 (s.d j*x)) / z 1 (s.d j*x)^s.M j)
      atTop (𝓝 (wave δ y x)) := by
  apply (centered_limit s.d_pos s.d_zero s.mesh_sq g.variance_limit hw δ x).congr_dist
  have hlim : Tendsto (fun j => 96*x^2*s.ell j + 3*δ^4*s.β j + s.d j * |x| * δ^2/2)
      atTop (𝓝 0) := by
    simpa using ((s.ell_zero.const_mul (96*x^2)).add (s.beta_zero.const_mul (3*δ^4))).add
      (((s.d_zero.mul_const |x|).mul_const (δ^2)).div_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [inside ht,inside hu] with j h1 h2
  rw [dist_comm,dist_eq_norm, ← sub_div,norm_div,norm_pow,z_norm zero_le_one,one_pow,div_one]
  have b := local_bound (g.nonneg j) (g.weight j) h1.1 h2.1 (s.d_pos j)
    h1.2.1 h2.2.1 (s.a j) (g.I j) (s.unit j) x
  rw [hδ] at b
  exact b

#print axioms centered
end Hybrid
end Circle
end
end Halfspace.Noise
