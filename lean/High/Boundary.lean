import High.LocalIntegral
import High.Mean

/-! A center for each interpolation product. Only the parameters at the
given index enter its choice. No uniform relation between d and ℓ is needed. -/
namespace Halfspace.Noise.Circle.Hybrid
open Real Filter Topology
noncomputable section
variable {n : ℕ → ℕ} {s : SharpSeq n} (g : Hybrid s)

lemma root_exists (j : ℕ) (he : error s j ≤ 1/2) :
    ∃ t : ℝ, 1 ≤ s.d j * t ∧ s.d j*t ≤ 2 ∧ g.μ j t = s.M j := by
  have hd := s.d_pos j
  let a := 1/s.d j
  let b := 2/s.d j
  have ea : s.d j * a = 1 := by unfold a; field_simp
  have eb : s.d j * b = 2 := by unfold b; field_simp
  have hab : a ≤ b := le_of_mul_le_mul_left (by linarith) hd
  have ha : g.μ j a ≤ s.M j := by
    refine (mean_bounds (g.weight j) (g.upper j) a).2.trans ?_
    apply le_of_mul_le_mul_left _ (pow_pos hd 2)
    rw [s.mesh_sq, ← mul_pow, ea]; norm_num
  have hb : (s.M j:ℝ) ≤ g.μ j b := by
    have e := (abs_le.mp (g.mean_sq j (show |s.d j*b| ≤ 8 by rw [eb]; norm_num))).1
    have e1 : b^2/2 ≤ g.μ j b := by linarith only [e,mul_le_mul_of_nonneg_right he (sq_nonneg b)]
    apply le_of_mul_le_mul_left _ (pow_pos hd 2)
    rw [s.mesh_sq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e1 (sq_nonneg _))
    rw [← mul_div_assoc,← mul_pow,eb]; norm_num
  have hc : Continuous (g.μ j) := by unfold μ mean; fun_prop
  obtain ⟨t,⟨ht,hu⟩,eq⟩ := intermediate_value_Icc hab hc.continuousOn
    (show (s.M j:ℝ) ∈ Set.Icc (g.μ j a) (g.μ j b) from ⟨ha,hb⟩)
  exact ⟨t,ea.symm.trans_le (mul_le_mul_of_nonneg_left ht hd.le),
    (mul_le_mul_of_nonneg_left hu hd.le).trans_eq eb,eq⟩

def center (j : ℕ) : ℝ :=
  if he : error s j ≤ 1/2 then (g.root_exists j he).choose else 1/s.d j

lemma center_spec :
    ∀ᶠ j in atTop, 1 ≤ s.d j * g.center j ∧ s.d j * g.center j ≤ 2 ∧
      g.μ j (g.center j) = s.M j := by
  filter_upwards [(error_zero s).eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with j h
  rw [center,dite_eq_left h]; exact (g.root_exists j h).choose_spec

lemma center_limit : Tendsto (fun j => s.d j * g.center j) atTop (𝓝 1) := by
  have h : Tendsto (fun j => 1+4*error s j) atTop (𝓝 1) := by
    simpa using ((error_zero s).const_mul 4).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (g.center_spec.mono fun _ hj => hj.1) ?_
  filter_upwards [g.center_spec] with j hj
  obtain ⟨h1,h2,h3⟩ := hj
  have e := (abs_le.mp (g.mean_sq j (show |s.d j*g.center j| ≤ 8 by
    rw [abs_of_nonneg (by linarith)]; linarith))).1
  rw [h3] at e
  have he : 0 ≤ error s j := by unfold error; have := s.ell_pos j; positivity
  have b : (s.d j*g.center j)^2 ≤ 4 := by nlinarith
  have k := mul_le_mul_of_nonneg_left e (sq_nonneg (s.d j))
  nlinarith only [k,s.mesh_sq j,h1,sq_nonneg (s.d j*g.center j-1),mul_le_mul_of_nonneg_left b he]

lemma offset_scale (x : ℝ) :
    Tendsto (fun j => s.d j * (g.center j+x)) atTop (𝓝 1) := by
  simpa only [mul_add,zero_mul,add_zero] using g.center_limit.add (s.d_zero.mul_const x)

lemma slope (x : ℝ) : Tendsto (fun j => s.d j*(g.μ j (g.center j+x)-s.M j))
    atTop (𝓝 (2*x)) := by
  have a : Tendsto (fun j => s.d j*((g.center j+x)^2 - g.center j^2)) atTop (𝓝 (2*x)) := by
    have k := (g.center_limit.mul_const (2*x)).add (s.d_zero.mul_const (x^2))
    rw [one_mul,zero_mul, add_zero] at k
    exact k.congr fun j => by ring
  apply a.congr_dist
  have h := (error_zero s).mul a.abs
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [g.center_spec,inside (g.offset_scale x),inside g.center_limit] with j hc ht hu
  rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_mul,abs_of_pos (s.d_pos j),← hc.2.2]
  have k := g.mean_diff j (ht.2.1.trans (by norm_num : (2:ℝ) ≤ 8))
    (hu.2.1.trans (by norm_num : (2:ℝ) ≤ 8))
  exact (mul_le_mul_of_nonneg_left k (s.d_pos j).le).trans_eq (by ring)

lemma midpoint_limit (x y : ℝ) :
    Tendsto (fun j => s.d j*(g.W j (g.center j+x) (g.center j+y) - s.M j)) atTop (𝓝 (x+y)) := by
  have h : Tendsto (fun j => s.d j*g.l j) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => mul_nonneg (s.d_pos j).le (g.weight j))
      (fun j => mul_le_of_le_one_right (s.d_pos j).le ?_) s.d_zero
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (g.upper j)
  have k := (((g.slope x).add (g.slope y)).div_const 2).sub (h.mul_const ((x-y)^2/2))
  rw [zero_mul,sub_zero,show (2*x+2*y)/2=x+y by ring] at k
  refine k.congr fun j => ?_
  unfold W μ
  rw [middle_eq]
  ring

/-- Local coefficient formula (9), in coordinates t = center+x and
u = center+y. The two Gaussian arguments become x-y and x+y. -/
theorem local_coefficient (x y : ℝ) :
    Tendsto (fun j => term (s.M j) (g.kernel j (g.center j+x) (g.center j+y)) / (s.d j:ℂ))
      atTop (𝓝 (Complex.ofReal ((√(2*π))⁻¹ * exp (-(x-y)^2/2) * exp (-(x+y)^2/2)))) :=
  g.coeff_limit (g.offset_scale x) (g.offset_scale y) (fun _ => by ring) (g.midpoint_limit x y)

#print axioms local_coefficient
end
end Halfspace.Noise.Circle.Hybrid
