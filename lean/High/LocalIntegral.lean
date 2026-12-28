import High.Window

/-! Dominated convergence on the rescaled unit circle, followed by the
one-dimensional Fourier transform of the normal density. -/
namespace Halfspace.Noise.Circle
open Real Finset Filter Topology MeasureTheory
noncomputable section

def arc (d : ℝ) (m : ℕ) (F : ℂ → ℂ) : ℝ → ℂ :=
  (Set.Ioc (-π/d) (π/d)).indicator fun x : ℝ => F (z 1 (d*x)) / z 1 (d*x)^m

lemma arc_meas (d : ℝ) (m : ℕ) {F : ℂ → ℂ} (hf : Differentiable ℂ F) :
    AEStronglyMeasurable (arc d m F) volume := by
  have h : Continuous (fun x : ℝ => z 1 (d*x)) := by unfold z; fun_prop
  have e (x : ℝ) : z 1 (d*x) ≠ 0 :=
    norm_pos_iff.mp (by rw [z_norm zero_le_one]; norm_num)
  exact (((hf.continuous.comp h).div (h.pow m) (fun x => pow_ne_zero _ (e x))).aestronglyMeasurable).indicator measurableSet_Ioc

lemma arc_eq {d : ℝ} (hd : 0 < d) (m : ℕ) {F : ℂ → ℂ} (hf : Differentiable ℂ F) :
    term m F / (d:ℂ) = (2*π:ℂ)⁻¹ * ∫ x, arc d m F x := by
  have hl : -π/d ≤ π/d := by gcongr; linarith [pi_pos]
  rw [← capture_eq one_pos m hf, angle one_pos, arc, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hl]
  rw [intervalIntegral.integral_comp_mul_left
    (fun θ => F (z 1 θ) / z 1 θ ^ m) hd.ne']
  rw [mul_div_cancel₀ _ hd.ne',mul_div_cancel₀ _ hd.ne', Complex.real_smul, Complex.ofReal_inv]
  ring

lemma wave_int (δ y : ℝ) :
    (2*π:ℂ)⁻¹ * (∫ x : ℝ, wave δ y x) =
      Complex.ofReal ((√(2*π))⁻¹ * exp (-δ^2/2) * exp (-y^2/2)) := by
  have h (x : ℝ) : wave δ y x = Complex.ofReal (exp (-δ^2/2)) *
      (Complex.exp (Complex.I * y * x) * Complex.exp (-(1/2) * (x:ℂ)^2)) := by
    rw [wave,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
    congr 1
    push_cast; ring
  simp_rw [h]
  rw [integral_const_mul, fourierIntegral_gaussian (b := (1/2:ℂ)) (by norm_num) (y:ℂ),
    show (π / (1/2) : ℂ) = ((2*π:ℝ):ℂ) by push_cast; ring,
    show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity),
    show -(y:ℂ)^2 / (4 * ((1/2:ℝ):ℂ)) = ((-y^2/2:ℝ):ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← sqrt_eq_rpow]
  have hπ : (2*π:ℂ) = (Complex.ofReal (√(2*π)))^2 := by
    rw [← Complex.ofReal_pow,sq_sqrt (by positivity)]; push_cast; rfl
  rw [hπ,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_inv]
  have hp : Complex.ofReal (√(2*π)) ≠ 0 := by exact_mod_cast (by positivity : √(2*π) ≠ 0)
  field_simp

variable {n : ℕ → ℕ} {s : SharpSeq n}
namespace Hybrid
variable (g : Hybrid s)

lemma arc_bound {t u : ℕ → ℝ}
    (ht : Tendsto (fun j => s.d j * t j) atTop (𝓝 1))
    (hu : Tendsto (fun j => s.d j * u j) atTop (𝓝 1)) :
    ∀ᶠ j in atTop, ∀ x : ℝ, ‖arc (s.d j) (s.M j) (g.kernel j (t j) (u j)) x‖ ≤
      exp 6145 * exp (-(1/24576) * x^2) := by
  filter_upwards [eventual_contour s,inside ht,inside hu,
    ht.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    hu.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with j h h1 h2 h3 h4 x
  rw [arc,Set.indicator_apply]
  split_ifs with hx
  · have hθ : |s.d j*x| ≤ π := by
      have hd := s.d_pos j
      rw [abs_le,mul_comm,← div_le_iff₀ hd,← le_div_iff₀ hd]
      exact ⟨hx.1.le,hx.2⟩
    have e := h (g.I j) (g.p j) (g.l j) (t j) (u j) 0 (s.d j*x)
      (g.nonneg j) (g.order j) (g.lower j) (g.upper j)
      h1.1 h2.1 h1.2.2 h2.2.2 (by norm_num) (by simp) hθ
    rw [exp_zero,zero_mul,zero_add] at e
    rw [norm_div,norm_pow,z_norm zero_le_one,one_pow,div_one,← Real.exp_add]
    refine e.trans (exp_le_exp.mpr ?_)
    have b := mul_le_mul h3 h4 (by norm_num) (by linarith)
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg x),sq_nonneg (t j-u j)]
  · rw [norm_zero]; positivity

set_option maxHeartbeats 500000 in
theorem coeff_limit {t u : ℕ → ℝ} {δ y : ℝ}
    (ht : Tendsto (fun j => s.d j * t j) atTop (𝓝 1))
    (hu : Tendsto (fun j => s.d j * u j) atTop (𝓝 1))
    (hδ : ∀ j, t j - u j = δ)
    (hw : Tendsto (fun j => s.d j * (g.W j (t j) (u j) - s.M j)) atTop (𝓝 y)) :
    Tendsto (fun j => term (s.M j) (g.kernel j (t j) (u j)) / (s.d j:ℂ)) atTop
      (𝓝 (Complex.ofReal ((√(2*π))⁻¹ * exp (-δ^2/2) * exp (-y^2/2)))) := by
  let f := fun j => arc (s.d j) (s.M j) (g.kernel j (t j) (u j))
  have point (x : ℝ) : Tendsto (fun j => f j x) atTop (𝓝 (wave δ y x)) := by
    refine (g.centered ht hu hδ hw x).congr' ?_
    have hz : Tendsto (fun j => x * s.d j) atTop (𝓝 0) := by simpa using s.d_zero.const_mul x
    filter_upwards [hz.eventually (lt_mem_nhds (neg_lt_zero.mpr pi_pos)),
      hz.eventually (gt_mem_nhds pi_pos)] with j h1 h2
    have hx : x ∈ Set.Ioc (-π/s.d j) (π/s.d j) :=
      ⟨(div_lt_iff₀ (s.d_pos j)).mpr h1,(le_div_iff₀ (s.d_pos j)).mpr h2.le⟩
    unfold f arc
    rw [Set.indicator_of_mem hx]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (F := f)
    (f := wave δ y) (fun x => exp 6145 * exp (-(1/24576) * x^2))
    (Eventually.of_forall fun j => arc_meas _ _ (diffQ _ _ _ _ _ _))
    ((g.arc_bound ht hu).mono fun _ he => Eventually.of_forall he)
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/24576)).const_mul _)
    (Eventually.of_forall point)
  rw [← wave_int]
  exact (h.const_mul (2*π:ℂ)⁻¹).congr fun j =>
    (arc_eq (s.d_pos j) _ (diffQ _ _ _ _ _ _)).symm

#print axioms coeff_limit
end Hybrid
end
end Halfspace.Noise.Circle
