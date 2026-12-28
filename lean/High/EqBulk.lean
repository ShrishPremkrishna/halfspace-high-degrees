import High.EqErr

/-! The limit of one replacement on the region t, u > 1. Any multiplier that
grows polynomially in d T and has a constant value near the root comes out
as that value times √(2π)/4 · d³. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory Halfspace.Noise.Circle
noncomputable section
variable {n : ℕ → ℕ} {s : SharpSeq n}

def core (g : Hybrid s) (j : ℕ) (z : ℝ × ℝ) : ℝ :=
  (oddTail (s.M j) (step (g.kernel j z.1 z.2))).re / s.d j
def lim (w : ℝ × ℝ) := (√(2*π))⁻¹ * exp (-(w.1-w.2)^2/2) * exp (-(w.1+w.2)^2/2) / 2

lemma lim_eq (w : ℝ × ℝ) : lim w = (√(2*π))⁻¹/2 * (exp (-1*w.1^2) * exp (-1*w.2^2)) := by
  rw [lim, mul_assoc, ← exp_add, ← exp_add,
    show -(w.1-w.2)^2/2 + -(w.1+w.2)^2/2 = -1*w.1^2 + -1*w.2^2 by ring]; ring

lemma lim_int : Integrable lim := by
  have h := integrable_exp_neg_mul_sq (b := 1) one_pos
  exact ((h.mul_prod h).const_mul ((√(2*π))⁻¹/2)).congr (.of_forall fun w => (lim_eq w).symm)

lemma lim_val : ∫ w, lim w = √(2*π)/4 := by
  simp only [lim_eq]
  rw [integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ => exp (-1*x^2)) (fun x : ℝ => exp (-1*x^2)),
    integral_gaussian, div_one, mul_self_sqrt pi_pos.le]
  have h : 0 < √(2*π) := by positivity
  have h2 : √(2*π)^2 = 2*π := sq_sqrt (by positivity)
  field_simp
  linarith

lemma lim_nonneg (w : ℝ × ℝ) : 0 ≤ lim w := by unfold lim; positivity

lemma errC_nonneg : 0 ≤ errC := by
  have := angular_nonneg
  unfold errC altC; positivity

lemma core_bound (g : Hybrid s) {j : ℕ} (h : Good g j) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hb : Sup (s.b j) (t,u)) :
    |core g j (t,u)| ≤ (angularMass+errC) * (wd (g.center j) (t,u)^3 * env (g.center j) (t,u)) := by
  have hd := s.d_pos j
  have hw := wd_one (g.center j) (t,u)
  have he := env_pos (g.center j) (t,u)
  have ha := angular_nonneg
  have hE := errC_nonneg
  have hT : 0 < Circle.T t u := by unfold Circle.T; linarith
  have h1 := step_error g h ht hu hb.1 hb.2
  have h2 := (h.pack t u ht hu hb.1 hb.2).coeff (s.M j)
  let X := wd (g.center j) (t,u)^3 * env (g.center j) (t,u)
  have hX : 0 ≤ X := by positivity
  have h3 : ‖term (s.M j) (g.kernel j t u)‖ ≤ angularMass * (s.d j * X) := by
    refine h2.trans ?_
    have k3 : wd (g.center j) (t,u) ≤ wd (g.center j) (t,u)^3 := le_self_pow₀ hw (by norm_num)
    calc _ = angularMass*(Circle.E t u (s.M j - g.μ j t) * (1/Circle.T t u)) := by ring
      _ ≤ angularMass*(env (g.center j) (t,u) * (s.d j*wd (g.center j) (t,u))) := by
          gcongr
          · exact h.loc t u ht hu hb.1
          · exact h.tl t u ht hu
      _ ≤ angularMass*(env (g.center j) (t,u) * (s.d j*wd (g.center j) (t,u)^3)) := by gcongr
      _ = _ := by ring
  have h4 := norm_add_le (oddTail (s.M j) (step (g.kernel j t u)) - term (s.M j) (g.kernel j t u)/2)
    (term (s.M j) (g.kernel j t u)/2)
  rw [sub_add_cancel, norm_div _ (2:ℂ), Complex.norm_two] at h4
  have h5 : s.d j^2*X ≤ s.d j*X := by
    refine mul_le_mul_of_nonneg_right ?_ hX
    nlinarith only [hd, h.d_one]
  have h6 : errC*(s.d j^2*X) ≤ errC*(s.d j*X) := mul_le_mul_of_nonneg_left h5 hE
  have h7 : 0 ≤ angularMass*(s.d j*X) := by positivity
  change ‖_‖ ≤ errC*(s.d j^2*X) at h1
  rw [core, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  refine (Complex.abs_re_le_norm _).trans (h4.trans ?_)
  change _ ≤ (angularMass+errC)*X*s.d j
  linarith

lemma shift_wd (c x y : ℝ) : wd c (c+x,c+y) = width x y := by simp [wd]
lemma shift_env (c x y : ℝ) : env c (c+x,c+y) = envelope x y := by simp [env]

lemma core_limit (g : Hybrid s) (x y : ℝ) :
    Tendsto (fun j => core g j (g.center j+x, g.center j+y)) atTop (𝓝 (lim (x,y))) := by
  have h1 := (Complex.continuous_re.tendsto _).comp (g.local_coefficient x y)
  rw [Complex.ofReal_re] at h1
  have h2 := h1.div_const 2
  have h3 : Tendsto (fun j => core g j (g.center j+x, g.center j+y) -
      (term (s.M j) (g.kernel j (g.center j+x) (g.center j+y)) / (s.d j:ℂ)).re/2) atTop (𝓝 0) := by
    have hz : Tendsto (fun j => errC * (width x y^3 * envelope x y) * s.d j) atTop (𝓝 0) := by
      simpa using s.d_zero.const_mul (errC * (width x y^3 * envelope x y))
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [good g, Hybrid.inside (g.offset_scale x), Hybrid.inside (g.offset_scale y)]
      with j h ht hu
    have hd := s.d_pos j
    have e := step_error g h ht.1 hu.1 ht.2.2 hu.2.2
    rw [shift_wd, shift_env] at e
    have e2 : core g j (g.center j+x, g.center j+y) -
        (term (s.M j) (g.kernel j (g.center j+x) (g.center j+y)) / (s.d j:ℂ)).re/2 =
        (oddTail (s.M j) (step (g.kernel j (g.center j+x) (g.center j+y))) -
          term (s.M j) (g.kernel j (g.center j+x) (g.center j+y))/2).re / s.d j := by
      rw [core, Complex.div_ofReal_re, Complex.sub_re, Complex.div_ofNat_re]; ring
    rw [e2, norm_eq_abs, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    refine (Complex.abs_re_le_norm _).trans (e.trans_eq ?_)
    ring
  have h4 := h3.add h2
  rw [zero_add] at h4
  refine h4.congr fun j => ?_
  simp only [Function.comp_apply]; ring

lemma weight_limit (q : EndCut) (g : Hybrid s) (x y : ℝ) :
    Tendsto (fun j => WW q (s.b j) (g.center j+x, g.center j+y) / s.d j^2) atTop (𝓝 1) := by
  have k (x : ℝ) : Tendsto (fun j => wt q (s.b j) (g.center j+x) / s.d j) atTop (𝓝 1) := by
    have h1 := g.offset_scale x
    have h2 : Tendsto (fun j => s.b j * (g.center j+x)) atTop (𝓝 0) := by
      have h := s.ell_zero.sqrt.mul h1
      rw [sqrt_zero, zero_mul] at h
      exact h.congr fun j => by rw [SharpSeq.b]; ring
    have h3 := (h1.inv₀ one_ne_zero)
    rw [inv_one] at h3
    refine h3.congr' ?_
    filter_upwards [h2.eventually q.near] with j hj
    rw [wt, hj, mul_inv, one_div]; ring
  have h := (k x).mul (k y)
  rw [one_mul] at h
  exact h.congr fun j => by rw [WW]; ring

lemma core_cont (g : Hybrid s) (j : ℕ) : Continuous (core g j) := by
  unfold core
  refine (Complex.continuous_re.comp (oddTail_cont (s.M j) ?_ fun z => step_diff ?_)).div_const _
  · exact (continuous_snd.sub continuous_const).mul (cont_Q (s.a j) (g.I j) (g.p j) (g.l j))
  · exact diffQ _ _ _ _ _ _

lemma WW_meas (q : EndCut) (b : ℝ) : Measurable (WW q b) := by
  have h : Measurable q.ψ := q.continuous.measurable
  unfold WW wt; fun_prop

theorem bulk (q : EndCut) (g : Hybrid s) {W : ℕ → ℝ × ℝ → ℝ} {κ : ℕ → ℝ} {K C : ℝ} {k : ℕ}
    (hm : ∀ j, Measurable (W j)) (hκ : ∀ j, |κ j| ≤ K) (hC : 0 ≤ C)
    (hb : ∀ᶠ j in atTop, ∀ z ∈ Big, Sup (s.b j) z → |W j z| ≤ C * (s.d j * Circle.T z.1 z.2)^k)
    (hl : ∀ x y, Tendsto (fun j => W j (g.center j+x, g.center j+y) - κ j) atTop (𝓝 0)) :
    Tendsto (fun j => (∫ z in Big, WW q (s.b j) z *
        (W j z * (oddTail (s.M j) (step (g.kernel j z.1 z.2))).re)) / s.d j^3 -
      κ j * (√(2*π)/4)) atTop (𝓝 0) := by
  obtain ⟨P, hP, hW⟩ := WW_bound q
  let f (j : ℕ) (z : ℝ × ℝ) := WW q (s.b j) z / s.d j^2 * (W j z * core g j z)
  let D := P * (C * 5^k * (angularMass+errC))
  have hE := errC_nonneg
  have hA := angular_nonneg
  have hD : 0 ≤ D := by positivity
  have hfm (j : ℕ) : Measurable (Big.indicator (f j)) :=
    (((WW_meas q _).div_const _).mul ((hm j).mul (core_cont g j).measurable)).indicator big_meas
  have hf : ∀ᶠ j in atTop, ∀ z, |Big.indicator (f j) z| ≤
      D * (wd (g.center j) z^(k+5) * env (g.center j) z) := by
    filter_upwards [good g, hb] with j h hj z
    have hw := wd_one (g.center j) z
    have he := env_pos (g.center j) z
    have hd := s.d_pos j
    by_cases hz : z ∈ Big
    · rw [Set.indicator_of_mem hz]
      by_cases hs : Sup (s.b j) z
      · have h1 : 1 < z.1 := hz.1
        have h2 : 1 < z.2 := hz.2
        have hT : 0 < Circle.T z.1 z.2 := by unfold Circle.T; linarith
        have k1 := hW (s.b j) (s.d j) (g.center j) hd h.lo z hz
        have k2 := (hj z hz hs).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (unit_width hd h.d_one h.hi) k) hC)
        have k3 := core_bound g h (t := z.1) (u := z.2) (by linarith) (by linarith) hs
        change |f j z| ≤ _
        simp only [f, abs_mul, abs_div]
        rw [abs_of_pos (by positivity : 0 < s.d j^2)]
        calc _ ≤ (P*s.d j^2*wd (g.center j) z^2)/s.d j^2 * ((C*(5*wd (g.center j) z)^k) *
              ((angularMass+errC)*(wd (g.center j) z^3*env (g.center j) z))) := by
                gcongr
                · exact k2
          _ = _ := by simp only [D, mul_pow, pow_add]; field_simp
      · simp only [f, WW_zero q hs, zero_div, zero_mul, abs_zero]; positivity
    · rw [Set.indicator_of_notMem hz, abs_zero]; positivity
  let F (j : ℕ) (w : ℝ × ℝ) := Big.indicator (f j) (w + (g.center j, g.center j)) - κ j * lim w
  have hF : Tendsto (fun j => ∫ w, F j w) atTop (𝓝 (∫ _ : ℝ × ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w => D * (width w.1 w.2^(k+5) * envelope w.1 w.2) + K * lim w) ?_ ?_ ?_ ?_
    · refine .of_forall fun j => Measurable.aestronglyMeasurable ?_
      refine ((hfm j).comp (measurable_id.add_const _)).sub (Measurable.const_mul ?_ _)
      unfold lim; fun_prop
    · filter_upwards [hf] with j hj
      refine .of_forall fun w => ?_
      have h1 := hj (w + (g.center j, g.center j))
      have e : wd (g.center j) (w + (g.center j, g.center j)) = width w.1 w.2 := by
        simp [wd]
      have e' : env (g.center j) (w + (g.center j, g.center j)) = envelope w.1 w.2 := by
        simp [env]
      rw [e, e'] at h1
      refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (lim_nonneg w)]
      exact mul_le_mul_of_nonneg_right (hκ j) (lim_nonneg w)
    · exact ((envelope_int (k+5)).const_mul D).add (lim_int.const_mul K)
    · refine .of_forall fun w => ?_
      have hc : ∀ x : ℝ, ∀ᶠ j in atTop, 1 < g.center j + x := by
        intro x
        have h1 := g.offset_scale x
        filter_upwards [h1.eventually_const_lt (by norm_num : (1/2:ℝ) < 1),
          s.d_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with j ha hb
        have hd := s.d_pos j
        by_contra hx
        have := mul_le_mul_of_nonneg_left (not_lt.mp hx) hd.le
        linarith
      have h1 : Tendsto (fun j => WW q (s.b j) (g.center j+w.1, g.center j+w.2) / s.d j^2 *
          ((W j (g.center j+w.1, g.center j+w.2) - κ j) * core g j (g.center j+w.1, g.center j+w.2)))
          atTop (𝓝 0) := by
        simpa using (weight_limit q g w.1 w.2).mul ((hl w.1 w.2).mul (core_limit g w.1 w.2))
      have h2 : Tendsto (fun j => κ j * (WW q (s.b j) (g.center j+w.1, g.center j+w.2) / s.d j^2 *
          core g j (g.center j+w.1, g.center j+w.2) - lim w)) atTop (𝓝 0) := by
        have h := ((weight_limit q g w.1 w.2).mul (core_limit g w.1 w.2)).sub_const (lim w)
        rw [one_mul, sub_self] at h
        refine squeeze_zero_norm (fun j => ?_) (by simpa using (h.norm.const_mul K))
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hκ j) (norm_nonneg _)
      have h3 := h1.add h2
      rw [add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [hc w.1, hc w.2] with j h1 h2
      have hz : w + (g.center j, g.center j) = (g.center j+w.1, g.center j+w.2) := by
        ext <;> simp [add_comm]
      have hB : w + (g.center j, g.center j) ∈ Big := by rw [hz]; exact ⟨h1, h2⟩
      simp only [F]
      rw [Set.indicator_of_mem hB, hz]
      simp only [f]; ring
  rw [integral_zero] at hF
  refine hF.congr' ?_
  filter_upwards [hf] with j hj
  have hd := s.d_pos j
  have hi : Integrable (Big.indicator (f j)) :=
    ((env_int (k+5) (g.center j)).const_mul D).mono' (hfm j).aestronglyMeasurable (.of_forall hj)
  simp only [F]
  rw [integral_sub (hi.comp_add_right _) (lim_int.const_mul _), integral_const_mul, lim_val,
    integral_add_right_eq_self, integral_indicator big_meas, ← integral_div]
  congr 1
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [f, core]
  field_simp

#print axioms bulk
end
end Halfspace.Noise
