import High.EqErr
import High.EqStrip

/-! The factor cos(aδ) - exp(-a²δ²/2). It is O(a⁴ δ⁴), and only the region
beyond the root contributes, so it costs O(a⁴ d) per bit. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory Halfspace.Noise.Circle
noncomputable section
variable {n : ℕ → ℕ} {s : SharpSeq n}

def cC (a : ℝ) (z : ℝ × ℝ) := cos (a*(z.1-z.2)) - exp (-(a*(z.1-z.2))^2/2)

lemma cC_bound (a : ℝ) (z : ℝ × ℝ) : |cC a z| ≤ a^4*(z.1-z.2)^4 := by
  refine (cos_exp _).trans_eq ?_; ring

def bump4 (v : ℝ) := (1+|v|) * v^4 * exp (6145 - v^2/6144)
lemma bump4_nonneg (v : ℝ) : 0 ≤ bump4 v := by unfold bump4; positivity

lemma bump4_int : Integrable bump4 := by
  have h (k : ℕ) : Integrable (fun t : ℝ => t^k * exp (-(1/6144)*t^2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1/6144) (by norm_num) (s := k)
      (by have : (0:ℝ) ≤ k := k.cast_nonneg
          linarith)
    refine h.congr (.of_forall fun t => ?_)
    simp only
    rw [rpow_natCast]
  refine (((h 4).add (h 5).norm).const_mul (exp 6145)).congr (.of_forall fun v => ?_)
  have e : ‖v^5 * exp (-(1/6144)*v^2)‖ = |v| * v^4 * exp (-(1/6144)*v^2) := by
    rw [norm_mul, norm_pow, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _),
      show |v|^5 = |v| * |v|^4 by ring, Even.pow_abs (by decide : Even 4)]
  simp only [Pi.add_apply]
  rw [e, bump4, show 6145 - v^2/6144 = 6145 + -(1/6144)*v^2 by ring, exp_add]; ring

def farI := ∫ v, bump4 v
lemma farI_nonneg : 0 ≤ farI := integral_nonneg bump4_nonneg

/-- Beyond c in the first frequency, with a bump in the difference. -/
def far (c : ℝ) (z : ℝ × ℝ) := (Set.Ioi c).indicator (fun t : ℝ => t^(-2:ℝ)) z.1 * bump4 (z.2-z.1)

lemma far_int {c : ℝ} (hc : 0 < c) : Integrable (far c) ∧ ∫ z, far c z = c⁻¹ * farI := by
  have h1 : Integrable ((Set.Ioi c).indicator (fun t : ℝ => t^(-2:ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hc)
  have hi : Integrable (far c) := by
    have hp := measurePreserving_prod_neg_add (volume : Measure ℝ) (volume : Measure ℝ)
    refine (hp.integrable_comp_of_integrable (h1.mul_prod bump4_int)).congr (.of_forall fun z => ?_)
    simp only [far, Function.comp_apply]
    rw [neg_add_eq_sub]
  refine ⟨hi, ?_⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp only [far, integral_const_mul]
  have e (t : ℝ) : (∫ u, bump4 (u-t)) = farI := integral_sub_right_eq_self bump4 t
  simp only [e]
  rw [integral_mul_const, integral_indicator measurableSet_Ioi,
    integral_Ioi_rpow_of_lt (by norm_num) hc]
  norm_num [rpow_neg_one]

lemma WW_far (q : EndCut) : ∃ P : ℝ, 0 < P ∧ ∀ b : ℝ, ∀ z ∈ Big,
    |WW q b z| ≤ P * ((1+|z.2-z.1|) * z.1^(-2:ℝ)) := by
  obtain ⟨P, -, hP, -, h, -⟩ := Cross.cut_bounds q
  refine ⟨P^2, by positivity, fun b z hz => ?_⟩
  have h1 : 1 < z.1 := hz.1
  have h2 : 1 < z.2 := hz.2
  have t0 : 0 < z.1 := by linarith
  have u0 : 0 < z.2 := by linarith
  have k : 1/z.2 ≤ (1+|z.2-z.1|)/z.1 := by
    rw [div_le_div_iff₀ u0 t0, one_mul]
    have h3 : |z.2-z.1| ≤ |z.2-z.1| * z.2 := le_mul_of_one_le_right (abs_nonneg _) h2.le
    linarith [neg_abs_le (z.2-z.1)]
  rw [WW, wt, wt, abs_mul, abs_div, abs_div, abs_of_pos t0, abs_of_pos u0,
    rpow_neg t0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, rpow_natCast]
  calc _ = |q.ψ (b*z.1)| * |q.ψ (b*z.2)| * (1/z.1*(1/z.2)) := by ring
    _ ≤ P*P*(1/z.1*((1+|z.2-z.1|)/z.1)) := by gcongr <;> exact h _
    _ = _ := by field_simp

/-- The value at 1. -/
lemma at_one (s : SharpSeq n) : ∀ᶠ j in atTop, ∀ g : Hybrid s, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
    s.b j*t ≤ 1/2 → s.b j*u ≤ 1/2 → ‖g.kernel j t u 1‖ ≤ exp (6145 - (t-u)^2/6144) := by
  filter_upwards [eventual_contour s] with j h g t u ht hu hb hb'
  have e := h (g.I j) (g.p j) (g.l j) t u 0 0 (g.nonneg j) (g.order j) (g.lower j) (g.upper j)
    ht hu hb hb' (by norm_num) (by norm_num) (by simpa using pi_pos.le)
  have hz : z (exp 0) 0 = 1 := by simp [z]
  rw [hz] at e
  refine e.trans_eq ?_
  congr 1; ring

/-- The odd tail itself, with its residues beyond the root. -/
lemma plain_tail (g : Hybrid s) {j : ℕ} (h : Good g j) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hb : s.b j*t ≤ 1/2) (hb' : s.b j*u ≤ 1/2)
    (h1 : ‖g.kernel j t u 1‖ ≤ exp (6145 - (t-u)^2/6144)) :
    ‖oddTail (s.M j) (g.kernel j t u)‖ ≤
      (4*angularMass+altC) * (wd (g.center j) (t,u)^3 * env (g.center j) (t,u)) +
      if g.center j < t then exp (6145 - (t-u)^2/6144) else 0 := by
  have hw := wd_one (g.center j) (t,u)
  have he := env_pos (g.center j) (t,u)
  have hd := s.d_pos j
  have ha := angular_nonneg
  have hC : 0 < altC := by unfold altC; positivity
  let X := wd (g.center j) (t,u)^3 * env (g.center j) (t,u)
  have hX0 : env (g.center j) (t,u) ≤ X := le_mul_of_one_le_left he.le (one_le_pow₀ hw)
  have hp := h.pack t u ht hu hb hb'
  have hE := h.loc t u ht hu hb
  have k (x : ℂ) (hx : ‖x‖ = 1) : ‖tail (s.M j) x (g.kernel j t u)‖ ≤
      4*angularMass*X + if g.center j < t then ‖g.kernel j t u x‖ else 0 := by
    have k1 := hp.upper (s.M j) x hx
    have k2 : ‖(if ((s.M j:ℝ)-g.μ j t < 0) then g.kernel j t u x else 0 : ℂ)‖ =
        if g.center j < t then ‖g.kernel j t u x‖ else 0 := by
      have e : ((s.M j:ℝ)-g.μ j t < 0) ↔ g.center j < t := by
        rw [← not_iff_not, not_lt, not_lt, ← h.sep t ht hb]
        constructor <;> intro <;> linarith
      simp only [e]; split_ifs <;> simp
    have k3 := norm_add_le (tail (s.M j) x (g.kernel j t u) -
      (if ((s.M j:ℝ)-g.μ j t < 0) then g.kernel j t u x else 0))
      (if ((s.M j:ℝ)-g.μ j t < 0) then g.kernel j t u x else 0)
    rw [sub_add_cancel, k2] at k3
    refine k3.trans (add_le_add (k1.trans ?_) le_rfl)
    have : 0 ≤ 4*angularMass := by positivity
    exact mul_le_mul_of_nonneg_left (hE.trans hX0) this
  have a1 := k 1 norm_one
  have a2 := k (-1) (by simp)
  have a3 : (if g.center j < t then ‖g.kernel j t u (-1)‖ else 0) ≤ altC*X := by
    split_ifs with hc
    · refine hp.alt.trans ((alt_small hd h.d_one h.lo hu hc.le).trans ?_)
      have : s.d j^2 ≤ 1 := pow_le_one₀ hd.le h.d_one
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (he.le.trans hX0) this) hC.le
    · exact mul_nonneg hC.le (he.le.trans hX0)
  have a4 : (if g.center j < t then ‖g.kernel j t u 1‖ else 0) ≤
      if g.center j < t then exp (6145 - (t-u)^2/6144) else 0 := by
    split_ifs
    · exact h1
    · exact le_rfl
  have a5 := norm_sub_le (tail (s.M j) 1 (g.kernel j t u)) (tail (s.M j) (-1) (g.kernel j t u))
  have a6 : 0 ≤ if g.center j < t then exp (6145 - (t-u)^2/6144) else 0 := by
    split_ifs <;> positivity
  have a7 : 0 ≤ altC*X := mul_nonneg hC.le (he.le.trans hX0)
  rw [oddTail, norm_div, Complex.norm_two]
  change _ ≤ (4*angularMass+altC)*X + _
  linarith

/-- The whole contribution of the first factor, for all bits at once. -/
theorem c_part (q : EndCut) : ∃ K : ℝ, 0 < K ∧ ∀ g : Hybrid s, ∀ᶠ j in atTop, ∀ a : ℝ,
    |∫ z in Big, WW q (s.b j) z * (cC a z * (oddTail (s.M j) (g.kernel j z.1 z.2)).re)| ≤
      K * (a^4 * s.d j) := by
  obtain ⟨P, hP, hs⟩ := WW_bound q
  obtain ⟨P', hP', hf⟩ := WW_far q
  have ha := angular_nonneg
  have hC : 0 < altC := by unfold altC; positivity
  have hI := envI_nonneg 9
  have hF := farI_nonneg
  let A := 4*angularMass+altC
  have hA : 0 < A := by positivity
  refine ⟨P*A*envI 9 + P'*farI + 1, by positivity, fun g => ?_⟩
  filter_upwards [good g, at_one s] with j h h1 a
  have hd := s.d_pos j
  have hc0 : 0 < g.center j := pos_of_mul_pos_right (by linarith [h.lo]) hd.le
  obtain ⟨fi, fv⟩ := far_int hc0
  let G (z : ℝ × ℝ) := a^4*(P*s.d j^2*A) * (wd (g.center j) z^9 * env (g.center j) z) +
    a^4*P' * far (g.center j) z
  have hG : Integrable G := ((env_int 9 _).const_mul _).add (fi.const_mul _)
  have far0 (z : ℝ × ℝ) : 0 ≤ far (g.center j) z := by
    refine mul_nonneg (Set.indicator_nonneg (fun t ht => ?_) _) (bump4_nonneg _)
    exact rpow_nonneg (hc0.trans ht).le _
  have hG0 (z : ℝ × ℝ) : 0 ≤ G z := by
    have hw := wd_one (g.center j) z
    have he := env_pos (g.center j) z
    have := far0 z
    simp only [G]; positivity
  have hp : ∀ z ∈ Big, |WW q (s.b j) z * (cC a z * (oddTail (s.M j) (g.kernel j z.1 z.2)).re)| ≤
      G z := by
    intro z hz
    by_cases hS : Sup (s.b j) z
    swap
    · rw [WW_zero q hS, zero_mul, abs_zero]; exact hG0 z
    have t1 : 1 < z.1 := hz.1
    have u1 : 1 < z.2 := hz.2
    have hw := wd_one (g.center j) z
    have he := env_pos (g.center j) z
    have k1 := plain_tail g h (t := z.1) (u := z.2) (by linarith) (by linarith) hS.1 hS.2
      (h1 g _ _ (by linarith) (by linarith) hS.1 hS.2)
    have k2 := cC_bound a z
    have kd : |z.1-z.2| ≤ wd (g.center j) z := by
      have := abs_sub_le z.1 (g.center j) z.2
      rw [abs_sub_comm (g.center j)] at this
      unfold wd width; linarith
    have k3 : (z.1-z.2)^4 ≤ wd (g.center j) z^4 := by
      rw [← Even.pow_abs (by decide : Even 4)]; exact pow_le_pow_left₀ (abs_nonneg _) kd 4
    have k4 := hs (s.b j) (s.d j) (g.center j) hd h.lo z hz
    have k5 := hf (s.b j) z hz
    have k6 := (Complex.abs_re_le_norm (oddTail (s.M j) (g.kernel j z.1 z.2))).trans k1
    rw [abs_mul, abs_mul]
    let Y := if g.center j < z.1 then exp (6145 - (z.1-z.2)^2/6144) else 0
    have hY : 0 ≤ Y := by simp only [Y]; split_ifs <;> positivity
    have m1 : |WW q (s.b j) z| * (a^4*(z.1-z.2)^4 * (A*(wd (g.center j) z^3*env (g.center j) z))) ≤
        a^4*(P*s.d j^2*A) * (wd (g.center j) z^9 * env (g.center j) z) := by
      calc _ ≤ (P*s.d j^2*wd (g.center j) z^2) *
            (a^4*wd (g.center j) z^4 * (A*(wd (g.center j) z^3*env (g.center j) z))) := by gcongr
        _ = _ := by ring
    have m2 : |WW q (s.b j) z| * (a^4*(z.1-z.2)^4 * Y) ≤ a^4*P' * far (g.center j) z := by
      by_cases hc : g.center j < z.1
      · have e : far (g.center j) z = z.1^(-2:ℝ) * bump4 (z.2-z.1) := by
          rw [far, Set.indicator_of_mem (show z.1 ∈ Set.Ioi (g.center j) from hc)]
        have e2 : Y = exp (6145 - (z.1-z.2)^2/6144) := by simp only [Y]; rw [ite_eq_left hc]
        rw [e, e2, bump4, show (z.2-z.1)^4 = (z.1-z.2)^4 by ring, show (z.2-z.1)^2 = (z.1-z.2)^2 by ring]
        calc _ ≤ (P' * ((1+|z.2-z.1|) * z.1^(-2:ℝ))) *
              (a^4*(z.1-z.2)^4 * exp (6145 - (z.1-z.2)^2/6144)) := by gcongr
          _ = _ := by ring
      · have e2 : Y = 0 := by simp only [Y]; rw [ite_eq_right hc]
        rw [e2, mul_zero, mul_zero]
        have := far0 z
        positivity
    calc _ ≤ |WW q (s.b j) z| * (a^4*(z.1-z.2)^4 *
          (A*(wd (g.center j) z^3*env (g.center j) z) + Y)) := by
            gcongr
      _ = |WW q (s.b j) z| * (a^4*(z.1-z.2)^4 * (A*(wd (g.center j) z^3*env (g.center j) z))) +
          |WW q (s.b j) z| * (a^4*(z.1-z.2)^4 * Y) := by ring
      _ ≤ _ := add_le_add m1 m2
  refine abs_integral_le_integral_abs.trans ?_
  have h2 := integral_mono_of_nonneg (μ := volume.restrict Big) (.of_forall fun z => abs_nonneg _)
    hG.integrableOn ((ae_restrict_iff' big_meas).mpr (.of_forall hp))
  refine h2.trans ((setIntegral_le_integral hG (.of_forall hG0)).trans ?_)
  simp only [G]
  rw [integral_add ((env_int 9 _).const_mul _) (fi.const_mul _), integral_const_mul,
    integral_const_mul, env_val, fv]
  have k1 : (g.center j)⁻¹ ≤ s.d j := by
    rw [inv_le_iff_one_le_mul₀ hc0]; exact h.lo
  have k2 : s.d j^2 ≤ s.d j := by nlinarith only [hd, h.d_one]
  have ha4 : 0 ≤ a^4*s.d j := by positivity
  calc _ ≤ a^4*(P*s.d j*A)*envI 9 + a^4*P'*(s.d j*farI) := by gcongr
    _ = (P*A*envI 9 + P'*farI) * (a^4*s.d j) := by ring
    _ ≤ _ := by linarith

#print axioms c_part
end
end Halfspace.Noise
