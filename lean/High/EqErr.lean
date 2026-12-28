import High.Envelope
import High.EqTele

/-! Bounds on the region t, u > 1 in coordinates centred at the root. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory Halfspace.Noise.Circle
noncomputable section
variable {n : ℕ → ℕ} {s : SharpSeq n}

def Big : Set (ℝ × ℝ) := Set.Ioi 1 ×ˢ Set.Ioi 1
lemma big_meas : MeasurableSet Big := measurableSet_Ioi.prod measurableSet_Ioi

/-- Width and envelope centred at c. -/
def wd (c : ℝ) (z : ℝ × ℝ) := width (z.1-c) (z.2-c)
def env (c : ℝ) (z : ℝ × ℝ) := envelope (z.1-c) (z.2-c)

lemma wd_one (c : ℝ) (z : ℝ × ℝ) : 1 ≤ wd c z := width_one _ _
lemma env_pos (c : ℝ) (z : ℝ × ℝ) : 0 < env c z := exp_pos _

def envI (k : ℕ) := ∫ w : ℝ × ℝ, width w.1 w.2^k * envelope w.1 w.2
lemma envI_nonneg (k : ℕ) : 0 ≤ envI k :=
  integral_nonneg fun _ => mul_nonneg (pow_nonneg (width_pos _ _).le _) (exp_pos _).le

lemma env_int (k : ℕ) (c : ℝ) : Integrable (fun z => wd c z^k * env c z) :=
  (envelope_int k).comp_sub_right (c,c)
lemma env_val (k : ℕ) (c : ℝ) : (∫ z, wd c z^k * env c z) = envI k :=
  integral_sub_right_eq_self (fun w : ℝ × ℝ => width w.1 w.2^k * envelope w.1 w.2) (c,c)

/-- Where the weight does not vanish. -/
def Sup (b : ℝ) (z : ℝ × ℝ) := b*z.1 ≤ 1/2 ∧ b*z.2 ≤ 1/2

lemma WW_zero (q : EndCut) {b : ℝ} {z : ℝ × ℝ} (h : ¬ Sup b z) : WW q b z = 0 := by
  have k (t : ℝ) (ht : ¬ b*t ≤ 1/2) : wt q b t = 0 := by
    rw [wt, q.support _ ((by linarith : (1:ℝ)/100 ≤ b*t).trans (le_abs_self _)), zero_div]
  unfold WW
  rcases not_and_or.mp h with h|h
  · rw [k _ h, zero_mul]
  · rw [k _ h, mul_zero]

lemma inv_le_wd {d c t y : ℝ} (hd : 0 < d) (h1 : 1 ≤ d*c) (ht : 1 < t) :
    1/(d*t) ≤ 1+|t-c|+|y| := by
  have ht0 : 0 < t := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h2 : c ≤ t + |t-c| := by linarith [neg_abs_le (t-c)]
  have h3 : |t-c| ≤ t*|t-c| := le_mul_of_one_le_left (abs_nonneg _) ht.le
  have h4 : 0 ≤ d*t*|y| := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h3 t)) hd.le, h1, h4]

lemma WW_bound (q : EndCut) : ∃ P : ℝ, 0 < P ∧ ∀ (b d c : ℝ), 0 < d → 1 ≤ d*c →
    ∀ z ∈ Big, |WW q b z| ≤ P * d^2 * wd c z^2 := by
  obtain ⟨P, -, hP, -, h, -⟩ := Cross.cut_bounds q
  refine ⟨P^2, by positivity, fun b d c hd h1 z hz => ?_⟩
  have h2 : 1 < z.1 := hz.1
  have h3 : 1 < z.2 := hz.2
  have k (t : ℝ) (ht : 1 < t) (hw : 1/(d*t) ≤ wd c z) : |wt q b t| ≤ P * (d*wd c z) := by
    have ht0 : 0 < t := by linarith
    rw [wt, abs_div, abs_of_pos ht0, div_eq_mul_inv]
    refine mul_le_mul (h _) ?_ (by positivity) hP.le
    calc t⁻¹ = d*(1/(d*t)) := by field_simp
      _ ≤ _ := by gcongr
  have a1 := k _ h2 (inv_le_wd (y := z.2-c) hd h1 h2)
  have a2 := k _ h3 (by
    have := inv_le_wd (y := z.1-c) hd h1 h3
    unfold wd width; linarith)
  rw [WW, abs_mul]
  refine (mul_le_mul a1 a2 (abs_nonneg _) (by have := wd_one c z; positivity)).trans_eq ?_
  ring

/-- The value at -1 matters only beyond the root, where it is negligible. -/
def altC := exp 1 * (8 * 393216^2)

lemma cube_exp {T : ℝ} (hT : 1 ≤ T) :
    T^3 * exp (-T^2/393216) ≤ altC * exp (-(T/32768)) := by
  have h1 := quadratic_le_exp_of_nonneg (x := T^2/(2*393216)) (by positivity)
  have h2 : T^4 ≤ 8*393216^2 * exp (T^2/(2*393216)) := by
    have : 0 ≤ T^2 := sq_nonneg T
    nlinarith only [h1, this]
  have h3 : T^3 ≤ T^4 := pow_le_pow_right₀ hT (by norm_num)
  have h4 : T^2/(2*393216) - T^2/393216 ≤ 1 - T/32768 := by nlinarith only [sq_nonneg (T-12)]
  calc _ ≤ 8*393216^2 * exp (T^2/(2*393216)) * exp (-T^2/393216) := by gcongr; exact h3.trans h2
    _ = 8*393216^2 * exp (T^2/(2*393216) - T^2/393216) := by
        rw [mul_assoc, ← exp_add]; congr 2; ring
    _ ≤ 8*393216^2 * exp (1 - T/32768) := by gcongr
    _ = _ := by rw [altC, sub_eq_add_neg, exp_add]; ring

lemma alt_small {d c t u : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (h1 : 1 ≤ d*c) (hu : 0 ≤ u) (hc : c ≤ t) :
    exp (6146 - (Circle.T t u)^2/393216) ≤ altC * (d^2 * (wd c (t,u)^3 * env c (t,u))) := by
  have hc0 : 0 < c := pos_of_mul_pos_right (by linarith) hd.le
  have ht : 0 ≤ t := by linarith
  have hT : 1 ≤ Circle.T t u := by unfold Circle.T; linarith
  have hs := scale_le hd h1 ht hu
  have hw := wd_one c (t,u)
  change 1 ≤ d*Circle.T t u*wd c (t,u) at hs
  have h := cube_exp hT
  have he : exp (-(Circle.T t u/32768)) ≤ exp (-6147) * env c (t,u) := by
    rw [env, envelope, ← exp_add, exp_le_exp]
    simp only
    have a1 : |t-c| ≤ t := by rw [abs_of_nonneg (by linarith)]; linarith
    have a2 : |u-c| ≤ u+t := abs_le.mpr ⟨by linarith, by linarith⟩
    unfold Circle.T; linarith
  have hC : 0 < altC := by unfold altC; positivity
  have h3 : exp (6146 - (Circle.T t u)^2/393216) * (Circle.T t u)^3 ≤ altC * env c (t,u) := by
    calc _ = exp 6146 * ((Circle.T t u)^3 * exp (-(Circle.T t u)^2/393216)) := by
          rw [sub_eq_add_neg, exp_add, neg_div]; ring
      _ ≤ exp 6146 * (altC * (exp (-6147) * env c (t,u))) := mul_le_mul_of_nonneg_left
          (h.trans (mul_le_mul_of_nonneg_left he hC.le)) (exp_pos _).le
      _ = altC * (exp (6146 + -6147) * env c (t,u)) := by rw [exp_add]; ring
      _ ≤ altC * (1 * env c (t,u)) := by
          have := env_pos c (t,u)
          gcongr; exact exp_le_one_iff.mpr (by norm_num)
      _ = _ := by rw [one_mul]
  have h4 : 1 ≤ (d*Circle.T t u*wd c (t,u))^3 := one_le_pow₀ hs
  have he0 := env_pos c (t,u)
  calc _ ≤ exp (6146 - (Circle.T t u)^2/393216) * (d*Circle.T t u*wd c (t,u))^3 :=
        le_mul_of_one_le_right (exp_pos _).le h4
    _ = (exp (6146 - (Circle.T t u)^2/393216) * (Circle.T t u)^3) * (d^3*wd c (t,u)^3) := by ring
    _ ≤ (altC * env c (t,u)) * (d^2*wd c (t,u)^3) := by
        gcongr ?_ * (?_ * _)
        exact pow_le_pow_of_le_one hd.le hd1 (by norm_num)
    _ = _ := by ring

/-- Everything known about the root, in one place. -/
structure Good (g : Hybrid s) (j : ℕ) : Prop where
  lo : 1 ≤ s.d j * g.center j
  hi : s.d j * g.center j ≤ 2
  d_one : s.d j ≤ 1
  loc : ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → s.b j*t ≤ 1/2 →
    Circle.E t u (s.M j - g.μ j t) ≤ env (g.center j) (t,u)
  sep : ∀ t : ℝ, 0 ≤ t → s.b j*t ≤ 1/2 → (g.μ j t ≤ s.M j ↔ t ≤ g.center j)
  pack : ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → s.b j*t ≤ 1/2 → s.b j*u ≤ 1/2 →
    Packet (g.kernel j t u) t u (g.μ j t)
  tl : ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → 1/Circle.T t u ≤ s.d j * wd (g.center j) (t,u)

lemma good (g : Hybrid s) : ∀ᶠ j in atTop, Good g j := by
  filter_upwards [g.center_spec, s.d_zero.eventually_le_const one_pos, g.localize, g.separation,
    packet s] with j h1 h2 h3 h4 h5
  refine ⟨h1.1, h1.2.1, h2, h3, fun t ht hb => (h4 t ht hb).2, fun t u ht hu hb hb' => ?_,
    fun t u ht hu => ?_⟩
  · exact h5 (g.I j) (g.p j) (g.l j) t u (g.nonneg j) (g.order j) (g.lower j) (g.upper j) ht hu hb hb'
  · have hT : 0 < Circle.T t u := by unfold Circle.T; linarith
    rw [div_le_iff₀ hT]
    have h := scale_le (s.d_pos j) h1.1 ht hu
    change 1 ≤ s.d j*Circle.T t u*wd (g.center j) (t,u) at h
    linarith

def errC := 8*angularMass + altC

/-- The odd tail of a step is half the boundary coefficient up to O(d²). -/
lemma step_error (g : Hybrid s) {j : ℕ} (h : Good g j) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hb : s.b j*t ≤ 1/2) (hb' : s.b j*u ≤ 1/2) :
    ‖oddTail (s.M j) (step (g.kernel j t u)) - term (s.M j) (g.kernel j t u)/2‖ ≤
      errC * (s.d j^2 * (wd (g.center j) (t,u)^3 * env (g.center j) (t,u))) := by
  have hp := h.pack t u ht hu hb hb'
  have h1 := hp.boundary (s.M j) (s.odd j)
  have hw := wd_one (g.center j) (t,u)
  have he := env_pos (g.center j) (t,u)
  have hd := s.d_pos j
  have hT : 0 < Circle.T t u := by unfold Circle.T; linarith
  have ha := angular_nonneg
  have h2 : 8 * angularMass * Circle.E t u (s.M j - g.μ j t) / (Circle.T t u)^2 ≤
      8*angularMass*(s.d j^2 * (wd (g.center j) (t,u)^3 * env (g.center j) (t,u))) := by
    have k1 := h.loc t u ht hu hb
    have k2 := pow_le_pow_left₀ (by positivity) (h.tl t u ht hu) 2
    have k3 : wd (g.center j) (t,u)^2 ≤ wd (g.center j) (t,u)^3 := pow_le_pow_right₀ hw (by norm_num)
    calc _ = 8*angularMass*(Circle.E t u (s.M j - g.μ j t) * (1/Circle.T t u)^2) := by ring
      _ ≤ 8*angularMass*(env (g.center j) (t,u) * (s.d j*wd (g.center j) (t,u))^2) := by gcongr
      _ = 8*angularMass*(s.d j^2 * (wd (g.center j) (t,u)^2 * env (g.center j) (t,u))) := by ring
      _ ≤ _ := by gcongr
  have h3 : ‖(if ((s.M j:ℝ)-g.μ j t < 0) then g.kernel j t u (-1) else 0 : ℂ)‖ ≤
      altC * (s.d j^2 * (wd (g.center j) (t,u)^3 * env (g.center j) (t,u))) := by
    split_ifs with hs
    · have hc : g.center j ≤ t := by
        by_contra hc
        have := (h.sep t ht hb).mpr (not_le.mp hc).le
        linarith
      exact hp.alt.trans (alt_small hd h.d_one h.lo hu hc)
    · rw [norm_zero]; have : 0 < altC := by unfold altC; positivity
      positivity
  have e := norm_add_le (oddTail (s.M j) (step (g.kernel j t u)) - term (s.M j) (g.kernel j t u)/2 -
    (if ((s.M j:ℝ)-g.μ j t < 0) then g.kernel j t u (-1) else 0))
    (if ((s.M j:ℝ)-g.μ j t < 0) then g.kernel j t u (-1) else 0)
  rw [sub_add_cancel] at e
  refine e.trans ((add_le_add (h1.trans h2) h3).trans_eq ?_)
  rw [errC]; ring

#print axioms step_error
end
end Halfspace.Noise
