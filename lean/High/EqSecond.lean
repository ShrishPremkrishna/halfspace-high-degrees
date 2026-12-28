import High.EqErr

/-! The second-order remainder for a bit below the mesh: with q = a² t u,
(exp((z-1)q) - 1 - (z-1)q) Q has a double zero at 1, so its odd tail is
O(q²/T²) near the root. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory Halfspace.Noise.Circle
noncomputable section
variable {n : ℕ → ℕ} {s : SharpSeq n}

lemma exp_quad_gen {ζ : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ζ.re ≤ r) :
    ‖Complex.exp ζ - 1 - ζ‖ ≤ 3*‖ζ‖^2*exp r := by
  have he : 1 ≤ exp r := one_le_exp hr
  rcases le_total ζ.re 0 with h0|h0
  · exact (exp_quad h0).trans (le_mul_of_one_le_right (by positivity) he)
  rcases le_total ‖ζ‖ 1 with h1|h1
  · refine (Complex.norm_exp_sub_one_sub_id_le h1).trans ?_
    have : 0 ≤ ‖ζ‖^2 := sq_nonneg _
    nlinarith only [this, mul_le_mul_of_nonneg_left he this]
  · have h2 : ‖ζ‖ ≤ ‖ζ‖^2 := by nlinarith only [h1]
    have h3 : ‖Complex.exp ζ‖ ≤ exp r := by rw [Complex.norm_exp]; exact exp_le_exp.mpr h
    have h4 := (norm_sub_le (Complex.exp ζ - 1) ζ).trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [norm_one] at h4
    have h5 : 1 ≤ ‖ζ‖^2 := one_le_pow₀ h1
    have h6 : ‖ζ‖^2 ≤ ‖ζ‖^2*exp r := le_mul_of_one_le_right (by positivity) he
    have h7 : exp r ≤ ‖ζ‖^2*exp r := le_mul_of_one_le_left (exp_pos _).le h5
    linarith

/-- The remainder, times the other factors. -/
def quadR (q : ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  (Complex.exp ((w-1)*(q:ℂ)) - 1 - (w-1)*(q:ℂ)) * F w

lemma quadR_diff (q : ℝ) {F : ℂ → ℂ} (hF : Differentiable ℂ F) : Differentiable ℂ (quadR q F) := by
  unfold quadR; fun_prop

lemma second_tail (s : SharpSeq n) : ∀ᶠ j in atTop, ∀ g : Hybrid s, ∀ t u q : ℝ, 0 ≤ t → 0 ≤ u →
    0 ≤ q → s.b j*t ≤ 1/2 → s.b j*u ≤ 1/2 →
    ‖oddTail (s.M j) (quadR q (g.kernel j t u))‖ ≤
      144*angularMass*(q^2*exp (q/Circle.T t u))*(Circle.E t u (s.M j-g.μ j t)/(Circle.T t u)^2) +
      6*q^2*(if (s.M j:ℝ)-g.μ j t < 0 then ‖g.kernel j t u (-1)‖ else 0) := by
  filter_upwards [extract_bound s] with j h g t u q ht hu hq hb hb'
  let T := Circle.T t u
  let e := (s.M j:ℝ)-g.μ j t
  let F := g.kernel j t u
  have hT : 1 ≤ T := by change 1 ≤ 1+t+u; linarith
  have hT0 : 0 < T := by linarith
  have hF : Differentiable ℂ F := diffQ _ _ _ _ _ _
  have hR0 : 0 < rad T e := exp_pos _
  have hx := fun K M hK => h (g.I j) (g.p j) (g.l j) t u (g.nonneg j) (g.order j) (g.lower j)
    (g.upper j) ht hu hb hb' (s.M j) K M hK
  have hrad := (radial hT e).2
  have hR1 : rad T e ≤ 1+1/T := by linarith [le_abs_self (rad T e - 1)]
  have hT1 : 1/T ≤ 1 := (div_le_one hT0).mpr hT
  have hz (θ : ℝ) : ‖Complex.exp ((z (rad T e) θ-1)*(q:ℂ)) - 1 - (z (rad T e) θ-1)*(q:ℂ)‖ ≤
      3*q^2*exp (q/T)*‖z (rad T e) θ-1‖^2 := by
    have hre : ((z (rad T e) θ-1)*(q:ℂ)).re ≤ q/T := by
      rw [Complex.re_mul_ofReal, Complex.sub_re, Complex.one_re]
      have h1 := (Complex.re_le_norm (z (rad T e) θ)).trans_eq (z_norm hR0.le θ)
      calc _ ≤ 1/T*q := mul_le_mul_of_nonneg_right (by linarith) hq
        _ = _ := by ring
    refine (exp_quad_gen (by positivity) hre).trans_eq ?_
    rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg hq]; ring
  have key (x : ℂ) (hx1 : ‖x‖ = 1)
      (hm : ∀ θ : ℝ, ‖z (rad T e) θ - 1‖^2 * ‖(z (rad T e) θ - x)⁻¹‖ ≤ 48/T*(1+(T*θ)^4)) :
      ‖tail (s.M j) x (quadR q F)‖ ≤
        144*angularMass*(q^2*exp (q/T))*(Circle.E t u e/T^2) +
        (if e < 0 then ‖quadR q F x‖ else 0) := by
    have k1 := tail_circle hR0 (s.M j) hx1 (rad_ne hT e) (quadR_diff q hF)
    have k2 : (fun w => quadR q F w/(w-x)) =
        fun w => ((Complex.exp ((w-1)*(q:ℂ)) - 1 - (w-1)*(q:ℂ))*(w-x)⁻¹) * F w := by
      funext w; rw [quadR]; ring
    have k3 := hx (fun w => (Complex.exp ((w-1)*(q:ℂ)) - 1 - (w-1)*(q:ℂ))*(w-x)⁻¹)
      (144*(q^2*exp (q/T))/T) (by positivity) (fun θ _ => by
        change ‖(Complex.exp ((z (rad T e) θ-1)*(q:ℂ)) - 1 - (z (rad T e) θ-1)*(q:ℂ)) *
          (z (rad T e) θ-x)⁻¹‖ ≤ 144*(q^2*exp (q/T))/T*(1+(T*θ)^4)
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_right (hz θ) (norm_nonneg _)).trans ?_
        have hc : 0 ≤ 3*q^2*exp (q/T) := by positivity
        calc _ = 3*q^2*exp (q/T) * (‖z (rad T e) θ-1‖^2 * ‖(z (rad T e) θ-x)⁻¹‖) := by ring
          _ ≤ 3*q^2*exp (q/T) * (48/T*(1+(T*θ)^4)) := mul_le_mul_of_nonneg_left (hm θ) hc
          _ = _ := by ring)
    change ‖capture (rad T e) (s.M j) _‖ ≤ angularMass * (_ * Circle.E t u e)/T at k3
    rw [k1, k2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hx1, one_pow, one_mul, add_comm]
    refine add_le_add (k3.trans_eq (by field_simp)) ?_
    simp only [residue hT e]
    split_ifs <;> simp
  have m1 (θ : ℝ) : ‖z (rad T e) θ - 1‖^2 * ‖(z (rad T e) θ - 1)⁻¹‖ ≤ 48/T*(1+(T*θ)^4) := by
    have h1 := small_factor hT e θ
    have h0 : ‖z (rad T e) θ - 1‖^2 * ‖(z (rad T e) θ - 1)⁻¹‖ ≤ ‖z (rad T e) θ - 1‖ := by
      rw [norm_inv]
      rcases eq_or_ne ‖z (rad T e) θ - 1‖ 0 with h'|h'
      · rw [h']; norm_num
      · rw [pow_two, mul_assoc, mul_inv_cancel₀ h', mul_one]
    refine h0.trans (h1.trans ?_)
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hT0.le
    have h2 : |T*θ| ≤ 1+(T*θ)^4 := by
      rw [← Even.pow_abs (by decide : Even 4)]
      nlinarith only [sq_nonneg (|T*θ|^2-1), sq_nonneg (|T*θ|-1), abs_nonneg (T*θ)]
    have h3 : 0 ≤ (T*θ)^4 := by positivity
    linarith
  have m2 (θ : ℝ) : ‖z (rad T e) θ - 1‖^2 * ‖(z (rad T e) θ - (-1))⁻¹‖ ≤ 48/T*(1+(T*θ)^4) := by
    have h1 := multiplier hT e θ
    have h2 : ‖z (rad T e) θ - 1‖ ≤ 3 := by
      refine (norm_sub_le _ _).trans ?_
      rw [z_norm hR0.le, norm_one]; linarith
    calc _ = ‖z (rad T e) θ - 1‖ * ‖(z (rad T e) θ - 1)/(z (rad T e) θ - (-1))‖ := by
          rw [norm_div, norm_inv]; ring
      _ ≤ 3 * (16/T*(1+(T*θ)^4)) := by gcongr
      _ = _ := by ring
  have z1 : quadR q F 1 = 0 := by simp [quadR]
  have a1 := key 1 norm_one m1
  have a2 := key (-1) (by simp) m2
  have a3 : ‖quadR q F (-1)‖ ≤ 12*q^2*‖F (-1)‖ := by
    rw [quadR, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (exp_quad ?_).trans_eq ?_
    · rw [Complex.re_mul_ofReal]; norm_num; exact hq
    · rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg hq,
        show (-1:ℂ)-1 = -2 by norm_num, norm_neg, Complex.norm_two]; ring
  have a4 : (if e < 0 then ‖quadR q F (-1)‖ else 0) ≤ 12*q^2*(if e < 0 then ‖F (-1)‖ else 0) := by
    split_ifs
    · exact a3
    · simp
  have a5 : (if e < 0 then ‖quadR q F 1‖ else 0) = 0 := by rw [z1]; simp
  rw [a5, add_zero] at a1
  have a6 := norm_sub_le (tail (s.M j) 1 (quadR q F)) (tail (s.M j) (-1) (quadR q F))
  have a7 : 0 ≤ angularMass*(q^2*exp (q/T))*(Circle.E t u e/T^2) := by
    have := angular_nonneg
    have : 0 ≤ Circle.E t u e := (exp_pos _).le
    positivity
  rw [oddTail, norm_div, Complex.norm_two]
  change _ ≤ 144*angularMass*(q^2*exp (q/T))*(Circle.E t u e/T^2) + _
  change _ ≤ _ + 6*q^2*(if e < 0 then ‖F (-1)‖ else 0)
  linarith

/-! ### Its integral -/

/-- A slower decay, which also absorbs exp(q/T) for a bit below the mesh. -/
def slow (c : ℝ) (z : ℝ × ℝ) := exp (6148 - (|z.1-c|+|z.2-c|)/131072)
lemma slow_pos (c : ℝ) (z : ℝ × ℝ) : 0 < slow c z := exp_pos _

lemma env_slow (c : ℝ) (z : ℝ × ℝ) {r : ℝ} (hr : r ≤ wd c z/131072) :
    exp r * env c z ≤ slow c z := by
  rw [env, envelope, slow, ← exp_add, exp_le_exp]
  unfold wd width at hr
  linarith

lemma slow_int (k : ℕ) : Integrable (fun w : ℝ × ℝ => width w.1 w.2^k * slow 0 w) := by
  have h := (decay_int.comp_div (two_ne_zero)).mul_prod (decay_int.comp_div (two_ne_zero))
  let b := 262144*((k:ℝ)+1)
  have hb : 1 ≤ b := by unfold b; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  refine (h.const_mul (b^k * exp 6148)).mono' (Continuous.aestronglyMeasurable (by
    unfold width slow; fun_prop)) (.of_forall fun w => ?_)
  have hw := width_pos w.1 w.2
  rw [norm_of_nonneg (mul_nonneg (pow_nonneg hw.le k) (slow_pos 0 w).le)]
  have h1 : width w.1 w.2 ≤ b * exp ((|w.1|+|w.2|)/b) := by
    have e := mul_le_mul_of_nonneg_left (add_one_le_exp ((|w.1|+|w.2|)/b)) hb0.le
    rw [mul_add, mul_div_cancel₀ _ hb0.ne'] at e
    unfold width; linarith
  have hc : (k:ℝ)*((|w.1|+|w.2|)/b) ≤ (|w.1|+|w.2|)/262144 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hb0 (by norm_num)]
    unfold b; linarith [abs_nonneg w.1, abs_nonneg w.2]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le h1 k) (slow_pos 0 w).le).trans ?_
  rw [mul_pow, ← Real.exp_natCast_mul, slow, decay, decay, mul_assoc, mul_assoc, ← exp_add,
    ← exp_add, ← exp_add, abs_div, abs_div, abs_two, sub_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hc])) (pow_nonneg hb0.le _)

def slowI (k : ℕ) := ∫ w : ℝ × ℝ, width w.1 w.2^k * slow 0 w
lemma slowI_nonneg (k : ℕ) : 0 ≤ slowI k :=
  integral_nonneg fun _ => mul_nonneg (pow_nonneg (width_pos _ _).le _) (slow_pos _ _).le
lemma slow_shift (k : ℕ) (c : ℝ) : Integrable (fun z => wd c z^k * slow c z) ∧
    (∫ z, wd c z^k * slow c z) = slowI k := by
  have e : (fun z : ℝ × ℝ => wd c z^k * slow c z) =
      fun z => (fun w : ℝ × ℝ => width w.1 w.2^k * slow 0 w) (z - (c,c)) := by
    funext z; simp [wd, slow]
  rw [e]
  exact ⟨(slow_int k).comp_sub_right (c,c),
    integral_sub_right_eq_self (fun w : ℝ × ℝ => width w.1 w.2^k * slow 0 w) (c,c)⟩

def secC := 625*(144*angularMass+6*altC)

/-- The remainder is O((a/d)⁴ d²) near the root for a bit below the mesh. -/
lemma second_bound (g : Hybrid s) : ∀ᶠ j in atTop, ∀ a : ℝ, |a| ≤ s.d j → ∀ z ∈ Big,
    Sup (s.b j) z → ‖oddTail (s.M j) (quadR (a^2*(z.1*z.2)) (g.kernel j z.1 z.2))‖ ≤
      secC * ((a/s.d j)^4*s.d j^2) * (wd (g.center j) z^7 * slow (g.center j) z) := by
  filter_upwards [second_tail s, good g, s.d_zero.eventually_le_const
    (show (0:ℝ) < 1/655360 by norm_num)] with j h1 h hdj a ha z hz hS
  have hd := s.d_pos j
  have t1 : 1 < z.1 := hz.1
  have u1 : 1 < z.2 := hz.2
  have t0 : 0 ≤ z.1 := by linarith
  have u0 : 0 ≤ z.2 := by linarith
  let T := Circle.T z.1 z.2
  let W := wd (g.center j) z
  let r := a/s.d j
  let q := a^2*(z.1*z.2)
  have hW : 1 ≤ W := wd_one _ _
  have he := env_pos (g.center j) z
  have hsl := slow_pos (g.center j) z
  have hT : 1 ≤ T := by change 1 ≤ 1+z.1+z.2; linarith
  have hT0 : 0 < T := by linarith
  have hq : 0 ≤ q := by positivity
  have hr : r^2 ≤ 1 := by
    have : |r| ≤ 1 := by
      simp only [r]; rw [abs_div, abs_of_pos hd]; exact (div_le_one hd).mpr ha
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
  have hdT : s.d j*T ≤ 5*W := unit_width hd h.d_one h.hi
  have q1 : q ≤ r^2*(s.d j*T)^2 := by
    have e : r^2*(s.d j*T)^2 = a^2*T^2 := by simp only [r]; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
    change z.1*z.2 ≤ (1+z.1+z.2)^2
    nlinarith only [t0, u0, mul_nonneg t0 u0]
  have q2 : q^2 ≤ 625*r^4*W^4 := by
    calc q^2 ≤ (r^2*(5*W)^2)^2 := by
          gcongr
          exact q1.trans (by gcongr)
      _ = _ := by ring
  have q3 : q/T ≤ W/131072 := by
    rw [div_le_iff₀ hT0]
    calc q ≤ 1*(s.d j*T)^2 := q1.trans (by gcongr)
      _ = s.d j*(s.d j*T)*T := by ring
      _ ≤ 1/655360*(5*W)*T := by gcongr
      _ = _ := by ring
  have hS2 := h1 g z.1 z.2 q t0 u0 hq hS.1 hS.2
  have k1 : exp (q/T)*(Circle.E z.1 z.2 (s.M j-g.μ j z.1)/T^2) ≤ s.d j^2*(W^2*slow (g.center j) z) := by
    have l1 := h.loc z.1 z.2 t0 u0 hS.1
    have l2 := pow_le_pow_left₀ (by positivity) (h.tl z.1 z.2 t0 u0) 2
    have l3 := env_slow (g.center j) z q3
    calc _ = exp (q/T)*Circle.E z.1 z.2 (s.M j-g.μ j z.1)*(1/T)^2 := by ring
      _ ≤ exp (q/T)*env (g.center j) z*(s.d j*W)^2 := by
          have : 0 ≤ Circle.E z.1 z.2 (s.M j-g.μ j z.1) := (exp_pos _).le
          gcongr
      _ ≤ slow (g.center j) z*(s.d j*W)^2 := by gcongr
      _ = _ := by ring
  have hC : 0 < altC := by unfold altC; positivity
  have k2 : (if (s.M j:ℝ)-g.μ j z.1 < 0 then ‖g.kernel j z.1 z.2 (-1)‖ else 0) ≤
      altC*(s.d j^2*(W^3*slow (g.center j) z)) := by
    split_ifs with hs
    · have hc : g.center j ≤ z.1 := by
        by_contra hc
        have := (h.sep z.1 t0 hS.1).mpr (not_le.mp hc).le
        linarith
      refine (h.pack z.1 z.2 t0 u0 hS.1 hS.2).alt.trans ((alt_small hd h.d_one h.lo u0 hc).trans ?_)
      have l3 := env_slow (g.center j) z (r := 0) (by positivity)
      rw [exp_zero, one_mul] at l3
      change altC*(s.d j^2*(W^3*env (g.center j) z)) ≤ _
      gcongr
    · positivity
  have ha := angular_nonneg
  refine hS2.trans ?_
  calc _ = 144*angularMass*q^2*(exp (q/T)*(Circle.E z.1 z.2 (s.M j-g.μ j z.1)/T^2)) +
        6*q^2*(if (s.M j:ℝ)-g.μ j z.1 < 0 then ‖g.kernel j z.1 z.2 (-1)‖ else 0) := by ring
    _ ≤ 144*angularMass*(625*r^4*W^4)*(s.d j^2*(W^3*slow (g.center j) z)) +
        6*(625*r^4*W^4)*(altC*(s.d j^2*(W^3*slow (g.center j) z))) := by
          have hE : 0 ≤ Circle.E z.1 z.2 (s.M j-g.μ j z.1) := (exp_pos _).le
          have k3 : s.d j^2*(W^2*slow (g.center j) z) ≤ s.d j^2*(W^3*slow (g.center j) z) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hW (by norm_num)) hsl.le) (sq_nonneg _)
          have k4 : 0 ≤ if (s.M j:ℝ)-g.μ j z.1 < 0 then ‖g.kernel j z.1 z.2 (-1)‖ else 0 := by
            split_ifs
            · exact norm_nonneg _
            · exact le_rfl
          exact add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left q2 (by positivity)) (k1.trans k3)
              (by positivity) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left q2 (by norm_num)) k2 k4 (by positivity))
    _ = _ := by rw [secC]; ring

/-- Its share of the replacement is O((a/d)⁴ d⁴). -/
theorem second_part (q : EndCut) : ∃ K : ℝ, 0 < K ∧ ∀ g : Hybrid s, ∀ᶠ j in atTop, ∀ a : ℝ,
    |a| ≤ s.d j → ∀ p : ℝ × ℝ → ℝ, (∀ z, |p z| ≤ 1) →
    |∫ z in Big, WW q (s.b j) z * (p z *
      (oddTail (s.M j) (quadR (a^2*(z.1*z.2)) (g.kernel j z.1 z.2))).re)| ≤
      K * ((a/s.d j)^4*s.d j^4) := by
  obtain ⟨P, hP, hW⟩ := WW_bound q
  have hC : 0 < altC := by unfold altC; positivity
  have hA := angular_nonneg
  have hsC : 0 < secC := by unfold secC; positivity
  have hI := slowI_nonneg 9
  refine ⟨P*secC*slowI 9+1, by positivity, fun g => ?_⟩
  filter_upwards [second_bound g, good g] with j h1 h a ha p hp
  have hd := s.d_pos j
  let G (z : ℝ × ℝ) := P*secC*((a/s.d j)^4*s.d j^4) * (wd (g.center j) z^9*slow (g.center j) z)
  obtain ⟨gi, gv⟩ := slow_shift 9 (g.center j)
  have hG : Integrable G := gi.const_mul _
  have hG0 (z : ℝ × ℝ) : 0 ≤ G z := by
    have := wd_one (g.center j) z
    have := slow_pos (g.center j) z
    simp only [G]; positivity
  have hb : ∀ z ∈ Big, |WW q (s.b j) z * (p z *
      (oddTail (s.M j) (quadR (a^2*(z.1*z.2)) (g.kernel j z.1 z.2))).re)| ≤ G z := by
    intro z hz
    by_cases hS : Sup (s.b j) z
    swap
    · rw [WW_zero q hS, zero_mul, abs_zero]; exact hG0 z
    have k1 := hW (s.b j) (s.d j) (g.center j) hd h.lo z hz
    have k2 := (Complex.abs_re_le_norm _).trans (h1 a ha z hz hS)
    have := wd_one (g.center j) z
    have := slow_pos (g.center j) z
    rw [abs_mul, abs_mul]
    calc _ ≤ (P*s.d j^2*wd (g.center j) z^2) * (1 *
          (secC*((a/s.d j)^4*s.d j^2)*(wd (g.center j) z^7*slow (g.center j) z))) := by
            gcongr
            · exact hp z
      _ = _ := by simp only [G]; ring
  refine abs_integral_le_integral_abs.trans ?_
  have h2 := integral_mono_of_nonneg (μ := volume.restrict Big) (.of_forall fun z => abs_nonneg _)
    hG.integrableOn ((ae_restrict_iff' big_meas).mpr (.of_forall hb))
  refine h2.trans ((setIntegral_le_integral hG (.of_forall hG0)).trans ?_)
  simp only [G]
  rw [integral_const_mul, gv]
  have : 0 ≤ (a/s.d j)^4*s.d j^4 := by positivity
  linarith

#print axioms second_tail
#print axioms second_part
end
end Halfspace.Noise
