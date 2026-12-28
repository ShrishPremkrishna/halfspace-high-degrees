import High.EqSplit

/-! The replacement of one bit on t, u > 1, uniformly in the bit. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory Halfspace.Noise.Circle
noncomputable section
variable {n : ℕ → ℕ} {N : ℕ}

lemma pz_cast (a : ℝ) (z : ℝ × ℝ) (w : ℂ) : B (a^2) (a^2) z.1 z.2 w =
    ((pz a z:ℝ):ℂ) * Complex.exp ((w-1)*((a^2*(z.1*z.2):ℝ):ℂ)) := by
  rw [B, pz, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma bitD_eq (a : ℝ) (z : ℝ × ℝ) (w : ℂ) : bitD a z w =
    ((cC a z:ℝ):ℂ) + (w-1)*((sin (a*z.1) * sin (a*z.2):ℝ):ℂ) -
      ((pz a z:ℝ):ℂ)*(Complex.exp ((w-1)*((a^2*(z.1*z.2):ℝ):ℂ)) - 1) := by
  rw [bitD, pz_cast, A_eq, cC, show a*z.1-a*z.2 = a*(z.1-z.2) by ring, ← pz, Complex.ofReal_sub]
  ring

lemma tail_comb (m : ℕ) (c : ℂ) {F : ℂ → ℂ} (G : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) :
    oddTail m (fun w => c * F w + G w) = c * oddTail m F + oddTail m G := by
  rw [oddTail_add m (hF.const_mul c) hG, oddTail_mul m _ hF]

lemma tail3 (m : ℕ) (c₁ c₂ c₃ : ℂ) {F G H : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (hH : Differentiable ℂ H) :
    oddTail m (fun w => c₁ * F w + (c₂ * G w + c₃ * H w)) =
      c₁ * oddTail m F + (c₂ * oddTail m G + c₃ * oddTail m H) := by
  have h : Differentiable ℂ fun w => c₂ * G w + c₃ * H w := (hG.const_mul c₂).add (hH.const_mul c₃)
  rw [tail_comb m c₁ _ hF h, tail_comb m c₂ _ hG (hH.const_mul c₃), oddTail_mul m _ hH]

/-- Below the mesh. -/
lemma delta_small (a : Fin N → ℝ) (i : Fin N) (z : ℝ × ℝ) (m : ℕ) :
    oddTail m (delta a i z) = ((cC (a i) z:ℝ):ℂ) * oddTail m (rest a i z) +
      ((m1 (a i) z:ℝ):ℂ) * oddTail m (step (rest a i z)) -
      ((pz (a i) z:ℝ):ℂ) * oddTail m (quadR (a i^2*(z.1*z.2)) (rest a i z)) := by
  have hF := diff_rest a i z
  have hS := step_diff hF
  have hQ := quadR_diff (a i^2*(z.1*z.2)) hF
  have e : delta a i z = fun w => ((cC (a i) z:ℝ):ℂ) * rest a i z w +
      (((m1 (a i) z:ℝ):ℂ) * step (rest a i z) w +
        (-((pz (a i) z:ℝ):ℂ)) * quadR (a i^2*(z.1*z.2)) (rest a i z) w) := by
    funext w
    rw [delta, bitD_eq, m1, step, quadR]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul (pz (a i) z)]
    ring
  rw [e, tail3 m _ _ _ hF hS hQ]
  ring

/-- Restoring the Poisson mass gradually. -/
lemma stage_int (a : Fin N → ℝ) (i : Fin N) (z : ℝ × ℝ) (m : ℕ) (hq : a i^2*(z.1*z.2) ≠ 0) :
    oddTail m (stage a i 1 z) - oddTail m (rest a i z) = ((a i^2*(z.1*z.2):ℝ):ℂ) *
      ∫ v in (0:ℝ)..1, oddTail m (step (stage a i v z)) := by
  let q := a i^2*(z.1*z.2)
  let F := fun (v : ℝ) => step (stage a i v z)
  have hF := diff_rest a i z
  have hq' : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hc : Continuous (Function.uncurry F) := by
    have h := (cont_stage a i).comp (show Continuous fun x : ℝ × ℂ => ((x.1, z), x.2) by fun_prop)
    exact (continuous_snd.sub continuous_const).mul h
  have hd (v : ℝ) : Differentiable ℂ (F v) := step_diff (diff_stage a i v z)
  have e (w : ℂ) : (∫ v in (0:ℝ)..1, F v w) =
      (q:ℂ)⁻¹ * (stage a i 1 z w + (-1)*rest a i z w) := by
    have hv (v : ℝ) : HasDerivAt (fun v : ℝ => (q:ℂ)⁻¹ * stage a i v z w) (F v w) v := by
      have h1 : HasDerivAt (fun v : ℝ => (v:ℂ)*((w-1)*(q:ℂ))) ((w-1)*(q:ℂ)) v := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).mul_const ((w-1)*(q:ℂ))
      have h2 := (h1.cexp.mul_const (rest a i z w)).const_mul (q:ℂ)⁻¹
      have e1 : (fun v : ℝ => (q:ℂ)⁻¹ * stage a i v z w) = fun v : ℝ =>
          (q:ℂ)⁻¹ * (Complex.exp ((v:ℂ)*((w-1)*(q:ℂ))) * rest a i z w) := by
        funext v; rw [stage_eq]
      rw [e1]
      refine h2.congr_deriv ?_
      simp only [F, step]
      rw [stage_eq]
      change _ = (w-1)*(Complex.exp ((v:ℂ)*((w-1)*(q:ℂ))) * rest a i z w)
      linear_combination ((w-1)*Complex.exp ((v:ℂ)*((w-1)*(q:ℂ)))*rest a i z w)*inv_mul_cancel₀ hq'
    have hci : Continuous fun v => F v w := hc.uncurry_right w
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hv v)
      (hci.intervalIntegrable _ _), stage_zero]
    ring
  have hG : Differentiable ℂ fun w => ∫ v in (0:ℝ)..1, F v w := by
    simp only [e]
    exact ((diff_stage a i 1 z).add (hF.const_mul _)).const_mul _
  have k1 : oddTail m (fun w => ∫ v in (0:ℝ)..1, F v w) = ∫ v in (0:ℝ)..1, oddTail m (F v) := by
    have c1 (w : ℂ) : IntervalIntegrable (fun v => F v w) volume 0 1 :=
      Continuous.intervalIntegrable (hc.uncurry_right w) _ _
    have c2 (k : ℕ) : IntervalIntegrable (fun v => term k (F v)) volume 0 1 :=
      (term_cont k hc hd).intervalIntegrable _ _
    have c3 : IntervalIntegrable (fun v => low m (F v)) volume 0 1 :=
      (low_cont m hc hd).intervalIntegrable _ _
    simp only [oddTail_eq, oddPart]
    rw [intervalIntegral.integral_sub (((c1 1).sub (c1 (-1))).div_const _) c3,
      intervalIntegral.integral_div, intervalIntegral.integral_sub (c1 1) (c1 (-1))]
    congr 1
    simp only [low]
    rw [intervalIntegral.integral_finsetSum fun k _ => c2 k]
    exact sum_congr rfl fun k _ => term_swap k hc hd hG
  have k2 : oddTail m (fun w => ∫ v in (0:ℝ)..1, F v w) =
      (q:ℂ)⁻¹ * (oddTail m (stage a i 1 z) + (-1)*oddTail m (rest a i z)) := by
    have h3 : Differentiable ℂ fun w => stage a i 1 z w + (-1)*rest a i z w :=
      (diff_stage a i 1 z).add (hF.const_mul _)
    simp only [e]
    rw [oddTail_mul m _ h3, oddTail_add m (diff_stage a i 1 z) (hF.const_mul _), oddTail_mul m _ hF]
  change _ = (q:ℂ) * ∫ v in (0:ℝ)..1, oddTail m (F v)
  rw [← k1, k2, mul_inv_cancel_left₀ hq']; ring

/-- Above the mesh. -/
lemma delta_big (a : Fin N → ℝ) (i : Fin N) (z : ℝ × ℝ) (m : ℕ) (hq : a i^2*(z.1*z.2) ≠ 0) :
    oddTail m (delta a i z) = ((cC (a i) z:ℝ):ℂ) * oddTail m (rest a i z) +
      ((sin (a i*z.1) * sin (a i*z.2):ℝ):ℂ) * oddTail m (step (rest a i z)) -
      ((pz (a i) z * (a i^2*(z.1*z.2)):ℝ):ℂ) *
        ∫ v in (0:ℝ)..1, oddTail m (step (stage a i v z)) := by
  have hF := diff_rest a i z
  have hS := step_diff hF
  have h1 := diff_stage a i 1 z
  have e : delta a i z = fun w => ((cC (a i) z:ℝ):ℂ) * rest a i z w +
      (((sin (a i*z.1) * sin (a i*z.2):ℝ):ℂ) * step (rest a i z) w +
        ((-((pz (a i) z:ℝ):ℂ)) * stage a i 1 z w + ((pz (a i) z:ℝ):ℂ) * rest a i z w)) := by
    funext w
    rw [delta, bitD_eq, step, stage_eq, Complex.ofReal_one, one_mul]
    ring
  have h3 : Differentiable ℂ fun w => (-((pz (a i) z:ℝ):ℂ)) * stage a i 1 z w +
      ((pz (a i) z:ℝ):ℂ) * rest a i z w := (h1.const_mul _).add (hF.const_mul _)
  have h2 : Differentiable ℂ fun w => ((sin (a i*z.1) * sin (a i*z.2):ℝ):ℂ) * step (rest a i z) w +
      ((-((pz (a i) z:ℝ):ℂ)) * stage a i 1 z w + ((pz (a i) z:ℝ):ℂ) * rest a i z w) :=
    (hS.const_mul _).add h3
  rw [e, tail_comb m _ _ hF h2, tail_comb m _ _ hS h3, tail_comb m _ _ h1 (hF.const_mul _),
    oddTail_mul m _ hF, Complex.ofReal_mul (pz (a i) z), mul_assoc,
    ← stage_int a i z m hq]
  ring

lemma tail_cont_re {X : Type*} [TopologicalSpace X] (m : ℕ) {F : X → ℂ → ℂ}
    (hc : Continuous (Function.uncurry F)) (hd : ∀ x, Differentiable ℂ (F x)) :
    Continuous fun x => (oddTail m (F x)).re := Complex.continuous_re.comp (oddTail_cont m hc hd)

lemma cont_step {X : Type*} [TopologicalSpace X] {F : X → ℂ → ℂ}
    (hc : Continuous (Function.uncurry F)) : Continuous (Function.uncurry fun x => step (F x)) :=
  (continuous_snd.sub continuous_const).mul hc

lemma cont_quadR (a : Fin N → ℝ) (i : Fin N) : Continuous
    (Function.uncurry fun z : ℝ × ℝ => quadR (a i^2*(z.1*z.2)) (rest a i z)) := by
  have h := cont_rest a i
  unfold quadR
  exact (by fun_prop : Continuous fun x : (ℝ × ℝ) × ℂ =>
    Complex.exp ((x.2-1)*((a i^2*(x.1.1*x.1.2):ℝ):ℂ)) - 1 -
      (x.2-1)*((a i^2*(x.1.1*x.1.2):ℝ):ℂ)).mul h

lemma stage_cont (a : Fin N → ℝ) (i : Fin N) (z : ℝ × ℝ) (m : ℕ) :
    Continuous fun v : ℝ => oddTail m (step (stage a i v z)) := by
  have h := oddTail_cont m (cont_step (cont_stage a i)) fun x => step_diff (diff_stage a i x.1 x.2)
  have h2 := h.comp (show Continuous fun v : ℝ => (v, z) by fun_prop)
  simpa only [Function.comp_def] using h2

/-- Integrability with the extra variable v. -/
lemma big_int2 (q : EndCut) {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ × ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Integrable (Function.uncurry fun v z => WW q b z * f v z)
      ((volume.restrict (Set.uIoc (0:ℝ) 1)).prod (volume.restrict Big)) := by
  let K : Set (ℝ × ℝ) := Set.Icc 1 (1/b) ×ˢ Set.Icc 1 (1/b)
  have hK : IsCompact (Set.Icc (0:ℝ) 1 ×ˢ K) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc := q.continuous
  rw [Measure.prod_restrict, Set.uIoc_of_le zero_le_one]
  have h1 : ContinuousOn (Function.uncurry fun v z => WW q b z * f v z) (Set.Icc (0:ℝ) 1 ×ˢ K) := by
    refine ContinuousOn.mul (f := fun x : ℝ × ℝ × ℝ => WW q b x.2) ?_ hf.continuousOn
    exact (cont_WW q b).comp continuousOn_snd fun z hz => ⟨hz.2.1.1, hz.2.2.1⟩
  have h2 : IntegrableOn (Function.uncurry fun v z => WW q b z * f v z) (Set.Icc (0:ℝ) 1 ×ˢ K)
      (volume.prod volume) := h1.integrableOn_compact hK
  refine h2.of_forall_diff_eq_zero (measurableSet_Ioc.prod big_meas) fun z hz => ?_
  have h3 : ¬ Sup b z.2 := by
    intro hS
    refine hz.2 ⟨⟨hz.1.1.1.le, hz.1.1.2⟩, ⟨(show 1 < z.2.1 from hz.1.2.1).le, ?_⟩,
      ⟨(show 1 < z.2.2 from hz.1.2.2).le, ?_⟩⟩
    · rw [le_div_iff₀ hb]; linarith [hS.1]
    · rw [le_div_iff₀ hb]; linarith [hS.2]
  simp only [Function.uncurry]
  rw [WW_zero q h3, zero_mul]

def mainBit (a d : ℝ) := lamb * d * (d^2*sin (a/d)^2 - a^2)
def lossBit (a d : ℝ) := a^2 * min 1 (a^2/d^2)

theorem near_bit (q : EndCut) (s : SharpSeq n) : ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j in atTop, ∀ i : Fin (n j),
    |(∫ z in Big, WW q (s.b j) z * (oddTail (s.M j) (delta (s.a j) i z)).re) -
      mainBit (s.a j i) (s.d j)| ≤ ε * (s.d j * lossBit (s.a j i) (s.d j)) + K * (s.a j i^4*s.d j) := by
  obtain ⟨K₁, hK₁, h₁⟩ := c_part (s := s) q
  obtain ⟨K₂, hK₂, h₂⟩ := second_part (s := s) q
  haveI : ∀ j, Nonempty (Fin (n j)) := fun j => by
    by_contra h
    rw [not_nonempty_iff] at h
    have := s.unit j
    simp at this
  let o : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨0, by simp⟩
  have u1 : ∀ᶠ j in atTop, ∀ i : Fin (n j), ∀ a : ℝ,
      |∫ z in Big, WW q (s.b j) z * (cC a z * (oddTail (s.M j) (stage (s.a j) i 0 z)).re)| ≤
        K₁ * (a^4 * s.d j) := pick fun i => h₁ (hyb s i o)
  have u2 : ∀ᶠ j in atTop, ∀ i : Fin (n j), ∀ a : ℝ,
      |a| ≤ s.d j → ∀ p : ℝ × ℝ → ℝ, (∀ z, |p z| ≤ 1) →
      |∫ z in Big, WW q (s.b j) z * (p z *
        (oddTail (s.M j) (quadR (a^2*(z.1*z.2)) (stage (s.a j) i 0 z))).re)| ≤
        K₂ * ((a/s.d j)^4*s.d j^4) := pick fun i => h₂ (hyb s i o)
  refine ⟨K₁, hK₁, fun ε hε => ?_⟩
  filter_upwards [u1, u2, unif1 q s (half_pos hε), unif2 q s (half_pos hε), unif3 q s (half_pos hε),
    (s.d_zero.const_mul K₂).eventually_le_const (show K₂*0 < ε/2 by rw [mul_zero]; positivity)]
    with j c1 c2 v1 v2 v3 hd1 i
  have hd := s.d_pos j
  have hb := s.b_pos j
  let a := s.a j i
  let d := s.d j
  let m := s.M j
  have hdn : d ≠ 0 := hd.ne'
  have ha4 : 0 ≤ a^4*d := by positivity
  have g1 := c1 i a
  simp only [stage_zero] at g1 c2 v1 v2
  have hrest := cont_rest (s.a j) i
  have hdr := diff_rest (s.a j) i
  have ccont : Continuous (cC a) := by unfold cC; fun_prop
  have i1 : IntegrableOn (fun z => WW q (s.b j) z * (cC a z * (oddTail m (rest (s.a j) i z)).re)) Big :=
    big_int q hb (ccont.mul (tail_cont_re m hrest hdr))
  have cstep := tail_cont_re m (cont_step hrest) fun z => step_diff (hdr z)
  have hpz : Continuous (pz a) := by unfold pz; fun_prop
  rcases le_or_gt |a| d with ha|ha
  · -- a bit below the mesh
    have hl : lossBit a d = a^4/d^2 := by
      have h2 : a^2 ≤ d^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
      rw [lossBit, min_eq_right ((div_le_one (by positivity)).mpr h2)]; ring
    have g2 := v1 i
    have g3 := c2 i a ha (pz a) fun z => by rw [abs_of_pos (pz_pos _ _)]; exact pz_le _ _
    have mcont : Continuous (m1 a) := by unfold m1; fun_prop
    have i2 : IntegrableOn (fun z => WW q (s.b j) z * (m1 a z *
      (oddTail m (step (rest (s.a j) i z))).re)) Big := big_int q hb (mcont.mul cstep)
    have i3 : IntegrableOn (fun z => WW q (s.b j) z * (pz a z *
      (oddTail m (quadR (a^2*(z.1*z.2)) (rest (s.a j) i z))).re)) Big := big_int q hb (hpz.mul (tail_cont_re m (cont_quadR (s.a j) i)
      fun z => quadR_diff _ (hdr z)))
    let I2 := ∫ z in Big, WW q (s.b j) z * (m1 a z * (oddTail m (step (rest (s.a j) i z))).re)
    have e2 : (∫ z in Big, WW q (s.b j) z * (W1 a d z * (oddTail m (step (rest (s.a j) i z))).re)) =
        I2/(a/d)^4 := by
      rw [← integral_div]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [W1]; rw [ite_eq_left ha]; ring
    change |(∫ z in Big, WW q (s.b j) z * (W1 a d z * (oddTail m (step (rest (s.a j) i z))).re))/d^3 -
      K1 a d*lamb| ≤ ε/2 at g2
    rw [e2, K1, ite_eq_left ha] at g2
    have g4 : |I2 - mainBit a d| ≤ ε/2*(a^4/d) := by
      rcases eq_or_ne a 0 with h0|h0
      · have : I2 = 0 := by simp [I2, m1, h0]
        rw [this, h0, mainBit]; simp
      have e4 : I2 - mainBit a d = (a^4/d)*(I2/(a/d)^4/d^3 - (sin (a/d)^2-(a/d)^2)/(a/d)^4*lamb) := by
        rw [mainBit]; field_simp
      rw [e4, abs_mul, abs_of_nonneg (by positivity), mul_comm]
      gcongr
    have e5 : (∫ z in Big, WW q (s.b j) z * (oddTail m (delta (s.a j) i z)).re) =
        (∫ z in Big, WW q (s.b j) z * (cC a z * (oddTail m (rest (s.a j) i z)).re)) + I2 -
        ∫ z in Big, WW q (s.b j) z * (pz a z *
          (oddTail m (quadR (a^2*(z.1*z.2)) (rest (s.a j) i z))).re) := by
      have i12 : IntegrableOn (fun z => WW q (s.b j) z * (cC a z * (oddTail m (rest (s.a j) i z)).re) +
        WW q (s.b j) z * (m1 a z * (oddTail m (step (rest (s.a j) i z))).re)) Big := i1.add i2
      rw [← integral_add i1 i2, ← integral_sub i12 i3]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only
      rw [delta_small, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
      ring
    have g5 : K₂*((a/d)^4*d^4) ≤ ε/2*(a^4/d) := by
      have e6 : K₂*((a/d)^4*d^4) = K₂*d*(a^4/d) := by field_simp
      rw [e6]
      exact mul_le_mul_of_nonneg_right hd1 (by positivity)
    have e7 : d*lossBit a d = a^4/d := by rw [hl]; field_simp
    change |(∫ z in Big, WW q (s.b j) z * (oddTail m (delta (s.a j) i z)).re) - mainBit a d| ≤
      ε*(d*lossBit a d) + K₁*(a^4*d)
    rw [e5, e7]
    have g6 := g3.trans g5
    have g7 : ε/2*(a^4/d) + ε/2*(a^4/d) = ε*(a^4/d) := by ring
    rw [abs_le] at g1 g4 g6 ⊢
    constructor <;> linarith [g1.1, g1.2, g4.1, g4.2, g6.1, g6.2]
  · -- a bit above the mesh
    have hn : ¬ |a| ≤ d := not_le.mpr ha
    have ha0 : a ≠ 0 := by
      intro h; rw [h, abs_zero] at ha; exact absurd ha hd.le.not_gt
    have hl : lossBit a d = a^2 := by
      have h2 : d^2 ≤ a^2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ hd.le ha.le 2
      rw [lossBit, min_eq_left ((one_le_div (by positivity)).mpr h2), mul_one]
    have hr0 : 0 < (a/d)^2 := by positivity
    have scont : Continuous fun z : ℝ × ℝ => sin (a*z.1) * sin (a*z.2) := by fun_prop
    have i2 : IntegrableOn (fun z => WW q (s.b j) z * (sin (a*z.1) * sin (a*z.2) *
      (oddTail m (step (rest (s.a j) i z))).re)) Big := big_int q hb (scont.mul cstep)
    let I2 := ∫ z in Big, WW q (s.b j) z * (sin (a*z.1) * sin (a*z.2) *
      (oddTail m (step (rest (s.a j) i z))).re)
    have g2 := v2 i
    have e2 : (∫ z in Big, WW q (s.b j) z * (W2 a d z * (oddTail m (step (rest (s.a j) i z))).re)) =
        I2/(a/d)^2 := by
      rw [← integral_div]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [W2]; rw [ite_eq_right hn]; ring
    change |(∫ z in Big, WW q (s.b j) z * (W2 a d z * (oddTail m (step (rest (s.a j) i z))).re))/d^3 -
      K2 a d*lamb| ≤ ε/2 at g2
    rw [e2, K2, ite_eq_right hn] at g2
    have g4 : |I2 - lamb*d*(d^2*sin (a/d)^2)| ≤ ε/2*(d*a^2) := by
      have e4 : I2 - lamb*d*(d^2*sin (a/d)^2) =
          (d*a^2)*(I2/(a/d)^2/d^3 - sin (a/d)^2/(a/d)^2*lamb) := by field_simp
      rw [e4, abs_mul, abs_of_nonneg (by positivity), mul_comm]
      gcongr
    -- the gradual part
    let R (v : ℝ) (z : ℝ × ℝ) := pz a z * (a^2*(z.1*z.2)) *
      (oddTail m (step (stage (s.a j) i v z))).re
    have hR : Continuous (Function.uncurry R) := by
      have h := tail_cont_re m (cont_step (cont_stage (s.a j) i)) fun x =>
        step_diff (diff_stage (s.a j) i x.1 x.2)
      exact ((hpz.comp continuous_snd).mul (by fun_prop)).mul h
    have hint := big_int2 q hb hR
    let X (v : ℝ) := ∫ z in Big, WW q (s.b j) z * R v z
    have hX : IntervalIntegrable X volume 0 1 := by
      rw [intervalIntegrable_iff]
      exact hint.integral_prod_left
    have hsw : (∫ v in (0:ℝ)..1, X v) = ∫ z in Big, ∫ v in (0:ℝ)..1, WW q (s.b j) z * R v z :=
      intervalIntegral_integral_swap hint
    have i3 : IntegrableOn (fun z => ∫ v in (0:ℝ)..1, WW q (s.b j) z * R v z) Big := by
      have h := hint.integral_prod_right
      refine h.congr (.of_forall fun z => ?_)
      simp only [Function.uncurry]
      rw [intervalIntegral.integral_of_le zero_le_one, Set.uIoc_of_le zero_le_one]
    have g3 : ∀ v ∈ Set.uIoc (0:ℝ) 1, ‖X v - lamb*d*a^2‖ ≤ ε/2*(d*a^2) := by
      intro v hv
      rw [Set.uIoc_of_le zero_le_one] at hv
      have h := v3 (i, ⟨v, hv.1.le, hv.2⟩)
      have e3 : (∫ z in Big, WW q (s.b j) z * (W3 a d z *
          (oddTail m (step (stage (s.a j) i v z))).re)) = X v/(a/d)^2 := by
        rw [← integral_div]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [W3, R]; rw [ite_eq_right hn]; field_simp
      change |(∫ z in Big, WW q (s.b j) z * (W3 a d z *
          (oddTail m (step (stage (s.a j) i v z))).re))/d^3 - K3 a d*lamb| ≤ ε/2 at h
      rw [e3, K3, ite_eq_right hn, one_mul] at h
      have e4 : X v - lamb*d*a^2 = (d*a^2)*(X v/(a/d)^2/d^3 - lamb) := by field_simp
      rw [e4, norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm]
      gcongr
    have g5 := intervalIntegral.norm_integral_le_of_norm_le_const g3
    rw [intervalIntegral.integral_sub hX intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul, abs_one, mul_one, norm_eq_abs] at g5
    have e5 : (∫ z in Big, WW q (s.b j) z * (oddTail m (delta (s.a j) i z)).re) =
        (∫ z in Big, WW q (s.b j) z * (cC a z * (oddTail m (rest (s.a j) i z)).re)) + I2 -
        ∫ v in (0:ℝ)..1, X v := by
      have i12 : IntegrableOn (fun z => WW q (s.b j) z * (cC a z * (oddTail m (rest (s.a j) i z)).re) +
        WW q (s.b j) z * (sin (a*z.1) * sin (a*z.2) *
          (oddTail m (step (rest (s.a j) i z))).re)) Big := i1.add i2
      rw [hsw, ← integral_add i1 i2, ← integral_sub i12 i3]
      refine setIntegral_congr_fun big_meas fun z hz => ?_
      have t1 : 1 < z.1 := hz.1
      have t2 : 1 < z.2 := hz.2
      have hq : s.a j i^2*(z.1*z.2) ≠ 0 := by
        have : s.a j i ≠ 0 := ha0
        have : 0 < z.1*z.2 := by positivity
        positivity
      have hre : (∫ v in (0:ℝ)..1, oddTail m (step (stage (s.a j) i v z))).re =
          ∫ v in (0:ℝ)..1, (oddTail m (step (stage (s.a j) i v z))).re := by
        have hc : Continuous fun v : ℝ => oddTail m (step (stage (s.a j) i v z)) := stage_cont _ _ _ _
        exact (Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1)).symm
      simp only [R]
      rw [delta_big _ _ _ _ hq, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, hre, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      ring
    change |(∫ z in Big, WW q (s.b j) z * (oddTail m (delta (s.a j) i z)).re) - mainBit a d| ≤
      ε*(d*lossBit a d) + K₁*(a^4*d)
    rw [e5, hl]
    have e8 : mainBit a d = lamb*d*(d^2*sin (a/d)^2) - lamb*d*a^2 := by rw [mainBit]; ring
    have g7 : ε/2*(d*a^2) + ε/2*(d*a^2) = ε*(d*a^2) := by ring
    rw [e8]
    rw [abs_le] at g1 g4 g5 ⊢
    constructor <;> linarith [g1.1, g1.2, g4.1, g4.2, g5.1, g5.2]

#print axioms near_bit
end
end Halfspace.Noise
