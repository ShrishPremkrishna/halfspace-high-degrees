import High.EqScalar
import High.EqSecond
import High.EqC
import High.EqTele

/-! The replacement of one bit on the region t, u > 1, uniformly in the bit.
Below the mesh the exponential is expanded to second order; above it the
Poisson mass is restored gradually and each stage has its own root. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory Halfspace.Noise.Circle
noncomputable section
variable {n : ℕ → ℕ}

/-- If a property holds eventually along every choice, it holds eventually for all. -/
lemma pick {α : ℕ → Type*} [∀ j, Nonempty (α j)] {P : ∀ j, α j → Prop}
    (h : ∀ x : ∀ j, α j, ∀ᶠ j in atTop, P j (x j)) : ∀ᶠ j in atTop, ∀ y, P j y := by
  classical
  let x (j : ℕ) : α j := if hx : ∃ y, ¬ P j y then hx.choose else Classical.arbitrary _
  filter_upwards [h x] with j hj y
  by_contra hy
  have hx : ∃ y, ¬ P j y := ⟨y, hy⟩
  have e : x j = hx.choose := dif_pos hx
  rw [e] at hj
  exact hx.choose_spec hj

/-- Bit i removed, with a share v of its Poisson mass restored. -/
def hyb (s : SharpSeq n) (i : ∀ j, Fin (n j)) (v : ℕ → Set.Icc (0:ℝ) 1) : Hybrid s where
  I j := before (i j)
  p j := after (s.a j) (i j)
  l j := after (s.a j) (i j) + v j * s.a j (i j)^2
  nonneg j := after_nonneg _ _
  order j := le_add_of_nonneg_right (mul_nonneg (v j).2.1 (sq_nonneg _))
  lower j := by
    have h := split_mass (s.a j) (i j)
    have h2 : s.a j (i j)^2 ≤ s.h j^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (s.le j _) 2
    rw [s.unit] at h
    unfold Circle.variance; linarith [sq_nonneg (s.h j)]
  upper j := by
    have h := split_mass (s.a j) (i j)
    rw [s.unit] at h
    have h2 := mul_le_of_le_one_left (sq_nonneg (s.a j (i j))) (v j).2.2
    unfold Circle.variance; linarith

/-- The mixed product at stage v. -/
def stage {N : ℕ} (a : Fin N → ℝ) (i : Fin N) (v : ℝ) (z : ℝ × ℝ) : ℂ → ℂ :=
  Circle.Q a (before i) (after a i) (after a i + v*a i^2) z.1 z.2

lemma stage_eq {N : ℕ} (a : Fin N → ℝ) (i : Fin N) (v : ℝ) (z : ℝ × ℝ) (w : ℂ) :
    stage a i v z w = Complex.exp ((v:ℂ)*((w-1)*((a i^2*(z.1*z.2):ℝ):ℂ))) * rest a i z w := by
  unfold stage rest Circle.Q B
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

lemma stage_zero {N : ℕ} (a : Fin N → ℝ) (i : Fin N) (z : ℝ × ℝ) : stage a i 0 z = rest a i z := by
  funext w; rw [stage_eq]; simp

lemma diff_stage {N : ℕ} (a : Fin N → ℝ) (i : Fin N) (v : ℝ) (z : ℝ × ℝ) :
    Differentiable ℂ (stage a i v z) := diffQ _ _ _ _ _ _

lemma cont_stage {N : ℕ} (a : Fin N → ℝ) (i : Fin N) :
    Continuous (Function.uncurry fun (x : ℝ × ℝ × ℝ) => stage a i x.1 x.2) := by
  unfold Function.uncurry stage Circle.Q B A; fun_prop

lemma cont_rest {N : ℕ} (a : Fin N → ℝ) (i : Fin N) : Continuous (Function.uncurry (rest a i)) :=
  cont_Q _ _ _ _

lemma cont_WW (q : EndCut) (b : ℝ) : ContinuousOn (WW q b) {z | 1 ≤ z.1 ∧ 1 ≤ z.2} := by
  have hc := q.continuous
  unfold WW wt
  refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_)
  · have := hz.1; linarith
  · have := hz.2; linarith

lemma big_int (q : EndCut) {b : ℝ} (hb : 0 < b) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun z => WW q b z * f z) Big := by
  let K : Set (ℝ × ℝ) := Set.Icc 1 (1/b) ×ˢ Set.Icc 1 (1/b)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc := q.continuous
  have h1 : ContinuousOn (fun z => WW q b z * f z) K := by
    refine ContinuousOn.mul (f := WW q b) ?_ hf.continuousOn
    exact (cont_WW q b).mono fun z hz => ⟨hz.1.1, hz.2.1⟩
  refine (h1.integrableOn_compact hK).of_forall_diff_eq_zero big_meas fun z hz => ?_
  have h2 : ¬ Sup b z := by
    intro hS
    refine hz.2 ⟨⟨(show 1 < z.1 from hz.1.1).le, ?_⟩, ⟨(show 1 < z.2 from hz.1.2).le, ?_⟩⟩
    · rw [le_div_iff₀ hb]; linarith [hS.1]
    · rw [le_div_iff₀ hb]; linarith [hS.2]
  rw [WW_zero q h2, zero_mul]

lemma abs_div_le {X R Y : ℝ} (hR : 0 ≤ R) (hY : 0 ≤ Y) (h : |X| ≤ R*Y) : |X/R| ≤ Y := by
  rw [abs_div, abs_of_nonneg hR]
  exact div_le_of_le_mul₀ hR hY (by linarith)

lemma root_error {s : SharpSeq n} (g : Hybrid s) (x y : ℝ) :
    Tendsto (fun j => |s.d j*(g.center j+x)-1| + |s.d j*(g.center j+y)-1|) atTop (𝓝 0) := by
  have h (x : ℝ) : Tendsto (fun j => |s.d j*(g.center j+x)-1|) atTop (𝓝 0) := by
    simpa using ((g.offset_scale x).sub_const 1).abs
  simpa using (h x).add (h y)

/-! ### Multipliers normalized -/

def W1 (a d : ℝ) (z : ℝ × ℝ) := if |a| ≤ d then m1 a z / (a/d)^4 else 0
def K1 (a d : ℝ) := if |a| ≤ d then (sin (a/d)^2 - (a/d)^2)/(a/d)^4 else 0
def W2 (a d : ℝ) (z : ℝ × ℝ) := if |a| ≤ d then 0 else sin (a*z.1) * sin (a*z.2) / (a/d)^2
def K2 (a d : ℝ) := if |a| ≤ d then 0 else sin (a/d)^2/(a/d)^2
def W3 (a d : ℝ) (z : ℝ × ℝ) := if |a| ≤ d then 0 else pz a z * (d^2*(z.1*z.2))
def K3 (a d : ℝ) : ℝ := if |a| ≤ d then 0 else 1

def lamb := √(2*π)/4

theorem unif1 (q : EndCut) (s : SharpSeq n) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ i : Fin (n j),
    |(∫ z in Big, WW q (s.b j) z * (W1 (s.a j i) (s.d j) z *
      (oddTail (s.M j) (step (stage (s.a j) i 0 z))).re))/s.d j^3 -
      K1 (s.a j i) (s.d j)*lamb| ≤ ε := by
  haveI : ∀ j, Nonempty (Fin (n j)) := fun j => by
    by_contra h
    rw [not_nonempty_iff] at h
    have := s.unit j
    simp at this
  refine pick fun i => ?_
  let g := hyb s i fun _ => ⟨0, by simp⟩
  have h := bulk q g (W := fun j => W1 (s.a j (i j)) (s.d j)) (κ := fun j => K1 (s.a j (i j)) (s.d j))
    (K := 1) (C := 1) (k := 4) (fun j => ?_) (fun j => ?_) zero_le_one ?_ ?_
  · have h' := h.eventually (Metric.ball_mem_nhds (0:ℝ) hε)
    filter_upwards [h'] with j hj
    rw [dist_zero_right, norm_eq_abs] at hj
    exact hj.le
  · unfold W1 m1 pz; split_ifs <;> fun_prop
  · unfold K1
    split_ifs
    · exact abs_div_le (by positivity) zero_le_one (by rw [mul_one]; exact kappa1 _)
    · simp
  · refine .of_forall fun j z hz _ => ?_
    have h1 : 1 < z.1 := hz.1
    have h2 : 1 < z.2 := hz.2
    unfold W1
    split_ifs
    · rw [one_mul]
      exact abs_div_le (by positivity) (by positivity)
        (m1_bound (s.d_pos j) (by linarith) (by linarith))
    · rw [abs_zero]; positivity
  · intro x y
    have he := root_error g x y
    have hd : Tendsto (fun j => 2*(s.d j*(x-y))^2) atTop (𝓝 0) := by
      simpa using ((s.d_zero.mul_const (x-y)).pow 2).const_mul 2
    refine squeeze_zero_norm' ?_ (by simpa using (he.const_mul 120).add hd)
    filter_upwards [he.eventually_le_const one_pos] with j h1
    have hdp := s.d_pos j
    rw [norm_eq_abs]
    unfold W1 K1
    split_ifs with ha
    · rw [← sub_div]
      refine abs_div_le (by positivity) (by positivity) ?_
      have k := m1_shift (abs_nonneg (s.a j (i j))) hdp ha h1
        (x := g.center j+x) (y := g.center j+y)
        (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
      rw [show g.center j + x - (g.center j + y) = x-y by ring] at k
      rcases abs_choice (s.a j (i j)) with e|e
      · rw [e] at k; exact k
      · rw [e] at k
        have e1 (z : ℝ × ℝ) : m1 (-s.a j (i j)) z = m1 (s.a j (i j)) z := by
          unfold m1 pz; simp only [neg_mul, sin_neg, neg_sq]; ring
        rw [e1, neg_div, sin_neg, neg_sq, neg_sq, Even.neg_pow (by decide : Even 4)] at k
        exact k
    · rw [sub_zero, abs_zero]; positivity

theorem unif2 (q : EndCut) (s : SharpSeq n) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ i : Fin (n j),
    |(∫ z in Big, WW q (s.b j) z * (W2 (s.a j i) (s.d j) z *
      (oddTail (s.M j) (step (stage (s.a j) i 0 z))).re))/s.d j^3 -
      K2 (s.a j i) (s.d j)*lamb| ≤ ε := by
  haveI : ∀ j, Nonempty (Fin (n j)) := fun j => by
    by_contra h
    rw [not_nonempty_iff] at h
    have := s.unit j
    simp at this
  refine pick fun i => ?_
  let g := hyb s i fun _ => ⟨0, by simp⟩
  have h := bulk q g (W := fun j => W2 (s.a j (i j)) (s.d j)) (κ := fun j => K2 (s.a j (i j)) (s.d j))
    (K := 1) (C := 1) (k := 2) (fun j => ?_) (fun j => ?_) zero_le_one ?_ ?_
  · have h' := h.eventually (Metric.ball_mem_nhds (0:ℝ) hε)
    filter_upwards [h'] with j hj
    rw [dist_zero_right, norm_eq_abs] at hj
    exact hj.le
  · unfold W2; split_ifs <;> fun_prop
  · unfold K2
    split_ifs
    · simp
    · refine abs_div_le (by positivity) zero_le_one ?_
      rw [mul_one, abs_of_nonneg (sq_nonneg _)]
      exact sin_sq_le_sq
  · refine .of_forall fun j z hz _ => ?_
    have h1 : 1 < z.1 := hz.1
    have h2 : 1 < z.2 := hz.2
    have hd := s.d_pos j
    unfold W2
    split_ifs
    · rw [abs_zero]; positivity
    · rw [one_mul]
      refine abs_div_le (by positivity) (by positivity) ?_
      have e : (s.a j (i j)/s.d j)^2*(s.d j*Circle.T z.1 z.2)^2 =
          s.a j (i j)^2*(1+z.1+z.2)^2 := by unfold Circle.T; field_simp
      rw [e, abs_mul]
      calc _ ≤ |s.a j (i j)*z.1| * |s.a j (i j)*z.2| :=
            mul_le_mul abs_sin_le_abs abs_sin_le_abs (abs_nonneg _) (abs_nonneg _)
        _ = s.a j (i j)^2*(z.1*z.2) := by
            rw [← abs_mul, abs_of_nonneg (by
              rw [show s.a j (i j)*z.1*(s.a j (i j)*z.2) = s.a j (i j)^2*(z.1*z.2) by ring]
              positivity)]; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            nlinarith only [h1, h2, mul_pos (zero_lt_one.trans h1) (zero_lt_one.trans h2)]
  · intro x y
    have he := root_error g x y
    refine squeeze_zero_norm (fun j => ?_) he
    have hd := s.d_pos j
    rw [norm_eq_abs]
    unfold W2 K2
    split_ifs with ha
    · rw [sub_zero, abs_zero]; positivity
    · rw [← sub_div]
      refine abs_div_le (by positivity) (by positivity) ?_
      let a := s.a j (i j)
      let r := a/s.d j
      have hr : 1 ≤ |r| := by
        simp only [r]; rw [abs_div, abs_of_pos hd, one_le_div hd]; exact (not_le.mp ha).le
      have ex (x : ℝ) : |sin (a*(g.center j+x)) - sin r| ≤ |r| * |s.d j*(g.center j+x)-1| := by
        refine (abs_sin_sub_sin_le _ _).trans_eq ?_
        rw [← abs_mul]; congr 1; simp only [r]; field_simp
      have e1 : sin (a*(g.center j+x)) * sin (a*(g.center j+y)) - sin r^2 =
          (sin (a*(g.center j+x)) - sin r)*sin (a*(g.center j+y)) +
          sin r*(sin (a*(g.center j+y)) - sin r) := by ring
      change |sin (a*(g.center j+x)) * sin (a*(g.center j+y)) - sin r^2| ≤ r^2*_
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hr2 : |r| ≤ r^2 := by rw [← sq_abs]; nlinarith only [hr]
      calc _ ≤ |r| * |s.d j*(g.center j+x)-1| * 1 + 1*(|r| * |s.d j*(g.center j+y)-1|) := by
            gcongr
            · exact ex x
            · exact abs_sin_le_one _
            · exact abs_sin_le_one _
            · exact ex y
        _ = |r| * (|s.d j*(g.center j+x)-1| + |s.d j*(g.center j+y)-1|) := by ring
        _ ≤ _ := by gcongr

theorem unif3 (q : EndCut) (s : SharpSeq n) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop,
    ∀ x : Fin (n j) × Set.Icc (0:ℝ) 1,
    |(∫ z in Big, WW q (s.b j) z * (W3 (s.a j x.1) (s.d j) z *
      (oddTail (s.M j) (step (stage (s.a j) x.1 x.2 z))).re))/s.d j^3 -
      K3 (s.a j x.1) (s.d j)*lamb| ≤ ε := by
  haveI : ∀ j, Nonempty (Fin (n j)) := fun j => by
    by_contra h
    rw [not_nonempty_iff] at h
    have := s.unit j
    simp at this
  refine pick (α := fun j => Fin (n j) × Set.Icc (0:ℝ) 1) fun x => ?_
  let i := fun j => (x j).1
  let g := hyb s i fun j => (x j).2
  have h := bulk q g (W := fun j => W3 (s.a j (i j)) (s.d j)) (κ := fun j => K3 (s.a j (i j)) (s.d j))
    (K := 1) (C := 1) (k := 2) (fun j => ?_) (fun j => ?_) zero_le_one ?_ ?_
  · have h' := h.eventually (Metric.ball_mem_nhds (0:ℝ) hε)
    filter_upwards [h'] with j hj
    rw [dist_zero_right, norm_eq_abs] at hj
    exact hj.le
  · unfold W3 pz; split_ifs <;> fun_prop
  · unfold K3; split_ifs <;> simp
  · refine .of_forall fun j z hz _ => ?_
    have h1 : 1 < z.1 := hz.1
    have h2 : 1 < z.2 := hz.2
    have hd := s.d_pos j
    unfold W3
    split_ifs
    · rw [abs_zero]; positivity
    · have h0 : 0 ≤ s.d j^2*(z.1*z.2) := by positivity
      rw [one_mul, abs_of_nonneg (mul_nonneg (pz_pos _ _).le h0)]
      refine (mul_le_of_le_one_left h0 (pz_le _ _)).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold Circle.T
      nlinarith only [h1, h2, mul_pos (zero_lt_one.trans h1) (zero_lt_one.trans h2)]
  · intro x y
    have k1 : Tendsto (fun j => pz (s.a j (i j)) (g.center j+x, g.center j+y)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun j => (s.h j*(x-y))^2/2) atTop (𝓝 0) := by
        simpa using ((s.h_zero.mul_const (x-y)).pow 2).div_const 2
      have h1 : Tendsto (fun j => 1 - (s.h j*(x-y))^2/2) atTop (𝓝 1) := by
        simpa using h0.const_sub 1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun j => ?_)
        fun j => pz_le _ _
      have h2 := pz_gap (s.a j (i j)) (g.center j+x, g.center j+y)
      have h3 : (s.a j (i j))^2 ≤ s.h j^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (s.le j _) 2
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (x-y))
      simp only at h2 ⊢
      rw [show g.center j + x - (g.center j + y) = x-y by ring, mul_pow] at h2
      rw [mul_pow]; linarith
    have k2 : Tendsto (fun j => pz (s.a j (i j)) (g.center j+x, g.center j+y) *
        ((s.d j*(g.center j+x))*(s.d j*(g.center j+y))) - 1) atTop (𝓝 0) := by
      simpa using (k1.mul ((g.offset_scale x).mul (g.offset_scale y))).sub_const 1
    refine squeeze_zero_norm (fun j => ?_) (by simpa using k2.norm)
    unfold W3 K3
    split_ifs
    · rw [sub_zero, norm_zero]; exact abs_nonneg _
    · refine le_of_eq ?_
      congr 1; ring

#print axioms unif1
#print axioms unif3
end
end Halfspace.Noise
