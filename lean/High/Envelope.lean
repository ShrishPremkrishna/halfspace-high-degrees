import High.Localization

/-! The angular estimate supplies an integrable bound even after fixed
polynomial losses in the distance from the transition center. -/
namespace Halfspace.Noise.Circle
open Real Filter Topology MeasureTheory
noncomputable section

def width (x y : ℝ) := 1+|x|+|y|
def decay (x : ℝ) := exp (-(1/131072) * |x|)

lemma width_one (x y : ℝ) : 1 ≤ width x y := by
  unfold width; linarith [abs_nonneg x,abs_nonneg y]

lemma width_pos (x y : ℝ) : 0 < width x y := zero_lt_one.trans_le (width_one x y)

lemma decay_int : Integrable decay := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ)),integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/131072) 0).congr_fun ?_
      measurableSet_Iic
    intro x hx
    change exp _ = exp _
    rw [abs_of_nonpos (show x ≤ 0 from hx),neg_mul_neg]
  · refine (integrableOn_exp_mul_Ioi (by norm_num : -(1/131072:ℝ) < 0) 0).congr_fun ?_
      measurableSet_Ioi
    intro x hx
    change exp _ = exp _
    rw [abs_of_pos (show 0 < x from hx)]

lemma absorb_width (k : ℕ) (x y : ℝ) :
    width x y ^ k * envelope x y ≤ (131072*((k:ℝ)+1))^k * exp 6147 * (decay x * decay y) := by
  let b := 131072*((k:ℝ)+1)
  have hb : 1 ≤ b := by unfold b; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have h : width x y ≤ b * exp ((|x|+|y|)/b) := by
    have e := mul_le_mul_of_nonneg_left (add_one_le_exp ((|x|+|y|)/b)) hb0.le
    rw [mul_add,mul_div_cancel₀ _ hb0.ne'] at e
    unfold width; linarith
  have hc : (k:ℝ)*((|x|+|y|)/b) ≤ (|x|+|y|)/131072 := by
    rw [← mul_div_assoc,div_le_div_iff₀ hb0 (by norm_num)]
    unfold b; linarith [abs_nonneg x,abs_nonneg y]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (width_pos x y).le h k)
    (show 0 ≤ envelope x y from (exp_pos _).le)).trans ?_
  rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, envelope, decay, decay,
    ← Real.exp_add, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hc])) (pow_nonneg hb0.le _)

lemma envelope_int (k : ℕ) :
    Integrable (fun w : ℝ × ℝ => width w.1 w.2 ^ k * envelope w.1 w.2) := by
  rw [Measure.volume_eq_prod]
  refine ((decay_int.mul_prod decay_int).const_mul ((131072*((k:ℝ)+1))^k * exp 6147)).mono'
    (Continuous.aestronglyMeasurable (by unfold width envelope; fun_prop))
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (width_pos w.1 w.2).le k) (show 0 ≤ envelope w.1 w.2 by unfold envelope; positivity))]
  exact absorb_width k _ _

lemma scale_le {d c t u : ℝ} (hd : 0 < d) (hc : 1 ≤ d*c) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    1 ≤ d*T t u*width (t-c) (u-c) := by
  have h : c ≤ T t u * width (t-c) (u-c) := by
    unfold T width
    nlinarith only [(abs_le.mp (le_refl |t-c|)).1, ht, hu, abs_nonneg (u-c),
      mul_nonneg (add_nonneg ht hu) (add_nonneg (abs_nonneg (t-c)) (abs_nonneg (u-c)))]
  exact hc.trans ((mul_le_mul_of_nonneg_left h hd.le).trans_eq (mul_assoc _ _ _).symm)

lemma unit_width {d c t u : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hc : d*c ≤ 2) :
    d*T t u ≤ 5 * width (t-c) (u-c) := by
  have aux (v : ℝ) : d*v ≤ 2+|v-c| := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (v-c)) hd.le,
      mul_le_of_le_one_left (abs_nonneg (v-c)) hd1]
  unfold T width
  linarith [aux t,aux u,abs_nonneg (t-c),abs_nonneg (u-c)]

variable {n : ℕ → ℕ} {s : SharpSeq n}

lemma Hybrid.coeff_envelope (g : Hybrid s) :
    ∀ᶠ j in atTop, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → s.b j*t ≤ 1/2 → s.b j*u ≤ 1/2 →
      ‖term (s.M j) (g.kernel j t u) / (s.d j:ℂ)‖ ≤
      angularMass * (width (t-g.center j) (u-g.center j) * envelope (t-g.center j) (u-g.center j)) := by
  filter_upwards [packet s,g.localize,g.center_spec] with j h he hc t u ht hu hb hb'
  have hp := h (g.I j) (g.p j) (g.l j) t u (g.nonneg j) (g.order j) (g.lower j) (g.upper j)
    ht hu hb hb'
  have hd := s.d_pos j
  have ht0 : 0 < T t u := by unfold T; positivity
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  refine le_trans (div_le_div_of_nonneg_right (hp.coeff (s.M j)) hd.le) ?_
  rw [div_le_iff₀ hd,div_le_iff₀ ht0]
  have hx := mul_le_mul_of_nonneg_left (he t u ht hu hb) angular_nonneg
  have ha := mul_le_mul_of_nonneg_left (scale_le hd hc.1 ht hu)
    (mul_nonneg angular_nonneg (show 0 ≤ envelope (t-g.center j) (u-g.center j) from (exp_pos _).le))
  unfold Hybrid.μ at hx
  linarith only [hx,ha]

#print axioms envelope_int
#print axioms Hybrid.coeff_envelope
end
end Halfspace.Noise.Circle
