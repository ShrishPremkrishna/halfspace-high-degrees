import High.EqRep
import Noise.SmoothVariance

/-! The Gaussian side: its full norm and its lower projection as the same
double integrals, with the generating function B 1 1. -/
namespace Halfspace.Noise
open Real Finset MeasureTheory Halfspace.Noise.Circle
noncomputable section

def gaussF (z : ℝ × ℝ) : ℂ → ℂ := B 1 1 z.1 z.2

/-- The coefficient of the smoothed sign at order k, before normalization. -/
def gc (q : EndCut) (b : ℝ) (k : ℕ) :=
  2/π * ∫ t in Set.Ioi (0:ℝ), wt q b t * (exp (-t^2/2) * t^k)

lemma gc_int (q : EndCut) {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun t => wt q b t * (exp (-t^2/2) * t^k)) (Set.Ioi 0) := by
  have hc := q.continuous
  have h : Integrable (fun t => q.ψ (b*t) * (exp (-t^2/2) * t^(k-1))) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(1/100/b)) (b := 1/100/b)) fun t ht => ?_
    by_contra h
    refine ht ?_
    have h' : 1/100 ≤ |b*t| := by
      rw [abs_mul, abs_of_pos hb]
      rw [Set.mem_Icc, ← abs_le, not_le, div_lt_iff₀ hb] at h
      linarith
    simp only [q.support _ h', zero_mul]
  refine h.integrableOn.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have h0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [wt, Nat.add_sub_cancel, pow_succ]
  field_simp

lemma gauss_low (z : ℝ × ℝ) (m : ℕ) : (low m (gaussF z)).re =
    ∑ k ∈ range (m+1) with Odd k,
      exp (-z.1^2/2) * z.1^k * (exp (-z.2^2/2) * z.2^k) / k.factorial := by
  simp only [low, gaussF, term_gauss]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

lemma gauss_piece (q : EndCut) {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∀ k ∈ (range (m+1)).filter Odd, IntegrableOn (fun z : ℝ × ℝ => WW q b z *
      (exp (-z.1^2/2) * z.1^k * (exp (-z.2^2/2) * z.2^k) / k.factorial)) Quad := by
  intro k hk
  have h := gc_int q hb (mem_filter.mp hk).2.pos
  exact ((prod_int q b h h).div_const (k.factorial:ℝ)).congr
    (.of_forall fun z => by simp only; ring)

theorem gauss_int (q : EndCut) {b : ℝ} (hb : 0 < b) (m : ℕ) :
    IntegrableOn (fun z => WW q b z * (low m (gaussF z)).re) Quad := by
  simp only [gauss_low, mul_sum]
  exact integrable_finsetSum _ (gauss_piece q hb m)

theorem gauss_rep (q : EndCut) {b : ℝ} (hb : 0 < b) (m : ℕ) :
    QI q b (fun z => (low m (gaussF z)).re) =
      ∑ k ∈ range (m+1) with Odd k, gc q b k^2 / k.factorial := by
  unfold QI
  simp only [gauss_low, mul_sum]
  rw [integral_finsetSum _ (gauss_piece q hb m), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h := prod_QI q b (fun t => exp (-t^2/2) * t^k) (fun t => exp (-t^2/2) * t^k)
  unfold QI at h
  simp only [mul_div_assoc']
  rw [integral_div, mul_div_assoc', h, pow_two]; rfl

lemma gauss_odd (z : ℝ × ℝ) : oddPart (gaussF z) =
    ((∫ x, sin (z.1*x) * sin (z.2*x) * gd 0 x : ℝ):ℂ) := by
  have h (t : ℝ) : Integrable (fun x => gd 0 x * cos (t*x)) :=
    (gd_int 0).mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun _ => abs_cos_le_one _)
  have e : (∫ x, sin (z.1*x) * sin (z.2*x) * gd 0 x) =
      1/2*(exp (-(z.1-z.2)^2/2) - exp (-(z.1+z.2)^2/2)) := by
    rw [← Smoothing.gd0_cos, ← Smoothing.gd0_cos, ← integral_sub (h _) (h _), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [sub_mul, add_mul, cos_sub, cos_add]; ring
  have h1 : gaussF z 1 = ((exp (-(z.1-z.2)^2/2):ℝ):ℂ) := by
    rw [gaussF, B, Complex.ofReal_exp]; congr 1; push_cast; ring
  have h2 : gaussF z (-1) = ((exp (-(z.1+z.2)^2/2):ℝ):ℂ) := by
    rw [gaussF, B, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [e, oddPart, h1, h2]; push_cast; ring

/-- Majorant for exchanging the frequencies with the Gaussian variable. -/
lemma gauss_fubini (q : EndCut) {b : ℝ} (hb : 0 < b) :
    Integrable (Function.uncurry fun (x : ℝ) (z : ℝ × ℝ) =>
      WW q b z * (sin (z.1*x) * sin (z.2*x)) * gd 0 x) (volume.prod (volume.restrict Quad)) := by
  have hc := q.continuous
  have hψ : Integrable (fun t => |q.ψ (b*t)|) := by
    refine Integrable.abs ?_
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(1/100/b)) (b := 1/100/b)) fun t ht => ?_
    by_contra h
    refine ht (q.support _ ?_)
    rw [abs_mul, abs_of_pos hb]
    rw [Set.mem_Icc, ← abs_le, not_le, div_lt_iff₀ hb] at h
    linarith
  have hx : Integrable (fun x : ℝ => x^2 * phi x) := by
    have h := (gd_int 2).add (gd_int 0)
    refine h.congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, gd_two, gd_zero]; ring
  have hm : Integrable (fun z : ℝ × ℝ => |q.ψ (b*z.1)| * |q.ψ (b*z.2)|) (volume.restrict Quad) :=
    (Integrable.mul_prod hψ hψ).integrableOn
  refine (Integrable.mul_prod hx hm).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have hg : Measurable (gd 0) := by
      rw [show gd 0 = phi from funext gd_zero]; unfold phi; fun_prop
    have h1 : Measurable q.ψ := hc.measurable
    unfold Function.uncurry WW wt
    fun_prop
  · have hQ : ∀ᵐ w : ℝ × ℝ × ℝ ∂(volume.prod (volume.restrict Quad)), w.2 ∈ Quad :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem quad_meas)
    filter_upwards [hQ] with w hw
    have h1 : 0 < w.2.1 := hw.1
    have h2 : 0 < w.2.2 := hw.2
    have hs (t : ℝ) (ht : 0 < t) : |wt q b t * sin (t*w.1)| ≤ |q.ψ (b*t)| * |w.1| := by
      rw [abs_mul, wt, abs_div, abs_of_pos ht, div_mul_eq_mul_div, div_le_iff₀ ht]
      have h := (abs_sin_le_abs (x := t*w.1)).trans_eq (abs_mul _ _)
      rw [abs_of_pos ht] at h
      calc _ ≤ |q.ψ (b*t)| * (t * |w.1|) := by gcongr
        _ = _ := by ring
    have hp : 0 ≤ phi w.1 := by unfold phi; have := k0_pos; positivity
    simp only [Function.uncurry, gd_zero]
    rw [show WW q b w.2 * (sin (w.2.1*w.1) * sin (w.2.2*w.1)) * phi w.1 =
      (wt q b w.2.1 * sin (w.2.1*w.1)) * (wt q b w.2.2 * sin (w.2.2*w.1)) * phi w.1 by
        unfold WW; ring, norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp]
    calc _ ≤ (|q.ψ (b*w.2.1)| * |w.1|) * (|q.ψ (b*w.2.2)| * |w.1|) * phi w.1 := by
          gcongr
          · exact hs _ h1
          · exact hs _ h2
      _ = _ := by rw [← sq_abs w.1]; ring

theorem gauss_full_int (q : EndCut) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z => WW q b z * (oddPart (gaussF z)).re) Quad := by
  refine (gauss_fubini q hb).integral_prod_right.congr (.of_forall fun z => ?_)
  simp only [gauss_odd, Complex.ofReal_re, Function.uncurry, mul_assoc, integral_const_mul]

theorem gauss_full (q : EndCut) {b : ℝ} (hb : 0 < b) :
    (∫ x, q.g (x/b)^2 * gd 0 x) = QI q b fun z => (oddPart (gaussF z)).re := by
  have h := integral_integral_swap (gauss_fubini q hb)
  unfold QI
  rw [show (∫ z in Quad, WW q b z * (oddPart (gaussF z)).re) =
    ∫ z in Quad, ∫ x, WW q b z * (sin (z.1*x) * sin (z.2*x)) * gd 0 x from
    integral_congr_ae (.of_forall fun z => by
      simp only [gauss_odd, Complex.ofReal_re, mul_assoc, integral_const_mul]), ← h,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  have e := prod_QI q b (fun t => sin (t*x)) (fun t => sin (t*x))
  rw [← g_sine q hb] at e
  rw [integral_mul_const, pow_two, ← e, QI]; ring

#print axioms gauss_rep
#print axioms gauss_full
end
end Halfspace.Noise
