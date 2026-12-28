import High.EqTerm
import Noise.CrossSine
import Noise.SmoothTransfer

/-! Squared projections as double integrals over positive frequencies. The
cube and the Gaussian differ only in the generating function. -/
namespace Halfspace.Noise
open Real Finset MeasureTheory Halfspace.Noise.Circle
noncomputable section
variable {N : ℕ}

def wt (q : EndCut) (b t : ℝ) := q.ψ (b*t) / t
def WW (q : EndCut) (b : ℝ) (z : ℝ × ℝ) := wt q b z.1 * wt q b z.2
def Quad : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0
/-- The bilinear form in the two frequencies. -/
def QI (q : EndCut) (b : ℝ) (f : ℝ × ℝ → ℝ) := (2/π)^2 * ∫ z in Quad, WW q b z * f z
def cubeF (a : Fin N → ℝ) (z : ℝ × ℝ) (w : ℂ) : ℂ := ∏ i, A (a i*z.1) (a i*z.2) w

lemma quad_meas : MeasurableSet Quad := measurableSet_Ioi.prod measurableSet_Ioi

lemma prod_int (q : EndCut) (b : ℝ) {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun t => wt q b t * f t) (Set.Ioi 0))
    (hg : IntegrableOn (fun t => wt q b t * g t) (Set.Ioi 0)) :
    IntegrableOn (fun z : ℝ × ℝ => WW q b z * (f z.1 * g z.2)) Quad := by
  unfold IntegrableOn Quad
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (Integrable.mul_prod hf hg).congr (.of_forall fun z => by simp only [WW]; ring)

lemma prod_QI (q : EndCut) (b : ℝ) (f g : ℝ → ℝ) :
    QI q b (fun z => f z.1 * g z.2) =
      (2/π * ∫ t in Set.Ioi (0:ℝ), wt q b t * f t) * (2/π * ∫ t in Set.Ioi (0:ℝ), wt q b t * g t) := by
  have h := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun t => wt q b t * f t) (fun t => wt q b t * g t) (Set.Ioi 0) (Set.Ioi 0)
  rw [← Measure.volume_eq_prod] at h
  unfold QI Quad
  rw [show (fun z : ℝ × ℝ => WW q b z * (f z.1 * g z.2)) =
    fun z => wt q b z.1 * f z.1 * (wt q b z.2 * g z.2) by funext z; simp only [WW]; ring, h]
  ring

lemma sine_wt (q : EndCut) {b : ℝ} (hb : 0 < b) (y : ℝ) :
    IntegrableOn (fun t => wt q b t * sin (t*y)) (Set.Ioi 0) :=
  (Cross.sine_integrable q hb y).congr_fun (fun t _ => by simp only [wt]; ring) measurableSet_Ioi

/-! ### The cube -/

/-- Product of sines on A and cosines off A. -/
def sc (a : Fin N → ℝ) (A : Finset (Fin N)) (t : ℝ) :=
  (∏ i ∈ A, sin (a i*t)) * ∏ i ∈ univ \ A, cos (a i*t)
def sineC (a : Fin N → ℝ) (A : Finset (Fin N)) (t : ℝ) := coeff (fun x => sin (t*lin a x)) A

lemma sine_coeff (a : Fin N → ℝ) (A : Finset (Fin N)) (t : ℝ) :
    sineC a A t = (Complex.I^A.card).im * sc a A t := by
  have h := sum_prod (R := ℂ) (n := N) fun i b =>
    Complex.exp (((t*a i:ℝ):ℂ)*(sg b:ℂ)*Complex.I) * (if i ∈ A then (sg b:ℂ) else 1)
  have hr (i : Fin N) : (Complex.exp (((t*a i:ℝ):ℂ)*(sg true:ℂ)*Complex.I) *
      (if i ∈ A then (sg true:ℂ) else 1) + Complex.exp (((t*a i:ℝ):ℂ)*(sg false:ℂ)*Complex.I) *
      (if i ∈ A then (sg false:ℂ) else 1))/2 =
      if i ∈ A then Complex.I * (sin (a i*t):ℂ) else (cos (a i*t):ℂ) := by
    rw [mul_comm (a i) t]
    simp only [sg, ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_one, mul_one,
      Complex.ofReal_neg, mul_neg, neg_mul, Complex.exp_mul_I, Complex.ofReal_sin, Complex.ofReal_cos]
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    split_ifs <;> ring
  simp only [hr] at h
  have hl (x : Cube N) : ∏ i, (Complex.exp (((t*a i:ℝ):ℂ)*(sg (x i):ℂ)*Complex.I) *
      (if i ∈ A then (sg (x i):ℂ) else 1)) =
      Complex.exp (((t*lin a x:ℝ):ℂ)*Complex.I) * ((walsh A x:ℝ):ℂ) := by
    rw [prod_mul_distrib, ← Complex.exp_sum, prod_ite_mem, univ_inter, walsh, Complex.ofReal_prod]
    congr 2
    rw [lin, mul_sum, Complex.ofReal_sum, sum_mul]
    exact sum_congr rfl fun i _ => by push_cast; ring
  simp only [hl] at h
  have hp : ∏ i, (if i ∈ A then Complex.I * (sin (a i*t):ℂ) else (cos (a i*t):ℂ)) =
      Complex.I^A.card * ((sc a A t:ℝ):ℂ) := by
    rw [prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff, prod_mul_distrib,
      prod_const, sc]
    push_cast; ring
  rw [hp, show (2:ℂ)^N = ((2^N:ℝ):ℂ) by push_cast; rfl] at h
  have h' := congrArg Complex.im h
  rw [Complex.div_ofReal_im, Complex.im_sum, Complex.im_mul_ofReal] at h'
  simp only [Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im] at h'
  exact h'

lemma I_im_sq (k : ℕ) : (Complex.I^k).im^2 = if Odd k then 1 else 0 := by
  rcases Nat.even_or_odd' k with ⟨c, rfl|rfl⟩
  · rw [ite_eq_right (by simp), pow_mul, Complex.I_sq]
    have : ((-1:ℂ)^c).im = 0 := by
      rcases Nat.even_or_odd c with h|h <;> simp [h.neg_one_pow]
    rw [this]; norm_num
  · have e : Complex.I^(2*c+1) = (-1:ℂ)^c * Complex.I := by rw [pow_succ, pow_mul, Complex.I_sq]
    rw [ite_eq_left (by simp), e]
    rcases Nat.even_or_odd c with h|h <;> simp [h.neg_one_pow]

lemma sine_coeff_mul (a : Fin N → ℝ) (A : Finset (Fin N)) (t u : ℝ) :
    sineC a A t * sineC a A u = if Odd A.card then sc a A t * sc a A u else 0 := by
  have h := I_im_sq A.card
  rw [sine_coeff, sine_coeff]
  split_ifs with ho
  · rw [ite_eq_left ho] at h; linear_combination (sc a A t * sc a A u) * h
  · rw [ite_eq_right ho] at h; linear_combination (sc a A t * sc a A u) * h

lemma cube_term (a : Fin N → ℝ) (z : ℝ × ℝ) (k : ℕ) :
    term k (cubeF a z) = ((∑ A : Finset (Fin N) with A.card = k, sc a A z.1 * sc a A z.2 : ℝ):ℂ) := by
  have h := term_bits (fun i => cos (a i*z.1) * cos (a i*z.2))
    (fun i => sin (a i*z.1) * sin (a i*z.2)) k
  refine Eq.trans h ?_
  congr 1
  refine sum_congr rfl fun A _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib, sc, sc]; ring

lemma cube_low (a : Fin N → ℝ) (z : ℝ × ℝ) (m : ℕ) :
    (low m (cubeF a z)).re =
      ∑ A : Finset (Fin N) with A.card ≤ m, sineC a A z.1 * sineC a A z.2 := by
  simp only [low, cube_term, sine_coeff_mul]
  rw [← Complex.ofReal_sum, Complex.ofReal_re, ← sum_filter, filter_filter,
    ← sum_fiberwise_of_maps_to (s := univ.filter fun A : Finset (Fin N) => A.card ≤ m ∧ Odd A.card)
      (t := (range (m+1)).filter Odd) (g := Finset.card)]
  · refine sum_congr rfl fun k hk => ?_
    rw [mem_filter, mem_range] at hk
    refine sum_congr ?_ fun _ _ => rfl
    ext A
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro rfl; exact ⟨⟨by omega, hk.2⟩, rfl⟩
    · exact fun h => h.2
  · intro A hA
    rw [mem_filter] at hA
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hA.2.2⟩

lemma sineC_eq (a : Fin N → ℝ) (A : Finset (Fin N)) (q : EndCut) (b t : ℝ) :
    wt q b t * sineC a A t = Ex fun x => walsh A x * (wt q b t * sin (t*lin a x)) := by
  unfold sineC coeff
  rw [← Ex_mul_left]; exact Ex_congr fun x => by ring

lemma ex_int {F : Cube N → ℝ → ℝ} {S : Set ℝ} (h : ∀ x, IntegrableOn (F x) S) :
    IntegrableOn (fun t => Ex fun x => F x t) S ∧
      (∫ t in S, Ex fun x => F x t) = Ex fun x => ∫ t in S, F x t := by
  unfold Ex
  refine ⟨(integrable_finsetSum _ fun x _ => h x).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun x _ => h x]

lemma sineC_int (a : Fin N → ℝ) (A : Finset (Fin N)) (q : EndCut) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t => wt q b t * sineC a A t) (Set.Ioi 0) := by
  simp only [sineC_eq]
  exact (ex_int fun x => (sine_wt q hb (lin a x)).const_mul _).1

lemma g_sine (q : EndCut) {b : ℝ} (hb : 0 < b) (y : ℝ) :
    q.g (y/b) = 2/π * ∫ t in Set.Ioi (0:ℝ), wt q b t * sin (t*y) := by
  rw [q.sine b hb]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp only [wt]; ring

lemma coeff_g (a : Fin N → ℝ) (A : Finset (Fin N)) (q : EndCut) {b : ℝ} (hb : 0 < b) :
    coeff (fun x => q.g (lin a x/b)) A = 2/π * ∫ t in Set.Ioi (0:ℝ), wt q b t * sineC a A t := by
  simp only [sineC_eq]
  rw [(ex_int fun x => (sine_wt q hb (lin a x)).const_mul _).2, ← Ex_mul_left]
  unfold coeff
  refine Ex_congr fun x => ?_
  simp only [g_sine q hb, integral_const_mul]; ring

theorem cube_int (a : Fin N → ℝ) (m : ℕ) (q : EndCut) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z => WW q b z * (low m (cubeF a z)).re) Quad := by
  simp only [cube_low, mul_sum]
  exact integrable_finsetSum _ fun A _ => prod_int q b (sineC_int a A q hb) (sineC_int a A q hb)

theorem cube_rep (a : Fin N → ℝ) (m : ℕ) (q : EndCut) {b : ℝ} (hb : 0 < b) :
    cMass m (fun x => q.g (lin a x/b)) = QI q b fun z => (low m (cubeF a z)).re := by
  unfold QI
  simp only [cube_low, mul_sum]
  rw [integral_finsetSum _ fun A _ => prod_int q b (sineC_int a A q hb) (sineC_int a A q hb),
    mul_sum, cMass]
  refine sum_congr rfl fun A _ => ?_
  rw [coeff_g a A q hb, pow_two]
  exact (prod_QI q b (sineC a A) (sineC a A)).symm

lemma cube_odd (a : Fin N → ℝ) (z : ℝ × ℝ) :
    oddPart (cubeF a z) = ((Ex fun x => sin (z.1*lin a x) * sin (z.2*lin a x) : ℝ):ℂ) := by
  have e (x : Cube N) : sin (z.1*lin a x) * sin (z.2*lin a x) =
      1/2*(cos ((z.1-z.2)*lin a x) - cos ((z.1+z.2)*lin a x)) := by
    rw [sub_mul, add_mul, cos_sub, cos_add]; ring
  have h1 : cubeF a z 1 = ((∏ i, cos ((z.1-z.2)*a i) : ℝ):ℂ) := by
    rw [cubeF, Complex.ofReal_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [A, one_mul, ← Complex.ofReal_add, ← cos_sub]; congr 2; ring
  have h2 : cubeF a z (-1) = ((∏ i, cos ((z.1+z.2)*a i) : ℝ):ℂ) := by
    rw [cubeF, Complex.ofReal_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [A, neg_one_mul, ← sub_eq_add_neg, ← Complex.ofReal_sub, ← cos_add]; congr 2; ring
  rw [oddPart, h1, h2]
  simp only [e]
  rw [Ex_mul_left, Ex_sub, end_ex_cos, end_ex_cos]
  push_cast; ring

theorem cube_full_int (a : Fin N → ℝ) (q : EndCut) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z => WW q b z * (oddPart (cubeF a z)).re) Quad := by
  simp only [cube_odd, Complex.ofReal_re]
  unfold Ex
  simp only [mul_div_assoc', mul_sum]
  exact (integrable_finsetSum _ fun x _ =>
    prod_int q b (sine_wt q hb (lin a x)) (sine_wt q hb (lin a x))).div_const _

theorem cube_full (a : Fin N → ℝ) (q : EndCut) {b : ℝ} (hb : 0 < b) :
    Ex (fun x => q.g (lin a x/b)^2) = QI q b fun z => (oddPart (cubeF a z)).re := by
  unfold QI
  simp only [cube_odd, Complex.ofReal_re]
  unfold Ex
  simp only [mul_div_assoc', mul_sum]
  rw [integral_div, integral_finsetSum _ fun x _ =>
    prod_int q b (sine_wt q hb (lin a x)) (sine_wt q hb (lin a x)), mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [g_sine q hb, pow_two]
  exact (prod_QI q b (fun t => sin (t*lin a x)) (fun t => sin (t*lin a x))).symm

#print axioms cube_rep
#print axioms cube_full
end
end Halfspace.Noise
