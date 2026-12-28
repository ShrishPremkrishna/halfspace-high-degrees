import High.Circle

/-! Product bound with a possibly incomplete Poisson factor. The Gaussian
mass p pays for the radial damping. The larger Poisson mass l contributes
to the mean. Bounding the change from tu to t² directly also covers R < 1. -/
namespace Halfspace.Noise.Circle
open Real Finset
noncomputable section
variable {N : ℕ}

def cost (t u θ : ℝ) := ((t-u)^2 + t*u*θ^2)/768
def drift (R t u : ℝ) := |R-1| * t * |t-u|

def B (p l t u : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (Complex.ofReal (-p*(t-u)^2/2) + (w-1)*Complex.ofReal (l*t*u))

def Q (a : Fin N → ℝ) (I : Finset (Fin N)) (p l t u : ℝ) (w : ℂ) :=
  B p l t u w * ∏ i ∈ I, A (a i*t) (a i*u) w

def mean (a : Fin N → ℝ) (I : Finset (Fin N)) (l t : ℝ) :=
  l*t^2 + ∑ i ∈ I, sin (a i*t)^2

lemma A_abs (a t u : ℝ) (w : ℂ) : A (|a| * t) (|a| * u) w = A (a*t) (a*u) w := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  · simp [A, abs_of_nonpos h]

lemma bernoulli {R θ t u : ℝ} (hr : 1/2 ≤ R) (hr' : R ≤ 2) (hθ : |θ| ≤ π)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (a : ℝ) (light : Prop) [Decidable light]
    (hl : light → |a| * t ≤ 1 ∧ |a| * u ≤ 1) :
    ‖A (a*t) (a*u) (z R θ)‖ ≤ exp ((R-1)*sin (a*t)^2 + drift R t u*a^2 -
      cost t u θ * (if light then a^2 else 0)) := by
  have e : |R-1| * |a*t| * |a*t-a*u| = drift R t u*a^2 := by
    rw [← mul_sub,abs_mul a,abs_mul a,abs_of_nonneg ht, drift]
    linarith only [congrArg (fun b : ℝ => |R-1| * t * |t-u| * b) (sq_abs a)]
  refine le_trans ?_ (add_one_le_exp _)
  split_ifs with h
  · have f := fine hr hr' hθ (mul_nonneg (abs_nonneg a) ht) (hl h).1
      (mul_nonneg (abs_nonneg a) hu) (hl h).2
    rw [A_abs] at f
    have ea : sin (|a| * t)^2 = sin (a*t)^2 := by
      rcases le_total 0 a with ha|ha
      · rw [abs_of_nonneg ha]
      · simp [abs_of_nonpos ha]
    have eb : |R-1| * abs (|a| * t) * abs (|a| * t-|a| * u) = drift R t u*a^2 := by
      rw [← mul_sub,abs_mul |a|,abs_mul |a|,abs_abs,abs_of_nonneg ht]
      rw [← e, ← mul_sub,abs_mul a,abs_mul a,abs_of_nonneg ht]
    have ec : ((|a| * t-|a| * u)^2+|a| * t*(|a| * u)*θ^2)/768 = cost t u θ*a^2 := by
      unfold cost
      linarith only [congrArg (fun b : ℝ => ((t-u)^2+t*u*θ^2)*b) (sq_abs a)]
    rw [ea,eb,ec] at f
    linarith
  · linarith only [coarse (by linarith : 0 ≤ R) (a*t) (a*u) θ,e]

lemma gaussian {R θ t u p l : ℝ} (hr : 1/2 ≤ R) (hθ : |θ| ≤ π) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hl : p ≤ l) :
    ‖B p l t u (z R θ)‖ ≤ exp ((R-1)*(l*t^2)+drift R t u*l-cost t u θ*p) := by
  rw [B,Complex.norm_exp,exp_le_exp]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
    Complex.sub_re,Complex.one_re,z_re,mul_zero,sub_zero]
  have h1 : (R-1)*l*t*(u-t) ≤ drift R t u*l := by
    refine (le_abs_self _).trans_eq ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg (hp.trans hl),abs_sub_comm u]
    unfold drift; ring
  have h2 : 1/2*(θ^2/8)*(p*t*u) ≤ R*(1-cos θ)*(l*t*u) :=
    mul_le_mul (mul_le_mul hr (cos_gap hθ) (by positivity) (by linarith)) (by gcongr)
      (by positivity) (mul_nonneg (by linarith) (sub_nonneg.mpr (cos_le_one _)))
  unfold cost
  linarith only [h1,h2,mul_nonneg hp (sq_nonneg (t-u)), show 0 ≤ p*t*u*θ^2 by positivity]

lemma product {R θ t u p l : ℝ} (hr : 1/2 ≤ R) (hr' : R ≤ 2) (hθ : |θ| ≤ π)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hp : 0 ≤ p) (hl : p ≤ l)
    (a : Fin N → ℝ) (I : Finset (Fin N)) (L : Finset (Fin N))
    (light : ∀ i ∈ L, |a i| * t ≤ 1 ∧ |a i| * u ≤ 1) :
    ‖Q a I p l t u (z R θ)‖ ≤ exp ((R-1)*mean a I l t +
      drift R t u*(l+∑ i ∈ I, a i^2) - cost t u θ*(p+∑ i ∈ I with i ∈ L, a i^2)) := by
  rw [Q,norm_mul,norm_prod]
  refine le_trans (mul_le_mul (gaussian hr hθ ht hu hp hl)
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
      bernoulli hr hr' hθ ht hu (a i) (i ∈ L) (light i))) (by positivity) (by positivity)) ?_
  rw [← Real.exp_sum,← Real.exp_add]
  apply le_of_eq
  congr 1
  simp only [mean, sum_filter, mul_add, mul_sum, sum_sub_distrib, sum_add_distrib]
  ring

#print axioms product
end
end Halfspace.Noise.Circle
