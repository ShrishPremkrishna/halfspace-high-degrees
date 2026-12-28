import High.EqBulk
import High.EqStrip

/-! Scalar estimates on the multipliers of one bit, with r = |a|/d and the
weight ρ = r² min(1, r²), so that a² min(1, a²/d²) = d² ρ. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory Halfspace.Noise.Circle
noncomputable section

/-- The Gaussian factor in the difference of the frequencies. -/
def pz (a : ℝ) (z : ℝ × ℝ) := exp (-(a*(z.1-z.2))^2/2)
lemma pz_pos (a : ℝ) (z : ℝ × ℝ) : 0 < pz a z := exp_pos _
lemma pz_le (a : ℝ) (z : ℝ × ℝ) : pz a z ≤ 1 :=
  exp_le_one_iff.mpr (by linarith [sq_nonneg (a*(z.1-z.2))])
lemma pz_gap (a : ℝ) (z : ℝ × ℝ) : 1 - pz a z ≤ (a*(z.1-z.2))^2/2 := by
  unfold pz; linarith [add_one_le_exp (-(a*(z.1-z.2))^2/2)]

lemma sin_shift (x y : ℝ) : |(sin x - x) - (sin y - y)| ≤ |x-y| * (|x|+|y|)^2 := by
  have e : (sin x - x) - (sin y - y) = 2*(sin ((x-y)/2) - (x-y)/2)*cos ((x+y)/2) +
      (x-y)*(cos ((x+y)/2) - 1) := by
    have h := sin_sub_sin x y
    linear_combination h
  have h1 := abs_sin_sub_le ((x-y)/2)
  have h2 : |cos ((x+y)/2) - 1| ≤ ((x+y)/2)^2/2 := by
    rw [abs_of_nonpos (by linarith [cos_le_one ((x+y)/2)])]
    linarith [one_sub_sq_div_two_le_cos (x := (x+y)/2)]
  have h3 : |x-y| ≤ |x|+|y| := abs_sub _ _
  have h4 : (x+y)^2 ≤ (|x|+|y|)^2 := by
    rw [← sq_abs (x+y)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 2
  have h5 : |x-y|^2 ≤ (|x|+|y|)^2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_two]
  have h6 : |(x-y)/2| = |x-y|/2 := by rw [abs_div, abs_two]
  rw [h6] at h1
  have hd := abs_nonneg (x-y)
  calc _ ≤ 2*((|x-y|/2)^3/6)*1 + |x-y| * (((x+y)/2)^2/2) := by
        gcongr; exact abs_cos_le_one _
    _ = |x-y| * (|x-y|^2/24 + (x+y)^2/8) := by ring
    _ ≤ _ := by gcongr; linarith [sq_nonneg (|x|+|y|)]

/-- Difference of the products sin x sin y - x y at two nearby points. -/
lemma product_shift {r x y e : ℝ} (hr : 0 ≤ r) (hx : |x| ≤ 2*r) (hy : |y| ≤ 2*r)
    (hxe : |x-r| ≤ r*e) (hye : |y-r| ≤ r*e) :
    |(sin x * sin y - x*y) - (sin r^2 - r^2)| ≤ 60*(r^4+r^6)*e := by
  let f := fun t : ℝ => sin t - t
  have hf (t : ℝ) (ht : |t| ≤ 2*r) (hte : |t-r| ≤ r*e) : |f t - f r| ≤ 9*r^3*e := by
    refine (sin_shift t r).trans ?_
    rw [abs_of_nonneg hr]
    calc _ ≤ (r*e)*(2*r+r)^2 := by gcongr; exact (abs_nonneg _).trans hte
      _ = _ := by ring
  have hb (t : ℝ) (ht : |t| ≤ 2*r) : |f t| ≤ 2*r^3 := by
    refine (abs_sin_sub_le t).trans ?_
    calc _ ≤ (2*r)^3/6 := by gcongr
      _ ≤ _ := by nlinarith only [pow_nonneg hr 3]
  have hrr : |r| ≤ 2*r := by rw [abs_of_nonneg hr]; linarith
  have he : 0 ≤ r*e := (abs_nonneg _).trans hxe
  have e1 : (sin x * sin y - x*y) - (sin r^2 - r^2) =
      (f x - f r)*f y + f r*(f y - f r) + (f x - f r)*y + f r*(y-r) + (x-r)*f y + r*(f y - f r) := by
    simp only [f]; ring
  have h3 : 0 ≤ r^3 := pow_nonneg hr 3
  have he3 : 0 ≤ 9*r^3*e := by
    have : 9*r^3*e = 9*r^2*(r*e) := by ring
    rw [this]; positivity
  have b1 := hf x hx hxe
  have b2 := hf y hy hye
  have b3 := hb y hy
  have b4 := hb r hrr
  rw [e1]
  have k1 : |(f x - f r)*f y| ≤ 9*r^3*e*(2*r^3) := by rw [abs_mul]; gcongr
  have k2 : |f r*(f y - f r)| ≤ 2*r^3*(9*r^3*e) := by rw [abs_mul]; gcongr
  have k3 : |(f x - f r)*y| ≤ 9*r^3*e*(2*r) := by rw [abs_mul]; gcongr
  have k4 : |f r*(y-r)| ≤ 2*r^3*(r*e) := by rw [abs_mul]; gcongr
  have k5 : |(x-r)*f y| ≤ r*e*(2*r^3) := by rw [abs_mul]; gcongr
  have k6 : |r*(f y - f r)| ≤ r*(9*r^3*e) := by rw [abs_mul, abs_of_nonneg hr]; gcongr
  have t1 := abs_add_le ((f x - f r)*f y + f r*(f y - f r) + (f x - f r)*y + f r*(y-r) + (x-r)*f y)
    (r*(f y - f r))
  have t2 := abs_add_le ((f x - f r)*f y + f r*(f y - f r) + (f x - f r)*y + f r*(y-r)) ((x-r)*f y)
  have t3 := abs_add_le ((f x - f r)*f y + f r*(f y - f r) + (f x - f r)*y) (f r*(y-r))
  have t4 := abs_add_le ((f x - f r)*f y + f r*(f y - f r)) ((f x - f r)*y)
  have t5 := abs_add_le ((f x - f r)*f y) (f r*(f y - f r))
  have e6 : 0 ≤ r^5*(r*e) := by positivity
  have e4 : 0 ≤ r^3*(r*e) := by positivity
  calc _ ≤ 36*(r^5*(r*e)) + 31*(r^3*(r*e)) := by linarith
    _ ≤ 60*(r^5*(r*e)) + 60*(r^3*(r*e)) := by linarith
    _ = _ := by ring

/-- Multiplier for a small bit, before division by r⁴. -/
def m1 (a : ℝ) (z : ℝ × ℝ) := sin (a*z.1) * sin (a*z.2) - pz a z * (a^2*(z.1*z.2))

lemma m1_bound {a d : ℝ} (hd : 0 < d) {z : ℝ × ℝ} (h1 : 0 ≤ z.1) (h2 : 0 ≤ z.2) :
    |m1 a z| ≤ (a/d)^4 * (d*Circle.T z.1 z.2)^4 := by
  have hq : 0 ≤ a^2*(z.1*z.2) := by positivity
  have e : m1 a z = (sin (a*z.1) * sin (a*z.2) - a*z.1*(a*z.2)) + (1-pz a z)*(a^2*(z.1*z.2)) := by
    unfold m1; ring
  have k1 := sin_mul_error (a*z.1) (a*z.2)
  rw [show a*z.1*(a*z.2) = a^2*(z.1*z.2) by ring, abs_of_nonneg hq] at k1
  have k2 : |(1-pz a z)*(a^2*(z.1*z.2))| ≤ (a*(z.1-z.2))^2/2*(a^2*(z.1*z.2)) := by
    rw [abs_of_nonneg (mul_nonneg (by linarith [pz_le a z]) hq)]
    exact mul_le_mul_of_nonneg_right (pz_gap a z) hq
  rw [show a^2*(z.1*z.2) = a*z.1*(a*z.2) by ring] at k1
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
  have e2 : (a/d)^4*(d*Circle.T z.1 z.2)^4 = a^4*(1+z.1+z.2)^4 := by unfold Circle.T; field_simp
  rw [e2]
  have ha : 0 ≤ a^4 := by positivity
  have hs : z.1*z.2*(z.1^2+z.2^2)/6 + (z.1-z.2)^2/2*(z.1*z.2) ≤ (1+z.1+z.2)^4 := by
    have a1 : z.1*z.2 ≤ (1+z.1+z.2)^2/4 := by nlinarith only [sq_nonneg (z.1-z.2), h1, h2]
    have a2 : (z.1^2+z.2^2)/6 + (z.1-z.2)^2/2 ≤ (1+z.1+z.2)^2 := by
      nlinarith only [h1, h2, mul_nonneg h1 h2]
    have a3 : 0 ≤ (z.1^2+z.2^2)/6 + (z.1-z.2)^2/2 := by positivity
    calc _ = z.1*z.2*((z.1^2+z.2^2)/6 + (z.1-z.2)^2/2) := by ring
      _ ≤ (1+z.1+z.2)^2/4*(1+z.1+z.2)^2 := by gcongr
      _ ≤ _ := by nlinarith only [sq_nonneg ((1+z.1+z.2)^2)]
  have := mul_le_mul_of_nonneg_left hs ha
  linarith

lemma m1_shift {a d x y e : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hr : a ≤ d) (he1 : e ≤ 1)
    (hx : |d*x-1| ≤ e) (hy : |d*y-1| ≤ e) :
    |m1 a (x,y) - (sin (a/d)^2 - (a/d)^2)| ≤ (a/d)^4 * (120*e + 2*(d*(x-y))^2) := by
  let r := a/d
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_one hd).mpr hr
  have ex (x : ℝ) : a*x = r*(d*x) := by simp only [r]; field_simp
  have hs (x : ℝ) (hx : |d*x-1| ≤ e) : |a*x-r| ≤ r*e ∧ |a*x| ≤ 2*r := by
    constructor
    · rw [ex, show r*(d*x)-r = r*(d*x-1) by ring, abs_mul, abs_of_nonneg hr0]; gcongr
    · rw [ex, abs_mul, abs_of_nonneg hr0, mul_comm]
      gcongr
      have := abs_le.mp hx
      rw [abs_le]; constructor <;> linarith
  have k1 := product_shift hr0 (hs x hx).2 (hs y hy).2 (hs x hx).1 (hs y hy).1
  have he0 : 0 ≤ e := (abs_nonneg _).trans hx
  have k2 : |(1-pz a (x,y))*(a*x*(a*y))| ≤ r^4*(2*(d*(x-y))^2) := by
    rw [abs_mul, abs_of_nonneg (by linarith [pz_le a (x,y)]), abs_mul]
    calc _ ≤ (a*(x-y))^2/2 * (2*r*(2*r)) := by
          gcongr
          · exact pz_gap a (x,y)
          · exact (hs x hx).2
          · exact (hs y hy).2
      _ = _ := by rw [ex (x-y)]; ring
  have e1 : m1 a (x,y) - (sin r^2 - r^2) = ((sin (a*x) * sin (a*y) - a*x*(a*y)) - (sin r^2-r^2)) +
      (1-pz a (x,y))*(a*x*(a*y)) := by simp only [m1]; ring
  have k3 : r^6 ≤ r^4 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
  change |m1 a (x,y) - (sin r^2 - r^2)| ≤ r^4*_
  rw [e1]
  refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
  have : 60*(r^4+r^6)*e ≤ 60*(r^4+r^4)*e := by gcongr
  linarith

lemma kappa1 (r : ℝ) : |sin r^2 - r^2| ≤ r^4 := by
  have h := sin_mul_error r r
  rw [← pow_two, ← pow_two, abs_of_nonneg (sq_nonneg r)] at h
  refine h.trans ?_
  nlinarith only [sq_nonneg (r^2)]

#print axioms m1_shift
end
end Halfspace.Noise
