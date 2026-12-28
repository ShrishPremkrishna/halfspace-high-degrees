import High.Sharp

/-! A one-coordinate bound for (7). Use the exact off-diagonal scalar
product at radius one. The change of radius is charged directly to the
mean at t, with a Lipschitz error in t-u. -/
namespace Halfspace.Noise.Circle
open Real Finset
noncomputable section

def z (R θ : ℝ) : ℂ := R * Complex.exp (θ * Complex.I)

lemma z_re (R θ : ℝ) : (z R θ).re = R * cos θ := by
  simp [z, Complex.exp_ofReal_mul_I_re]

lemma z_norm {R : ℝ} (hr : 0 ≤ R) (θ : ℝ) : ‖z R θ‖ = R := by
  simp [z, abs_of_nonneg hr]

lemma cos_gap {x : ℝ} (hx : |x| ≤ π) : x^2 / 8 ≤ 1 - cos x := by
  have h : (1:ℝ)/8 ≤ 2/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pi_lt_four,pi_pos]
  linarith only [cos_le_one_sub_mul_cos_sq hx, mul_le_mul_of_nonneg_right h (sq_nonneg x)]

lemma sin_half {x : ℝ} (h : 0 ≤ x) (u : x ≤ 1) : x/2 ≤ sin x := by
  have e : (1:ℝ)/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
  linarith only [mul_le_mul_of_nonneg_right e h, mul_le_sin h (by linarith [pi_gt_three])]

lemma cos_half {x : ℝ} (h : 0 ≤ x) (u : x ≤ 1) : 1/2 ≤ cos x := by
  nlinarith [one_sub_sq_div_two_le_cos (x := x)]

lemma triangle {p q R : ℝ} (hr : 0 ≤ R) (θ : ℝ) :
    ‖(p:ℂ) + z R θ * q‖ ≤ |p| + R*|q| := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, norm_mul,z_norm hr] using
    norm_add_le (p:ℂ) (z R θ * q)

lemma gap_id (p q R θ : ℝ) :
    (p+R*q)^2 - ‖(p:ℂ) + z R θ * q‖^2 = 2*p*R*q*(1-cos θ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [z, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linarith only [congrArg (fun u : ℝ => R^2*q^2*u) (sin_sq_add_cos_sq θ)]

lemma gap {p q R θ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ R)
    (h3 : p+R*q ≤ 3) (ht : |θ| ≤ π) :
    ‖(p:ℂ) + z R θ * q‖ ≤ p+R*q-p*R*q*θ^2/24 := by
  have h := triangle (p := p) (q := q) hr θ
  rw [abs_of_nonneg hp, abs_of_nonneg hq] at h
  have a := mul_le_mul_of_nonneg_left (cos_gap ht) (show 0 ≤ 2*p*R*q by positivity)
  have b := mul_le_mul_of_nonneg_right
    (show p+R*q+‖(p:ℂ) + z R θ * q‖ ≤ 6 by linarith) (sub_nonneg.mpr h)
  linarith only [gap_id p q R θ, a, b]

def A (x y : ℝ) (w : ℂ) : ℂ := ↑(cos x * cos y) + w * ↑(sin x * sin y)

lemma A_eq (x y : ℝ) (w : ℂ) :
    A x y w = ↑(cos (x-y)) + (w-1) * ↑(sin x * sin y) := by
  rw [A, cos_sub]; push_cast; ring

lemma radius_error (x y R : ℝ) :
    (R-1)*(|sin x * sin y| - sin x ^ 2) ≤ |R-1| * |x| * |x-y| := by
  have e : abs (|sin x * sin y| - sin x ^ 2) ≤ |x| * |x-y| := by
    rw [abs_mul, ← sq_abs, sq, ← mul_sub, abs_mul, abs_abs]
    exact mul_le_mul abs_sin_le_abs
      ((abs_abs_sub_abs_le_abs_sub (sin y) (sin x)).trans (by rw [abs_sub_comm]; exact abs_sin_sub_sin_le x y))
      (abs_nonneg _) (abs_nonneg _)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left e (abs_nonneg _)

lemma coarse {R : ℝ} (hr : 0 ≤ R) (x y θ : ℝ) :
    ‖A x y (z R θ)‖ ≤ 1 + (R-1)*sin x^2 + |R-1| * |x| * |x-y| := by
  have h : |cos x*cos y| + |sin x*sin y| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have a := sq_nonneg (|cos x|-|cos y|)
    have b := sq_nonneg (|sin x|-|sin y|)
    rw [sub_sq,sq_abs,sq_abs] at a b
    linarith [sin_sq_add_cos_sq x, sin_sq_add_cos_sq y]
  unfold A
  linarith only [h, triangle (p := cos x*cos y) (q := sin x*sin y) hr θ, radius_error x y R]

lemma fine {R θ x y : ℝ} (hr : 1/2 ≤ R) (hr' : R ≤ 2) (hθ : |θ| ≤ π)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    ‖A x y (z R θ)‖ ≤ 1 + (R-1)*sin x^2 + |R-1| * |x| * |x-y| -
      ((x-y)^2 + x*y*θ^2)/768 := by
  have hp : 1/4 ≤ cos x * cos y := by
    linarith only [mul_le_mul (cos_half hx hx') (cos_half hy hy') (by norm_num)
      (by linarith [cos_half hx hx'])]
  have hq : x*y/4 ≤ sin x * sin y := by
    linarith only [mul_le_mul (sin_half hx hx') (sin_half hy hy') (by positivity)
      (by linarith [sin_half hx hx'])]
  have hp0 : 0 ≤ cos x * cos y := by linarith
  have hq0 : 0 ≤ sin x * sin y := (by positivity : 0 ≤ x*y/4).trans hq
  have h3 : cos x*cos y + R*(sin x*sin y) ≤ 3 := by
    have e := mul_le_mul_of_nonneg_right hr' hq0
    have ec : cos x * cos y ≤ 1 := (le_abs_self _).trans (by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_le_one _))
    have es : sin x * sin y ≤ 1 := (le_abs_self _).trans (by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sin_le_one _))
    linarith only [e,ec,es]
  have h1 := gap hp0 hq0 (by linarith : 0 ≤ R) h3 hθ
  have h2 : 1/4*(1/2)*(x*y/4)*θ^2 ≤ cos x*cos y*R*(sin x*sin y)*θ^2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul hp hr (by norm_num) hp0) hq (by positivity)
        (mul_nonneg hp0 (by linarith))) (sq_nonneg _)
  have h4 := radius_error x y R
  rw [abs_of_nonneg hq0] at h4
  have h5 := cos_gap (show |x-y| ≤ π from abs_le.mpr
    ⟨by linarith [pi_gt_three],by linarith [pi_gt_three]⟩)
  rw [cos_sub] at h5
  unfold A
  linarith only [h1,h2,h4,h5,sq_nonneg (x-y)]

#print axioms fine
end
end Halfspace.Noise.Circle
