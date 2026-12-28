import High.LocalFactor
import Noise.SmoothEProduct
import Half.CosProd

/-! Near an axis (one frequency at most 1) a very large circle beats
everything: radius √m/(64 min(t,1) min(u,1)). It also returns the factor t u
that cancels the singular weight, so no derivative is needed. -/
namespace Halfspace.Noise.Circle
open Real Finset Filter Topology
noncomputable section
variable {N : ℕ}

lemma capture_big {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (m : ℕ) {F : ℂ → ℂ}
    (h : ∀ w : ℂ, ‖w‖ = R → ‖F w‖ ≤ M) : ‖capture R m F‖ ≤ M / R^m := by
  have e := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (c := 0) hR.le
    (f := fun w => F w / w^(m+1)) (C := M / R^(m+1)) fun w hw => by
      have hw' : ‖w‖ = R := by simpa using hw
      rw [norm_div, norm_pow, hw']
      exact div_le_div_of_nonneg_right (h w hw') (by positivity)
  rw [smul_eq_mul] at e
  refine e.trans_eq ?_
  rw [pow_succ]; field_simp

lemma tail_one {R M : ℝ} (hR : 2 ≤ R) (hM : 0 ≤ M) (m : ℕ) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h : ∀ w : ℂ, ‖w‖ = R → ‖F w‖ ≤ M) (x : ℂ) (hx : ‖x‖ = 1) : ‖tail m x F‖ ≤ M / R^m := by
  have hR0 : 0 < R := by linarith
  have hR1 : R ≠ 1 := by intro e; rw [e] at hR; norm_num at hR
  have hn : ¬ R < 1 := by linarith
  have e : tail m x F = x^(m+1) * capture R m (fun w => F w / (w-x)) := by
    have e := tail_circle hR0 m hx hR1 hF
    rw [ite_eq_right hn, zero_add] at e
    exact e
  rw [e, norm_mul, norm_pow, hx, one_pow, one_mul]
  refine capture_big hR0 hM m fun w hw => ?_
  have h1 : 1 ≤ ‖w - x‖ := by
    have := norm_sub_norm_le w x
    rw [hw, hx] at this; linarith
  rw [norm_div]
  exact (div_le_self (norm_nonneg _) h1).trans (h w hw)

lemma tail_big {R M : ℝ} (hR : 2 ≤ R) (hM : 0 ≤ M) (m : ℕ) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h : ∀ w : ℂ, ‖w‖ = R → ‖F w‖ ≤ M) : ‖oddTail m F‖ ≤ M / R^m := by
  have h1 := tail_one hR hM m hF h 1 norm_one
  have h2 := tail_one hR hM m hF h (-1) (by simp)
  rw [oddTail, norm_div, Complex.norm_two]
  have := norm_sub_le (tail m 1 F) (tail m (-1) F)
  linarith

lemma cos_le_exp {x : ℝ} (hx : |x| ≤ 1) : cos x ≤ exp (-(x^2)/8) := by
  have h := cos_gap (hx.trans (by linarith [pi_gt_three]))
  have := add_one_le_exp (-(x^2)/8)
  linarith

lemma A_big {R : ℝ} (hR : 0 ≤ R) (x y : ℝ) {w : ℂ} (hw : ‖w‖ = R) :
    ‖A x y w‖ ≤ |cos x| * |cos y| + R * |x*y| := by
  unfold A
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hw, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs, abs_mul,
    abs_mul (sin x), abs_mul x]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul abs_sin_le_abs abs_sin_le_abs (abs_nonneg _) (abs_nonneg _)) hR)

lemma A_big_light {R : ℝ} (hR : 0 ≤ R) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) {w : ℂ}
    (hw : ‖w‖ = R) : ‖A x y w‖ ≤ exp (-(x^2+y^2)/8 + 2*(R*|x*y|)) := by
  have hc {x : ℝ} (hx : |x| ≤ 1) : |cos x| ≤ exp (-(x^2)/8) := by
    rw [abs_of_nonneg (cos_nonneg_of_mem_Icc (by
      rw [Set.mem_Icc, ← abs_le]; linarith [pi_gt_three]))]
    exact cos_le_exp hx
  refine (A_big hR x y hw).trans ?_
  have h1 : |cos x| * |cos y| ≤ exp (-(x^2+y^2)/8) := by
    refine (mul_le_mul (hc hx) (hc hy) (abs_nonneg _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]; congr 1; ring
  have h2 : 1/2 ≤ exp (-(x^2+y^2)/8) := by
    have hx' := pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hy' := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at hx' hy'
    linarith [add_one_le_exp (-(x^2+y^2)/8)]
  have h3 : 0 ≤ R*|x*y| := by positivity
  rw [exp_add]
  calc _ ≤ exp (-(x^2+y^2)/8) + (2*exp (-(x^2+y^2)/8)) * (R*|x*y|) := by
        refine add_le_add h1 (le_mul_of_one_le_left h3 (by linarith))
    _ = exp (-(x^2+y^2)/8) * (2*(R*|x*y|) + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le

/-- Every mixed product on a large circle. -/
lemma Q_big {R t u p : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) (hu : 0 ≤ u) (hp : 0 ≤ p)
    (a : Fin N → ℝ) (I L : Finset (Fin N))
    (light : ∀ i ∈ L, |a i| * t ≤ 1 ∧ |a i| * u ≤ 1)
    (hm : p + ∑ i ∈ I, a i^2 ≤ 1) (hw : 1/4 ≤ p + ∑ i ∈ I with i ∈ L, a i^2)
    {w : ℂ} (hn : ‖w‖ = R) :
    ‖Q a I p p t u w‖ ≤ exp (-(t^2+u^2)/32 + 2*(R*(t*u))) := by
  have hq : 0 ≤ t*u := mul_nonneg ht hu
  have hB : ‖B p p t u w‖ ≤ exp (-(t^2+u^2)/8*p + 2*(R*(t*u))*p) := by
    rw [B, Complex.norm_exp, exp_le_exp]
    have hr : w.re ≤ R := (Complex.re_le_norm w).trans_eq hn
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have h1 := mul_le_mul_of_nonneg_right hr (mul_nonneg hp hq)
    have h2 : 0 ≤ p*(t^2+u^2) := by positivity
    have h3 : 0 ≤ R*(p*(t*u)) := by positivity
    linarith
  have hA (i : Fin N) : ‖A (a i*t) (a i*u) w‖ ≤
      exp (-(t^2+u^2)/8*(if i ∈ L then a i^2 else 0) + 2*(R*(t*u))*a i^2) := by
    have e : |a i*t*(a i*u)| = t*u*a i^2 := by
      rw [show a i*t*(a i*u) = t*u*a i^2 by ring, abs_of_nonneg (by positivity)]
    split_ifs with h
    · have hl := light i h
      refine (A_big_light hR (x := a i*t) (y := a i*u) (by rw [abs_mul, abs_of_nonneg ht]; exact hl.1)
        (by rw [abs_mul, abs_of_nonneg hu]; exact hl.2) hn).trans_eq ?_
      rw [e]; congr 1; ring
    · refine (A_big hR _ _ hn).trans ?_
      rw [e, mul_zero, zero_add]
      have h1 : |cos (a i*t)| * |cos (a i*u)| ≤ 1 :=
        (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_le_one _)
      have h2 : 0 ≤ R*(t*u)*a i^2 := by positivity
      have := add_one_le_exp (2*(R*(t*u))*a i^2)
      linarith
  unfold Q
  rw [norm_mul, norm_prod]
  refine (mul_le_mul hB (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hA i)
    (prod_nonneg fun _ _ => norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_sum, ← exp_add, exp_le_exp, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
  have h1 : 0 ≤ (t^2+u^2)/8 := by positivity
  have h2 : 0 ≤ 2*(R*(t*u)) := by positivity
  linarith [mul_le_mul_of_nonneg_left hw h1, mul_le_mul_of_nonneg_left hm h2]

lemma cos_exp (v : ℝ) : |cos v - exp (-(v^2)/2)| ≤ v^4 := by
  have h1 := Smoothing.R4_upper v
  have h2 := R4_nonneg v
  have h3 := exp_quad (w := ((-(v^2)/2:ℝ):ℂ)) (by rw [Complex.ofReal_re]; nlinarith [sq_nonneg v])
  rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs, sq_abs] at h3
  have h4 := add_one_le_exp (-(v^2)/2)
  unfold R4 at h1 h2
  rw [abs_le] at h3 ⊢
  constructor <;> nlinarith [h3.1, h3.2, sq_nonneg (v^2)]

lemma sin_mul_error (x y : ℝ) : |sin x * sin y - x*y| ≤ |x*y| * (x^2+y^2)/6 := by
  have h1 := abs_sin_sub_le x
  have h2 := abs_sin_sub_le y
  have h3 := abs_sin_le_abs (x := x)
  rw [show sin x * sin y - x*y = sin x * (sin y-y) + (sin x-x)*y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, ← sq_abs x, ← sq_abs y]
  calc _ ≤ |x| * (|y|^3/6) + |x|^3/6 * |y| := by gcongr
    _ = _ := by ring

/-- One factor's difference on a large circle, with its fourth power. -/
lemma bit_big {R t u a : ℝ} (hR : 2 ≤ R) (ht : 0 ≤ t) (hu : 0 ≤ u) (ha : a^2 ≤ 1)
    {w : ℂ} (hn : ‖w‖ = R) :
    ‖A (a*t) (a*u) w - B (a^2) (a^2) t u w‖ ≤
      8*R^2*(a^4*(t^2+u^2)^2) * exp (2*(R*(t*u))) := by
  let q := a^2*(t*u)
  let v := a*t-a*u
  let S := a^2*(t^2+u^2)
  let p := exp (-(v^2)/2)
  have hq : 0 ≤ q := by positivity
  have hS : 0 ≤ S := by positivity
  have hqS : q ≤ S/2 := by
    have := mul_nonneg (sq_nonneg a) (sq_nonneg (t-u))
    change a^2*(t*u) ≤ a^2*(t^2+u^2)/2; linarith
  have hv : v^2 ≤ S := by
    have : 0 ≤ a^2*(t*u) := hq
    change (a*t-a*u)^2 ≤ a^2*(t^2+u^2); linarith
  have hz : ‖w-1‖ ≤ 2*R := by
    refine (norm_sub_le _ _).trans ?_; rw [hn, norm_one]; linarith
  have hp0 : 0 ≤ p := (exp_pos _).le
  have hp1 : p ≤ 1 := exp_le_one_iff.mpr (by linarith [sq_nonneg v])
  have hp2 : 1-p ≤ S/2 := by linarith [add_one_le_exp (-(v^2)/2)]
  have e : A (a*t) (a*u) w - B (a^2) (a^2) t u w =
      ((cos v - p : ℝ):ℂ) + (w-1)*((sin (a*t) * sin (a*u) - a*t*(a*u) : ℝ):ℂ) +
        (w-1)*((q*(1-p) : ℝ):ℂ) - (p:ℂ)*(Complex.exp ((w-1)*(q:ℂ)) - 1 - (w-1)*(q:ℂ)) := by
    have eB : B (a^2) (a^2) t u w = (p:ℂ) * Complex.exp ((w-1)*(q:ℂ)) := by
      rw [B, Complex.exp_add, ← Complex.ofReal_exp]
      congr 3
      · change -a^2*(t-u)^2/2 = -((a*t-a*u)^2)/2; ring
      · change ((a^2*t*u:ℝ):ℂ) = ((a^2*(t*u):ℝ):ℂ); rw [mul_assoc]
    rw [A_eq, eB]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, q, Complex.ofReal_pow, v]
    ring
  have k1 : ‖((cos v - p : ℝ):ℂ)‖ ≤ S^2 := by
    rw [Complex.norm_real, norm_eq_abs]
    refine (cos_exp v).trans ?_
    calc v^4 = (v^2)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hv 2
  have k2 : ‖(w-1)*((sin (a*t) * sin (a*u) - a*t*(a*u) : ℝ):ℂ)‖ ≤ R*S^2 := by
    rw [norm_mul, Complex.norm_real, norm_eq_abs]
    have h := sin_mul_error (a*t) (a*u)
    rw [show |a*t*(a*u)| = q by
      rw [show a*t*(a*u) = q by change _ = a^2*(t*u); ring]; exact abs_of_nonneg hq,
      show (a*t)^2+(a*u)^2 = S by change _ = a^2*(t^2+u^2); ring] at h
    have h' : q*S/6 ≤ S^2/12 := by nlinarith only [mul_le_mul_of_nonneg_right hqS hS]
    refine (mul_le_mul hz (h.trans h') (abs_nonneg _) (by linarith)).trans ?_
    nlinarith only [mul_nonneg (show 0 ≤ R by linarith) (sq_nonneg S)]
  have k3 : ‖(w-1)*((q*(1-p) : ℝ):ℂ)‖ ≤ R*S^2 := by
    rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg (mul_nonneg hq (by linarith))]
    have h' : q*(1-p) ≤ S/2*(S/2) := mul_le_mul hqS hp2 (by linarith) (by linarith)
    refine (mul_le_mul hz h' (mul_nonneg hq (by linarith)) (by linarith)).trans ?_
    nlinarith only [mul_nonneg (show 0 ≤ R by linarith) (sq_nonneg S)]
  have k4 : ‖(p:ℂ)*(Complex.exp ((w-1)*(q:ℂ)) - 1 - (w-1)*(q:ℂ))‖ ≤
      R^2*S^2*exp (2*(R*(t*u))) := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((w-1)*(q:ℂ)) 2
    simp only [sum_range_succ, sum_range_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, zero_add, pow_one, Nat.factorial_one] at h
    have hn' : ‖(w-1)*(q:ℂ)‖ ≤ 2*R*q := by
      rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg hq]
      exact mul_le_mul_of_nonneg_right hz hq
    have hq' : 2*R*q ≤ 2*(R*(t*u)) := by
      have := mul_le_mul_of_nonneg_right ha (mul_nonneg ht hu)
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2*R by linarith)
      change 2*R*(a^2*(t*u)) ≤ _; linarith
    rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg hp0, sub_sub]
    refine (mul_le_of_le_one_left (norm_nonneg _) hp1).trans (h.trans ?_)
    refine mul_le_mul ?_ (exp_le_exp.mpr (hn'.trans hq')) (exp_pos _).le (by positivity)
    refine (pow_le_pow_left₀ (norm_nonneg _) hn' 2).trans ?_
    calc (2*R*q)^2 = 4*R^2*q^2 := by ring
      _ ≤ 4*R^2*(S/2)^2 := by gcongr
      _ = _ := by ring
  have hE : 1 ≤ exp (2*(R*(t*u))) := one_le_exp (by positivity)
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add k1 k2)) k3)) k4).trans ?_)
  have hR1 : 1 ≤ R^2 := by nlinarith only [hR]
  have hR2 : R ≤ R^2 := by nlinarith only [hR]
  have e2 : a^4*(t^2+u^2)^2 = S^2 := by change _ = (a^2*(t^2+u^2))^2; ring
  rw [e2]
  have hs := sq_nonneg S
  calc S^2 + R*S^2 + R*S^2 + R^2*S^2*exp (2*(R*(t*u)))
      ≤ 7*R^2*S^2 + R^2*S^2*exp (2*(R*(t*u))) := by
        nlinarith only [mul_le_mul_of_nonneg_right hR1 hs, mul_le_mul_of_nonneg_right hR2 hs]
    _ ≤ 7*R^2*S^2*exp (2*(R*(t*u))) + R^2*S^2*exp (2*(R*(t*u))) := by
        exact add_le_add (le_mul_of_one_le_right (by positivity) hE) le_rfl
    _ = _ := by ring

#print axioms bit_big
#print axioms Q_big
end
end Halfspace.Noise.Circle
