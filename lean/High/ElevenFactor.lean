import High.ElevenTilt

/-! The mean of the modulus of the generating function in a window. There is no
correction for the linear term. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

/-- One factor of the generating function by degree of exp(i x X). -/
def fac (x : ℝ) (w : ℂ) (X : ℝ) : ℂ := cos x + w * (Complex.I * ((X * sin x : ℝ) : ℂ))

def facB (x : ℝ) (w : ℂ) := cos x ^ 2 + ‖w‖ ^ 2 * sin x ^ 2
def facR (x : ℝ) (w : ℂ) := 2 * |cos x * sin x * w.im| / facB x w

lemma fac_sq (x : ℝ) (w : ℂ) {X : ℝ} (hX : X ^ 2 = 1) :
    ‖fac x w X‖ ^ 2 = facB x w - 2 * X * (cos x * sin x * w.im) := by
  rw [facB, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [fac, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (w.re ^ 2 + w.im ^ 2) * sin x ^ 2 * hX

lemma facB_bounds (x : ℝ) {w : ℂ} (h1 : 1 / 2 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2) :
    1 / 4 ≤ facB x w ∧ facB x w ≤ 4 := by
  have e := sin_sq_add_cos_sq x
  have k1 : 1 / 4 ≤ ‖w‖ ^ 2 := by nlinarith
  have k2 : ‖w‖ ^ 2 ≤ 4 := by nlinarith
  unfold facB
  constructor <;> nlinarith [sq_nonneg (sin x), sq_nonneg (cos x)]

lemma facB_exp (x : ℝ) {w : ℂ} (h1 : 1 / 2 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2) :
    √(facB x w) ≤ exp ((‖w‖ ^ 2 - 1) / 2 * sin x ^ 2) := by
  rw [sqrt_le_left (exp_pos _).le, ← exp_natCast_mul]
  refine le_trans (le_of_eq ?_) (add_one_le_exp _)
  unfold facB
  push_cast
  linear_combination sin_sq_add_cos_sq x

lemma facR_le_one (x : ℝ) {w : ℂ} (h1 : 1 / 2 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2) :
    0 ≤ facR x w ∧ facR x w ≤ 1 := by
  have hB := (facB_bounds x h1 h2).1
  refine ⟨by unfold facR; positivity, ?_⟩
  rw [facR, div_le_one (by linarith), facB]
  have h := Complex.abs_im_le_norm w
  rw [abs_mul, abs_mul]
  have k : |sin x| * |w.im| ≤ |sin x| * ‖w‖ := mul_le_mul_of_nonneg_left h (abs_nonneg _)
  nlinarith [sq_nonneg (|cos x| - |sin x| * ‖w‖), sq_abs (cos x), sq_abs (sin x), abs_nonneg (cos x),
    mul_le_mul_of_nonneg_left k (abs_nonneg (cos x))]

/-- Scalars: P² = B - p, Q² = B + p. -/
lemma pair_scalar {P Q B p : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : 0 < B) (h1 : P ^ 2 = B - p)
    (h2 : Q ^ 2 = B + p) :
    (P + Q) / 2 ≤ √B * exp (-(|p| / B) ^ 2 / 8) ∧ |P - Q| ≤ |p| / B * (P + Q) := by
  have hsum : 2 * B ≤ (P + Q) ^ 2 := by nlinarith [mul_nonneg hP hQ]
  have hpos : 0 < P + Q := by
    rcases (add_nonneg hP hQ).eq_or_lt with h | h
    · rw [← h] at hsum; linarith
    · exact h
  have hpB : p ^ 2 ≤ B ^ 2 := by nlinarith [sq_nonneg (P * Q), mul_nonneg (sq_nonneg P) (sq_nonneg Q)]
  constructor
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt hB.le, ← exp_natCast_mul]
    have k : P * Q ≤ B - p ^ 2 / (2 * B) := by
      have k1 : p ^ 2 / (2 * B) ≤ B / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      refine le_of_sq_le_sq ?_ (by linarith)
      have e : (B - p ^ 2 / (2 * B)) ^ 2 = B ^ 2 - p ^ 2 + (p ^ 2 / (2 * B)) ^ 2 := by
        field_simp; ring
      rw [e, mul_pow, h1, h2]
      nlinarith [sq_nonneg (p ^ 2 / (2 * B))]
    have k2 := mul_le_mul_of_nonneg_left (add_one_le_exp (-(|p| / B) ^ 2 / 4)) hB.le
    have e2 : B * (-(|p| / B) ^ 2 / 4 + 1) = B - p ^ 2 / (4 * B) := by
      rw [div_pow, sq_abs]; field_simp; ring
    rw [show ((2:ℕ):ℝ) * (-(|p| / B) ^ 2 / 8) = -(|p| / B) ^ 2 / 4 by push_cast; ring]
    have e3 : p ^ 2 / (4 * B) = p ^ 2 / (2 * B) / 2 := by field_simp; norm_num
    rw [e2, e3] at k2
    nlinarith
  · have k : |P - Q| * (P + Q) = 2 * |p| := by
      rw [← abs_of_pos hpos, ← abs_mul, show (P - Q) * (P + Q) = -(2 * p) by nlinarith, abs_neg,
        abs_mul, abs_two]
    rw [← mul_le_mul_iff_left₀ hpos, k, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hB]
    nlinarith [abs_nonneg p]

lemma tilt_scalar {P Q r v : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hr : 0 ≤ r)
    (h : |P - Q| ≤ r * (P + Q)) (hv : |v| ≤ 1) :
    (P * exp v + Q * exp (-v)) / 2 ≤ (P + Q) / 2 * exp (17 * v ^ 2 + r ^ 2 / 16) ∧
    (r ≤ 1 / 3 → |P * exp v - Q * exp (-v)| ≤ 9 / 10 * (P * exp v + Q * exp (-v))) := by
  have hv1 := abs_le.mp hv
  constructor
  · have k1 : cosh v ≤ exp (v ^ 2 / 2) := cosh_le_exp_half_sq v
    have k2 : |sinh v| ≤ 2 * |v| := by
      have a1 := abs_exp_sub_one_le hv
      have a2 := abs_exp_sub_one_le (x := -v) (by rwa [abs_neg])
      rw [abs_neg] at a2
      rw [sinh_eq, show (exp v - exp (-v)) / 2 = ((exp v - 1) - (exp (-v) - 1)) / 2 by ring, abs_div,
        abs_two]
      linarith [abs_sub (exp v - 1) (exp (-v) - 1)]
    have e : (P * exp v + Q * exp (-v)) / 2 = (P + Q) / 2 * cosh v + (P - Q) / 2 * sinh v := by
      rw [cosh_eq, sinh_eq]; ring
    have k3 : (P - Q) / 2 * sinh v ≤ (P + Q) / 2 * (r * (2 * |v|)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_div, abs_two]
      calc
        _ ≤ r * (P + Q) / 2 * (2 * |v|) := by gcongr
        _ = _ := by ring
    have k4 : cosh v + r * (2 * |v|) ≤ exp (17 * v ^ 2 + r ^ 2 / 16) := by
      have a1 : r * (2 * |v|) ≤ 16 * v ^ 2 + r ^ 2 / 16 := by
        nlinarith [sq_nonneg (4 * |v| - r / 4), sq_abs v]
      have a2 := add_one_le_exp (16 * v ^ 2 + r ^ 2 / 16)
      have a3 : 1 ≤ exp (v ^ 2 / 2) := one_le_exp (by positivity)
      have a4 : exp (v ^ 2 / 2) * exp (16 * v ^ 2 + r ^ 2 / 16) ≤ exp (17 * v ^ 2 + r ^ 2 / 16) := by
        rw [← exp_add]; exact exp_le_exp.mpr (by linarith [sq_nonneg v])
      nlinarith [show 0 ≤ 16 * v ^ 2 + r ^ 2 / 16 by positivity]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left k4 (show 0 ≤ (P + Q) / 2 by linarith),
      mul_le_mul_of_nonneg_left (le_refl (cosh v)) (show 0 ≤ (P + Q) / 2 by linarith)]
  · intro hr3
    have hpq : |P - Q| ≤ 1 / 3 * (P + Q) := h.trans (by gcongr)
    have h1 := abs_le.mp hpq
    have a1 : P ≤ 2 * Q := by linarith
    have a2 : Q ≤ 2 * P := by linarith
    have he : exp 1 ^ 2 ≤ 19 / 2 := by
      have := exp_one_lt_d9
      nlinarith [exp_pos 1]
    have b1 : exp v ≤ exp 1 := exp_le_exp.mpr hv1.2
    have b2 : exp (-v) ≤ exp 1 := exp_le_exp.mpr (by linarith)
    have b3 : exp v * exp (-v) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have p1 := exp_pos v
    have p2 := exp_pos (-v)
    -- exp v ≤ 19/2 exp(-v) and conversely
    have c1 : exp v ≤ 19 / 2 * exp (-v) := by nlinarith [mul_le_mul_of_nonneg_right b1 p1.le]
    have c2 : exp (-v) ≤ 19 / 2 * exp v := by nlinarith [mul_le_mul_of_nonneg_right b2 p2.le]
    have d1 : P * exp v ≤ 19 * (Q * exp (-v)) := by
      calc
        _ ≤ 2 * Q * (19 / 2 * exp (-v)) := by gcongr
        _ = _ := by ring
    have d2 : Q * exp (-v) ≤ 19 * (P * exp v) := by
      calc
        _ ≤ 2 * P * (19 / 2 * exp v) := by gcongr
        _ = _ := by ring
    rw [abs_le]; constructor <;> linarith

lemma facR_eq (x : ℝ) (w : ℂ) : facR x w = |sin (2 * x)| * |w.im| / facB x w := by
  rw [facR, sin_two_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_two]; ring

/-- One bit, both the factor and an exponential tilt. -/
lemma bit_mean (x v : ℝ) {w : ℂ} (h1 : 1 / 2 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2) (hv : |v| ≤ 1) :
    (‖fac x w (sg true)‖ * exp (v * sg true) + ‖fac x w (sg false)‖ * exp (v * sg false)) / 2 ≤
      exp ((‖w‖ ^ 2 - 1) / 2 * sin x ^ 2 + 17 * v ^ 2 - facR x w ^ 2 / 16) ∧
    (|x| ≤ 1 / 50 → |‖fac x w (sg true)‖ * exp (v * sg true) - ‖fac x w (sg false)‖ * exp (v * sg false)| ≤
      9 / 10 * (‖fac x w (sg true)‖ * exp (v * sg true) + ‖fac x w (sg false)‖ * exp (v * sg false))) := by
  have hB := facB_bounds x h1 h2
  have e1 := fac_sq x w (X := sg true) (by simp [sg])
  have e2 := fac_sq x w (X := sg false) (by simp [sg])
  have t1 : v * sg true = v := by simp [sg]
  have t2 : v * sg false = -v := by simp [sg]
  rw [t1, t2]
  have k := pair_scalar (norm_nonneg _) (norm_nonneg _) (by linarith : 0 < facB x w)
    (p := 2 * (cos x * sin x * w.im)) (by rw [e1]; simp [sg]) (by rw [e2]; simp [sg])
  have hr : |2 * (cos x * sin x * w.im)| / facB x w = facR x w := by rw [abs_mul, abs_two]; rfl
  rw [hr] at k
  have hr0 := (facR_le_one x h1 h2).1
  have q := tilt_scalar (norm_nonneg _) (norm_nonneg _) hr0 k.2 hv
  constructor
  · refine q.1.trans ((mul_le_mul_of_nonneg_right (k.1.trans (mul_le_mul_of_nonneg_right
      (facB_exp x h1 h2) (exp_pos _).le)) (exp_pos _).le).trans_eq ?_)
    rw [← exp_add, ← exp_add]; congr 1; ring
  · intro hx
    refine q.2 ?_
    rw [facR_eq, div_le_iff₀ (by linarith)]
    have a1 : |sin (2 * x)| ≤ 1 / 25 := by
      refine abs_sin_le_abs.trans ?_
      rw [abs_mul, abs_two]; linarith
    have a2 : |w.im| ≤ 2 := (Complex.abs_im_le_norm w).trans h2
    nlinarith [mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)]

/-- Bound (12): J is everything, or everything but one bit. -/
theorem window_mean (a v : Fin n → ℝ) {b t : ℝ} (hb : 0 < b) (hm : 1 / 2 ≤ endMass a (2 * b))
    (ht : 0 ≤ t) (htb : t * b ≤ 1 / 100) {w : ℂ} (h1 : 1 / 2 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2)
    (hv : dot v v ≤ 1) (J : Finset (Fin n)) (hJ : Jᶜ.card ≤ 1) :
    Ex (fun x => (∏ i ∈ J, ‖fac (t * a i) w (sg (x i))‖) * exp (lin v x) / (1 + |lin a x / b| ^ 2)) ≤
      80 * √(π / 2) * b * exp (20 + (‖w‖ ^ 2 - 1) / 2 * (∑ i, sin (t * a i) ^ 2) -
        t ^ 2 * w.im ^ 2 / 512) := by
  let h (i : Fin n) (c : Bool) : ℝ := (if i ∈ J then ‖fac (t * a i) w (sg c)‖ else 1) * exp (v i * sg c)
  have hvi (i : Fin n) : |v i| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; exact (sq_le_dot v i).trans hv
  have h0 (i : Fin n) (c : Bool) : 0 ≤ h i c := by simp only [h]; split_ifs <;> positivity
  have hflat (i : Fin n) (hi : i ∉ J) := tilt_scalar (P := 1) (Q := 1) (r := 0) zero_le_one zero_le_one le_rfl
    (by simp) (hvi i)
  have key := prod_concentration a hb hm h h0 (by
    intro i hi
    by_cases hJi : i ∈ J
    · simp only [h, hJi, ite_true]
      refine (bit_mean (t * a i) (v i) h1 h2 (hvi i)).2 ?_
      rw [abs_mul, abs_of_nonneg ht]
      nlinarith [mul_le_mul_of_nonneg_left hi ht]
    · simp only [h, hJi, ite_false]
      simpa [sg] using (hflat i hJi).2 (by norm_num))
  have e (x : Cube n) : ∏ i, h i (x i) = (∏ i ∈ J, ‖fac (t * a i) w (sg (x i))‖) * exp (lin v x) := by
    simp only [h, prod_mul_distrib, lin, exp_sum, prod_ite_mem, univ_inter]
  simp only [e] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hb1 (i : Fin n) : (h i true + h i false) / 2 ≤
      exp ((‖w‖ ^ 2 - 1) / 2 * sin (t * a i) ^ 2 + 17 * v i ^ 2 - facR (t * a i) w ^ 2 / 16 +
        if i ∈ J then 0 else 2) := by
    by_cases hJi : i ∈ J
    · simp only [h, hJi, ite_true, add_zero]
      exact (bit_mean (t * a i) (v i) h1 h2 (hvi i)).1
    · simp only [h, hJi, ite_false]
      have k := (hflat i hJi).1
      have t1 : v i * sg true = v i := by simp [sg]
      have t2 : v i * sg false = -v i := by simp [sg]
      rw [t1, t2]
      refine k.trans ?_
      rw [show ((1:ℝ) + 1) / 2 = 1 by norm_num, one_mul, exp_le_exp]
      have r := facR_le_one (t * a i) h1 h2
      have s := sin_sq_le_one (t * a i)
      have s0 := sq_nonneg (sin (t * a i))
      nlinarith [show facR (t * a i) w ^ 2 ≤ 1 by nlinarith]
  refine (prod_le_prod₀ (fun i _ => by linarith [h0 i true, h0 i false]) fun i _ => hb1 i).trans ?_
  rw [← exp_sum, exp_le_exp, sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← sum_div]
  rw [dot_self_eq] at hv
  have c1 : ∑ i, (if i ∈ J then (0:ℝ) else 2) ≤ 2 := by
    have : ∑ i, (if i ∈ J then (0:ℝ) else 2) = Jᶜ.card * 2 := by
      rw [← sum_compl_add_sum J, sum_congr rfl (g := fun _ => (2:ℝ)) (fun i hi => ite_eq_right (mem_compl.mp hi)),
        sum_congr (s₁ := J) rfl (g := fun _ => (0:ℝ)) (fun i hi => ite_eq_left hi)]
      simp
    rw [this]
    have : (Jᶜ.card : ℝ) ≤ 1 := by exact_mod_cast hJ
    linarith
  have c2 : t ^ 2 * w.im ^ 2 / 32 ≤ ∑ i, facR (t * a i) w ^ 2 := by
    have k := end_sine_mass (u := 2 * t) a hm (by rw [abs_of_nonneg (by positivity)]; nlinarith)
    calc
      _ = w.im ^ 2 / 16 * ((2 * t) ^ 2 / 8) := by ring
      _ ≤ w.im ^ 2 / 16 * ∑ i, sin (2 * t * a i) ^ 2 := by gcongr
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        have hB := facB_bounds (t * a i) h1 h2
        rw [facR_eq, div_pow, mul_pow, sq_abs, sq_abs, le_div_iff₀ (by nlinarith), ← mul_assoc 2]
        have : facB (t * a i) w ^ 2 ≤ 16 := by nlinarith
        nlinarith [mul_nonneg (sq_nonneg (w.im)) (sq_nonneg (sin (2 * t * a i)))]
  linarith

#print axioms window_mean
end
end Halfspace.Noise
