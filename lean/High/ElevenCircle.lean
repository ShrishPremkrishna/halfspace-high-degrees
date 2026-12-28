import High.ElevenOdd

/-! The window, the circle and the scalar estimates. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory
noncomputable section
variable {n : ℕ → ℕ}

lemma SharpSeq.mass_half (s : SharpSeq n) : ∀ᶠ j in atTop, 1 / 2 ≤ endMass (s.a j) (2 * s.b j) := by
  filter_upwards [s.loss_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with j hj
  have := s.small_mass j
  unfold SharpSeq.ell at this
  linarith

lemma SharpSeq.window_nonneg (s : SharpSeq n) (q : EndCut) (j : ℕ) (x : Cube (n j)) :
    0 ≤ s.window q j x := by unfold SharpSeq.window; split_ifs <;> positivity

lemma window_weight (q : EndCut) (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ → ℕ) (s : SharpSeq n) (j : ℕ)
    (x : Cube (n j)), |s.res q j x| * (1 + |lin (s.a j) x / s.b j| ^ k) ≤
      C / (1 + |lin (s.a j) x / s.b j| ^ 2) := by
  obtain ⟨C, hC, h⟩ := q.res_weight k
  refine ⟨C, hC, fun n s j x => ?_⟩
  have hb := s.b_pos j
  have e : s.res q j x = Real.sign (lin (s.a j) x / s.b j) - q.g (lin (s.a j) x / s.b j) := by
    rw [← inv_mul_eq_div (s.b j) (lin (s.a j) x), sign_smul (inv_pos.mpr hb), inv_mul_eq_div]; rfl
  rw [le_div_iff₀ (by positivity), e]
  exact h _

lemma window_le_res (s : SharpSeq n) (q : EndCut) (j : ℕ) (x : Cube (n j)) :
    s.window q j x ≤ |s.res q j x| := by
  unfold SharpSeq.window; split_ifs
  · exact le_rfl
  · positivity

/-- The modulus of the mean on the circle, without the boundary factor. -/
def bulkExp (s : SharpSeq n) (j : ℕ) (t : ℝ) (w : ℂ) :=
  exp ((‖w‖ ^ 2 - 1) / 2 * s.mu j t - t ^ 2 * w.im ^ 2 / 512)

lemma bulk_pos (s : SharpSeq n) (j : ℕ) (t : ℝ) (w : ℂ) : 0 < bulkExp s j t w := exp_pos _

lemma res_prod (q : EndCut) (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ → ℕ) (s : SharpSeq n) (j : ℕ),
    1 / 2 ≤ endMass (s.a j) (2 * s.b j) → ∀ t : ℝ, 0 ≤ t → t * s.b j ≤ 1 / 100 →
    ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → ∀ J : Finset (Fin (n j)), Jᶜ.card ≤ 1 →
    ∀ v : Fin (n j) → ℝ, dot v v ≤ 1 →
    Ex (fun x => |s.res q j x| * (1 + |lin (s.a j) x / s.b j| ^ k) *
      ((∏ i ∈ J, ‖fac (t * s.a j i) w (sg (x i))‖) * exp |lin v x|)) ≤ C * s.b j * bulkExp s j t w := by
  obtain ⟨C, hC, h⟩ := window_weight q k
  refine ⟨C * (2 * (80 * √(π / 2) * exp 20)), by positivity, ?_⟩
  intro n s j hm t ht htb w h1 h2 J hJ v hv
  have k1 := window_mean (s.a j) v (s.b_pos j) hm ht htb h1 h2 hv J hJ
  have k2 := window_mean (s.a j) (-v) (s.b_pos j) hm ht htb h1 h2 (by simpa [dot] using hv) J hJ
  have e : exp (20 + (‖w‖ ^ 2 - 1) / 2 * (∑ i, sin (t * s.a j i) ^ 2) - t ^ 2 * w.im ^ 2 / 512) =
      exp 20 * bulkExp s j t w := by rw [bulkExp, ← exp_add, SharpSeq.mu]; congr 1; ring
  rw [e] at k1 k2
  calc
    _ ≤ Ex (fun x => C * ((∏ i ∈ J, ‖fac (t * s.a j i) w (sg (x i))‖) * exp (lin v x) /
          (1 + |lin (s.a j) x / s.b j| ^ 2) +
        (∏ i ∈ J, ‖fac (t * s.a j i) w (sg (x i))‖) * exp (lin (-v) x) /
          (1 + |lin (s.a j) x / s.b j| ^ 2))) := by
      refine Ex_mono fun x => ?_
      have p0 : 0 ≤ ∏ i ∈ J, ‖fac (t * s.a j i) w (sg (x i))‖ := prod_nonneg fun _ _ => norm_nonneg _
      have q0 : exp |lin v x| ≤ exp (lin v x) + exp (lin (-v) x) := by
        rw [show lin (-v) x = -lin v x by simp [lin]]
        rcases abs_choice (lin v x) with h | h <;> rw [h] <;>
          linarith [exp_pos (lin v x), exp_pos (-lin v x)]
      calc
        _ ≤ C / (1 + |lin (s.a j) x / s.b j| ^ 2) * ((∏ i ∈ J, ‖fac (t * s.a j i) w (sg (x i))‖) *
            (exp (lin v x) + exp (lin (-v) x))) := by gcongr; exact h n s j x
        _ = _ := by ring
    _ ≤ _ := by
      rw [Ex_mul_left, Ex_add]
      calc
        _ ≤ C * (80 * √(π / 2) * s.b j * (exp 20 * bulkExp s j t w) +
          80 * √(π / 2) * s.b j * (exp 20 * bulkExp s j t w)) := by gcongr
        _ = _ := by ring

/-- The three uses: nothing, S, and any form, inside the window. -/
theorem window_prod (q : EndCut) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ → ℕ) (s : SharpSeq n) (j : ℕ),
    1 / 2 ≤ endMass (s.a j) (2 * s.b j) → ∀ t : ℝ, 0 ≤ t → t * s.b j ≤ 1 / 100 →
    ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → ∀ J : Finset (Fin (n j)), Jᶜ.card ≤ 1 →
    Ex (fun x => s.window q j x * ∏ i ∈ J, ‖fac (t * s.a j i) w (sg (x i))‖) ≤
      C * s.b j * bulkExp s j t w ∧
    Ex (fun x => s.window q j x * (|lin (s.a j) x| * ∏ i ∈ J, ‖fac (t * s.a j i) w (sg (x i))‖)) ≤
      C * s.b j * bulkExp s j t w * s.b j ∧
    ∀ v : Fin (n j) → ℝ,
      Ex (fun x => s.window q j x * (|lin v x| * ∏ i ∈ J, ‖fac (t * s.a j i) w (sg (x i))‖)) ≤
        C * s.b j * bulkExp s j t w * √(dot v v) := by
  obtain ⟨C, hC, h⟩ := res_prod q 1
  refine ⟨C, hC, ?_⟩
  intro n s j hm t ht htb w h1 h2 J hJ
  have hb := s.b_pos j
  have p0 (x : Cube (n j)) : 0 ≤ ∏ i ∈ J, ‖fac (t * s.a j i) w (sg (x i))‖ :=
    prod_nonneg fun _ _ => norm_nonneg _
  have k0 := h n s j hm t ht htb w h1 h2 J hJ 0 (by simp)
  simp only [lin_zero, abs_zero, exp_zero, mul_one, pow_one] at k0
  refine ⟨(Ex_mono fun x => ?_).trans k0, ?_, fun v => ?_⟩
  · have := window_le_res s q j x
    calc
      _ ≤ |s.res q j x| * 1 * ∏ i ∈ J, ‖fac (t * s.a j i) w (sg (x i))‖ := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_right this (p0 x)
      _ ≤ _ := by
        have := p0 x
        gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right k0 hb.le)
    rw [← Ex_mul_right]
    refine Ex_mono fun x => ?_
    have e : |lin (s.a j) x| = |lin (s.a j) x / s.b j| * s.b j := by
      rw [abs_div, abs_of_pos hb, div_mul_cancel₀ _ hb.ne']
    have := window_le_res s q j x
    have := p0 x
    calc
      _ ≤ |s.res q j x| * ((|lin (s.a j) x / s.b j| * s.b j) *
          ∏ i ∈ J, ‖fac (t * s.a j i) w (sg (x i))‖) := by rw [← e]; gcongr
      _ = |s.res q j x| * |lin (s.a j) x / s.b j| *
          (∏ i ∈ J, ‖fac (t * s.a j i) w (sg (x i))‖) * s.b j := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one
  · by_cases hv : v = 0
    · subst hv
      simp [Ex]
    have hr : 0 < √(dot v v) := sqrt_pos.mpr
      ((dot_self_nonneg v).lt_of_ne fun h => hv ((dot_self_eq_zero v).mp h.symm))
    set r := √(dot v v) with hrd
    have hu : dot (r⁻¹ • v) (r⁻¹ • v) ≤ 1 := by
      rw [dot_smul_left, dot_smul_right, ← mul_self_sqrt (dot_self_nonneg v), ← hrd]
      apply le_of_eq; field_simp
    have k := h n s j hm t ht htb w h1 h2 J hJ (r⁻¹ • v) hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_right k hr.le)
    rw [← Ex_mul_right]
    refine Ex_mono fun x => ?_
    have e : |lin v x| ≤ exp |lin (r⁻¹ • v) x| * r := by
      rw [lin_smul, abs_mul, abs_inv, abs_of_pos hr, inv_mul_eq_div]
      have := add_one_le_exp (|lin v x| / r)
      calc
        _ = |lin v x| / r * r := by rw [div_mul_cancel₀ _ hr.ne']
        _ ≤ _ := by gcongr; linarith
    have := window_le_res s q j x
    have := p0 x
    calc
      _ ≤ |s.res q j x| * 1 * ((exp |lin (r⁻¹ • v) x| * r) *
          ∏ i ∈ J, ‖fac (t * s.a j i) w (sg (x i))‖) := by rw [mul_one]; gcongr
      _ ≤ |s.res q j x| * (1 + |lin (s.a j) x / s.b j| ^ 1) * ((exp |lin (r⁻¹ • v) x| * r) *
          ∏ i ∈ J, ‖fac (t * s.a j i) w (sg (x i))‖) := by
        gcongr; exact le_add_of_nonneg_right (by positivity)
      _ = _ := by ring

lemma damp_continuous (T : ℝ) : Continuous fun θ : ℝ => 1 / (1 + T ^ 2 * sin θ ^ 2) := by
  have h : Continuous fun θ : ℝ => 1 + T ^ 2 * sin θ ^ 2 := by fun_prop
  exact continuous_const.div h fun θ => (by positivity : (0:ℝ) < 1 + T ^ 2 * sin θ ^ 2).ne'

/-- The angular integral of the damping. -/
lemma sin_int {T : ℝ} (hT : 0 < T) :
    ∫ θ : ℝ in -π..π, 1 / (1 + T ^ 2 * sin θ ^ 2) ≤ 6 * π / T := by
  let g (k θ : ℝ) := (1 + (T / 2 * θ - T / 2 * k) ^ 2)⁻¹
  have hI (k : ℝ) : Integrable (g k) ∧ ∫ θ, g k θ = 2 * π / T := by
    have h1 := integrable_inv_one_add_sq.comp_sub_right (T / 2 * k)
    have h2 := h1.comp_mul_left' (show T / 2 ≠ 0 by positivity)
    refine ⟨h2, ?_⟩
    have e := Measure.integral_comp_mul_left (fun x : ℝ => (1 + (x - T / 2 * k) ^ 2)⁻¹) (T / 2)
    rw [integral_sub_right_eq_self (fun x : ℝ => (1 + x ^ 2)⁻¹) (T / 2 * k),
      integral_univ_inv_one_add_sq, abs_of_pos (by positivity), smul_eq_mul] at e
    rw [show ∫ θ, g k θ = _ from e]; field_simp
  have low {y : ℝ} (hy : |y| ≤ π / 2) : (T / 2 * y) ^ 2 ≤ T ^ 2 * sin y ^ 2 := by
    have hs := sin_sq_ge y
    rw [dpi_eq hy, sq_abs] at hs
    have e : 1 / 4 ≤ 4 / π ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [pi_lt_four, pi_pos]
    have : y ^ 2 / 4 ≤ sin y ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right e (sq_nonneg y)]
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg T)]
  have pt (θ : ℝ) (hθ : θ ∈ Set.Icc (-π) π) :
      1 / (1 + T ^ 2 * sin θ ^ 2) ≤ g (-π) θ + g 0 θ + g π θ := by
    have g0 (k : ℝ) : 0 ≤ g k θ := by simp only [g]; positivity
    have one (k : ℝ) (h : |θ - k| ≤ π / 2) (hs : sin (θ - k) ^ 2 = sin θ ^ 2) :
        1 / (1 + T ^ 2 * sin θ ^ 2) ≤ g k θ := by
      have := low h
      rw [hs] at this
      simp only [g]
      rw [one_div, ← mul_sub]
      gcongr
    by_cases h1 : θ ≤ -(π / 2)
    · have := one (-π) (by rw [abs_le]; constructor <;> linarith [hθ.1, pi_pos])
        (by rw [sub_neg_eq_add, sin_add_pi, neg_sq])
      linarith [g0 0, g0 π]
    by_cases h2 : π / 2 ≤ θ
    · have := one π (by rw [abs_le]; constructor <;> linarith [hθ.2, pi_pos])
        (by rw [sin_sub_pi, neg_sq])
      linarith [g0 0, g0 (-π)]
    · have := one 0 (by rw [sub_zero, abs_le]; constructor <;> linarith) (by rw [sub_zero])
      linarith [g0 π, g0 (-π)]
  have hp : -π ≤ π := by linarith [pi_pos]
  have i3 := ((hI (-π)).1.add (hI 0).1).add (hI π).1
  calc
    _ ≤ ∫ θ : ℝ in -π..π, (g (-π) θ + g 0 θ + g π θ) := by
      refine intervalIntegral.integral_mono_on hp ?_ i3.intervalIntegrable pt
      exact (damp_continuous T).intervalIntegrable _ _
    _ ≤ ∫ θ : ℝ, (g (-π) θ + g 0 θ + g π θ) := by
      rw [intervalIntegral.integral_of_le hp]
      refine setIntegral_le_integral i3 (Eventually.of_forall fun θ => ?_)
      simp only [Pi.zero_apply, g]; positivity
    _ = 6 * π / T := by
      have a1 := integral_add ((hI (-π)).1.add (hI 0).1) (hI π).1
      have a2 := integral_add (hI (-π)).1 (hI 0).1
      simp only [Pi.add_apply] at a1
      rw [a1, a2, (hI (-π)).2, (hI 0).2, (hI π).2]; ring

/-- From a bound on the circle to the sharp projection, for weights G. -/
theorem circle_tail {N : ℕ} (G : Cube N → ℝ) (hG : ∀ x, 0 ≤ G x) (F : Cube N → ℂ → ℂ)
    (hF : ∀ x, Differentiable ℂ (F x)) {T K : ℝ} (hT : 1 ≤ T) (hK : 0 ≤ K) (e : ℝ) (m : ℕ)
    (h : ∀ θ : ℝ, Ex (fun x => G x * ‖F x (Circle.z (Circle.rad T e) θ)‖) / Circle.rad T e ^ m ≤
      K / (1 + T ^ 2 * sin θ ^ 2)) :
    Ex (fun x => G x * ‖Circle.tail m 1 (F x) - (if e < 0 then F x 1 else 0)‖) ≤ 12 * K := by
  have hT0 : 0 < T := by linarith
  set R := Circle.rad T e with hR
  have hR0 : 0 < R := exp_pos _
  have hzc : Continuous (Circle.z R) := by unfold Circle.z; fun_prop
  have hz (θ : ℝ) : ‖Circle.z R θ‖ = R := Circle.z_norm hR0.le θ
  let g (x : Cube N) (θ : ℝ) := 4 * T * ‖F x (Circle.z R θ)‖ / R ^ m
  have hgc (x : Cube N) : Continuous (g x) := by
    have := ((hF x).continuous.comp hzc).norm
    exact (continuous_const.mul this).div_const _
  have hp : -π ≤ π := by linarith [pi_pos]
  have k1 (x : Cube N) : ‖Circle.tail m 1 (F x) - (if e < 0 then F x 1 else 0)‖ ≤
      (2 * π)⁻¹ * ∫ θ : ℝ in -π..π, g x θ := by
    rw [Circle.norm_tail (hF x) hT e m 1 norm_one, Circle.angle hR0, norm_mul]
    have c : ‖((2 * π : ℂ))⁻¹‖ = (2 * π)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos pi_pos]; simp
    rw [c]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine intervalIntegral.norm_integral_le_of_norm_le hp (Eventually.of_forall fun θ _ => ?_)
      ((hgc x).intervalIntegrable _ _)
    rw [norm_div, norm_mul, norm_pow, hz]
    simp only [g]
    gcongr
    exact Circle.pole_bound hT e θ norm_one
  calc
    _ ≤ Ex (fun x => G x * ((2 * π)⁻¹ * ∫ θ : ℝ in -π..π, g x θ)) :=
      Ex_mono fun x => mul_le_mul_of_nonneg_left (k1 x) (hG x)
    _ = (2 * π)⁻¹ * ∫ θ : ℝ in -π..π, Ex (fun x => G x * g x θ) := by
      have a : ∫ θ : ℝ in -π..π, Ex (fun x => G x * g x θ) =
          Ex (fun x => G x * ∫ θ : ℝ in -π..π, g x θ) := by
        simp only [Ex]
        rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum
          fun x _ => ((hgc x).const_mul (G x)).intervalIntegrable _ _]
        simp only [intervalIntegral.integral_const_mul]
      rw [a, ← Ex_mul_left]
      exact Ex_congr fun x => by ring
    _ ≤ (2 * π)⁻¹ * ∫ θ : ℝ in -π..π, 4 * T * K * (1 / (1 + T ^ 2 * sin θ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine intervalIntegral.integral_mono_on hp ?_ ?_ fun θ _ => ?_
      · refine Continuous.intervalIntegrable ?_ _ _
        unfold Ex
        exact (continuous_finsetSum _ fun x _ => (hgc x).const_mul (G x)).div_const _
      · exact (continuous_const.mul (damp_continuous T)).intervalIntegrable _ _
      · calc
          _ = 4 * T * (Ex (fun x => G x * ‖F x (Circle.z R θ)‖) / R ^ m) := by
            rw [← Ex_div, ← Ex_mul_left]; exact Ex_congr fun x => by simp only [g]; ring
          _ ≤ 4 * T * (K / (1 + T ^ 2 * sin θ ^ 2)) :=
            mul_le_mul_of_nonneg_left (h θ) (by positivity)
          _ = _ := by ring
    _ ≤ (2 * π)⁻¹ * (4 * T * K * (6 * π / T)) := by
      rw [intervalIntegral.integral_const_mul]
      gcongr; exact sin_int hT0
    _ = _ := by field_simp; ring

#print axioms window_prod
#print axioms circle_tail
end
end Halfspace.Noise
