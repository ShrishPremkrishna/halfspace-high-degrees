import High.Parity

namespace Halfspace.Noise.Circle
open Real Finset Filter
noncomputable section

/-- A single packet of bounds for all hybrid products along one sequence. -/
structure Packet (F : ℂ → ℂ) (t u μ : ℝ) : Prop where
  coeff : ∀ m : ℕ, ‖term m F‖ ≤ angularMass * E t u (m-μ) / T t u
  difference : ∀ m : ℕ, ‖term m (step F)‖ ≤
    3 * angularMass * E t u (m-μ) / (T t u)^2
  boundary : ∀ m : ℕ, Odd m →
    ‖oddTail m (step F) - term m F / 2 - (if (m:ℝ)-μ < 0 then F (-1) else 0)‖ ≤
      8 * angularMass * E t u (m-μ) / (T t u)^2
  upper : ∀ (m : ℕ) (x : ℂ), ‖x‖ = 1 →
    ‖tail m x F - (if (m:ℝ)-μ < 0 then F x else 0)‖ ≤
      4 * angularMass * E t u (m-μ)
  alt : ‖F (-1)‖ ≤ exp (6146 - (T t u)^2/393216)

lemma loss_pi {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    6145 - ((t-u)^2 + t*u*π^2)/6144 ≤ 6146 - (T t u)^2/393216 := by
  have h := angular_loss ht hu (show |π| ≤ π by rw [abs_of_pos pi_pos])
  have h1 : 1 ≤ π^2 := one_le_pow₀ (by linarith [pi_gt_three])
  rw [mul_pow (T t u)] at h
  linarith only [h,sq_nonneg (t-u),mul_le_mul_of_nonneg_left h1 (sq_nonneg (T t u))]

lemma norm_tail {F : ℂ → ℂ} (hf : Differentiable ℂ F) {v : ℝ} (hv : 1 ≤ v)
    (e : ℝ) (m : ℕ) (x : ℂ) (hx : ‖x‖ = 1) :
    ‖tail m x F - (if e < 0 then F x else 0)‖ =
    ‖capture (rad v e) m (fun w => (w-x)⁻¹ * F w)‖ := by
  have hr : 0 < rad v e := exp_pos _
  rw [tail_circle hr m hx (rad_ne hv e) hf]
  simp only [residue hv e, add_sub_cancel_left, norm_mul, norm_pow, hx,one_pow,one_mul,
    div_eq_inv_mul]

theorem packet {n : ℕ → ℕ} (s : SharpSeq n) :
    ∀ᶠ j in atTop, ∀ (I : Finset (Fin (n j))) (p l t u : ℝ),
    0 ≤ p → p ≤ l → 1-3*s.h j^2 ≤ p + ∑ i ∈ I, s.a j i ^ 2 →
    l + ∑ i ∈ I, s.a j i ^ 2 ≤ 1 →
    0 ≤ t → 0 ≤ u → s.b j*t ≤ 1/2 → s.b j*u ≤ 1/2 →
    Packet (Q (s.a j) I p l t u) t u (mean (s.a j) I l t) := by
  filter_upwards [extract_bound s,parity_bound s,eventual_contour s] with
    j h b c I p l t u hp hl h0 h1 ht hu hb hb'
  have hT : 1 ≤ T t u := by unfold T; linarith
  have ht0 : 0 < T t u := by linarith
  let μ := mean (s.a j) I l t
  let F := Q (s.a j) I p l t u
  have e := h I p l t u hp hl h0 h1 ht hu hb hb'
  have hf : Differentiable ℂ F := diffQ _ _ _ _ _ _
  constructor
  · intro m
    have k := e m (fun _ => 1) 1 zero_le_one (fun θ _ => by
      rw [norm_one,one_mul]; exact le_add_of_nonneg_right (by positivity))
    simpa only [one_mul,capture_eq (exp_pos _) _ (diffQ _ _ _ _ _ _)] using k
  · intro m
    have he : ∀ θ : ℝ, |θ| ≤ π →
        ‖z (rad (T t u) (m-μ)) θ - 1‖ ≤ 3/T t u * (1+(T t u*θ)^4) := by
      intro θ _
      refine (small_factor hT _ _).trans ?_
      field_simp
      nlinarith [sq_nonneg (|T t u*θ|-1),sq_abs (T t u*θ),sq_nonneg ((T t u*θ)^2-1)]
    have k := e m (fun w => w-1) (3/T t u) (by positivity) he
    rw [← capture_eq (exp_pos (shift (T t u) (m-μ))) m (step_diff hf)]
    exact k.trans_eq (by ring)
  · exact b I p l t u hp hl h0 h1 ht hu hb hb'
  · intro m x hx
    have k := e m (fun w => (w-x)⁻¹) (4*T t u) (by positivity) (fun θ _ =>
      (pole_bound hT (m-μ) θ hx).trans (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (by positivity))))
    rw [norm_tail hf hT _ m x hx]
    refine k.trans_eq ?_
    field_simp
  · have hθ : |π| ≤ π := (abs_of_pos pi_pos).le
    have k := c I p l t u 0 π hp hl h0 h1 ht hu hb hb' (by norm_num) (by simp) hθ
    rw [exp_zero,show z 1 π = -1 by simp [z,Complex.exp_pi_mul_I],zero_mul,zero_add] at k
    exact k.trans (exp_le_exp.mpr (loss_pi ht hu))

#print axioms packet
end
end Halfspace.Noise.Circle
