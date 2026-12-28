import High.Circle

/-! Coefficients and upper tails of entire functions, including the Poisson
factors that occur in intermediate products. No series interchange. -/
namespace Halfspace.Noise.Circle
open Real Finset Metric
noncomputable section

def capture (R : ℝ) (m : ℕ) (F : ℂ → ℂ) :=
  (2 * π * Complex.I : ℂ)⁻¹ * ∮ w in C(0,R), F w / w^(m+1)

def term (m : ℕ) (F : ℂ → ℂ) := iteratedDeriv m F (0 : ℂ) / (m.factorial : ℂ)

def tail (m : ℕ) (x : ℂ) (F : ℂ → ℂ) :=
  F x - ∑ k ∈ range (m+1), x^k * term k F

lemma capture_eq {R : ℝ} (hR : 0 < R) (m : ℕ) {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    capture R m F = term m F := by
  have h := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul
    (c := 0) hR m hF.differentiableOn
  simp only [sub_zero,smul_eq_mul,one_div,← div_eq_inv_mul] at h
  rw [capture,h,term]
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  field_simp

lemma angle {R : ℝ} (hR : 0 < R) (m : ℕ) (F : ℂ → ℂ) :
    capture R m F = (2 * π : ℂ)⁻¹ *
      ∫ θ : ℝ in -π..π, F (z R θ) / z R θ ^ m := by
  let g := fun w : ℂ => F w / w^m
  have hper := ((periodic_circleMap 0 R).comp g).intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2*π = π by ring] at hper
  have hcm (θ : ℝ) : circleMap 0 R θ = z R θ := by simp [circleMap,z]
  simp only [Function.comp_apply,g,hcm] at hper
  rw [← hper, capture,circleIntegral]
  have e (θ : ℝ) : deriv (circleMap 0 R) θ •
      (F (circleMap 0 R θ) / circleMap 0 R θ ^ (m+1)) =
      Complex.I * (F (z R θ) / z R θ ^ m) := by
    have hz : z R θ ≠ 0 := norm_pos_iff.mp (by rw [z_norm hR.le]; exact hR)
    rw [deriv_circleMap, hcm, smul_eq_mul, pow_succ]
    field_simp
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul]
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  field_simp

lemma split_pole {x w : ℂ} (hw : w ≠ 0) (hx : w ≠ x) (m : ℕ) (v : ℂ) :
    v / (w-x) = (∑ j ∈ range (m+1), x^j * (v / w^(j+1))) +
      x^(m+1) * (v/(w-x) / w^(m+1)) := by
  have h := sub_ne_zero.mpr hx
  induction m with
  | zero =>
    simp only [Nat.zero_add, sum_range_one,pow_zero,pow_one,one_mul]
    field_simp; ring
  | succ m ih =>
    rw [sum_range_succ, add_assoc]
    refine ih.trans (congrArg (_ + ·) ?_)
    rw [pow_succ x (m+1),pow_succ w (m+1)]
    field_simp; ring

lemma pole_expansion {R : ℝ} (hR : 0 < R) (m : ℕ) {x : ℂ} (hx : ‖x‖ ≠ R)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    (2 * π * Complex.I : ℂ)⁻¹ * (∮ w in C(0,R), F w / (w-x)) =
      (∑ j ∈ range (m+1), x^j * term j F) +
        x^(m+1) * capture R m (fun w => F w / (w-x)) := by
  have nh {w : ℂ} (hw : w ∈ sphere (0:ℂ) R) : ‖w‖ = R := by
    simpa only [mem_sphere,dist_zero_right] using hw
  have hw {w : ℂ} (h : w ∈ sphere (0:ℂ) R) : w ≠ 0 :=
    norm_pos_iff.mp (by rw [nh h]; exact hR)
  have hwx {w : ℂ} (h : w ∈ sphere (0:ℂ) R) : w ≠ x := by
    intro e; exact hx (e ▸ nh h)
  let u := fun (j : ℕ) (w : ℂ) => x^j * (F w / w^(j+1))
  let v := fun w : ℂ => x^(m+1) * (F w/(w-x) / w^(m+1))
  have hu (j : ℕ) : ContinuousOn (u j) (sphere 0 R) :=
    continuousOn_const.mul (hF.continuous.continuousOn.div (continuousOn_id.pow _)
      fun _ h => pow_ne_zero _ (hw h))
  have hv : ContinuousOn v (sphere 0 R) :=
    continuousOn_const.mul ((hF.continuous.continuousOn.div
      (continuousOn_id.sub continuousOn_const) (fun _ h => sub_ne_zero.mpr (hwx h))).div
        (continuousOn_id.pow _) fun _ h => pow_ne_zero _ (hw h))
  have he : Set.EqOn (fun w => F w / (w-x)) (fun w => (∑ j ∈ range (m+1), u j w) + v w)
      (sphere 0 R) := fun _ h => split_pole (hw h) (hwx h) _ _
  rw [circleIntegral.integral_congr hR.le he, circleIntegral.integral_add
    (ContinuousOn.circleIntegrable hR.le (continuousOn_finsetSum _ (fun j _ => hu j)))
    (hv.circleIntegrable hR.le), circleIntegral.integral_fun_sum
      (f := u) (fun j _ => (hu j).circleIntegrable hR.le), mul_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [← capture_eq hR j hF, capture]
    unfold u
    rw [circleIntegral.integral_const_mul]; ring
  · unfold v capture
    rw [circleIntegral.integral_const_mul]; ring

/-- A single formula for the ordinary and alternating tails, x=1 and x=-1.
The inside contour contributes a residue at x, the outside contour does not. -/
theorem tail_circle {R : ℝ} (hR : 0 < R) (m : ℕ) {x : ℂ} (hx : ‖x‖ = 1) (hne : R ≠ 1)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    tail m x F = (if R < 1 then F x else 0) +
        x^(m+1) * capture R m (fun w => F w / (w-x)) := by
  have e := pole_expansion hR m (show ‖x‖ ≠ R by rw [hx]; exact hne.symm) hF
  unfold tail
  rcases lt_or_gt_of_ne hne with h|h
  · have d : DifferentiableOn ℂ (fun w => F w / (w-x)) (closedBall 0 R) := by
      refine hF.differentiableOn.div (differentiableOn_id.sub_const _) ?_
      intro w hw
      apply sub_ne_zero.mpr
      intro he
      rw [he,mem_closedBall,dist_zero_right,hx] at hw
      exact h.not_ge hw
    have q := (d.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR.le
    rw [q,mul_zero] at e
    rw [ite_eq_left h]
    linear_combination e
  · have hw : x ∈ ball (0:ℂ) R := by simpa only [mem_ball,dist_zero_right,hx] using h
    have c := (hF.differentiableOn (s := closedBall 0 R)).circleIntegral_sub_inv_smul hw
    simp only [smul_eq_mul,← div_eq_inv_mul] at c
    have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    rw [c, inv_mul_cancel_left₀ (by simp [hπ])] at e
    rw [ite_eq_right h.not_gt,zero_add]
    linear_combination e

#print axioms angle
#print axioms tail_circle
end
end Halfspace.Noise.Circle
