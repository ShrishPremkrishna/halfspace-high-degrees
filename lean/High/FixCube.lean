import High.FixMom
import High.FixGauss
import Noise.AssembleHomogeneous

/-! The third absolute moment to second order, atom included. It is the
limit at small correlation of the corrected comparison for the smoothed sign. -/
namespace Halfspace.Noise.Fix
open Real
noncomputable section

lemma remH_cube {C v : ℝ} (b : JetBound C v) (x : ℝ) :
    |remH v x + k0*slope v^3/6*|x|^3| ≤ C*v^5*|x|^5 := by
  have hC := b.pos
  have hv := b.lo
  let F := fun y => H v 0 y - k0*slope v*y + k0*slope v^3/6*y^3
  let F1 := fun y => iteratedDeriv 1 (H v 0) y - k0*slope v + k0*slope v^3/2*y^2
  have hF (y : ℝ) : HasDerivAt F (F1 y) y := by
    have h := H_iter_deriv v 0 0 y
    rw [iteratedDeriv_zero] at h
    refine ((h.sub ((hasDerivAt_id' y).const_mul (k0*slope v))).add
      ((hasDerivAt_pow 3 y).const_mul (k0*slope v^3/6))).congr_deriv ?_
    simp only [F1, zero_add]; push_cast; ring
  have hb (y : ℝ) : |F1 y| ≤ C*v^5*|y|^4 := by
    have h := taylor3 (by positivity : 0 ≤ C*v^5) (H_iter_deriv v 0 1) (H_iter_deriv v 0 2)
      (H_iter_deriv v 0 3) (H_iter_deriv v 0 4)
      (fun z => b.jet 0 z 5 (by decide) (by decide)) 0 y
    rw [zero_add, H_first_zero, H_second_zero, H_third_zero, H_fourth_zero] at h
    refine le_trans (le_of_eq (congrArg abs ?_)) h
    simp only [F1]; ring
  have h := local_mvt (x := 0) (y := x) (C := C*v^5*|x|^4) hF fun z hz => (hb z).trans (by
    rw [sub_zero, sub_zero] at hz
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz 4) (by positivity))
  have h0 : F 0 = 0 := by simp [F, H_zero]
  rw [h0, sub_zero, sub_zero] at h
  have e : remH v x + k0*slope v^3/6*|x|^3 = Real.sign x * F x := by
    have hs : |x|^3 = Real.sign x * x^3 := by
      rw [pow_succ, sq_abs, ← sign_mul_abs' x]; ring
    rw [hs, remH]; simp only [F]; ring
  rw [e]
  exact (sign_prod_le _ _).trans (h.trans_eq (by ring))

lemma gint_abs (k : ℕ) : GInt (fun x => |x|^k) := by
  have h := (phi_pow_int k).abs
  simpa only [GInt, abs_mul, abs_pow, abs_of_pos (phi_pos _)] using h

lemma Eg_cube : Eg (fun x => |x|^3) = 2*k0 := by
  have h := sign_parts (Polynomial.X^2) 0
  have hi := gint_abs 3
  have hj := gint_abs 1
  have e : Eg (fun x => Real.sign (x-0) * (Polynomial.X*Polynomial.X^2 -
      Polynomial.derivative (Polynomial.X^2) : Polynomial ℝ).eval x) =
      Eg (fun x => |x|^3) - 2 * Eg (fun x => |x|) := by
    simp only [pow_one] at hj
    simp only [Eg]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub hi (hj.const_mul 2)]
    congr 1; funext x
    have h1 := sign_mul_abs' x
    have hs : |x|^3 = Real.sign x * x^3 := by rw [pow_succ, sq_abs, ← sign_mul_abs' x]; ring
    change _ = |x|^3*phi x - 2*(|x| *phi x)
    rw [hs, ← sign_mul_abs' x]
    simp; ring
  rw [e, Eg_abs] at h
  simp at h
  linarith

theorem Reg.cube : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Reg,
    |Ex (fun x => |r.U x|^3) - 2*k0 + r.B*(k0/2)| ≤ C*(r.h*r.β) := by
  obtain ⟨C,hC,hj⟩ := range_jets (R := 1/4) (by norm_num) (by norm_num)
  refine ⟨12*(10^5*C*801*10^11), by positivity, fun r => ?_⟩
  have hh := r.p.pos
  have hB := r.B0
  let X := Ex (fun x => |r.U x|^3) - 2*k0 + r.B*(k0/2)
  let m5 := Ex (fun x => |r.U x|^5)
  let g5 := Eg (fun x => |x|^5)
  have hm5 : 0 ≤ m5 := Ex_nonneg fun _ => by positivity
  have hg5 : 0 ≤ g5 := MeasureTheory.integral_nonneg fun x => by have := phi_pos x; positivity
  have key (v : ℝ) (hv : 0 < v) (hv' : v ≤ 1/4) :
      |X| ≤ 12*(v^2*(C*(m5+g5)+r.B)) + 12*(10^5*C*801*(r.h*r.B)) := by
    obtain ⟨b,-⟩ := hj v hv.le hv'
    have t := b.rem_test
    have hS := stein_corrected r.n r.u (801*r.h) r.hu (by positivity) r.um _ _ _ t
    have hE : |Ex (fun x => remH v (r.U x)) + k0*slope v^3/6*Ex (fun x => |r.U x|^3)| ≤ C*v^5*m5 := by
      rw [← Ex_mul_left, ← Ex_add, ← Ex_mul_left]
      exact (abs_Ex_le _).trans (Ex_mono fun x => remH_cube b _)
    have hG : |Eg (remH v) + k0*slope v^3/6*(2*k0)| ≤ C*v^5*g5 := by
      have i1 : GInt (remH v) := t.lip.gint t.hL
      have i3 := gint_abs 3
      have i5 := gint_abs 5
      unfold GInt at i1 i3 i5
      rw [← Eg_cube]
      simp only [Eg, g5]
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_add i1 (i3.const_mul _)]
      refine MeasureTheory.abs_integral_le_integral_abs.trans (MeasureTheory.integral_mono
        ((i1.add (i3.const_mul _)).abs) (i5.const_mul _) fun x => ?_)
      dsimp only
      rw [← mul_assoc, ← mul_assoc, ← add_mul, abs_mul, abs_of_pos (phi_pos x)]
      exact mul_le_mul_of_nonneg_right (remH_cube b x) (phi_pos x).le
    obtain ⟨hA,-,hf⟩ := gauss_coefficients.1 v hv.le (by linarith)
    rw [hf, hA, ← k0_sq] at hS
    set s := slope v with hs
    have s1 : v ≤ s := slope_ge hv (by linarith)
    have s2 : s ≤ 2*v := by
      rw [hs, slope, div_le_iff₀ (sqrt_pos.mpr (by nlinarith))]
      have : 1/2 ≤ √(1-v^2) := le_sqrt_of_sq_le (by nlinarith)
      nlinarith
    have hs0 : 0 < s := hv.trans_le s1
    have hq : 0 ≤ k0^2*s^5*(3+s^2)/(1+s^2)^2 ∧ k0^2*s^5*(3+s^2)/(1+s^2)^2 ≤ 3*s^5 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hk : k0^2 ≤ 1 := pow_le_one₀ k0_pos.le k0_bounds.2
      have h1 : 3+s^2 ≤ 3*(1+s^2)^2 := by nlinarith [sq_nonneg s, sq_nonneg (s^2)]
      calc
        _ ≤ 1*s^5*(3*(1+s^2)^2) := by gcongr
        _ = _ := by ring
    set q := k0^2*s^5*(3+s^2)/(1+s^2)^2
    have hBq : 0 ≤ r.B*q ∧ r.B*q ≤ r.B*(3*s^5) :=
      ⟨mul_nonneg hB hq.1, mul_le_mul_of_nonneg_left hq.2 hB⟩
    change |Ex (fun x => remH v (r.U x)) - Eg (remH v) + r.B/12*(q - k0^2*s^3)| ≤ 10^5*(C*v^3)*(801*r.h)*r.B at hS
    have h1 : |k0*s^3/6*X| ≤ C*v^5*(m5+g5) + r.B/4*s^5 + 10^5*(C*v^3)*(801*r.h)*r.B := by
      rw [show k0*s^3/6*X = (Ex (fun x => remH v (r.U x)) + k0*s^3/6*Ex (fun x => |r.U x|^3)) -
        (Eg (remH v) + k0*s^3/6*(2*k0)) - (Ex (fun x => remH v (r.U x)) - Eg (remH v) +
          r.B/12*(q - k0^2*s^3)) + r.B*q/12 by simp only [X]; ring]
      rw [abs_le] at hE hG hS ⊢
      constructor <;> linarith only [hE.1,hE.2,hG.1,hG.2,hS.1,hS.2,hBq.1,hBq.2]
    have v3 : v^3 ≤ s^3 := pow_le_pow_left₀ hv.le s1 3
    have v5 : v^5 ≤ v^2*s^3 := by
      rw [show v^5 = v^2*v^3 by ring]; exact mul_le_mul_of_nonneg_left v3 (by positivity)
    have s5 : s^5 ≤ 4*v^2*s^3 := by
      rw [show s^5 = s^2*s^3 by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h2 : C*v^5*(m5+g5) + r.B/4*s^5 + 10^5*(C*v^3)*(801*r.h)*r.B ≤
        s^3*(v^2*(C*(m5+g5)+r.B) + 10^5*C*801*(r.h*r.B)) := by
      have a1 := mul_le_mul_of_nonneg_left v5 (show 0 ≤ C*(m5+g5) by positivity)
      have a2 := mul_le_mul_of_nonneg_left s5 (show 0 ≤ r.B/4 by positivity)
      have a3 := mul_le_mul_of_nonneg_left v3 (show 0 ≤ 10^5*C*801*(r.h*r.B) by positivity)
      linarith only [a1,a2,a3]
    have h3 : s^3*(|X|/12) ≤ |k0*s^3/6*X| := by
      rw [abs_mul, abs_of_nonneg (by have := k0_pos; positivity : 0 ≤ k0*s^3/6)]
      have := mul_le_mul_of_nonneg_right k0_bounds.1 (show 0 ≤ s^3*|X| by positivity)
      linarith only [this]
    have h4 := le_of_mul_le_mul_left (h3.trans (h1.trans h2)) (by positivity : 0 < s^3)
    linarith only [h4]
  have lim : |X| ≤ 12*(10^5*C*801*(r.h*r.B)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let K := 12*(C*(m5+g5)+r.B)
    have hK : 0 ≤ K := by positivity
    let v := min (1/4:ℝ) (ε/(K+1))
    have hv : 0 < v := by unfold v; positivity
    have h := key v hv (min_le_left _ _)
    have h1 : v^2*K ≤ ε := by
      have a1 : v ≤ ε/(K+1) := min_le_right _ _
      have a2 : v ≤ 1 := (min_le_left _ _).trans (by norm_num)
      rw [le_div_iff₀ (by positivity)] at a1
      nlinarith [mul_nonneg hv.le hK, mul_nonneg (mul_nonneg hv.le hK) (sub_nonneg.mpr a2)]
    simp only [K] at h1
    linarith only [h,h1]
  refine lim.trans ?_
  have := mul_le_mul_of_nonneg_left r.Bβ (show 0 ≤ 12*(10^5*C*801)*r.h by positivity)
  linarith only [this]

#print axioms Reg.cube
end
end Halfspace.Noise.Fix
