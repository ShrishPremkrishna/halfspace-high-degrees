import High.FixHerm
import Noise.SteinBase
import Noise.GaussKernel

/-! Gaussian means of the sign times a polynomial, at any threshold, and strict
growth of the cumulative weight in the threshold. -/
namespace Halfspace.Noise.Fix
open Real MeasureTheory Set Polynomial Filter Topology
noncomputable section

lemma gint_poly (p : ℝ[X]) : GInt (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [GInt, eval_add, add_mul]; exact Integrable.add hp hq
  | monomial j c =>
    simp only [GInt, eval_monomial, mul_assoc]; exact (phi_pow_int j).const_mul c

lemma sign_gint (p : ℝ[X]) (s : ℝ) : GInt (fun x => Real.sign (x-s) * p.eval x) := by
  refine (gint_poly p).mono (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  rw [norm_mul, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (sign_bound _)) (norm_nonneg _)

lemma Eg_sign (p : ℝ[X]) (s : ℝ) : Eg (fun x => Real.sign (x-s) * p.eval x) =
    2 * (∫ x in Ioi s, p.eval x * phi x) - Eg (fun x => p.eval x) := by
  have h := gint_poly p
  have e : (fun x => Real.sign (x-s) * p.eval x * phi x) =ᵐ[volume]
      fun x => 2 * (Ioi s).indicator (fun x => p.eval x * phi x) x - p.eval x * phi x := by
    filter_upwards [(countable_singleton s).ae_notMem volume] with x hx
    rcases lt_or_gt_of_ne (show x ≠ s from hx) with hl|hl
    · rw [Real.sign_of_neg (sub_neg.mpr hl), indicator_of_notMem (by simpa using hl.le)]; ring
    · rw [Real.sign_of_pos (sub_pos.mpr hl), indicator_of_mem (by simpa using hl)]; ring
  unfold GInt at h
  rw [Eg, integral_congr_ae e, integral_sub ((h.indicator measurableSet_Ioi).const_mul 2) h,
    integral_const_mul, integral_indicator measurableSet_Ioi]
  rfl

lemma gint_X (q : ℝ[X]) : GInt (fun x => x * q.eval x) := by
  have h := gint_poly (X*q)
  have e : (fun x : ℝ => (X*q).eval x) = fun x => x * q.eval x := by
    funext x; rw [eval_mul, eval_X]
  rwa [e] at h

lemma parts_tail (q : ℝ[X]) (s : ℝ) : (∫ x in Ioi s, (derivative q).eval x * phi x) =
    (∫ x in Ioi s, x * q.eval x * phi x) - q.eval s * phi s :=
  gparts_tail (a := s) (f := fun x => q.eval x) (f' := fun x => (derivative q).eval x)
    q.continuous.continuousAt (fun x _ => q.hasDerivAt x) (gint_poly q) (gint_poly (derivative q)) (gint_X q)

lemma parts_all (q : ℝ[X]) : (∫ x, (derivative q).eval x * phi x) = ∫ x, x * q.eval x * phi x := by
  have hd (x : ℝ) : HasDerivAt (fun y => q.eval y * phi y)
      ((derivative q).eval x * phi x - x * q.eval x * phi x) x :=
    ((q.hasDerivAt x).mul (phi_deriv x)).congr_deriv (by ring)
  have i1 : Integrable (fun x => (derivative q).eval x * phi x) := gint_poly (derivative q)
  have i2 : Integrable (fun x => x * q.eval x * phi x) := gint_X q
  have h2 := integral_eq_zero_of_hasDerivAt_of_integrable hd (i1.sub i2) (gint_poly q)
  rw [integral_sub i1 i2] at h2
  linarith

lemma sign_parts (q : ℝ[X]) (s : ℝ) :
    Eg (fun x => Real.sign (x-s) * (X*q-derivative q).eval x) = 2 * phi s * q.eval s := by
  have i1 : Integrable (fun x => (derivative q).eval x * phi x) := gint_poly (derivative q)
  have i2 : Integrable (fun x => x * q.eval x * phi x) := gint_X q
  have e (x : ℝ) : (X*q-derivative q).eval x * phi x = x * q.eval x * phi x - (derivative q).eval x * phi x := by
    rw [eval_sub, eval_mul, eval_X, sub_mul]
  have h1 := parts_tail q s
  have h2 := parts_all q
  rw [Eg_sign, Eg]
  simp only [e]
  rw [integral_sub i2 i1, integral_sub i2.integrableOn i1.integrableOn]
  linarith

/-- The k-th Gaussian coefficient of the sign with threshold s. -/
def co (k : ℕ) (s : ℝ) := Eg (fun x => Real.sign (x-s) * (hp k).eval x)

lemma co_zero (s : ℝ) : co 0 s = -Q1 s := by simp [co, hp, sign_mean]

lemma co_succ (k : ℕ) (s : ℝ) : ((k:ℝ)+1) * co (k+1) s = 2 * phi s * (hp k).eval s := by
  rw [← sign_parts]
  have e : X * hp k - derivative (hp k) = C ((k:ℝ)+1) * hp (k+1) := by
    cases k with
    | zero => simp [hp]
    | succ k => rw [hp_deriv, ← hp_rec]; push_cast; ring_nf
  rw [e, co, Eg, Eg, ← integral_const_mul]
  congr 1; funext x
  simp only [eval_mul, eval_C]; ring

/-- Cumulative Gaussian weight through degree m. -/
def curve (m : ℕ) (s : ℝ) := ∑ k ∈ Finset.range (m+1), (k.factorial:ℝ) * co k s^2

def energy (m : ℕ) (s : ℝ) := ∑ j ∈ Finset.range m, (j.factorial:ℝ)/(j+1) * (hp j).eval s^2
def mix (m : ℕ) (s : ℝ) := ∑ j ∈ Finset.range m, (j.factorial:ℝ) * ((hp j).eval s * (hp (j+1)).eval s)

lemma curve_eq (m : ℕ) (s : ℝ) : curve m s = Q1 s^2 + (2*phi s)^2 * energy m s := by
  rw [curve, Finset.sum_range_succ', co_zero, energy, Finset.mul_sum, add_comm]
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, neg_sq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := co_succ j s
  have hj : ((j:ℝ)+1) ≠ 0 := by positivity
  rw [show co (j+1) s = 2*phi s*(hp j).eval s/((j:ℝ)+1) by rw [← h]; field_simp,
    Nat.factorial_succ]
  push_cast
  field_simp

lemma hp_step (j : ℕ) (s : ℝ) :
    s*(hp j).eval s - (derivative (hp j)).eval s = ((j:ℝ)+1)*(hp (j+1)).eval s := by
  cases j with
  | zero => simp [hp]
  | succ j =>
    have h := congrArg (eval s) (hp_rec j)
    simp only [eval_mul, eval_C, eval_sub, eval_X] at h
    rw [hp_deriv, ← h]; push_cast; ring

def gapf (m : ℕ) (s : ℝ) := Q1 s - 2*phi s*mix m s

lemma curve_deriv (m : ℕ) (s : ℝ) : HasDerivAt (curve m) (2*(2*phi s)*gapf m s) s := by
  rw [show curve m = fun s => Q1 s^2 + (2*phi s)^2 * energy m s from funext (curve_eq m)]
  have he : HasDerivAt (energy m) (∑ j ∈ Finset.range m,
      (j.factorial:ℝ)/(j+1) * (2*(hp j).eval s*(derivative (hp j)).eval s)) s := by
    unfold energy
    refine HasDerivAt.fun_sum fun j _ => ?_
    refine (((hp j).hasDerivAt s).pow 2 |>.const_mul ((j.factorial:ℝ)/(j+1))).congr_deriv ?_
    push_cast; ring
  refine (((Q1_deriv_phi s).pow 2).add ((((phi_deriv s).const_mul 2).pow 2).mul he)).congr_deriv ?_
  have hs : s * energy m s - (∑ j ∈ Finset.range m,
      (j.factorial:ℝ)/(j+1) * ((hp j).eval s*(derivative (hp j)).eval s)) = mix m s := by
    rw [energy, Finset.mul_sum, ← Finset.sum_sub_distrib, mix]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := hp_step j s
    have hj : ((j:ℝ)+1) ≠ 0 := by positivity
    field_simp
    linear_combination (hp j).eval s * h
  have hs' : (∑ j ∈ Finset.range m, (j.factorial:ℝ)/(j+1) * (2*(hp j).eval s*(derivative (hp j)).eval s)) =
      2*∑ j ∈ Finset.range m, (j.factorial:ℝ)/(j+1) * ((hp j).eval s*(derivative (hp j)).eval s) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs', gapf, ← hs]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
  ring

lemma mix_deriv (m : ℕ) (s : ℝ) : HasDerivAt (mix m)
    (s*mix m s + 1 - m.factorial*(hp m).eval s^2) s := by
  induction m with
  | zero =>
    rw [show mix 0 = fun _ => 0 from funext fun s => by simp [mix]]
    exact (hasDerivAt_const s (0:ℝ)).congr_deriv (by simp [hp])
  | succ m ih =>
    have e : mix (m+1) = fun s => mix m s + (m.factorial:ℝ)*((hp m).eval s*(hp (m+1)).eval s) := by
      funext s; rw [mix, Finset.sum_range_succ, mix]
    rw [e]
    refine (ih.add ((((hp m).hasDerivAt s).mul ((hp (m+1)).hasDerivAt s)).const_mul _)).congr_deriv ?_
    have h := hp_step m s
    rw [hp_deriv, Nat.factorial_succ]
    push_cast
    linear_combination -(m.factorial:ℝ) * (hp (m+1)).eval s * h

lemma gapf_deriv (m : ℕ) (s : ℝ) :
    HasDerivAt (gapf m) (2*phi s*(m.factorial*(hp m).eval s^2)) s := by
  refine ((Q1_deriv_phi s).sub (((phi_deriv s).const_mul 2).mul (mix_deriv m s))).congr_deriv ?_
  ring

lemma mix_zero (m : ℕ) : mix m 0 = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases Nat.even_or_odd j with h|h
  · rw [← coeff_zero_eq_eval_zero (hp (j+1)), hp_parity _ _ (by simpa using h.add_one)]; simp
  · rw [← coeff_zero_eq_eval_zero (hp j), hp_parity _ _ (by simpa using h)]; simp

lemma hp_ne (k : ℕ) : hp k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih => intro h; apply ih; rw [← hp_deriv, h, derivative_zero]

lemma gapf_pos (m : ℕ) {s : ℝ} (hs : 0 < s) : 0 < gapf m s := by
  have hm : StrictMonoOn (gapf m) (Icc 0 s) := by
    have hmono : MonotoneOn (gapf m) (Icc 0 s) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ => (gapf_deriv m x).continuousAt.continuousWithinAt)
        (fun x _ => (gapf_deriv m x).differentiableAt.differentiableWithinAt)
        (fun x _ => by rw [(gapf_deriv m x).deriv]; have := phi_pos x; positivity)
    intro x hx y hy hxy
    refine lt_of_le_of_ne (hmono hx hy hxy.le) fun he => ?_
    have hz : ∀ t ∈ Ioo x y, (hp m).eval t = 0 := by
      intro t ht
      have hc : gapf m =ᶠ[𝓝 t] fun _ => gapf m x := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with w hw
        have hw' : w ∈ Icc 0 s := ⟨hx.1.trans hw.1.le, hw.2.le.trans hy.2⟩
        exact le_antisymm ((hmono hw' hy hw.2.le).trans he.ge) (hmono hx hw' hw.1.le)
      have h := ((gapf_deriv m t).congr_of_eventuallyEq hc.symm).unique (hasDerivAt_const t _)
      have hp0 := phi_pos t
      have hf : (0:ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
      by_contra hne
      have : 0 < (hp m).eval t^2 := by positivity
      exact absurd h (by positivity)
    exact hp_ne m (Polynomial.eq_zero_of_infinite_isRoot _ ((Ioo_infinite hxy).mono hz))
  have h := hm (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
  rwa [show gapf m 0 = 0 by rw [gapf, Q1_zero, mix_zero]; ring] at h

lemma curve_mono (m : ℕ) : StrictMonoOn (curve m) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x _ => (curve_deriv m x).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]
  intro x hx
  rw [(curve_deriv m x).deriv]
  have := phi_pos x
  have := gapf_pos m hx
  positivity

lemma co_neg (k : ℕ) (s : ℝ) : co k (-s)^2 = co k s^2 := by
  have hq (x : ℝ) : (hp k).eval (-x) = (-1)^k * (hp k).eval x := by
    rw [eval_eq_sum_range, eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.even_or_odd (k+i) with h|h
    · have : (-1:ℝ)^i = (-1)^k := by
        rcases Nat.even_or_odd k with a|a
        · rw [a.neg_one_pow, ((Nat.even_add.mp h).mp a).neg_one_pow]
        · rw [a.neg_one_pow, (Nat.not_even_iff_odd.mp fun b => (Nat.not_even_iff_odd.mpr a) ((Nat.even_add.mp h).mpr b)).neg_one_pow]
      rw [neg_pow, this]; ring
    · rw [hp_parity k i h]; ring
  have e : co k (-s) = -(-1)^k * co k s := by
    rw [co, ← Eg_neg_arg, co, Eg, Eg, ← integral_const_mul]
    congr 1; funext x
    rw [hq, show -x - -s = -(x-s) by ring, Real.sign_neg]; ring
  rw [e, mul_pow, neg_sq, ← pow_mul, mul_comm k 2, pow_mul]; norm_num

lemma curve_abs (m : ℕ) (s : ℝ) : curve m |s| = curve m s := by
  rcases abs_choice s with h|h
  · rw [h]
  · rw [h]; exact Finset.sum_congr rfl fun k _ => by rw [co_neg]

/-- At a threshold away from zero the Gaussian excess is bounded below. -/
theorem curve_gap (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s : ℝ, η ≤ |s| → curve m 0 + γ ≤ curve m s := by
  refine ⟨curve m η - curve m 0, sub_pos.mpr (curve_mono m self_mem_Ici hη.le hη), fun s hs => ?_⟩
  rw [← curve_abs m s]
  linarith [(curve_mono m).monotoneOn hη.le (abs_nonneg s) hs]

#print axioms curve_gap
end
end Halfspace.Noise.Fix
