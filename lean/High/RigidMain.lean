import High.Skeleton
import High.RigidGauss
import High.RigidRegular

/-! All halfspaces: a bounded head, then the regular case. -/
namespace Halfspace.Noise
open Real Finset Filter Topology
noncomputable section
variable {n : ℕ}

lemma tail_le_one (m : ℕ) (f : Cube n → ℝ) (hf : ∀ x, |f x| ≤ 1) : tail m f ≤ 1 :=
  (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (energy_le_one f hf)

/-- A bound with the right order for every halfspace, small when the threshold is far. -/
lemma crude_tail (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s) {m : ℕ} (hm : 2 ≤ m)
    {w : ℝ} (hw : 0 < w) :
    √(m:ℝ) * tail m (fun x => Real.sign (lin a x - s)) ≤
      5 / 2 * ((if |s| ≤ w then 1 else 0) + 2 / w * √(dot a a) + 1 / √(m:ℝ)) := by
  set f := fun x => Real.sign (lin a x - s) with hf
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hr := sqrt_pos.mpr hm0
  set d := (√(m:ℝ))⁻¹ with hd
  have hd0 : 0 < d := inv_pos.mpr hr
  have hd2 : d ^ 2 = 1 / m := by rw [hd, inv_pow, sq_sqrt hm0.le, one_div]
  have hd1 : d ^ 2 ≤ 1 / 2 := by rw [hd2]; gcongr
  have h1 := mask_bound a s hs hd0 (by linarith)
  have h2 := rest_window a (maskDir a d) (maskDir_norm a hd0 (by linarith)) (-s) hw
  have h3 : restCorr a (maskDir a d) (-s) = dot (affineChow a s) (maskDir a d) := by
    rw [dot_comm]; unfold restCorr affineChow
    rw [← Ex_mul_lin]
    exact Ex_congr fun x => by rw [show -s + lin a x = lin a x - s by ring]
  rw [h3, abs_neg] at h2
  set R := (if |s| ≤ w then (1:ℝ) else 0) + 2 / w * √(dot a a)
  set r := 1 - 2 * d ^ 2 with hrd
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by nlinarith [sq_nonneg d]
  have hrm : r ^ m ≤ 1 / 5 := by
    have k1 : r ≤ exp (-2 * d ^ 2) := by linarith [add_one_le_exp (-2 * d ^ 2)]
    have k2 := pow_le_pow_left₀ hr0 k1 m
    rw [← exp_natCast_mul, hd2, show (m:ℝ) * (-2 * (1 / m)) = -2 by field_simp] at k2
    refine k2.trans ?_
    rw [exp_neg, ← one_div]
    gcongr
    linarith [quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  have h4 : 4 / 5 * tail m f ≤ 1 - stab r f := by
    have e : 1 - stab r f = ∑ A, (1 - r ^ A.card) * coeff f A ^ 2 := by
      simp only [sub_mul, one_mul, sum_sub_distrib]
      rw [energy_one f fun x => sign_sq (sub_ne_zero.mpr (hs x)), stab]
    rw [e, tail, mul_sum]
    refine (sum_le_sum fun A hA => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun A : Finset (Fin n) => m < A.card) _) fun A _ _ => mul_nonneg ?_ (sq_nonneg _))
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := pow_le_pow_of_le_one hr0 hr1 (mem_filter.mp hA).2.le
      linarith
    · linarith [pow_le_one₀ hr0 hr1 (n := A.card)]
  have h5 : tail m f ≤ 5 / 2 * (d * R + d ^ 2) := by
    have := mul_le_mul_of_nonneg_left h2 hd0.le
    linarith
  calc
    _ ≤ √(m:ℝ) * (5 / 2 * (d * R + d ^ 2)) := mul_le_mul_of_nonneg_left h5 hr.le
    _ = 5 / 2 * (√(m:ℝ) * d * (R + d)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hr.ne', one_mul, one_div]

/-- An eventual bound for the scaled tail, uniform over all halfspaces. -/
def TailBound (B : ℝ) : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ {n : ℕ} (a : Fin n → ℝ) (s : ℝ), (∀ x, lin a x ≠ s) →
    √(m:ℝ) * tail m (fun x => Real.sign (lin a x - s)) ≤ B

lemma tail_bound_start : TailBound 8 := by
  refine ⟨2, fun m hm n a s hs => ?_⟩
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hq := sqrt_nonneg (dot a a)
  have h := crude_tail a s hs hm (w := 2 * √(dot a a) + 1) (by positivity)
  have h1 : (if |s| ≤ 2 * √(dot a a) + 1 then (1:ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have h2 : 2 / (2 * √(dot a a) + 1) * √(dot a a) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  have h3 : 1 / √(m:ℝ) ≤ 1 := by
    rw [div_le_one (sqrt_pos.mpr (by linarith))]; exact one_le_sqrt.mpr (by linarith)
  linarith

/-- Fixing a head loses K/√m. -/
lemma head_scaled (H : Finset (Fin n)) (m : ℕ) (hH : H.card < m) (a : Fin n → ℝ) (s : ℝ) :
    √(m:ℝ) * tail m (fun x => Real.sign (lin a x - s)) ≤
      Ex (fun y => √((m - H.card : ℕ):ℝ) * tail (m - H.card)
        (fun x => Real.sign (lin (offHead H a) x - (s - lin (onHead H a) y)))) +
      H.card / √(m:ℝ) := by
  have h1 := tail_head H m (fun x => Real.sign (lin a x - s)) hH.le
  simp only [head_sign] at h1
  set k := m - H.card with hk
  have hm : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hr := sqrt_pos.mpr hm
  have h2 : √(m:ℝ) - √(k:ℝ) ≤ H.card / √(m:ℝ) := by
    rw [le_div_iff₀ hr]
    have e : (m:ℝ) = k + H.card := by exact_mod_cast (by omega : m = k + H.card)
    have h3 : √(k:ℝ) ≤ √(m:ℝ) := sqrt_le_sqrt (by exact_mod_cast (by omega : k ≤ m))
    nlinarith [mul_self_sqrt hm.le, mul_self_sqrt (show (0:ℝ) ≤ k by positivity),
      mul_le_mul_of_nonneg_left h3 (sqrt_nonneg (k:ℝ))]
  refine (mul_le_mul_of_nonneg_left h1 hr.le).trans ?_
  rw [← Ex_mul_left, ← Ex_const (n := n) (r := (H.card:ℝ) / √(m:ℝ)), ← Ex_add]
  refine Ex_mono fun y => ?_
  set T := tail k (fun x => Real.sign (lin (offHead H a) x - (s - lin (onHead H a) y)))
  have h4 : 0 ≤ T := tail_nonneg _ _
  have h5 : T ≤ 1 := tail_le_one _ _ fun x => abs_sign_le _
  have h6 : 0 ≤ (H.card:ℝ) / √(m:ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2 h4]

/-- window_half around any center. -/
lemma window_shift (h : Fin n → ℝ) (i : Fin n) (s : ℝ) {w : ℝ} (hw : w < |h i|) :
    Ex (fun x => if |s - lin h x| ≤ w then (1 : ℝ) else 0) ≤ 1 / 2 := by
  refine pair_mean i _ fun x => ?_
  have e : |h i * sg (x i)| = |h i| := by rw [abs_mul, abs_sg, mul_one]
  rw [lin_fl]
  split_ifs with h1 h2
  · exfalso
    have h3 := abs_sub (s - (lin h x - 2 * (h i * sg (x i)))) (s - lin h x)
    rw [show s - (lin h x - 2 * (h i * sg (x i))) - (s - lin h x) = 2 * (h i * sg (x i)) by ring,
      abs_mul, abs_two, e] at h3
    linarith
  all_goals norm_num

/-- Either a bounded head leaves a regular rest, or half of the general bound suffices. -/
theorem split_tail {B ε : ℝ} (hB : 0 ≤ B) (hb : TailBound B) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ {n : ℕ} (a : Fin n → ℝ) (s : ℝ), ∑ i, a i ^ 2 = 1 →
      (∀ x, lin a x ≠ s) →
      √(m:ℝ) * tail m (fun x => Real.sign (lin a x - s)) ≤ B / 2 + ε ∨
      ∃ H : Finset (Fin n), 2 * H.card ≤ m ∧ 0 < √(dot (offHead H a) (offHead H a)) ∧
        √(m:ℝ) * tail m (fun x => Real.sign (lin a x - s)) ≤
          Ex (fun y => radialSlope ((s - lin (onHead H a) y) / √(dot (offHead H a) (offHead H a))) *
            (2 / π) / √(1 + endLoss ((√(dot (offHead H a) (offHead H a)))⁻¹ • offHead H a)
              (√((m - H.card : ℕ):ℝ))⁻¹ / 200)) + ε := by
  obtain ⟨τ, hτ, hτ', m₁, hm₁, hreg⟩ := regular_tail (half_pos hε)
  obtain ⟨m₂, hb⟩ := hb
  have hη : 0 < (ε * τ / 40) ^ 2 := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hη (show 1 - τ ^ 2 < 1 by nlinarith)
  obtain ⟨N, hN⟩ := exists_nat_gt ((40 * ((k:ℝ) + 2) / ε) ^ 2)
  refine ⟨2 * (m₁ + m₂ + k + N + 4), fun m hm n a s ha hs => ?_⟩
  have hroot {j : ℕ} (hj : N ≤ j) (hj0 : 0 < j) : 1 / √(j:ℝ) ≤ ε / (40 * (k + 2)) := by
    have hj' : (0:ℝ) < j := by exact_mod_cast hj0
    have h : 40 * ((k:ℝ) + 2) / ε ≤ √(j:ℝ) :=
      le_sqrt_of_sq_le (hN.le.trans (by exact_mod_cast hj))
    rw [div_le_iff₀ hε] at h
    rw [div_le_div_iff₀ (sqrt_pos.mpr hj') (by positivity)]; linarith
  have hloss (H : Finset (Fin n)) (hH : H.card ≤ k + 1) : (H.card:ℝ) / √(m:ℝ) ≤ ε / 40 := by
    have h1 := hroot (j := m) (by omega) (by omega)
    have h2 : (H.card:ℝ) ≤ k + 2 := by
      have : (H.card:ℝ) ≤ ((k + 1 : ℕ):ℝ) := by exact_mod_cast hH
      push_cast at this; linarith
    calc
      _ = H.card * (1 / √(m:ℝ)) := by ring
      _ ≤ (k + 2) * (ε / (40 * (k + 2))) := by gcongr
      _ = _ := by field_simp
  have hstrict (H : Finset (Fin n)) (x y : Cube n) : lin (offHead H a) x ≠ s - lin (onHead H a) y := by
    have h := sub_ne_zero.mpr (hs (headMix H x y))
    rw [head_sign] at h
    exact sub_ne_zero.mp h
  -- a regular rest
  have regular (H : Finset (Fin n)) (hH : H.card ≤ k + 1)
      (hS : 0 < √(dot (offHead H a) (offHead H a)))
      (hr : ∀ i, |offHead H a i| ≤ τ * √(dot (offHead H a) (offHead H a))) :
      2 * H.card ≤ m ∧ 0 < √(dot (offHead H a) (offHead H a)) ∧
        √(m:ℝ) * tail m (fun x => Real.sign (lin a x - s)) ≤
          Ex (fun y => radialSlope ((s - lin (onHead H a) y) / √(dot (offHead H a) (offHead H a))) *
            (2 / π) / √(1 + endLoss ((√(dot (offHead H a) (offHead H a)))⁻¹ • offHead H a)
              (√((m - H.card : ℕ):ℝ))⁻¹ / 200)) + ε := by
    refine ⟨by omega, hS, (head_scaled H m (by omega) a s).trans ?_⟩
    set S := √(dot (offHead H a) (offHead H a)) with hSd
    have hu : ∑ i, (S⁻¹ • offHead H a) i ^ 2 = 1 := by
      rw [← dot_self_eq, dot_smul_left, dot_smul_right, ← mul_self_sqrt (dot_self_nonneg (offHead H a)),
        ← hSd]
      field_simp
    have hl (i : Fin n) : |(S⁻¹ • offHead H a) i| ≤ τ := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hS, inv_mul_le_iff₀ hS, mul_comm]
      exact hr i
    have key (y : Cube n) : √((m - H.card : ℕ):ℝ) * tail (m - H.card)
        (fun x => Real.sign (lin (offHead H a) x - (s - lin (onHead H a) y))) ≤
        radialSlope ((s - lin (onHead H a) y) / S) * (2 / π) /
          √(1 + endLoss (S⁻¹ • offHead H a) (√((m - H.card : ℕ):ℝ))⁻¹ / 200) + ε / 2 := by
      have e : (fun x => Real.sign (lin (offHead H a) x - (s - lin (onHead H a) y))) =
          fun x => Real.sign (lin (S⁻¹ • offHead H a) x - (s - lin (onHead H a) y) / S) := by
        funext x
        rw [← sign_smul (inv_pos.mpr hS), lin_smul]
        congr 1; ring
      rw [e]
      refine hreg _ (by omega) _ _ hu hl fun x h => hstrict H x y ?_
      rw [lin_smul] at h
      field_simp at h
      exact h
    have h1 := Ex_mono key
    rw [Ex_add, Ex_const] at h1
    linarith [hloss H hH]
  by_cases hall : ∀ i, |a i| ≤ τ
  · right
    refine ⟨∅, regular ∅ (by simp) ?_ ?_⟩
    all_goals
      have e : offHead ∅ a = a := by funext i; simp [offHead]
      rw [e, dot_self_eq, ha, sqrt_one]
    · exact one_pos
    · simpa using hall
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  obtain ⟨H, hiH, hH, ⟨hS, hr⟩ | hsmall⟩ := choose_head a ha i hτ hτ' k
  · exact Or.inr ⟨H, regular H hH hS hr⟩
  left
  refine (head_scaled H m (by omega) a s).trans ?_
  have hS : √(dot (offHead H a) (offHead H a)) ≤ ε * τ / 40 := by
    rw [← sqrt_sq (show 0 ≤ ε * τ / 40 by positivity)]
    exact sqrt_le_sqrt (hsmall.trans hk.le)
  have key (y : Cube n) : √((m - H.card : ℕ):ℝ) * tail (m - H.card)
      (fun x => Real.sign (lin (offHead H a) x - (s - lin (onHead H a) y))) ≤
      B * (if |s - lin (onHead H a) y| ≤ τ then 1 else 0) + ε / 2 := by
    split_ifs with h
    · linarith [hb (m - H.card) (by omega) (offHead H a) (s - lin (onHead H a) y) fun x => hstrict H x y]
    · have h1 := crude_tail (offHead H a) (s - lin (onHead H a) y) (fun x => hstrict H x y)
        (m := m - H.card) (by omega) hτ
      rw [ite_eq_right h] at h1
      have h2 : 2 / τ * √(dot (offHead H a) (offHead H a)) ≤ ε / 20 := by
        calc
          _ ≤ 2 / τ * (ε * τ / 40) := by gcongr
          _ = _ := by field_simp; norm_num
      have h3 := hroot (j := m - H.card) (by omega) (by omega)
      have h4 : ε / (40 * ((k:ℝ) + 2)) ≤ ε / 40 := by
        gcongr; nlinarith [show (0:ℝ) ≤ k by positivity]
      linarith
  have h1 := Ex_mono key
  rw [Ex_add, Ex_const, Ex_mul_left (r := B)] at h1
  have h2 := window_shift (onHead H a) i s (w := τ) (by simpa [onHead, hiH] using hi)
  have h3 := mul_le_mul_of_nonneg_left h2 hB
  have h4 := hloss H hH
  linarith

lemma slope_le (s : ℝ) : radialSlope s ≤ k0 := by
  unfold radialSlope
  exact mul_le_of_le_one_right k0_pos.le (exp_le_one_iff.mpr (by nlinarith [sq_nonneg s]))

lemma tail_bound_step {B ε : ℝ} (hB : 0 ≤ B) (hb : TailBound B) (hε : 0 < ε) :
    TailBound (max (k0 * (2 / π)) (B / 2) + ε) := by
  obtain ⟨m₀, h⟩ := split_tail hB hb hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((5 / 2 / ε) ^ 2)
  refine ⟨m₀ + N + 2, fun m hm n a s hs => ?_⟩
  have hK : 0 < k0 * (2 / π) := mul_pos k0_pos (by positivity)
  have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  by_cases h0 : a = 0
  · subst h0
    have hs0 : 0 < |s| := by
      have := hs (fun _ => true)
      rw [lin_zero] at this
      exact abs_pos.mpr this.symm
    have k := crude_tail (0 : Fin n → ℝ) s hs (m := m) (by omega) (half_pos hs0)
    rw [ite_eq_right (by linarith), dot_zero_left, sqrt_zero, mul_zero, add_zero, zero_add] at k
    have k2 : 5 / 2 / ε ≤ √(m:ℝ) :=
      le_sqrt_of_sq_le (hN.le.trans (by exact_mod_cast (by omega : N ≤ m)))
    rw [div_le_iff₀ hε] at k2
    have k3 : 5 / 2 * (1 / √(m:ℝ)) ≤ ε := by
      rw [mul_one_div, div_le_iff₀ (sqrt_pos.mpr hm')]; linarith
    linarith [le_max_left (k0 * (2 / π)) (B / 2)]
  have hS : 0 < √(dot a a) := sqrt_pos.mpr
    ((dot_self_nonneg a).lt_of_ne fun h => h0 ((dot_self_eq_zero a).mp h.symm))
  set S := √(dot a a) with hSd
  have hu : ∑ i, (S⁻¹ • a) i ^ 2 = 1 := by
    rw [← dot_self_eq, dot_smul_left, dot_smul_right, ← mul_self_sqrt (dot_self_nonneg a), ← hSd]
    field_simp
  have e : (fun x => Real.sign (lin a x - s)) = fun x => Real.sign (lin (S⁻¹ • a) x - s / S) := by
    funext x
    rw [← sign_smul (inv_pos.mpr hS), lin_smul]
    congr 1; ring
  rw [e]
  rcases h m (by omega) (S⁻¹ • a) (s / S) hu (fun x h => hs x (by
    rw [lin_smul] at h; field_simp at h; exact h)) with k | ⟨H, -, -, k⟩
  · linarith [le_max_right (k0 * (2 / π)) (B / 2)]
  · refine k.trans (add_le_add_left (((Ex_mono fun y => ?_).trans_eq
      (Ex_const (r := k0 * (2 / π)))).trans (le_max_left _ _)) ε)
    refine div_le_of_le_mul₀ (sqrt_nonneg _) hK.le ?_
    have k1 : 1 ≤ √(1 + endLoss ((√(dot (offHead H (S⁻¹ • a)) (offHead H (S⁻¹ • a))))⁻¹ •
        offHead H (S⁻¹ • a)) (√((m - H.card : ℕ):ℝ))⁻¹ / 200) := by
      refine one_le_sqrt.mpr (le_add_of_nonneg_right (div_nonneg ?_ (by norm_num)))
      exact sum_nonneg fun i _ => by positivity
    calc
      _ ≤ k0 * (2 / π) * 1 := by rw [mul_one]; gcongr; exact slope_le _
      _ ≤ _ := mul_le_mul_of_nonneg_left k1 hK.le

/-- The sharp constant, uniformly over all halfspaces and thresholds. -/
theorem sharp_tail {ε : ℝ} (hε : 0 < ε) : TailBound (k0 * (2 / π) + ε) := by
  have hK : 0 < k0 * (2 / π) := mul_pos k0_pos (by positivity)
  have mono {B C : ℝ} (h : B ≤ C) (hb : TailBound B) : TailBound C := by
    obtain ⟨m, hb⟩ := hb
    exact ⟨m, fun k hk n a s hs => (hb k hk a s hs).trans h⟩
  have h (k : ℕ) : TailBound (k0 * (2 / π) + ε / 2 + 8 / 2 ^ k) := by
    induction k with
    | zero => exact mono (by rw [pow_zero]; linarith) tail_bound_start
    | succ k ih =>
      refine mono ?_ (tail_bound_step (by positivity) ih (show 0 < ε / 4 by positivity))
      have hp : (0:ℝ) < 8 / 2 ^ (k + 1) := by positivity
      have e : (8:ℝ) / 2 ^ k = 2 * (8 / 2 ^ (k + 1)) := by rw [pow_succ]; field_simp
      rw [← le_sub_iff_add_le, e]
      exact max_le (by linarith) (by linarith)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 16 by positivity) (show (1/2:ℝ) < 1 by norm_num)
  refine mono ?_ (h k)
  have e : (8:ℝ) / 2 ^ k = 8 * (1 / 2) ^ k := by rw [div_pow, one_pow]; ring
  rw [e]; linarith

#print axioms sharp_tail
end
end Halfspace.Noise
