import High.Sharp
import Mathlib.Analysis.Real.Pi.Wallis

/-! The Gaussian tail from below: 1 - H m ≥ κK/√(m+2). -/
namespace Halfspace.Noise
open Real Finset Filter Topology
noncomputable section

/-- The central binomial coefficient over 4^j. -/
def cb (j : ℕ) : ℝ := ((2*j).choose j : ℝ) / 4^j

lemma cb_pos (j : ℕ) : 0 < cb j := by
  unfold cb
  have : 0 < (2*j).choose j := Nat.choose_pos (by omega)
  positivity

lemma cb_succ (j : ℕ) : (2*(j:ℝ)+2) * cb (j+1) = (2*(j:ℝ)+1) * cb j := by
  have h := Nat.succ_mul_centralBinom_succ j
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((j:ℝ)+1) * ((2*(j+1)).choose (j+1) : ℝ) = 2*(2*j+1) * ((2*j).choose j : ℝ) := by
    exact_mod_cast h
  unfold cb
  rw [pow_succ]
  field_simp
  linarith

lemma cb_wallis (k : ℕ) : Real.Wallis.W k * (cb k ^ 2 * (2*(k:ℝ)+1)) = 1 := by
  induction k with
  | zero => simp [Real.Wallis.W, cb]
  | succ k ih =>
    rw [Real.Wallis.W_succ]
    have h := cb_succ k
    have h1 : cb (k+1) = (2*(k:ℝ)+1) * cb k / (2*k+2) := by
      rw [eq_div_iff (by positivity)]; linarith
    rw [h1]
    refine Eq.trans ?_ ih
    push_cast
    field_simp
    ring

lemma cb_lower (k : ℕ) : k0 / √(2*(k:ℝ)+1) ≤ cb k := by
  have h := cb_wallis k
  have hW := Real.Wallis.W_le k
  have hc := cb_pos k
  rw [k0, ← sqrt_div (by positivity)]
  refine sqrt_le_iff.mpr ⟨hc.le, ?_⟩
  rw [div_le_iff₀ (by positivity), div_le_iff₀ pi_pos]
  nlinarith [mul_le_mul_of_nonneg_right hW (show 0 ≤ cb k ^ 2 * (2*(k:ℝ)+1) by positivity)]

lemma cb_zero : Tendsto cb atTop (𝓝 0) := by
  have h (k : ℕ) (hk : 0 < k) : cb k ≤ √(2 / (k:ℝ)) := by
    have h := cb_wallis k
    have hW := Real.Wallis.le_W k
    have hc := cb_pos k
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have h1 : 1/2 ≤ Real.Wallis.W k := by
      refine le_trans ?_ hW
      rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [pi_gt_three, mul_nonneg hk'.le (sub_nonneg.mpr pi_gt_three.le)]
    have h2 : 1/2 * (cb k ^ 2 * (2*(k:ℝ)+1)) ≤ 1 := by
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq h
    refine le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hk']
    nlinarith [sq_nonneg (cb k)]
  have h0 : Tendsto (fun k : ℕ => √(2 / (k:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).sqrt
  exact squeeze_zero' (Eventually.of_forall fun k => (cb_pos k).le)
    ((eventually_gt_atTop 0).mono h) h0

/-- Derivative of the truncated secant series times the cosine. -/
lemma cb_deriv (J : ℕ) (t : ℝ) :
    HasDerivAt (fun t => cos t * ∑ j ∈ range J, cb j * sin t ^ (2*j))
      (-(2*(J:ℝ) * cb J * sin t ^ (2*J-1))) t := by
  induction J with
  | zero => simpa using hasDerivAt_const t (0:ℝ)
  | succ J ih =>
    have h := ih.add (((hasDerivAt_cos t).mul ((hasDerivAt_sin t).pow (2*J))).const_mul (cb J))
    convert h using 1
    · funext t
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, sum_range_succ]
      ring
    · have h2 := cb_succ J
      have h3 := sin_sq_add_cos_sq t
      rw [show 2*(J+1)-1 = 2*J+1 by omega]
      push_cast
      have e : (2*((J:ℝ)+1) * cb (J+1)) = (2*(J:ℝ)+1) * cb J := by linarith
      rw [e]
      rcases Nat.eq_zero_or_pos J with rfl | hJ
      · simp
      obtain ⟨i, rfl⟩ : ∃ i, J = i+1 := ⟨J-1, by omega⟩
      rw [show 2*(i+1)-1 = 2*i+1 by omega]
      have h4 : cos t * cos t = 1 - sin t ^ 2 := by nlinarith
      simp only [Pi.pow_apply]
      push_cast
      linear_combination (-(cb (i+1) * (2*((i:ℝ)+1)) * sin t ^ (2*i+1))) * h4

lemma cb_sum_le (J : ℕ) : ∑ j ∈ range J, cb j / (2*(j:ℝ)+1) ≤ π / 2 := by
  have hs (t : ℝ) (ht : t ∈ Set.Icc 0 (π/2)) : 0 ≤ sin t :=
    sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
  have h1 : AntitoneOn (fun t => cos t * ∑ j ∈ range J, cb j * sin t ^ (2*j)) (Set.Icc 0 (π/2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t _ => (cb_deriv J t).continuousAt.continuousWithinAt)
      (fun t _ => (cb_deriv J t).hasDerivWithinAt) fun t ht => ?_
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) (cb_pos J).le)
      (pow_nonneg (hs t (interior_subset ht)) _))
  have h2 (t : ℝ) (ht : t ∈ Set.Icc 0 (π/2)) : cos t * ∑ j ∈ range J, cb j * sin t ^ (2*j) ≤ 1 := by
    refine (h1 ⟨le_rfl, by positivity⟩ ht ht.1).trans ?_
    simp only [cos_zero, sin_zero, one_mul]
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simp
    · rw [sum_eq_single 0 (fun j _ hj => by rw [zero_pow (by omega), mul_zero])
        (fun h => absurd (mem_range.mpr hJ) h)]
      simp [cb]
  have hd (t : ℝ) : HasDerivAt (fun t => t - ∑ j ∈ range J, cb j / (2*(j:ℝ)+1) * sin t ^ (2*j+1))
      (1 - cos t * ∑ j ∈ range J, cb j * sin t ^ (2*j)) t := by
    refine (hasDerivAt_id t).sub ?_
    rw [mul_sum]
    refine HasDerivAt.fun_sum fun j _ => ?_
    convert ((hasDerivAt_sin t).pow (2*j+1)).const_mul (cb j / (2*(j:ℝ)+1)) using 1
    push_cast
    field_simp
  have h3 : MonotoneOn (fun t => t - ∑ j ∈ range J, cb j / (2*(j:ℝ)+1) * sin t ^ (2*j+1))
      (Set.Icc 0 (π/2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) fun t ht => ?_
    linarith [h2 t (interior_subset ht)]
  have h4 := h3 ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (show (0:ℝ) ≤ π/2 by positivity)
  simpa using h4

lemma cb_sum_add_le (J : ℕ) : ∑ j ∈ range J, cb j / (2*(j:ℝ)+1) + cb J ≤ π / 2 := by
  have hm : Monotone fun J => ∑ j ∈ range J, cb j / (2*(j:ℝ)+1) + cb J := by
    refine monotone_nat_of_le_succ fun J => ?_
    rw [sum_range_succ]
    have h := cb_succ J
    have hc := cb_pos J
    have h1 : cb (J+1) = cb J - cb J / (2*(J:ℝ)+2) := by
      field_simp; linarith
    have h2 : cb J / (2*(J:ℝ)+2) ≤ cb J / (2*(J:ℝ)+1) := by gcongr; norm_num
    rw [h1]; linarith
  have h : Tendsto (fun N => π/2 + cb N) atTop (𝓝 (π/2)) := by simpa using cb_zero.const_add (π/2)
  exact ge_of_tendsto h ((eventually_ge_atTop J).mono fun N hN =>
    (hm hN).trans (by dsimp only; linarith [cb_sum_le N]))

theorem gauss_tail {m : ℕ} (ho : Odd m) : k0 * (2/π) / √((m:ℝ)+2) ≤ 1 - Cutoff.H m := by
  obtain ⟨k, rfl⟩ := ho
  have e : Cutoff.H (2*k+1) = 2/π * ∑ j ∈ range (k+1), cb j / (2*(j:ℝ)+1) := by
    unfold Cutoff.H
    congr 1
    have hr : (range (2*k+1+1)).filter (fun j => 2*j+1 ≤ 2*k+1) = range (k+1) := by
      ext j; simp only [mem_filter, mem_range]; omega
    rw [hr]
    exact sum_congr rfl fun j _ => by unfold cb; rw [div_div]
  have h1 := cb_sum_add_le (k+1)
  have h2 := cb_lower (k+1)
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2/π by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2/π by positivity)
  rw [show 2/π * (π/2) = 1 by field_simp, mul_add] at h3
  rw [e]
  have e2 : k0 * (2/π) / √(((2*k+1 : ℕ):ℝ)+2) = 2/π * (k0 / √(2*((k+1:ℕ):ℝ)+1)) := by
    push_cast
    rw [show 2*(k:ℝ)+1+2 = 2*(k+1)+1 by ring]
    ring
  rw [e2]
  linarith

#print axioms gauss_tail
end
end Halfspace.Noise
