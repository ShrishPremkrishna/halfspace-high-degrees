import High.Sharp
import Noise.SmoothTransfer

/-! Full norms of g(S) and g(N) differ by O(b β): the transform of g² - 1 is
O(b) and lives on |b t| ≤ 1/50, where the two characteristic functions agree
up to β t⁴ times a Gaussian. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory
open Smoothing (cut spec F)
noncomputable section
variable {n : ℕ → ℕ}

/-- Mean of g(N/b)² for a standard normal N. -/
def fullG (b : ℝ) := F b 1 0 0

lemma quartic_int : IntegrableOn (fun t : ℝ => t^4 * exp (-t^2/16)) (Set.Ioi 0) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1/16) (by norm_num) (s := 4) (by norm_num))
  refine (h.congr (Eventually.of_forall fun t => ?_)).integrableOn
  simp only
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, rpow_natCast]
  congr 2; ring

lemma spec_le {C b : ℝ} (hC : (∫ u : ℝ, |Smoothing.slice b 0 u|) ≤ C * (b + |(0:ℝ)|))
    (hi : Integrable (Smoothing.slice b 0)) (t : ℝ) : |spec b 0 t| ≤ C * b := by
  rw [abs_zero, add_zero] at hC
  refine le_trans ?_ hC
  unfold spec Smoothing.cosine
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hi.abs ?_)
  filter_upwards with x
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem full_norm : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ → ℕ} (s : SharpSeq n), ∀ᶠ j in atTop,
    |Ex (fun x => s.smooth cut j x ^ 2) - fullG (s.b j)| ≤ C * (s.b j * s.β j) := by
  obtain ⟨C, hC, hs⟩ := Smoothing.slice_bounds.loss
  let J := ∫ t in Set.Ioi (0:ℝ), t^4 * exp (-t^2/16)
  have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
  refine ⟨1/π * (C * (2 * exp 1) * J) + 1, by positivity, fun {n} s => ?_⟩
  filter_upwards [s.ell_zero.eventually_le_const (show (0:ℝ) < 1/8 by norm_num)] with j hl
  have hb := s.b_pos j
  have hβ : 0 ≤ s.β j := sum_nonneg fun _ _ => by positivity
  let I : Cube (n j) := fun _ => false
  have hI : Smoothing.unflipped (s.a j) I = s.a j := by
    funext i; simp [Smoothing.unflipped, I]
  have hq : Smoothing.q (s.a j) I = 0 := by
    have h := Smoothing.unflipped_variance (s.a j) I
    rw [hI] at h; linarith
  have e := Smoothing.transfer_eq (s.a j) I hb one_pos 0 0
  rw [zero_div, zero_mul, sub_zero, hI] at e
  have hc : Smoothing.conditional (s.a j) I (s.b j) 0 = Ex (fun x => s.smooth cut j x ^ 2) := by
    unfold Smoothing.conditional
    rw [hI]
    refine Ex_congr fun x => ?_
    simp only [Smoothing.pair, add_zero, sub_zero, ← pow_two]
    rfl
  rw [hc] at e
  change _ - fullG _ = _ at e
  rw [e, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/π)]
  have hp (t : ℝ) : |spec (s.b j) 0 t *
      (Smoothing.cf (s.a j) t - Smoothing.linCF 1 0 t)| ≤
      C * s.b j * (2 * exp 1 * s.β j) * (t^4 * exp (-t^2/16)) := by
    by_cases ht : s.b j * |t| ≤ 1/50
    · have h := Smoothing.transfer_bound (s.a j) (s.unit j) I (by rw [hq]; norm_num)
        (d := 0) (by norm_num) (by linarith [s.small_mass j]) ht
      rw [hq, hI] at h
      norm_num at h
      rw [abs_mul, mul_assoc (C * s.b j)]
      refine mul_le_mul (spec_le (hs _ hb 0).2 (hs _ hb 0).1 t) ?_ (abs_nonneg _) (by positivity)
      exact h
    · rw [(Smoothing.spec_band hb 0).support t (not_le.mp ht), zero_mul, abs_zero]
      positivity
  have hi := abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _)
    (quartic_int.const_mul (C * s.b j * (2 * exp 1 * s.β j)))
    (Eventually.of_forall hp) : _ ≤ ∫ t in Set.Ioi (0:ℝ), _)
  rw [integral_const_mul] at hi
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
  have : 0 ≤ s.b j * s.β j := by positivity
  change 1/π * (C * s.b j * (2 * exp 1 * s.β j) * J) ≤ _
  linarith

#print axioms full_norm
end
end Halfspace.Noise
