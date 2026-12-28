import High.Multipliers

/-! Ordinary, alternating and odd tails. The ordinary tail telescopes
exactly. The alternating one retains a factor (z−1)/(z+1). -/
namespace Halfspace.Noise.Circle
open Real Finset Filter Metric
noncomputable section

def oddTail (m : ℕ) (F : ℂ → ℂ) := (tail m 1 F - tail m (-1) F)/2

def step (F : ℂ → ℂ) (w : ℂ) := (w-1)*F w

lemma step_diff {F : ℂ → ℂ} (hf : Differentiable ℂ F) : Differentiable ℂ (step F) :=
  (differentiable_id.sub_const _).mul hf

lemma ordinary_step (m : ℕ) {F : ℂ → ℂ} (hf : Differentiable ℂ F) :
    tail m 1 (step F) = term m F := by
  have h : (0:ℝ) < 2 := by norm_num
  rw [tail_circle h m norm_one (by norm_num) (step_diff hf),
    ite_eq_right (by norm_num : ¬ (2:ℝ) < 1), zero_add, one_pow, one_mul, ← capture_eq h m hf]
  unfold capture
  congr 1
  refine circleIntegral.integral_congr h.le fun w hw => ?_
  have hw1 : w ≠ 1 := by
    intro e
    simp [e] at hw
  change ((w-1)*F w/(w-1))/w^(m+1) = F w/w^(m+1)
  rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hw1)]

lemma tail_identity {m : ℕ} (hm : Odd m) {R : ℝ} (hR : 0 < R) (hne : R ≠ 1)
    {F : ℂ → ℂ} (hf : Differentiable ℂ F) :
    oddTail m (step F) = term m F / 2 + (if R < 1 then F (-1) else 0) -
      capture R m (fun w => (w-1)/(w-(-1))*F w) / 2 := by
  rw [oddTail, ordinary_step m hf, tail_circle hR m (show ‖(-1:ℂ)‖ = 1 by simp)
    hne (step_diff hf),pow_succ,hm.neg_one_pow]
  have e : (fun w => step F w / (w-(-1))) = (fun w : ℂ => (w-1)/(w-(-1))*F w) := by
    funext w; rw [step,div_mul_eq_mul_div]
  rw [e]; unfold step
  split <;> ring

lemma diffQ {N : ℕ} (a : Fin N → ℝ) (I : Finset (Fin N)) (p l t u : ℝ) :
    Differentiable ℂ (Q a I p l t u) := by
  unfold Q B A
  fun_prop

lemma residue {v : ℝ} (hv : 1 ≤ v) (e : ℝ) : rad v e < 1 ↔ e < 0 := by
  unfold rad shift
  have h : 0 < v := by linarith
  rw [exp_lt_one_iff]
  have hp : 0 < 1/(2*v) := by positivity
  split <;> constructor <;> intro h' <;> linarith

variable {n : ℕ → ℕ} (s : SharpSeq n)

theorem parity_bound :
    ∀ᶠ j in atTop, ∀ (I : Finset (Fin (n j))) (p l t u : ℝ),
    0 ≤ p → p ≤ l → 1-3*s.h j^2 ≤ p + ∑ i ∈ I, s.a j i ^ 2 →
    l + ∑ i ∈ I, s.a j i ^ 2 ≤ 1 →
    0 ≤ t → 0 ≤ u → s.b j*t ≤ 1/2 → s.b j*u ≤ 1/2 →
    ∀ m : ℕ, Odd m →
      let e := (m:ℝ)-mean (s.a j) I l t
      let F := Q (s.a j) I p l t u
      ‖oddTail m (step F) - term m F / 2 - (if e < 0 then F (-1) else 0)‖ ≤
        8 * angularMass * E t u e / (T t u)^2 := by
  filter_upwards [extract_bound s] with j h I p l t u hp hl h0 h1 ht hu hb hb' m hm e F
  have hT : 1 ≤ T t u := by unfold T; linarith
  have ha := h I p l t u hp hl h0 h1 ht hu hb hb' m (fun w => (w-1)/(w-(-1)))
    (16/T t u) (by positivity) (fun θ _ => multiplier hT e θ)
  let R := rad (T t u) e
  have hr : 0 < R := exp_pos _
  let D := capture R m (fun w => (w-1)/(w-(-1))*F w)
  have he : (R < 1) = (e < 0) := propext (residue hT e)
  rw [tail_identity hm hr (rad_ne hT e) (diffQ _ _ _ _ _ _)]
  simp only [he]
  change ‖term m F / 2 + _ - D / 2 - _ - _‖ ≤ _
  rw [show term m F / 2 + (if e < 0 then F (-1) else 0) - D / 2 - term m F / 2 -
    (if e < 0 then F (-1) else 0) = -(D/2) by ring, norm_neg,norm_div,Complex.norm_two]
  refine (div_le_div_of_nonneg_right ha (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold e; ring

#print axioms ordinary_step
#print axioms parity_bound
end
end Halfspace.Noise.Circle
