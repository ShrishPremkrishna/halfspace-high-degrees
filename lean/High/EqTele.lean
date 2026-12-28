import High.EqGauss

/-! One bit at a time: the cube product minus the Gaussian one is a sum of
one-factor differences times mixed products. -/
namespace Halfspace.Noise
open Real Finset MeasureTheory Halfspace.Noise.Circle
noncomputable section
variable {N : ℕ}

def before (i : Fin N) : Finset (Fin N) := univ.filter (· < i)
def after (a : Fin N → ℝ) (i : Fin N) : ℝ := ∑ j with i < j, a j^2
/-- The other factors: bits before i, Gaussians after it. -/
def rest (a : Fin N → ℝ) (i : Fin N) (z : ℝ × ℝ) : ℂ → ℂ :=
  Circle.Q a (before i) (after a i) (after a i) z.1 z.2
def bitD (a : ℝ) (z : ℝ × ℝ) (w : ℂ) : ℂ := A (a*z.1) (a*z.2) w - B (a^2) (a^2) z.1 z.2 w
def delta (a : Fin N → ℝ) (i : Fin N) (z : ℝ × ℝ) (w : ℂ) : ℂ := bitD (a i) z w * rest a i z w

lemma after_nonneg (a : Fin N → ℝ) (i : Fin N) : 0 ≤ after a i := sum_nonneg fun _ _ => sq_nonneg _

lemma split_mass (a : Fin N → ℝ) (i : Fin N) :
    after a i + ∑ j ∈ before i, a j^2 = (∑ j, a j^2) - a i^2 := by
  have h := sum_filter_add_sum_filter_not univ (fun j => j < i) (fun j => a j^2)
  have h' := sum_filter_add_sum_filter_not (univ.filter fun j => ¬ j < i) (fun j => i < j)
    (fun j => a j^2)
  rw [filter_filter, filter_filter,
    show (univ.filter fun j => ¬ j < i ∧ i < j) = univ.filter fun j => i < j by
      ext j; simp only [mem_filter, mem_univ, true_and]; exact ⟨And.right, fun h => ⟨h.asymm, h⟩⟩,
    show (univ.filter fun j => ¬ j < i ∧ ¬ i < j) = {i} by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => le_antisymm (not_lt.mp h.2) (not_lt.mp h.1), fun h => by simp [h]⟩,
    sum_singleton] at h'
  unfold after before
  linarith

lemma prod_B (s : Finset (Fin N)) (a : Fin N → ℝ) (t u : ℝ) (w : ℂ) :
    ∏ i ∈ s, B (a i^2) (a i^2) t u w = B (∑ i ∈ s, a i^2) (∑ i ∈ s, a i^2) t u w := by
  unfold B
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [sum_add_distrib, ← mul_sum]
  congr 1
  · rw [← sum_neg_distrib, sum_mul, sum_div]
  · rw [sum_mul, sum_mul]

theorem telescope (a : Fin N → ℝ) (ha : ∑ i, a i^2 = 1) (z : ℝ × ℝ) (w : ℂ) :
    cubeF a z w = gaussF z w + ∑ i, delta a i z w := by
  have h := prod_add_ordered univ (fun i => B (a i^2) (a i^2) z.1 z.2 w) (fun i => bitD (a i) z w)
  have e (i : Fin N) : B (a i^2) (a i^2) z.1 z.2 w + bitD (a i) z w = A (a i*z.1) (a i*z.2) w := by
    rw [bitD]; ring
  simp only [e] at h
  rw [cubeF, h, prod_B, ha, gaussF]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [prod_B, delta, rest, Circle.Q, before, after]; ring

lemma diff_bitD (a : ℝ) (z : ℝ × ℝ) : Differentiable ℂ (bitD a z) := by
  unfold bitD A B; fun_prop
lemma diff_rest (a : Fin N → ℝ) (i : Fin N) (z : ℝ × ℝ) : Differentiable ℂ (rest a i z) :=
  diffQ _ _ _ _ _ _
lemma diff_delta (a : Fin N → ℝ) (i : Fin N) (z : ℝ × ℝ) : Differentiable ℂ (delta a i z) :=
  (diff_bitD _ _).mul (diff_rest _ _ _)
lemma diff_gauss (z : ℝ × ℝ) : Differentiable ℂ (gaussF z) := by unfold gaussF B; fun_prop

lemma cont_Q (a : Fin N → ℝ) (I : Finset (Fin N)) (p l : ℝ) :
    Continuous (Function.uncurry fun z : ℝ × ℝ => Circle.Q a I p l z.1 z.2) := by
  unfold Function.uncurry Circle.Q B A; fun_prop
lemma cont_bitD (a : ℝ) : Continuous (Function.uncurry (bitD a)) := by
  unfold Function.uncurry bitD B A; fun_prop
lemma cont_delta (a : Fin N → ℝ) (i : Fin N) : Continuous (Function.uncurry (delta a i)) :=
  (cont_bitD _).mul (cont_Q _ _ _ _)

lemma tail_telescope (a : Fin N → ℝ) (ha : ∑ i, a i^2 = 1) (z : ℝ × ℝ) (m : ℕ) :
    oddTail m (cubeF a z) = oddTail m (gaussF z) + ∑ i, oddTail m (delta a i z) := by
  rw [show cubeF a z = fun w => gaussF z w + ∑ i, delta a i z w from funext (telescope a ha z),
    oddTail_add m (diff_gauss z) (Differentiable.fun_sum fun i _ => diff_delta a i z),
    oddTail_sum _ m fun i _ => diff_delta a i z]

/-- The exact comparison: full norms, minus the replacements in the tail. -/
theorem comparison (a : Fin N → ℝ) (ha : ∑ i, a i^2 = 1) (m : ℕ) (q : EndCut) {b : ℝ} (hb : 0 < b)
    (hi : ∀ i, IntegrableOn (fun z => WW q b z * (oddTail m (delta a i z)).re) Quad) :
    cMass m (fun x => q.g (lin a x/b)) = (∑ k ∈ range (m+1) with Odd k, gc q b k^2 / k.factorial) +
      (Ex (fun x => q.g (lin a x/b)^2) - ∫ x, q.g (x/b)^2 * gd 0 x) -
      ∑ i, QI q b (fun z => (oddTail m (delta a i z)).re) := by
  rw [cube_rep a m q hb, ← gauss_rep q hb, cube_full a q hb, gauss_full q hb]
  have h1 := cube_full_int a q hb
  have h2 := gauss_full_int q hb
  have h3 := gauss_int q hb m
  have h12 : IntegrableOn (fun z => WW q b z * (oddPart (cubeF a z)).re -
      WW q b z * (oddPart (gaussF z)).re) Quad := h1.sub h2
  have h123 : IntegrableOn (fun z => WW q b z * (low m (gaussF z)).re +
      (WW q b z * (oddPart (cubeF a z)).re - WW q b z * (oddPart (gaussF z)).re)) Quad := h3.add h12
  have hS : IntegrableOn (fun z => ∑ i, WW q b z * (oddTail m (delta a i z)).re) Quad :=
    integrable_finsetSum _ fun i _ => hi i
  have e : (∫ z in Quad, WW q b z * (low m (cubeF a z)).re) =
      ((∫ z in Quad, WW q b z * (low m (gaussF z)).re) +
        ((∫ z in Quad, WW q b z * (oddPart (cubeF a z)).re) -
          ∫ z in Quad, WW q b z * (oddPart (gaussF z)).re)) -
      ∑ i, ∫ z in Quad, WW q b z * (oddTail m (delta a i z)).re := by
    rw [← integral_finsetSum _ fun i _ => hi i, ← integral_sub h1 h2, ← integral_add h3 h12,
      ← integral_sub h123 hS]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only
    rw [low_eq, low_eq, tail_telescope a ha z m]
    simp only [Complex.sub_re, Complex.add_re, Complex.re_sum, ← mul_sum]
    ring
  unfold QI
  rw [e, ← mul_sum]; ring

#print axioms comparison
end
end Halfspace.Noise
