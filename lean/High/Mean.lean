import High.Window

/-! Difference quotients of the diagonal mean. The identity for the
difference of two squared sines controls all spacings at once. -/
namespace Halfspace.Noise.Circle
open Real Finset Filter Topology
noncomputable section

lemma sine_error {d a t : ℝ} (hd : 0 < d) (ht : |d*t| ≤ 16) :
    |sin (a*t)-a*t| ≤ 256 * min 1 (a^2/d^2) * |a*t| := by
  rcases min_choice (1:ℝ) (a^2/d^2) with h|h <;> rw [h]
  · linarith only [abs_sub (sin (a*t)) (a*t),abs_sin_le_abs (x := a*t),abs_nonneg (a*t)]
  have e : |a*t|^2 ≤ 256 * (a^2/d^2) := by
    have k := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at k ⊢
    field_simp
    linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg a)]
  refine (abs_sin_sub_le (a*t)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right e (abs_nonneg (a*t)),pow_nonneg (abs_nonneg (a*t)) 3]

lemma sine_diff (x y : ℝ) : sin x ^ 2 - sin y ^ 2 = sin (x+y)*sin (x-y) := by
  rw [sin_add,sin_sub]
  linear_combination sin y^2 * sin_sq_add_cos_sq x - sin x^2 * sin_sq_add_cos_sq y

lemma mean_bit {d t u : ℝ} (hd : 0 < d) (ht : |d*t| ≤ 8) (hu : |d*u| ≤ 8) (a : ℝ) :
    |sin (a*t)^2 - sin (a*u)^2 - a^2*(t^2-u^2)| ≤
      512 * (a^2*min 1 (a^2/d^2)) * |t^2-u^2| := by
  let x := a*(t+u)
  let y := a*(t-u)
  have ex : |sin x-x| ≤ 256 * min 1 (a^2/d^2) * |x| :=
    sine_error hd (by rw [mul_add]; linarith only [abs_add_le (d*t) (d*u),ht,hu])
  have ey : |sin y-y| ≤ 256 * min 1 (a^2/d^2) * |y| :=
    sine_error hd (by rw [mul_sub]; linarith only [abs_sub (d*t) (d*u),ht,hu])
  have e : x*y = a^2*(t^2-u^2) := by unfold x y; ring
  rw [sine_diff, ← mul_add,← mul_sub,← e]
  change |sin x*sin y-x*y| ≤ _
  rw [show sin x*sin y-x*y = (sin x-x)*sin y + x*(sin y-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul x]
  have b : |x| * |y| = a^2 * |t^2-u^2| := by
    rw [← abs_mul,e,abs_mul,abs_of_nonneg (sq_nonneg a)]
  have h := mul_le_mul ex (abs_sin_le_abs (x := y)) (abs_nonneg _) (by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left ey (abs_nonneg x),
    congrArg (fun z => min 1 (a^2/d^2) * z) b]

variable {n : ℕ → ℕ} {s : SharpSeq n}
namespace Hybrid
variable (g : Hybrid s)

def error (s : SharpSeq n) (j : ℕ) := 3*s.h j^2 + 512*s.ell j

lemma error_zero (s : SharpSeq n) : Tendsto (error s) atTop (𝓝 0) := by
  unfold error
  simpa using ((s.h_zero.pow 2).const_mul 3).add (s.ell_zero.const_mul 512)

lemma mean_diff (j : ℕ) {t u : ℝ} (ht : |s.d j*t| ≤ 8) (hu : |s.d j*u| ≤ 8) :
    |g.μ j t - g.μ j u - (t^2-u^2)| ≤ error s j * |t^2-u^2| := by
  let D := t^2-u^2
  let f := fun i => sin (s.a j i*t)^2 - sin (s.a j i*u)^2 - (s.a j i)^2*D
  let v := variance (s.a j) (g.I j) (g.l j)
  have h : |∑ i ∈ g.I j, f i| ≤ 512*s.ell j * |D| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i _ => mean_bit (s.d_pos j) ht hu (s.a j i)).trans ?_
    rw [← sum_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
      (by norm_num)) (abs_nonneg _)
  have hv : |v-1| ≤ 3*s.h j^2 := by
    have h0 : 1-3*s.h j^2 ≤ v := (g.lower j).trans (add_le_add (g.order j) le_rfl)
    have h1 : v ≤ 1 := g.upper j
    rw [abs_of_nonpos (by linarith)]
    linarith
  have e : g.μ j t - g.μ j u - (t^2-u^2) = (v-1)*D + ∑ i ∈ g.I j, f i := by
    simp only [μ,mean,v,variance,D,f,sum_sub_distrib,← sum_mul]
    ring
  rw [e,error, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ h)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)

lemma mean_sq (j : ℕ) {t : ℝ} (ht : |s.d j*t| ≤ 8) :
    |g.μ j t - t^2| ≤ error s j * t^2 := by
  have e : g.μ j 0 = 0 := by simp [μ,mean]
  simpa [e,abs_of_nonneg (sq_nonneg t)] using g.mean_diff j ht (u := 0) (by simp)

#print axioms mean_diff
end Hybrid
end
end Halfspace.Noise.Circle
