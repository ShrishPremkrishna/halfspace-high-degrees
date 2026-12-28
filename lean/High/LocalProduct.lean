import High.LocalFactor

/-! Dimension-free error at a fixed rescaled angle. -/
namespace Halfspace.Noise.Circle
open Real Finset Filter Topology
noncomputable section
variable {N : ℕ}

def variance (a : Fin N → ℝ) (I : Finset (Fin N)) (p : ℝ) := p + ∑ i ∈ I, a i ^ 2
def middle (a : Fin N → ℝ) (I : Finset (Fin N)) (l t u : ℝ) :=
  l*t*u + ∑ i ∈ I, sym (a i*t) (a i*u)
def model (V W δ θ : ℝ) :=
  Complex.exp (Complex.ofReal (-V*δ^2/2) + (z 1 θ-1)*Complex.ofReal W)

lemma middle_eq (a : Fin N → ℝ) (I : Finset (Fin N)) (l t u : ℝ) :
    middle a I l t u = (mean a I l t + mean a I l u)/2 - l*(t-u)^2/2 := by
  simp only [middle,mean,sym,← sum_div,sum_add_distrib]
  ring

lemma model_eq (a : Fin N → ℝ) (I : Finset (Fin N)) (p l t u θ : ℝ) :
    model (variance a I p) (middle a I l t u) (t-u) θ =
    B p l t u (z 1 θ) * ∏ i ∈ I, Complex.exp (phase (a i*t) (a i*u) θ) := by
  rw [model,B,← Complex.exp_sum,← Complex.exp_add]
  congr 1
  have e (i : Fin N) : (a i*t-a i*u)^2/2 = (a i)^2*((t-u)^2/2) := by ring
  simp only [phase,e,sum_sub_distrib,← mul_sum,← Complex.ofReal_sum,← sum_mul]
  unfold variance middle
  push_cast
  ring

lemma bound_B {p l t u : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (θ : ℝ) : ‖B p l t u (z 1 θ)‖ ≤ 1 := by
  rw [B,Complex.norm_exp,exp_le_one_iff]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.sub_re,z_re,Complex.one_re,one_mul,mul_zero,sub_zero]
  exact add_nonpos (by linarith only [mul_nonneg hp (sq_nonneg (t-u))])
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (cos_le_one _)) (by positivity))

lemma fourth_bit {d t : ℝ} (hd : 0 < d) (ht : |d*t| ≤ 2) (a : ℝ) :
    d^2 * sin (a*t)^4 ≤ 16 * (a^2 * min 1 (a^2/d^2)) := by
  have h : d^2 * sin (a*t)^2 ≤ 4*a^2 := by
    have hb := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hb
    linarith only [mul_le_mul_of_nonneg_left (sin_sq_le_sq (x := a*t)) (sq_nonneg d),
      mul_le_mul_of_nonneg_left hb (sq_nonneg a)]
  have h' : sin (a*t)^2 ≤ 4 * min 1 (a^2/d^2) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
    refine le_min (by linarith [sin_sq_le_one (a*t)]) ?_
    field_simp; linarith
  linarith only [mul_le_mul h h' (sq_nonneg _) (by positivity)]

lemma sum_fourth {d t : ℝ} (hd : 0 < d) (ht : |d*t| ≤ 2)
    (a : Fin N → ℝ) (I : Finset (Fin N)) :
    d^2 * ∑ i ∈ I, sin (a i*t)^4 ≤ 16 * endLoss a d := by
  rw [mul_sum,endLoss,mul_sum]
  exact (sum_le_sum fun i _ => fourth_bit hd ht (a i)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))

lemma local_bound {p l t u d : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ l)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hd : 0 < d) (ht' : |d*t| ≤ 2) (hu' : |d*u| ≤ 2)
    (a : Fin N → ℝ) (I : Finset (Fin N)) (ha : ∑ i, a i^2 = 1) (x : ℝ) :
    ‖Q a I p l t u (z 1 (d*x)) - model (variance a I p) (middle a I l t u) (t-u) (d*x)‖ ≤
      96*x^2 * endLoss a d + 3*(t-u)^4*(∑ i, a i^4) + d * |x| * (t-u)^2/2 := by
  rw [model_eq,Q,← mul_sub,norm_mul]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (bound_B hp hl ht hu _)) ?_
  refine le_trans (norm_prod_error I _ _ ?_ ?_) ?_
  · intro i _
    simpa using coarse (by norm_num : (0:ℝ) ≤ 1) (a i*t) (a i*u) (d*x)
  · intro i _
    rw [Complex.norm_exp,exp_le_one_iff]
    exact phase_re _ _ _
  refine le_trans (sum_le_sum fun i _ => A_approx (a i*t) (a i*u) (d*x)) ?_
  have p1 := sum_fourth hd ht' a I
  have p2 := sum_fourth hd hu' a I
  have p3 : (∑ i ∈ I, a i^4) ≤ ∑ i, a i^4 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have p4 : (∑ i ∈ I, a i^2) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans_eq ha
  have e (i : Fin N) : a i*t - a i*u = a i*(t-u) := (mul_sub _ _ _).symm
  simp only [e, mul_pow, abs_mul, abs_of_pos hd, sum_add_distrib, ← sum_div, ← mul_sum, ← sum_mul]
  linarith only [mul_le_mul_of_nonneg_left p1 (sq_nonneg x),
    mul_le_mul_of_nonneg_left p2 (sq_nonneg x),
    mul_le_mul_of_nonneg_left p3 (show 0 ≤ (t-u)^4 by positivity),
    mul_le_mul_of_nonneg_left p4 (show 0 ≤ d * |x| * (t-u)^2 by positivity)]

#print axioms local_bound
end
end Halfspace.Noise.Circle
