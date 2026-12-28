import High.TailBounds
import Noise.SmoothEProduct

/-! Local Gaussian approximation on the unit circle. Symmetrize the mean
before Taylor expansion. This avoids division by a cosine, including for
negative Bernoulli parameters. -/
namespace Halfspace.Noise.Circle
open Real Finset
noncomputable section

lemma norm_prod_error {ι : Type*} (I : Finset ι) (F G : ι → ℂ)
    (hf : ∀ i ∈ I, ‖F i‖ ≤ 1) (hg : ∀ i ∈ I, ‖G i‖ ≤ 1) :
    ‖∏ i ∈ I, F i - ∏ i ∈ I, G i‖ ≤ ∑ i ∈ I, ‖F i-G i‖ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have h : ‖∏ j ∈ I, G j‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun j _ => norm_nonneg _) (fun j hj => hg j (mem_insert_of_mem hj))
    specialize ih (fun j hj => hf j (mem_insert_of_mem hj)) (fun j hj => hg j (mem_insert_of_mem hj))
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    rw [show F i * ∏ j ∈ I, F j - G i * ∏ j ∈ I, G j =
      (F i-G i)*(∏ j ∈ I, G j) + F i*((∏ j ∈ I, F j)-(∏ j ∈ I, G j)) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hf i (mem_insert_self _ _))).trans ih

lemma exp_quad {w : ℂ} (h : w.re ≤ 0) :
    ‖Complex.exp w - 1 - w‖ ≤ 3 * ‖w‖^2 := by
  rcases le_total ‖w‖ 1 with hw|hw
  · exact (Complex.norm_exp_sub_one_sub_id_le hw).trans (by nlinarith [sq_nonneg ‖w‖])
  have e : ‖Complex.exp w‖ ≤ 1 := by rw [Complex.norm_exp]; exact exp_le_one_iff.mpr h
  refine (norm_sub_le _ _).trans ?_
  nlinarith [norm_sub_le (Complex.exp w) 1,norm_one (α := ℂ)]

def sym (x y : ℝ) := (sin x ^ 2 + sin y ^ 2)/2
def phase (x y θ : ℝ) := (z 1 θ - 1)*Complex.ofReal (sym x y) - Complex.ofReal ((x-y)^2/2)

lemma sym_pos (x y : ℝ) : 0 ≤ sym x y := by unfold sym; positivity

lemma phase_re (x y θ : ℝ) : (phase x y θ).re ≤ 0 := by
  simp only [phase,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,z_re,one_mul,mul_zero,sub_zero]
  exact sub_nonpos.mpr (le_trans
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (cos_le_one _)) (sym_pos x y))
    (by positivity))

lemma z_one (θ : ℝ) : ‖z 1 θ - 1‖ ≤ |θ| := by
  rw [z,Complex.ofReal_one,one_mul,mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma phase_norm (x y θ : ℝ) :
    ‖phase x y θ‖ ≤ |θ| * sym x y + (x-y)^2/2 := by
  unfold phase
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sym_pos x y),
    abs_of_nonneg (by positivity : 0 ≤ (x-y)^2/2)]
  exact add_le_add (mul_le_mul_of_nonneg_right (z_one _) (sym_pos _ _)) le_rfl

lemma phase_sq (x y θ : ℝ) :
    ‖phase x y θ‖^2 ≤ θ^2*(sin x^4+sin y^4)+(x-y)^4/2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (phase_norm x y θ) 2).trans ?_
  have a := sq_nonneg (|θ| * sym x y - (x-y)^2/2)
  have b := mul_nonneg (sq_nonneg θ) (sq_nonneg (sin x^2-sin y^2))
  rw [sub_sq,mul_pow,sq_abs] at a
  rw [add_sq,mul_pow,sq_abs]
  unfold sym at *
  linarith only [a,b]

lemma A_approx (x y θ : ℝ) :
    ‖A x y (z 1 θ) - Complex.exp (phase x y θ)‖ ≤
      3*θ^2*(sin x^4+sin y^4) + 3*(x-y)^4 + |θ| * (x-y)^2/2 := by
  have e : A x y (z 1 θ) - Complex.exp (phase x y θ) =
      (Complex.ofReal (R4 (x-y)) - (z 1 θ-1)*Complex.ofReal ((sin x-sin y)^2/2)) -
        (Complex.exp (phase x y θ) - 1 - phase x y θ) := by
    rw [A_eq]
    unfold R4 phase sym
    push_cast
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (exp_quad (phase_re x y θ))).trans ?_)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (R4_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ (sin x-sin y)^2/2)]
  have hs : (sin x-sin y)^2 ≤ (x-y)^2 := sq_le_sq.mpr (abs_sin_sub_sin_le _ _)
  have h := mul_le_mul (z_one θ) (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (abs_nonneg _)
  linarith only [h,Smoothing.R4_upper (x-y),phase_sq x y θ, show 0 ≤ (x-y)^4 by positivity]

#print axioms A_approx
end
end Halfspace.Noise.Circle
