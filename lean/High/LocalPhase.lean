import High.LocalProduct

/-! The centered Poisson phase on a shrinking angular scale. -/
namespace Halfspace.Noise.Circle
open Real Filter Topology
noncomputable section

def quadratic (d x : ℝ) : ℂ :=
  (z 1 (d*x) - 1 - Complex.ofReal (d*x)*Complex.I) / Complex.ofReal (d^2)

lemma quadratic_error {d : ℝ} (hd : 0 < d) (x : ℝ) :
    ‖quadratic d x - Complex.ofReal (-(x^2)/2)‖ ≤ d^2*x^4+d * |x|^3/6 := by
  have h : quadratic d x - Complex.ofReal (-(x^2)/2) =
      Complex.ofReal (R4 (d*x)/d^2) +
      Complex.ofReal ((sin (d*x)-d*x)/d^2)*Complex.I := by
    rw [quadratic,z,Complex.ofReal_one,one_mul,Complex.exp_ofReal_mul_I,R4]
    have e : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp
    ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
    abs_div,abs_of_nonneg (sq_nonneg d),abs_of_nonneg (R4_nonneg _)]
  have e := abs_sin_sub_le (d*x)
  rw [abs_mul,abs_of_pos hd] at e
  field_simp
  linarith only [Smoothing.R4_upper (d*x),e]

lemma quadratic_limit {d : ℕ → ℝ} (hd : ∀ j, 0 < d j) (hz : Tendsto d atTop (𝓝 0))
    (x : ℝ) : Tendsto (fun j => quadratic (d j) x) atTop (𝓝 (Complex.ofReal (-(x^2)/2))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => quadratic_error (hd j) x) ?_
  simpa using ((hz.pow 2).mul_const (x^4)).add ((hz.mul_const (|x|^3)).div_const 6)

lemma centered_eq {d : ℝ} (hd : 0 < d) (V W δ x : ℝ) (m : ℕ) :
    model V W δ (d*x) / (z 1 (d*x))^m =
      Complex.exp (Complex.ofReal (-V*δ^2/2) + quadratic d x*Complex.ofReal (d^2*W) +
        Complex.ofReal (x*(d*(W-m))) * Complex.I) := by
  have hz : z 1 (d*x)^m = Complex.exp (m*(Complex.ofReal (d*x)*Complex.I)) := by
    rw [Complex.exp_natCast_mul,z,Complex.ofReal_one,one_mul]
  rw [hz, model,← Complex.exp_sub,quadratic]
  congr 1
  have e : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp
  ring

def wave (δ y x : ℝ) : ℂ := Complex.exp (Complex.ofReal (-δ^2/2) +
  Complex.ofReal (-x^2/2) + Complex.ofReal (x*y)*Complex.I)

set_option maxHeartbeats 500000 in
lemma centered_limit {d V W : ℕ → ℝ} {M : ℕ → ℕ} {y : ℝ}
    (hd : ∀ j, 0 < d j) (hz : Tendsto d atTop (𝓝 0))
    (hm : ∀ j, d j^2 * M j = (1:ℝ))
    (hV : Tendsto V atTop (𝓝 1))
    (hW : Tendsto (fun j => d j * (W j - M j)) atTop (𝓝 y)) (δ x : ℝ) :
    Tendsto (fun j => model (V j) (W j) δ (d j*x) / (z 1 (d j*x))^(M j))
      atTop (𝓝 (wave δ y x)) := by
  have hWW : Tendsto (fun j => d j^2 * W j) atTop (𝓝 1) := by
    have h := (hz.mul hW).add_const 1
    rw [zero_mul,zero_add] at h
    exact h.congr fun j => by linarith only [hm j]
  have h1 := ((hV.neg.mul_const (δ^2)).div_const 2).ofReal
  have h2 := (quadratic_limit hd hz x).mul hWW.ofReal
  have h3 := (hW.const_mul x).ofReal.mul_const Complex.I
  have h := ((h1.add h2).add h3).cexp
  rw [Complex.ofReal_one, mul_one, neg_one_mul] at h
  refine h.congr fun j => ?_
  exact (centered_eq (hd j) (V j) (W j) δ x (M j)).symm

#print axioms centered_limit
end
end Halfspace.Noise.Circle
