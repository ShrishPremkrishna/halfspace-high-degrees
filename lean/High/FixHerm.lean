import Noise.GaussSpec

/-! Normalized Hermite polynomials and the two moment functionals: the Gaussian
mean of sign times a polynomial, and its first correction on the cube. -/
namespace Halfspace.Noise.Fix
open Polynomial
noncomputable section

/-- He_k / k!. -/
def hp : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | k+2 => C (((k:ℝ)+2)⁻¹) * (X * hp (k+1) - hp k)

lemma hp_rec (k : ℕ) : C ((k:ℝ)+2) * hp (k+2) = X * hp (k+1) - hp k := by
  rw [hp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (by positivity), C_1, one_mul]

lemma hp_deriv : ∀ k, derivative (hp (k+1)) = hp k
  | 0 => by simp [hp]
  | 1 => by
    rw [hp]; simp only [hp, derivative_sub, derivative_mul, derivative_X,
      derivative_one]
    rw [show (1 * X + X * 1 - 0 : ℝ[X]) = C 2 * X by rw [C_ofNat]; ring, ← mul_assoc, ← C_mul]
    norm_num
  | k+2 => by
    have e := hp_rec k
    rw [hp, derivative_C_mul, derivative_sub, derivative_mul, derivative_X, hp_deriv (k+1),
      hp_deriv k, one_mul, add_sub_assoc, ← e]
    nth_rw 1 [← one_mul (hp (k+2))]
    rw [← add_mul, ← mul_assoc, ← C_1, ← C_add, ← C_mul]
    push_cast
    rw [show ((k:ℝ)+1+2)⁻¹ * (1+((k:ℝ)+2)) = 1 by field_simp; ring, C_1, one_mul]

lemma hp_iter : ∀ i k, derivative^[i] (hp k) = if i ≤ k then hp (k-i) else 0
  | 0, k => by simp
  | i+1, 0 => by
    rw [Function.iterate_succ_apply]; simp [hp]
  | i+1, k+1 => by
    rw [Function.iterate_succ_apply, hp_deriv, hp_iter i k]
    simp

lemma hp_rec_iter (i k : ℕ) : C ((k:ℝ)+2) * derivative^[i] (hp (k+2)) =
    X * derivative^[i] (hp (k+1)) - derivative^[i] (hp k) + (i:ℝ[X]) * derivative^[i] (hp (k+2)) := by
  induction i with
  | zero => simpa only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, add_zero] using hp_rec k
  | succ i ih =>
    have e := congrArg derivative ih
    have h : derivative^[i] (hp (k+1)) = derivative^[i+1] (hp (k+2)) := by
      rw [Function.iterate_succ_apply, hp_deriv]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_X, derivative_C, zero_mul, zero_add,
      derivative_natCast, ← Function.iterate_succ_apply'] at e
    rw [e, h]
    push_cast
    ring

def z0 (k : ℕ) := (hp k).eval 0

lemma z0_rec (k : ℕ) : ((k:ℝ)+2) * z0 (k+2) = -z0 k := by
  have e := congrArg (eval 0) (hp_rec k)
  simpa [z0] using e

lemma hp_parity : ∀ k i, Odd (k+i) → (hp k).coeff i = 0
  | 0, i, h => by
    rw [hp, coeff_one, ite_eq_right]; rintro rfl; simp at h
  | 1, i, h => by
    rw [hp, coeff_X, ite_eq_right]; rintro rfl; exact absurd h (by decide)
  | k+2, i, h => by
    rw [hp, coeff_C_mul, coeff_sub, hp_parity k i (by grind)]
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul, hp_parity (k+1) i (by grind)]; simp

/-- Gaussian means of sign(x) x^j. -/
def gm : ℕ → ℝ
  | 0 => 0
  | 1 => k0
  | j+2 => (j+1) * gm j

/-- The coefficient of -∑ u⁴ in the same mean on the cube. -/
def dm : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => k0/2
  | j+4 => (j+3) * dm (j+2) + (j+3)*(j+2)*(j+1)/3 * gm j

def Lam (a : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ := lsum fun j => a j • LinearMap.id

lemma Lam_mono (a : ℕ → ℝ) (j : ℕ) (c : ℝ) : Lam a (monomial j c) = a j * c := by
  rw [Lam, lsum_apply, sum_monomial_index]
  · simp
  · simp

lemma Lam_C_mul (a : ℕ → ℝ) (c : ℝ) (p : ℝ[X]) : Lam a (C c * p) = c * Lam a p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

lemma mean_X (p : ℝ[X]) : Lam gm (X*p) = Lam gm (derivative p) + k0 * p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, derivative_add, map_add, eval_add]; ring
  | monomial j c =>
    rw [X_mul_monomial, derivative_monomial, Lam_mono, Lam_mono, eval_monomial]
    cases j with
    | zero => simp [gm]
    | succ j => simp [gm]; ring

lemma corr_X (p : ℝ[X]) : Lam dm (X*p) = Lam dm (derivative p) +
    Lam gm (derivative^[3] p) / 3 + k0/4 * (derivative^[2] p).eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, map_add, hp, hq, iterate_map_add, iterate_map_add,
      derivative_add, map_add, map_add, eval_add]; ring
  | monomial j c =>
    simp only [X_mul_monomial, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq, derivative_monomial, Lam_mono, eval_monomial]
    match j with
    | 0 => simp [dm]
    | 1 => simp [dm]
    | 2 => simp [dm, gm]; ring
    | j+3 => simp [dm]; ring

lemma mean_hp : ∀ k : ℕ, ((k:ℝ)+1) * Lam gm (hp (k+1)) = k0 * z0 k
  | 0 => by
    have e := mean_X 1
    simp only [mul_one, derivative_one, map_zero, zero_add, eval_one] at e
    simp [hp, z0, e]
  | k+1 => by
    have e := congrArg (Lam gm) (hp_rec k)
    rw [Lam_C_mul, map_sub, mean_X, hp_deriv] at e
    push_cast
    unfold z0
    linear_combination e

/-- Correction on the Hermite polynomial of degree k+3, by means of its derivatives. -/
lemma corr_hp (k : ℕ) : 12 * Lam dm (hp (k+3)) = Lam gm (derivative (hp k)) + k0 * z0 k := by
  have e := congrArg (Lam dm) (hp_rec (k+1))
  rw [Lam_C_mul, map_sub, corr_X, hp_deriv] at e
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hp_deriv] at e
  have h : k0 * ((k:ℝ) * z0 k) = -((k:ℝ)-1) * Lam gm (derivative (hp k)) := by
    match k with
    | 0 => simp [hp]
    | 1 => simp [hp, z0]
    | k+2 =>
      have h1 := z0_rec k
      have h2 := mean_hp k
      rw [hp_deriv]
      push_cast
      linear_combination k0*h1 + h2
  have hk : ((k:ℝ)+3) ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  push_cast at e
  unfold z0 at h ⊢
  linear_combination 12*e - h

end
end Halfspace.Noise.Fix
