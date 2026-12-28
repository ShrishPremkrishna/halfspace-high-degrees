import Mathlib

/-! The theorem in full, from mathlib alone. No part of the proof or of the cube
library is imported. Bit true stands for +1, false for -1. -/
namespace HighDegree
open Finset Real
noncomputable section

/-- K times the sum of 4^(-j) binom(2j,j)/(2j+1) over 2j+1 ≤ m. For K = 2/π these are
the coefficients of (2/π) arcsin r up to degree m. -/
def H (K : ℝ) (m : ℕ) : ℝ :=
  K * ∑ j ∈ range (m+1) with 2*j+1 ≤ m, ((2*j).choose j : ℝ) / (4^j * (2*(j:ℝ)+1))

/-- The Fourier weight of f on the degrees from 0 to m. -/
def C {n : ℕ} (m : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ A : Finset (Fin n) with A.card ≤ m,
    ((∑ x, f x * ∏ i ∈ A, (if x i then (1:ℝ) else -1)) / 2^n)^2

/-- The halfspace with weights a, threshold s and the value b on every tie. -/
def half {n : ℕ} (a : Fin n → ℝ) (s b : ℝ) (x : Fin n → Bool) : ℝ :=
  if ∑ i, a i * (if x i then (1:ℝ) else -1) = s then b
  else Real.sign (∑ i, a i * (if x i then (1:ℝ) else -1) - s)

/-- One degree m₀ and one δ for all dimensions and all halfspaces. In the first part the
weights are any real numbers, in the second they have sum of squares one. -/
def statement (K : ℝ) : Prop :=
  ∃ (m₀ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
    (∀ m ≥ m₀, H K m < C m (half a s b)) ∧
    (∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ δ) → ∀ m ≥ 1, H K m < C m (half a s b))

/-- For each degree m ≥ 1 a bound on the weights. -/
def eachDegree (K : ℝ) : Prop :=
  ∀ m ≥ 1, ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
    ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ δ) → H K m < C m (half a s b)

def main : Prop := statement (2/π)
def fixed : Prop := eachDegree (2/π)

/-- Altered statements, with 3/π in place of 2/π. Both are false. -/
def mainThree : Prop := statement (3/π)
def fixedThree : Prop := eachDegree (3/π)

end
end HighDegree
