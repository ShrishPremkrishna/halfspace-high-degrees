import Mathlib

/-! Independent target. Neither the degree threshold nor the regularity constant
is specified. Bit true represents +1. -/
namespace Cutoff
noncomputable section
open Finset Real

def H (m : ℕ) : ℝ :=
  2 / π * ∑ j ∈ range (m+1) with 2*j+1 ≤ m,
    ((2*j).choose j : ℝ) / (4^j * (2*(j:ℝ)+1))

def C {n : ℕ} (m : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ A : Finset (Fin n) with A.card ≤ m,
    ((∑ x, f x * ∏ i ∈ A, (if x i then (1:ℝ) else -1)) / 2^n)^2

def half {n : ℕ} (a : Fin n → ℝ) (s b : ℝ) (x : Fin n → Bool) : ℝ :=
  let z := ∑ i, a i * (if x i then (1:ℝ) else -1)
  if z = s then b else Real.sign (z-s)

def AtDegree (m : ℕ) (δ : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ δ) →
    ∀ (s b : ℝ), b = 1 ∨ b = -1 → H m < C m (half a s b)

def High : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 →
    ∀ (s b : ℝ), b = 1 ∨ b = -1 → H m < C m (half a s b)

def Fixed : Prop := ∀ m : ℕ, 1 ≤ m → ∃ δ : ℝ, 0 < δ ∧ AtDegree m δ

def Goal : Prop :=
  ∃ (m₀ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 →
    ∀ (s b : ℝ), b = 1 ∨ b = -1 → ∀ m : ℕ, 1 ≤ m →
      m₀ ≤ m ∨ (∀ i, |a i| ≤ δ) → H m < C m (half a s b)

end
end Cutoff
