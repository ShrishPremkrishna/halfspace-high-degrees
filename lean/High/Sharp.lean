import High.Cutoff
import Noise.EndSplit
import Noise.EndMask
import Noise.SmoothCut

/-! Sharp cutoff sequences. Adapted from Noise.EndSpec and EndSplit (MIT).
No noise failure is assumed. All three terms are divided by 2κ so the
resonance calculation uses exactly its original units. -/
namespace Halfspace.Noise
open Real Finset Filter Topology Cutoff
noncomputable section
variable {N : ℕ}

def cMass (m : ℕ) (f : Cube N → ℝ) :=
  ∑ A : Finset (Fin N) with A.card ≤ m, (coeff f A)^2

def project (m : ℕ) (f : Cube N → ℝ) (x : Cube N) :=
  ∑ A : Finset (Fin N) with A.card ≤ m, coeff f A * walsh A x

theorem projection_inner (m : ℕ) (f g : Cube N → ℝ) :
    Ex (fun x => g x * project m f x) =
      ∑ A : Finset (Fin N) with A.card ≤ m, coeff f A * coeff g A := by
  simp only [project, mul_sum]
  rw [Ex_sum _ (fun A x => g x * (coeff f A * walsh A x))]
  refine sum_congr rfl fun A _ => ?_
  conv_rhs => rhs; unfold coeff
  rw [← Ex_mul_left]
  exact Ex_congr fun x => by ring

theorem cMass_add (m : ℕ) (f g : Cube N → ℝ) :
    cMass m (fun x => f x + g x) = cMass m f +
      2 * Ex (fun x => g x * project m f x) + cMass m g := by
  rw [projection_inner]
  simp only [cMass, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  simp only [coeff, add_mul, Ex_add]
  ring

structure SharpSeq (n : ℕ → ℕ) where
  a : ∀ j, Fin (n j) → ℝ
  M : ℕ → ℕ
  odd : ∀ j, Odd (M j)
  grows : Tendsto M atTop atTop
  h : ℕ → ℝ
  d : ℕ → ℝ
  mesh : ∀ j, d j = (√(M j : ℝ))⁻¹
  unit : ∀ j, ∑ i, a j i ^ 2 = 1
  strict : ∀ j x, lin (a j) x ≠ 0
  h_pos : ∀ j, 0 < h j
  le : ∀ j i, |a j i| ≤ h j
  h_zero : Tendsto h atTop (𝓝 0)
  d_pos : ∀ j, 0 < d j
  d_zero : Tendsto d atTop (𝓝 0)
  loss_pos : ∀ j, 0 < endLoss (a j) (d j)
  loss_zero : Tendsto (fun j => endLoss (a j) (d j)) atTop (𝓝 0)
  fail : ∀ j, cMass (M j) (fun x => Real.sign (lin (a j) x)) ≤ Cutoff.H (M j)

variable {n : ℕ → ℕ}
namespace SharpSeq
variable (s : SharpSeq n)
def ell (m : ℕ) := endLoss (s.a m) (s.d m)
def b (m : ℕ) := s.d m * √(s.ell m)
def scale (m : ℕ) := s.d m * s.ell m
def β (m : ℕ) := ∑ i, s.a m i ^ 4
def lightCut (m : ℕ) := s.d m * √(√(s.ell m))
def light (m : ℕ) := univ.filter (fun i => |s.a m i| ≤ s.lightCut m)
def L (m : ℕ) := ∑ i ∈ s.light m, s.a m i ^ 4
def S (m : ℕ) := lin (s.a m)
def f (m : ℕ) (x : Cube (n m)) := Real.sign (s.S m x)

theorem ell_pos (m : ℕ) : 0 < s.ell m := s.loss_pos m
theorem ell_zero : Tendsto s.ell atTop (𝓝 0) := s.loss_zero
theorem b_pos (m : ℕ) : 0 < s.b m := mul_pos (s.d_pos m) (sqrt_pos.mpr (s.ell_pos m))
theorem scale_pos (m : ℕ) : 0 < s.scale m := mul_pos (s.d_pos m) (s.ell_pos m)

def comp (φ : ℕ → ℕ) (hφ : StrictMono φ) : SharpSeq (fun m => n (φ m)) where
  a m := s.a (φ m)
  M := s.M ∘ φ
  odd m := s.odd (φ m)
  grows := s.grows.comp hφ.tendsto_atTop
  mesh m := s.mesh (φ m)
  h m := s.h (φ m)
  d m := s.d (φ m)
  unit m := s.unit (φ m)
  strict m := s.strict (φ m)
  h_pos m := s.h_pos (φ m)
  le m := s.le (φ m)
  h_zero := s.h_zero.comp hφ.tendsto_atTop
  d_pos m := s.d_pos (φ m)
  d_zero := s.d_zero.comp hφ.tendsto_atTop
  loss_pos m := s.loss_pos (φ m)
  loss_zero := s.loss_zero.comp hφ.tendsto_atTop
  fail m := s.fail (φ m)

/-- Equality and one-sided comparison up to o(d ℓ), respectively. -/
def Approx (u v : ℕ → ℝ) : Prop :=
  Tendsto (fun m => (u m - v m) / s.scale m) atTop (𝓝 0)

def Lower (u v : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, v m - ε * s.scale m ≤ u m

structure Split : Prop where
  beta_le : ∀ m, s.β m ≤ (s.d m ^ 2 + s.h m ^ 2) * s.ell m
  beta_small : Tendsto (fun m => s.β m / s.ell m) atTop (𝓝 0)
  L_le : ∀ m, s.L m ≤ s.b m ^ 2
  small_mass : ∀ m, 3 / 4 - s.ell m ≤ endMass (s.a m) (2 * s.b m)
  light_mass : ∀ m, 1 - √(s.ell m) - s.ell m ≤ endMass (s.a m) (s.lightCut m)

theorem ell_le (m : ℕ) : s.ell m ≤ 1 := endLoss_le (s.unit m) _
theorem b_sq (m : ℕ) : s.b m ^ 2 = s.d m ^ 2 * s.ell m := by
  rw [b, mul_pow, sq_sqrt (s.ell_pos m).le]
theorem lightCut_pos (m : ℕ) : 0 < s.lightCut m :=
  mul_pos (s.d_pos m) (sqrt_pos.mpr (sqrt_pos.mpr (s.ell_pos m)))
theorem lightCut_sq (m : ℕ) : s.lightCut m ^ 2 = s.d m ^ 2 * √(s.ell m) := by
  rw [lightCut, mul_pow, sq_sqrt (sqrt_nonneg _)]
theorem lightCut_le (m : ℕ) : s.lightCut m ≤ s.d m :=
  mul_le_of_le_one_right (s.d_pos m).le (sqrt_le_one.mpr (sqrt_le_one.mpr (s.ell_le m)))

theorem beta_le (m : ℕ) : s.β m ≤ (s.d m ^ 2 + s.h m ^ 2) * s.ell m :=
  endLoss_fourth (s.d_pos m) (s.le m)

theorem beta_small : Tendsto (fun m => s.β m / s.ell m) atTop (𝓝 0) := by
  have h : Tendsto (fun m => s.d m ^ 2 + s.h m ^ 2) atTop (𝓝 0) := by
    simpa using (s.d_zero.pow 2).add (s.h_zero.pow 2)
  exact squeeze_zero (fun m => div_nonneg (sum_nonneg fun _ _ => by positivity)
    (s.ell_pos m).le) (fun m => (div_le_iff₀ (s.ell_pos m)).mpr (s.beta_le m)) h

theorem L_le (m : ℕ) : s.L m ≤ s.b m ^ 2 := by
  have hd := s.d_pos m
  rw [L, light, sum_filter, b_sq, ell, endLoss, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · have h1 := h.trans (s.lightCut_le m)
    have h2 : s.a m i ^ 2 ≤ s.d m ^ 2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    rw [min_eq_right ((div_le_one (by positivity)).mpr h2)]
    field_simp; exact le_rfl
  · positivity

theorem small_mass (m : ℕ) : 3 / 4 - s.ell m ≤ endMass (s.a m) (2 * s.b m) := by
  have hd := s.d_pos m
  have hl := s.ell_pos m
  refine le_trans ?_ (endMass_lower (s.unit m) hd (mul_pos (by norm_num) (s.b_pos m)))
  change _ ≤ 1 - _ * s.ell m - s.ell m
  rw [mul_pow, b_sq, show s.d m ^ 2 / (2 ^ 2 * (s.d m ^ 2 * s.ell m)) * s.ell m =
    1 / 4 by field_simp; ring]
  linarith

theorem light_mass (m : ℕ) :
    1 - √(s.ell m) - s.ell m ≤ endMass (s.a m) (s.lightCut m) := by
  have hd := s.d_pos m
  have hl := s.ell_pos m
  refine le_trans ?_ (endMass_lower (s.unit m) hd (s.lightCut_pos m))
  change _ ≤ 1 - _ * s.ell m - s.ell m
  rw [lightCut_sq, show s.d m ^ 2 / (s.d m ^ 2 * √(s.ell m)) * s.ell m = √(s.ell m) by
    field_simp; rw [sq_sqrt hl.le]]

theorem split_bounds : s.Split :=
  ⟨s.beta_le, s.beta_small, s.L_le, s.small_mass, s.light_mass⟩

def smooth (q : EndCut) (m : ℕ) (x : Cube (n m)) := q.g (s.S m x / s.b m)
def res (q : EndCut) (m : ℕ) (x : Cube (n m)) := s.f m x - s.smooth q m x
def proj (q : EndCut) (v : ∀ m, Fin (n m) → ℝ) (m : ℕ) :=
  Ex (fun x => s.res q m x * lin (v m) x)

def Test (v : ∀ m, Fin (n m) → ℝ) : Prop :=
  Tendsto (fun m => dot (v m) (v m)) atTop (𝓝 1) ∧
  Tendsto (fun m => dot (v m) (s.a m)) atTop (𝓝 0)


def gain (q : EndCut) (j : ℕ) :=
  (cMass (s.M j) (s.smooth q j) - Cutoff.H (s.M j)) / (2*k0)
def cross (q : EndCut) (j : ℕ) :=
  Ex (fun x => s.res q j x * project (s.M j) (s.smooth q j) x) / k0
def energy (q : EndCut) (j : ℕ) :=
  cMass (s.M j) (s.res q j) / (2*k0)

theorem decomp (q : EndCut) (j : ℕ) :
    (cMass (s.M j) (s.f j) - Cutoff.H (s.M j)) / (2*k0) =
      s.gain q j + s.cross q j + s.energy q j := by
  have e := cMass_add (s.M j) (s.smooth q j) (s.res q j)
  rw [show (fun x => s.smooth q j x + s.res q j x) = s.f j by
    funext x; rw [res,add_sub_cancel]] at e
  unfold gain cross energy
  rw [e]
  ring

/-- d² R₄(2a/d) = 2(a²-d² sin²(a/d)). Thus this is (4) divided by 2κ. -/
def mainTerm (j : ℕ) := (2/π) * s.d j * endJ (s.a j) (s.d j) 2 / 8

theorem mainTerm_eq (j : ℕ) :
    s.mainTerm j = (2/π) * s.d j / 4 *
      ∑ i, (s.a j i ^ 2 - s.d j ^ 2 * sin (s.a j i / s.d j)^2) := by
  have hd := s.d_pos j
  simp only [mainTerm, endJ, mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [R4, mul_div_assoc 2, cos_two_mul_eq_one_sub]
  field_simp
  ring

def mu (j : ℕ) (t : ℝ) := ∑ i, sin (t*s.a j i)^2
def lossAt (j : ℕ) (t : ℝ) := ∑ i, s.a j i ^ 2 * min 1 (t^2 * s.a j i^2)
def window (q : EndCut) (j : ℕ) (x : Cube (n j)) :=
  if |s.S j x| ≤ 1 then |s.res q j x| else 0
def edge (q : EndCut) (j : ℕ) (t : ℝ) (F : Cube (n j) → ℝ) :=
  Ex fun x => s.window q j x *
    |project (s.M j) F x - if s.mu j t ≤ (s.M j : ℝ) then F x else 0|

end SharpSeq

def Eq4 (q : EndCut) : Prop := ∀ {n} (s : SharpSeq n), s.Approx (s.gain q) s.mainTerm
def Eq5 (q : EndCut) : Prop := ∀ {n} (s : SharpSeq n),
  s.Approx (s.cross q) (fun j => k0 / s.d j * Ex (fun x => s.res q j x * s.S j x))

/-- The only two instances needed of (6), including asymptotic orthogonality. -/
structure Eq6 (q : EndCut) : Prop where
  one : ∀ {n} (s : SharpSeq n) (v : ∀ m, Fin (n m) → ℝ), s.Test v →
    s.Lower (s.energy q) (fun m => s.proj q v m ^ 2 / (2 * s.d m))
  two : ∀ {n} (s : SharpSeq n) (v w : ∀ m, Fin (n m) → ℝ), s.Test v → s.Test w →
    Tendsto (fun m => dot (v m) (w m)) atTop (𝓝 0) →
    s.Lower (s.energy q) (fun m => (s.proj q v m ^ 2 + s.proj q w m ^ 2) / (2 * s.d m))

/-- The two tests in (11). Constants are uniform over frequencies and unit forms.
The same small support radius must contain the support of the selected cutoff. -/
def Eq11 (q : EndCut) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ (∀ t, c₀ ≤ |t| → q.ψ t = 0) ∧
    ∀ {n} (s : SharpSeq n), ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ j in atTop, ∀ t : ℝ, 0 < t → t ≤ c₀ / s.b j →
        let B := C * s.b j * exp (-c * |(s.M j : ℝ) - s.mu j t| / (1+t))
        s.edge q j t (fun x => sin (t*s.S j x)) ≤ B * (t*s.b j + √(s.lossAt j t)) ∧
        ∀ v : Fin (n j) → ℝ, dot v v = 1 →
          s.edge q j t (fun x => lin v x * cos (t*s.S j x)) ≤ B

structure SharpBounds (q : EndCut) : Prop where
  saving : ∃ c : ℝ, 0 < c ∧ ∀ {n} (s : SharpSeq n),
    s.Lower (s.gain q) (fun m => c * s.scale m)
  light : ∀ {n} (s : SharpSeq n),
    s.Lower (s.gain q) (fun m => (2 / π) * s.L m / (12 * s.d m))

def SharpRounding : Prop := ∀ q : EndCut, SharpBounds q → Eq5 q → Eq6 q →
  ∀ {n}, SharpSeq n → False

#print axioms SharpSeq.decomp
#print axioms SharpSeq.mainTerm_eq
end
end Halfspace.Noise
