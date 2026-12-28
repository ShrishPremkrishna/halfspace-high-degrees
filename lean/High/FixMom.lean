import High.FixHerm
import Noise.AssembleRegular
import Half.XbTail

/-! Families of functions on cubes of all dimensions with all moments bounded by
the powers of a scale. Constants depend only on the order of the moment. -/
namespace Halfspace.Noise.Fix
open Real Finset
noncomputable section
variable {ι : Type*} {N : ι → ℕ}

def Mo (F : ∀ i, Cube (N i) → ℝ) (δ : ι → ℝ) : Prop :=
  ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Ex (fun x => |F i x|^p) ≤ C * δ i ^ p

variable {F G : ∀ i, Cube (N i) → ℝ} {δ ε : ι → ℝ}

lemma Mo.dom (h : Mo F δ) (hd : ∀ i x, |G i x| ≤ |F i x|) : Mo G δ := fun p => by
  obtain ⟨C,hC,h⟩ := h p
  exact ⟨C,hC,fun i => (Ex_mono fun x => pow_le_pow_left₀ (abs_nonneg _) (hd i x) p).trans (h i)⟩

lemma Mo.mono (h : Mo F δ) (h0 : ∀ i, 0 ≤ δ i) {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ i, δ i ≤ K * ε i) : Mo F ε := fun p => by
  obtain ⟨C,hC,h⟩ := h p
  refine ⟨C*K^p, by positivity, fun i => (h i).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 i) (hd i) p) hC

lemma Mo.add (h : Mo F δ) (h' : Mo G δ) : Mo (fun i x => F i x + G i x) δ := fun p => by
  obtain ⟨C,hC,h⟩ := h p
  obtain ⟨D,hD,h'⟩ := h' p
  refine ⟨2^(p-1)*(C+D), by positivity, fun i => ?_⟩
  refine (Ex_mono fun x => (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) p).trans
    (add_pow_le (abs_nonneg _) (abs_nonneg _) p)).trans ?_
  rw [Ex_mul_left, Ex_add, mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (h i) (h' i)) (by positivity)

lemma Mo.mul (h : Mo F δ) (h' : Mo G ε) (h0 : ∀ i, 0 ≤ δ i) (h1 : ∀ i, 0 ≤ ε i) :
    Mo (fun i x => F i x * G i x) (fun i => δ i * ε i) := fun p => by
  obtain ⟨C,hC,h⟩ := h (p*2)
  obtain ⟨D,hD,h'⟩ := h' (p*2)
  refine ⟨C+D, by positivity, fun i => ?_⟩
  have hd := h0 i
  have he := h1 i
  apply le_of_sq_le_sq _ (by positivity)
  simp only [abs_mul, mul_pow]
  refine (Ex_cs _ _).trans ?_
  simp only [← pow_mul]
  refine (mul_le_mul (h i) (h' i) (Ex_nonneg fun _ => by positivity) (by positivity)).trans ?_
  have e : C*D ≤ (C+D)^2 := by nlinarith
  calc
    _ = (C*D)*(δ i^(p*2) * ε i^(p*2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right e (by positivity)

lemma Mo.const {c : ι → ℝ} (h : ∀ i, |c i| ≤ δ i) : Mo (N := N) (fun i _ => c i) δ := fun p =>
  ⟨1, zero_le_one, fun i => by
    rw [Ex_const, one_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) p⟩

lemma Mo.cmul (c : ℝ) (h : Mo F δ) : Mo (fun i x => c * F i x) δ := fun p => by
  obtain ⟨C,hC,h⟩ := h p
  refine ⟨|c|^p*C, by positivity, fun i => ?_⟩
  simp only [abs_mul, mul_pow]
  rw [Ex_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (by positivity)

lemma Mo.sub (h : Mo F δ) (h' : Mo G δ) : Mo (fun i x => F i x - G i x) δ := by
  refine (h.add (h'.cmul (-1))).dom fun i x => le_of_eq ?_
  rw [neg_one_mul, sub_eq_add_neg]

lemma Mo.sum {κ : Type*} (s : Finset κ) {F : κ → ∀ i, Cube (N i) → ℝ} (h0 : ∀ i, 0 ≤ δ i)
    (h : ∀ k ∈ s, Mo (F k) δ) : Mo (fun i x => ∑ k ∈ s, F k i x) δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Mo.const (c := fun _ => 0) (by simpa using h0)).dom fun i x => by simp
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Mo.mean (h : Mo F δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Ex (fun x => |F i x|) ≤ C * δ i := by
  simpa only [pow_one] using h 1

lemma Mo.pow (h : Mo F δ) (h0 : ∀ i, 0 ≤ δ i) (k : ℕ) :
    Mo (fun i x => F i x ^ k) (fun i => δ i ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact Mo.const (by simp)
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul h (fun i => pow_nonneg (h0 i) k) h0

lemma Mo.poly (h : Mo F (fun _ => 1)) (p : Polynomial ℝ) :
    Mo (fun i x => p.eval (F i x)) (fun _ => 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial j c =>
    simp only [Polynomial.eval_monomial]
    simpa only [one_pow] using (h.pow (fun _ => zero_le_one) j).cmul c

lemma Mo.lin {v : ∀ i, Fin (N i) → ℝ} (h0 : ∀ i, 0 ≤ δ i) (h : ∀ i, dot (v i) (v i) ≤ δ i^2) :
    Mo (fun i => lin (v i)) δ := fun p => by
  refine ⟨p.factorial * (2*exp 18), by positivity, fun i => ?_⟩
  change Ex (fun x => |Halfspace.lin (v i) x|^p) ≤ _
  rcases (h0 i).eq_or_lt with h2|h2
  · have hv : v i = 0 := (dot_self_eq_zero _).mp
      (le_antisymm (by simpa [← h2] using h i) (dot_self_nonneg _))
    rw [← h2, hv]
    cases p with
    | zero => simp; linarith [one_le_exp (show (0:ℝ) ≤ 18 by norm_num)]
    | succ p => simp [Halfspace.lin]
  · have hd : dot ((δ i)⁻¹ • v i) ((δ i)⁻¹ • v i) ≤ 1 := by
      rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
      exact h i
    have e (x : Cube (N i)) : |Halfspace.lin (v i) x|^p ≤
        δ i^p * (p.factorial * exp (6*|Halfspace.lin ((δ i)⁻¹ • v i) x|)) := by
      rw [show Halfspace.lin (v i) x = δ i * Halfspace.lin ((δ i)⁻¹ • v i) x by
        rw [lin_smul, mul_inv_cancel_left₀ h2.ne'], abs_mul, abs_of_pos h2, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have k := pow_div_factorial_le_exp _ (abs_nonneg (Halfspace.lin ((δ i)⁻¹ • v i) x)) p
      rw [div_le_iff₀ (by positivity), mul_comm] at k
      refine k.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
      linarith [abs_nonneg (Halfspace.lin ((δ i)⁻¹ • v i) x)]
    refine (Ex_mono e).trans ?_
    rw [Ex_mul_left, Ex_mul_left, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (X.exp_abs_le hd) (by positivity)) (by positivity)

/-- All sufficiently regular unit normals, in all dimensions. -/
structure Reg where
  n : ℕ
  a : Fin n → ℝ
  h : ℝ
  p : RegularInput a h

namespace Reg
variable (r : Reg)
def u := direction r.a
def β := mass4 r.a
def B := mass4 r.u
def U := lin r.u
def V := lin (r.u - r.a)
def f (x : Cube r.n) := Real.sign (lin r.a x)
def σ := √r.β
def one : ℝ := 1

lemma β0 : 0 ≤ r.β := mass4_nonneg _
lemma σ0 : 0 ≤ r.σ := sqrt_nonneg _
lemma σsq : r.σ^2 = r.β := sq_sqrt r.β0
lemma σh : r.σ ≤ r.h := r.p.root
lemma h1 : r.h ≤ 1 := r.p.one
lemma σ1 : r.σ ≤ 1 := r.σh.trans r.h1
lemma B0 : 0 ≤ r.B := mass4_nonneg _
lemma Bβ : r.B ≤ 10^11 * r.β := by have := r.p.B; norm_num at this ⊢; exact this
lemma hu : ∑ i, r.u i^2 = 1 := r.p.unit_u
lemma um (i) : |r.u i| ≤ 801*r.h := r.p.max_u i
lemma u1 (i) : |r.u i| ≤ 1 := (r.um i).trans (by linarith [r.p.small])

lemma moU : Mo (N := Reg.n) (fun r => r.U) (fun _ => 1) :=
  Mo.lin (fun _ => zero_le_one) fun r => by rw [dot_self_eq, r.hu]; norm_num

lemma moV : Mo (N := Reg.n) (fun r => r.V) Reg.σ :=
  Mo.mono (δ := fun r => 1000*r.σ) (Mo.lin (fun r => mul_nonneg (by norm_num) r.σ0) fun r => by
    rw [mul_pow, r.σsq]
    exact (direction_close r.a r.p.unit r.p.tiny).trans (by unfold β; linarith [mass4_nonneg r.a]))
    (fun r => mul_nonneg (by norm_num) r.σ0) (by norm_num) (fun r => le_rfl)

lemma moZ : Mo (N := Reg.n) (fun r => Z r.u) (fun r => r.h * r.σ) :=
  Mo.mono (δ := fun r => 10^9*(r.h*r.σ)) (Mo.lin (fun r => by have := r.σ0; have := r.p.pos; positivity) fun r => by
    have e := Z_sq_le _ r.um
    rw [Z, Ex_sq] at e
    refine e.trans ?_
    have := mul_le_mul_of_nonneg_left r.Bβ (sq_nonneg (801*r.h))
    refine this.trans ?_
    rw [show (10^9*(r.h*r.σ))^2 = 10^18*(r.h^2*r.σ^2) by ring, r.σsq]
    linarith [mul_nonneg (sq_nonneg r.h) r.β0])
    (fun r => by have := r.σ0; have := r.p.pos; positivity) (by norm_num) (fun r => le_rfl)

/-- Replacing the sign of the original form by that of the rotated one. The test has a
zero of order j, and on a disagreement the rotated form is at most |V|. -/
lemma change (j : ℕ) {q : ∀ r : Reg, Cube r.n → ℝ} {ε : Reg → ℝ} (h0 : ∀ r, 0 ≤ ε r)
    (hq : Mo (N := Reg.n) q ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Reg,
      |Ex (fun x => r.f x * (r.U x^j * q r x)) - Ex (fun x => Real.sign (r.U x) * (r.U x^j * q r x))| ≤
        C * (r.σ^j * ε r) := by
  obtain ⟨C,hC,h⟩ := ((moV.pow σ0 j).mul hq (fun r => pow_nonneg r.σ0 j) h0).mean
  refine ⟨2*C, by positivity, fun r => ?_⟩
  rw [← Ex_sub, mul_assoc]
  refine (abs_Ex_le _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (h r) zero_le_two))
  rw [← Ex_mul_left]
  refine Ex_mono fun x => ?_
  by_cases he : r.f x = Real.sign (r.U x)
  · rw [he, sub_self, abs_zero]; positivity
  rw [← sub_mul, abs_mul]
  have hs : |r.f x - Real.sign (r.U x)| ≤ 2 :=
    (abs_sub _ _).trans (by unfold f; linarith [sign_bound (lin r.a x), sign_bound (r.U x)])
  refine mul_le_mul hs ?_ (abs_nonneg _) (by norm_num)
  rw [abs_mul, abs_mul, abs_pow, abs_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (disagreement r.a r.u x he) j) (abs_nonneg _)

end Reg
end
end Halfspace.Noise.Fix
