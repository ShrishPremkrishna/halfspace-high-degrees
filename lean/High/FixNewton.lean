import High.FixMom

/-! Newton's identities give the elementary symmetric tests to second order,
without a logarithm. -/
namespace Halfspace.Noise.Fix
open Real Finset
noncomputable section

def el {n : ℕ} (y : Fin n → ℝ) (k : ℕ) := ∑ A ∈ powersetCard k univ, ∏ i ∈ A, y i
def ps {n : ℕ} (y : Fin n → ℝ) (j : ℕ) := ∑ i, y i ^ j

section
variable {n : ℕ} (y : Fin n → ℝ)

lemma el_zero : el y 0 = 1 := by simp [el]

lemma newton (k : ℕ) :
    (k:ℝ) * el y k = ∑ j ∈ range k, (-1)^j * ps y (j+1) * el y (k-1-j) := by
  have e := congrArg (MvPolynomial.aeval y) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
  have he (j : ℕ) : MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) ℝ j) = el y j := by
    simp [MvPolynomial.esymm, el, map_sum, map_prod]
  have hp (j : ℕ) : MvPolynomial.aeval y (MvPolynomial.psum (Fin n) ℝ j) = ps y j := by
    simp [MvPolynomial.psum, ps, map_sum]
  rw [sum_filter, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ] at e
  simp only [map_mul, map_natCast, he, hp, map_pow, map_neg, map_one, map_add, map_sum,
    lt_irrefl, ite_false, map_zero, add_zero] at e
  rw [e, mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [ite_eq_left (by omega : k-1-j < k)]
  simp only [map_mul, he, hp, map_pow, map_neg, map_one]
  rw [show k-(k-1-j) = j+1 by omega, ← mul_assoc, ← mul_assoc, ← pow_add,
    show k+1+(k-1-j) = 2*(k-j)+j by omega, pow_add, pow_mul]
  norm_num
  ring

def pad (i k : ℕ) := if i ≤ k then el y (k-i) else 0

lemma newton_two (k : ℕ) : ((k:ℝ)+2) * el y (k+2) = ps y 1 * el y (k+1) - ps y 2 * el y k +
    ps y 3 * pad y 3 (k+2) - ps y 4 * pad y 4 (k+2) +
      ∑ j ∈ range (k-2), (-1)^j * ps y (j+5) * el y (k-3-j) := by
  have e := newton y (k+2)
  push_cast at e
  rw [e]
  match k with
  | 0 => simp [sum_range_succ, pad]; ring
  | 1 => simp [sum_range_succ, pad]; ring
  | k+2 =>
    rw [sum_range_succ', sum_range_succ', sum_range_succ', sum_range_succ']
    simp only [pad, show 3 ≤ k+2+2 by omega, show 4 ≤ k+2+2 by omega, ite_true]
    have h : ∑ j ∈ range k, (-1:ℝ)^(j+1+1+1+1) * ps y (j+1+1+1+1+1) * el y (k+2+1-(j+1+1+1+1)) =
        ∑ j ∈ range (k+2-2), (-1)^j * ps y (j+5) * el y (k+2-3-j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [show k+2+1-(j+1+1+1+1) = k+2-3-j by omega]
      ring
    rw [h]
    simp only [zero_add, Nat.reduceAdd, show k+2+1-0 = k+2+1 by omega, show k+2+1-1 = k+2 by omega,
      show k+2+1-2 = k+2+2-3 by omega, show k+2+1-3 = k+2+2-4 by omega]
    ring

end

namespace Reg
variable (r : Reg)

def y (x : Cube r.n) (i : Fin r.n) := r.u i * sg (x i)
def e (k : ℕ) (r : Reg) (x : Cube r.n) := el (r.y x) k

lemma sg_two (b : Bool) : sg b^2 = 1 := by cases b <;> simp [sg]

lemma ps_one (x) : ps (r.y x) 1 = r.U x := by simp [ps, y, U, lin]
lemma ps_two (x) : ps (r.y x) 2 = 1 := by
  simp only [ps, y, mul_pow, sg_two, mul_one, r.hu]
lemma ps_three (x) : ps (r.y x) 3 = Z r.u x := by
  simp only [ps, y, mul_pow, Z, lin, pow_succ (sg _) 2, sg_two, one_mul]
lemma ps_four (x) : ps (r.y x) 4 = r.B := by
  simp only [ps, y, mul_pow, B, mass4, show 4=2*2 from rfl, pow_mul (sg _), sg_two, one_pow, mul_one]

lemma y_abs (x i) : |r.y x i| = |r.u i| := by rw [y, abs_mul, abs_sg, mul_one]

lemma ps_small (x) (j : ℕ) : |ps (r.y x) (j+5)| ≤ 801*r.h*r.B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [B, mass4, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_pow, y_abs, show j+5 = j+(1+4) by ring, pow_add, pow_add, pow_one,
    show |r.u i|^4 = r.u i^4 by simpa using Even.pow_abs (by decide : Even 4) (r.u i)]
  refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) (r.u1 i))).trans ?_
  exact mul_le_mul_of_nonneg_right (r.um i) (by positivity)

lemma ps_unit (x) (j : ℕ) : |ps (r.y x) (j+2)| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← r.hu]
  refine sum_le_sum fun i _ => ?_
  rw [abs_pow, y_abs, pow_add, sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (r.u1 i))

lemma moE (k : ℕ) : Mo (N := Reg.n) (e k) (fun _ => 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  cases k with
  | zero => exact Mo.const (c := fun _ => 1) (by simp) |>.dom fun r x => by simp [e, el_zero]
  | succ k =>
    have h : Mo (N := Reg.n) (fun r x => ∑ j ∈ range (k+1),
        (-1:ℝ)^j * ps (r.y x) (j+1) * e (k-j) r x) (fun _ => 1) := by
      refine Mo.sum _ (fun _ => zero_le_one) fun j _ => ?_
      have hp : Mo (N := Reg.n) (fun r x => ps (r.y x) (j+1)) (fun _ => 1) := by
        cases j with
        | zero => exact moU.dom fun r x => by rw [zero_add, ps_one]
        | succ j =>
          exact (Mo.const (c := fun _ => (1:ℝ)) (δ := fun _ => 1) (by simp)).dom fun r x => by
            rw [abs_one]; exact r.ps_unit x j
      have := ((hp.cmul ((-1)^j)).mul (ih (k-j) (by omega)) (fun _ => zero_le_one) (fun _ => zero_le_one))
      simpa only [mul_one] using this
    refine (h.cmul (((k:ℝ)+1)⁻¹)).dom fun r x => le_of_eq (congrArg abs ?_)
    have hn := newton (r.y x) (k+1)
    push_cast at hn
    unfold e
    rw [← hn, inv_mul_cancel_left₀ (by positivity)]

/-- An entire polynomial evaluated at the rotated form. -/
def ev (p : Polynomial ℝ) (r : Reg) (x : Cube r.n) := p.eval (r.U x)

lemma moP (p : Polynomial ℝ) : Mo (N := Reg.n) (ev p) (fun _ => 1) := moU.poly p

def D (i k : ℕ) (r : Reg) (x : Cube r.n) :=
  pad (r.y x) i k - ev (Polynomial.derivative^[i] (hp k)) r x

def main (k : ℕ) (r : Reg) (x : Cube r.n) := ev (hp k) r x +
  Z r.u x * ev (Polynomial.derivative^[3] (hp k)) r x / 3 -
  r.B * ev (Polynomial.derivative^[4] (hp k)) r x / 4

def err (k : ℕ) (r : Reg) (x : Cube r.n) := e k r x - main k r x

lemma hp0 (r : Reg) : 0 ≤ r.h := r.p.pos.le
lemma hσ0 (r : Reg) : 0 ≤ r.h * r.σ := mul_nonneg r.hp0 r.σ0
lemma hβ0 (r : Reg) : 0 ≤ r.h * r.β := mul_nonneg r.hp0 r.β0

lemma moB : Mo (N := Reg.n) (fun r _ => r.B) Reg.β :=
  (Mo.const (δ := fun r : Reg => 10^11*r.β) fun r => by rw [abs_of_nonneg r.B0]; exact r.Bβ).mono
    (fun r => mul_nonneg (by norm_num) r.β0) (by norm_num) fun _ => le_rfl

lemma β_le (r : Reg) : r.β ≤ 1 * (r.h * r.σ) := by
  rw [one_mul, ← r.σsq, sq]; exact mul_le_mul_of_nonneg_right r.σh r.σ0

lemma Mo.nil {δ : Reg → ℝ} (h : ∀ r, 0 ≤ δ r) : Mo (N := Reg.n) (fun _ _ => (0:ℝ)) δ :=
  Mo.const (c := fun _ => (0:ℝ)) fun r => by simpa using h r

lemma moErr (k : ℕ) : Mo (N := Reg.n) (err k) (fun r => r.h * r.β) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k with
  | 0 =>
    exact (Mo.nil hβ0).dom fun r x => by
      simp [err, main, e, el_zero, hp, ev]
  | 1 =>
    refine (Mo.nil hβ0).dom fun r x => ?_
    have hn := newton (r.y x) 1
    simp [el_zero, ps_one] at hn
    simp [err, main, e, hn, hp, ev]
  | k+2 =>
    have moD (i : ℕ) (hi : 1 ≤ i) : Mo (N := Reg.n) (D i (k+2)) (fun r => r.h*r.σ) := by
      by_cases hk : i ≤ k+2
      · have h1 := (ih (k+2-i) (by omega)).mono (ε := fun r : Reg => r.h*r.σ) hβ0 zero_le_one fun r => by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (r.β_le.trans (by
            rw [one_mul]; exact mul_le_of_le_one_left r.σ0 r.h1)) r.hp0
        have h2 := moZ.mul (moP (Polynomial.derivative^[3] (hp (k+2-i)))) hσ0 (fun _ => zero_le_one)
        have h3 := (moB.mul (moP (Polynomial.derivative^[4] (hp (k+2-i)))) β0 (fun _ => zero_le_one)).mono
          (ε := fun r : Reg => r.h*r.σ) (fun r => by rw [mul_one]; exact r.β0) zero_le_one
          fun r => by rw [mul_one]; exact r.β_le
        simp only [mul_one] at h2
        refine ((h1.add (h2.cmul (1/3))).sub (h3.cmul (1/4))).dom fun r x => le_of_eq (congrArg abs ?_)
        rw [D, pad, ite_eq_left hk, hp_iter, ite_eq_left hk, err, main, e]
        ring
      · refine (Mo.nil hσ0).dom fun r x => ?_
        rw [D, pad, ite_eq_right hk, hp_iter, ite_eq_right hk]; simp [ev]
    have a1 := moU.mul (ih (k+1) (by omega)) (fun _ => zero_le_one) hβ0
    have a2 := ih k (by omega)
    have a3 := (moZ.mul (moD 3 (by decide)) hσ0 hσ0).mono (ε := fun r : Reg => r.h*r.β)
      (fun r => mul_nonneg r.hσ0 r.hσ0) zero_le_one fun r => by
        rw [one_mul, show r.h*r.σ*(r.h*r.σ) = r.h*(r.h*r.σ^2) by ring, r.σsq]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left r.β0 r.h1) r.hp0
    have a4 := (moB.mul (moD 4 (by decide)) β0 hσ0).mono (ε := fun r : Reg => r.h*r.β)
      (fun r => mul_nonneg r.β0 r.hσ0) zero_le_one fun r => by
        rw [one_mul, show r.β*(r.h*r.σ) = r.σ*(r.h*r.β) by ring]
        exact mul_le_of_le_one_left r.hβ0 r.σ1
    have a5 : Mo (N := Reg.n) (fun r x => ∑ j ∈ range (k-2), (-1:ℝ)^j * ps (r.y x) (j+5) * e (k-3-j) r x)
        (fun r => r.h*r.β) := by
      refine Mo.sum _ hβ0 fun j _ => ?_
      have hq : Mo (N := Reg.n) (fun r x => ps (r.y x) (j+5)) (fun r => r.h*r.β) :=
        (Mo.const (δ := fun r : Reg => 801*10^11*(r.h*r.β)) (c := fun r : Reg => 801*r.h*r.B) fun r => by
          rw [abs_of_nonneg (by have := r.hp0; have := r.B0; positivity)]
          linarith [mul_le_mul_of_nonneg_left r.Bβ r.hp0]).mono
          (fun r => mul_nonneg (by norm_num) r.hβ0) (by norm_num) (fun _ => le_rfl) |>.dom fun r x =>
            (r.ps_small x j).trans (le_abs_self _)
      simpa only [mul_one] using (hq.cmul ((-1)^j)).mul (moE (k-3-j)) hβ0 (fun _ => zero_le_one)
    simp only [one_mul] at a1
    refine ((((a1.sub a2).add a3).sub a4).add a5 |>.cmul (((k:ℝ)+2)⁻¹)).dom fun r x =>
      le_of_eq (congrArg abs ?_)
    have hk : ((k:ℝ)+2) ≠ 0 := by positivity
    rw [eq_inv_mul_iff_mul_eq₀ hk]
    have hn := newton_two (r.y x) k
    rw [ps_one, ps_two, ps_three, ps_four] at hn
    have h0 := congrArg (Polynomial.eval (r.U x)) (hp_rec_iter 0 k)
    have h3 := congrArg (Polynomial.eval (r.U x)) (hp_rec_iter 3 k)
    have h4 := congrArg (Polynomial.eval (r.U x)) (hp_rec_iter 4 k)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, Function.iterate_zero, id_eq] at h0 h3 h4
    push_cast at h0 h3 h4
    simp only [err, main, e, D, ev]
    linear_combination hn - h0 - Z r.u x/3 * h3 + r.B/4 * h4

end Reg
end
end Halfspace.Noise.Fix
