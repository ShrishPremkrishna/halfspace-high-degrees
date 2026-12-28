import High.FixOdd
import High.FixNewton

/-! The weight of one odd level at least the Gaussian one, up to o(∑ a⁴). -/
namespace Halfspace.Noise.Fix
open Real Finset
noncomputable section
namespace Reg

/-- Families of numbers. -/
def Bd (c δ : Reg → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |c r| ≤ C * δ r

lemma Bd.add {c d δ} (h : Bd c δ) (h' : Bd d δ) : Bd (fun r => c r + d r) δ := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,h'⟩ := h'
  exact ⟨C+D, by positivity, fun r => (abs_add_le _ _).trans (by linarith [h r, h' r])⟩

lemma Bd.cmul {c δ} (a : ℝ) (h : Bd c δ) : Bd (fun r => a * c r) δ := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨|a| * C, by positivity, fun r => by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h r) (abs_nonneg _)⟩

lemma Bd.sum {κ : Type*} (s : Finset κ) {c : κ → Reg → ℝ} {δ} (h : ∀ k ∈ s, Bd (c k) δ) :
    Bd (fun r => ∑ k ∈ s, c k r) δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Bd.congr {c d δ} (h : Bd c δ) (e : ∀ r, d r = c r) : Bd d δ := by
  rwa [show d = c from funext e]

lemma Bd.mul {c d δ ε} (h : Bd c δ) (h' : Bd d ε) : Bd (fun r => c r * d r) (fun r => δ r * ε r) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,h'⟩ := h'
  refine ⟨C*D, by positivity, fun r => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul (h r) (h' r) (abs_nonneg _) ((abs_nonneg _).trans (h r))).trans_eq (by ring)

lemma Bd.mono {c δ ε} (h : Bd c δ) {K : ℝ} (hK : 0 ≤ K) (e : ∀ r, δ r ≤ K * ε r) : Bd c ε := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C*K, by positivity, fun r => (h r).trans
    ((mul_le_mul_of_nonneg_left (e r) hC).trans_eq (by ring))⟩

lemma Bd.of_mo {c δ} (h : Mo (N := Reg.n) (fun r _ => c r) δ) : Bd c δ := by
  obtain ⟨C,hC,h⟩ := h.mean
  exact ⟨C,hC,fun r => by simpa only [Ex_const] using h r⟩

/-- The error scale. -/
def τ (r : Reg) := r.h * r.β

lemma bdB : Bd B β := ⟨10^11, by positivity, fun r => by rw [abs_of_nonneg r.B0]; exact r.Bβ⟩

lemma β_h (r : Reg) : r.β ≤ r.h := r.p.beta'

lemma Lam_sum (a : ℕ → ℝ) (p : Polynomial ℝ) :
    Lam a p = ∑ j ∈ range (p.natDegree+1), p.coeff j * a j := by
  rw [Lam, Polynomial.lsum_apply, Polynomial.sum_over_range _ (by simp)]
  exact sum_congr rfl fun j _ => by simp [mul_comm]

/-- Mean of the sign of the rotated form times a polynomial and a further factor. -/
def SM (p : Polynomial ℝ) (G : ∀ r : Reg, Cube r.n → ℝ) (r : Reg) :=
  Ex (fun x => Real.sign (r.U x) * (ev p r x * G r x))

lemma SM_sum (p : Polynomial ℝ) (G : ∀ r : Reg, Cube r.n → ℝ) (r : Reg) :
    SM p G r = ∑ j ∈ range (p.natDegree+1), p.coeff j * Ex (fun x => sp j (r.U x) * G r x) := by
  simp only [← Ex_mul_left]
  rw [← Ex_sum _ (fun j x => p.coeff j * (sp j (r.U x) * G r x))]
  refine Ex_congr fun x => ?_
  rw [ev, Polynomial.eval_eq_sum_range, sum_mul, mul_sum]
  exact sum_congr rfl fun j _ => by unfold sp; ring

lemma SM_two (p : Polynomial ℝ) (h1 : p.coeff 1 = 0) :
    Bd (fun r => SM p (fun _ _ => 1) r - Lam gm p + r.B*Lam dm p) τ := by
  have h := Bd.sum (range (p.natDegree+1)) (δ := τ)
    (c := fun j r => p.coeff j * (M j r - gm j + r.B*dm j)) fun j _ => by
      by_cases hj : j = 1
      · exact ⟨0, le_rfl, by simp [hj, h1]⟩
      · exact Bd.cmul _ (second j hj)
  refine h.congr fun r => ?_
  rw [SM_sum, Lam_sum, Lam_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by simp only [mul_one, M]; ring

lemma SM_zero (p : Polynomial ℝ) : Bd (fun r => SM p (fun _ _ => 1) r - Lam gm p) Reg.h := by
  have h := Bd.sum (range (p.natDegree+1)) (δ := Reg.h)
    (c := fun j r => p.coeff j * (M j r - gm j)) fun j _ => Bd.cmul _ (leading j)
  refine h.congr fun r => ?_
  rw [SM_sum, Lam_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by simp only [mul_one, M]; ring

lemma Z_bits (j : ℕ) : Bd (fun r => Ex (fun x => sp (j+2) (r.U x) * Z r.u x) -
    r.B*((j+2)*gm (j+1))) τ := by
  obtain ⟨C,hC,b⟩ := bit1 j
  have h1 : Bd (fun r => Ex (fun x => sp (j+2) (r.U x) * Z r.u x) - r.B*((j+2)*M (j+1) r)) τ := by
    refine ⟨C*(801*10^11), by positivity, fun r => ?_⟩
    have s := r.sum_bits (fun i => r.u i^3) (fun x => sp (j+2) (r.U x)) _ _ (b r)
    have e : ∑ i, r.u i^3*(r.u i*(((j:ℝ)+2)*M (j+1) r)) = r.B*((j+2)*M (j+1) r) := by
      rw [B, mass4, sum_mul]; exact sum_congr rfl fun i _ => by ring
    rw [e] at s
    refine s.trans ?_
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left r.sixth hC).trans_eq (by unfold τ; ring))
    rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [abs_pow]; ring
  have h2 := ((bdB.mul (leading (j+1))).cmul ((j:ℝ)+2)).mono (ε := τ) zero_le_one fun r => by
    unfold τ; linarith [mul_comm r.h r.β]
  refine (h1.add h2).congr fun r => ?_
  ring

lemma Lam_deriv (p : Polynomial ℝ) : Lam gm (Polynomial.derivative p) =
    ∑ j ∈ range (p.natDegree+1), p.coeff j * (j * gm (j-1)) := by
  conv_lhs => rw [p.as_sum_range' (p.natDegree+1) (Nat.lt_succ_self _)]
  rw [Polynomial.derivative_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.derivative_monomial, Lam_mono]; ring

lemma SM_Z (p : Polynomial ℝ) (h0 : p.coeff 0 = 0) (h1 : p.coeff 1 = 0) :
    Bd (fun r => SM p (fun r => Z r.u) r - r.B*Lam gm (Polynomial.derivative p)) τ := by
  have h := Bd.sum (range (p.natDegree+1)) (δ := τ)
    (c := fun j r => p.coeff j * (Ex (fun x => sp j (r.U x) * Z r.u x) - r.B*(j*gm (j-1)))) fun j _ => by
      match j with
      | 0 => exact ⟨0, le_rfl, by simp [h0]⟩
      | 1 => exact ⟨0, le_rfl, by simp [h1]⟩
      | j+2 =>
        refine Bd.cmul _ ((Z_bits j).congr fun r => ?_)
        push_cast; rfl
  refine h.congr fun r => ?_
  rw [SM_sum, Lam_deriv, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Replace the original sign on a polynomial with a zero of order i. -/
lemma swap (i : ℕ) (p : Polynomial ℝ) (hp : ∀ l < i, p.coeff l = 0) {G : ∀ r : Reg, Cube r.n → ℝ}
    {ε : Reg → ℝ} (h0 : ∀ r, 0 ≤ ε r) (hG : Mo (N := Reg.n) G ε) :
    Bd (fun r => Ex (fun x => r.f x*(ev p r x*G r x)) - SM p G r) (fun r => r.σ^i*ε r) := by
  obtain ⟨q,hq0⟩ := Polynomial.X_pow_dvd_iff.mpr hp
  have hq : Mo (N := Reg.n) (fun r x => ev q r x * G r x) ε := by
    simpa only [one_mul] using (moP q).mul hG (fun _ => zero_le_one) h0
  obtain ⟨C,hC,h⟩ := change (q := fun r x => ev q r x * G r x) i h0 hq
  refine ⟨C,hC,fun r => ?_⟩
  have e (x : Cube r.n) : ev p r x*G r x = r.U x^i*(ev q r x*G r x) := by
    unfold ev; rw [hq0, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc]
  have h' := h r
  simp only [← e] at h'
  exact h'

/-- The square root of the first level. -/
def w (r : Reg) := √(W r.a)

lemma w_close : Bd (fun r => r.w - k0) β := ⟨72000, by norm_num, fun r => sqrt_W_close r.a r.p.unit⟩
lemma mean_U (r : Reg) : Ex (fun x => r.f x*r.U x) = r.w := Ex_direction r.a r.p.unit
lemma mean_Z (r : Reg) : Ex (fun x => r.f x*Z r.u x) = r.B*r.w := Ex_sign_Z r.a r.p.unit

lemma mean_const (a : ℝ) (r : Reg) : ev (Polynomial.C a) r = fun _ => a := by funext x; simp [ev]

lemma coeff_deriv_zero (k : ℕ) (hk : Even k) : (Polynomial.derivative (hp k)).coeff 0 = 0 := by
  rw [Polynomial.coeff_derivative, hp_parity k (0+1) (by grind)]; ring

/-- The correlation with the k-th test, k = j+3 odd. -/
theorem corr (j : ℕ) (hj : Even j) : Bd (fun r => Ex (fun x => r.f x*e (j+3) r x) -
    (z0 (j+2)*(r.w-k0) + Lam gm (hp (j+3)) + r.B*(k0*z0 j/4))) τ := by
  have hβτ (r : Reg) : r.σ^3 ≤ 1*τ r := by
    unfold τ; rw [one_mul, pow_succ, r.σsq, mul_comm]; exact mul_le_mul_of_nonneg_right r.σh r.β0
  -- the error of the expansion
  have t0 : Bd (fun r => Ex (fun x => r.f x*err (j+3) r x)) τ := by
    obtain ⟨C,hC,h⟩ := (moErr (j+3)).mean
    exact ⟨C,hC,fun r => (abs_Ex_le _).trans ((Ex_mono fun x => sign_prod_le _ _).trans (h r))⟩
  -- the main polynomial
  let ρ := hp (j+3) - Polynomial.C (z0 (j+2))*Polynomial.X
  have c1 : (hp (j+3)).coeff 1 = z0 (j+2) := by
    have h := Polynomial.coeff_derivative (hp (j+3)) 0
    rw [hp_deriv, Polynomial.coeff_zero_eq_eval_zero] at h
    simp at h; exact h.symm
  have hρ : ∀ l < 3, ρ.coeff l = 0 := by
    intro l hl
    interval_cases l
    · simp [ρ, hp_parity (j+3) 0 (by grind)]
    · simp [ρ, c1]
    · simp [ρ, hp_parity (j+3) 2 (by grind), Polynomial.coeff_X]
  have mo1 : Mo (N := Reg.n) (fun _ _ => (1:ℝ)) (fun _ => 1) := Mo.const (c := fun _ => 1) (by simp)
  have t1 := ((swap 3 ρ hρ (fun _ => zero_le_one) mo1).mono (ε := τ) zero_le_one
    fun r => by rw [mul_one]; exact hβτ r).add (SM_two ρ (hρ 1 (by decide)))
  have L1 : Lam gm ρ = Lam gm (hp (j+3)) - z0 (j+2)*k0 := by
    rw [map_sub, Lam_C_mul, ← Polynomial.monomial_one_one_eq_X, Lam_mono]; simp [gm]
  have L2 : Lam dm ρ = Lam dm (hp (j+3)) := by
    rw [map_sub, Lam_C_mul, ← Polynomial.monomial_one_one_eq_X, Lam_mono]; simp [dm]
  have E1 (r : Reg) : Ex (fun x => r.f x*ev (hp (j+3)) r x) =
      z0 (j+2)*r.w + Ex (fun x => r.f x*(ev ρ r x*1)) := by
    rw [← mean_U, ← Ex_mul_left, ← Ex_add]
    refine Ex_congr fun x => ?_
    simp only [ev, ρ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
  -- the cubic correction
  let ρ' := hp j - Polynomial.C (z0 j)
  have hρ' : ∀ l < 2, ρ'.coeff l = 0 := by
    intro l hl
    interval_cases l
    · simp [ρ', z0, Polynomial.coeff_zero_eq_eval_zero]
    · simp [ρ', hp_parity j 1 (by grind), Polynomial.coeff_C]
  have t2 := ((swap 2 ρ' hρ' hσ0 moZ).mono (ε := τ) zero_le_one fun r => by
    rw [one_mul, r.σsq, τ, mul_comm r.h r.β]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right r.hp0 r.σ1) r.β0).add
      (SM_Z ρ' (hρ' 0 (by decide)) (hρ' 1 (by decide)))
  have D2 : Polynomial.derivative ρ' = Polynomial.derivative (hp j) := by simp [ρ']
  have t2' := ((bdB.mul w_close).cmul (z0 j)).mono (ε := τ) zero_le_one fun r => by
    rw [one_mul, τ]; exact mul_le_mul_of_nonneg_right r.β_h r.β0
  have E2 (r : Reg) : Ex (fun x => r.f x*(Z r.u x*ev (hp j) r x)) =
      z0 j*(r.B*r.w) + Ex (fun x => r.f x*(ev ρ' r x*Z r.u x)) := by
    rw [← mean_Z, ← Ex_mul_left, ← Ex_add]
    refine Ex_congr fun x => ?_
    simp only [ev, ρ', Polynomial.eval_sub, Polynomial.eval_C]; ring
  -- the quartic correction
  have t3 := (((swap 1 (Polynomial.derivative (hp j)) (fun l hl => by
      interval_cases l; exact coeff_deriv_zero j hj) (fun _ => zero_le_one) mo1).mono (ε := Reg.h) zero_le_one
      fun r => by rw [pow_one, mul_one, one_mul]; exact r.σh).add (SM_zero (Polynomial.derivative (hp j))))
  have t3' := (bdB.mul t3).mono (ε := τ) zero_le_one fun r => by rw [one_mul, τ, mul_comm]
  have E (r : Reg) : Ex (fun x => r.f x*e (j+3) r x) = Ex (fun x => r.f x*ev (hp (j+3)) r x) +
      1/3*Ex (fun x => r.f x*(Z r.u x*ev (hp j) r x)) -
      r.B/4*Ex (fun x => r.f x*(ev (Polynomial.derivative (hp j)) r x*1)) + Ex (fun x => r.f x*err (j+3) r x) := by
    rw [← Ex_mul_left, ← Ex_mul_left, ← Ex_add, ← Ex_sub, ← Ex_add]
    refine Ex_congr fun x => ?_
    have h3 : Polynomial.derivative^[3] (hp (j+3)) = hp j := by rw [hp_iter]; simp
    have h4 : Polynomial.derivative^[4] (hp (j+3)) = Polynomial.derivative (hp j) := by
      rw [Function.iterate_succ_apply', h3]
    rw [err, main, h3, h4]; ring
  refine ((((t1.add (t2.cmul (1/3))).add (t2'.cmul (1/3))).add (t3'.cmul (-1/4))).add t0).congr fun r => ?_
  have hc := corr_hp j
  rw [E, E1, E2, L1, L2, D2]
  linear_combination -r.B/12*hc

/-- Squares of the coefficients of the test. -/
def sq (r : Reg) (i : Fin r.n) := r.u i^2

lemma sq_one (r : Reg) : ps r.sq 1 = 1 := by simp [ps, sq, r.hu]
lemma sq_two (r : Reg) : ps r.sq 2 = r.B := by
  simp only [ps, sq, ← pow_mul]; rfl
lemma sq_small (j : ℕ) : Bd (fun r => ps r.sq (j+3)) τ := by
  refine ⟨801*10^11, by positivity, fun r => ?_⟩
  refine le_trans ?_ r.sixth
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [sq, abs_pow, abs_pow, ← pow_mul, ← pow_succ', show 2*(j+3) = (2*j+1)+(4+1) by ring, pow_add]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) (r.u1 i))

lemma sq_bd (j : ℕ) : Bd (fun r => ps r.sq (j+1)) (fun _ => 1) := by
  refine ⟨1, zero_le_one, fun r => ?_⟩
  rw [mul_one, ← r.hu]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [sq, abs_pow, abs_pow, ← pow_mul, show 2*(j+1) = 2*j+2 by ring, pow_add, sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (r.u1 i))

lemma el_bd (k : ℕ) : Bd (fun r => el r.sq k) (fun _ => 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  cases k with
  | zero => exact ⟨1, zero_le_one, fun r => by simp [el_zero]⟩
  | succ k =>
    have h : Bd (fun r => ∑ j ∈ range (k+1), (-1:ℝ)^j*(ps r.sq (j+1)*el r.sq (k-j))) (fun _ => 1) :=
      Bd.sum _ fun j _ => Bd.cmul _ (((sq_bd j).mul (ih (k-j) (by omega))).mono zero_le_one (by simp))
    refine (h.cmul (((k:ℝ)+1)⁻¹)).congr fun r => ?_
    have hn := newton r.sq (k+1)
    push_cast at hn
    simp only [Nat.add_sub_cancel, mul_assoc] at hn
    rw [← hn, inv_mul_cancel_left₀ (by positivity)]

lemma pad_bd (i k : ℕ) : Bd (fun r => pad r.sq i k) (fun _ => 1) := by
  by_cases h : i ≤ k
  · simpa only [pad, h, ite_true] using el_bd (k-i)
  · simp only [pad, h, ite_false]; exact ⟨0, le_rfl, by simp⟩

theorem norm_test (k : ℕ) :
    Bd (fun r => (k.factorial:ℝ)*el r.sq k - 1 + (k:ℝ)*(k-1)/2*r.B) τ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k with
  | 0 => exact ⟨0, le_rfl, fun r => by simp [el_zero]⟩
  | 1 =>
    refine ⟨0, le_rfl, fun r => ?_⟩
    have hn := newton r.sq 1
    simp [el_zero, sq_one] at hn
    simp [hn]
  | k+2 =>
    have s (i) {c : Reg → ℝ} (hc : Bd c (fun _ => 1)) : Bd (fun r => ps r.sq (i+3)*c r) τ :=
      ((sq_small i).mul hc).mono zero_le_one (by simp)
    have h5 : Bd (fun r => ∑ j ∈ range (k-2), (-1:ℝ)^j*(ps r.sq (j+5)*el r.sq (k-3-j))) τ :=
      Bd.sum _ fun j _ => Bd.cmul _ (s (j+2) (el_bd _))
    have hR := ((s 0 (pad_bd 3 (k+2))).add ((s 1 (pad_bd 4 (k+2))).cmul (-1))).add h5
    have hB1 := (bdB.mul (ih k (by omega))).mono (ε := τ) zero_le_one fun r => by
      rw [one_mul]; exact mul_le_of_le_one_left r.hβ0 (r.β_h.trans r.h1)
    have hB2 := (bdB.mul bdB).mono (ε := τ) zero_le_one fun r => by
      rw [one_mul]; exact mul_le_mul_of_nonneg_right r.β_h r.β0
    refine (((ih (k+1) (by omega)).add (hB1.cmul (-((k:ℝ)+1)))).add
      ((hB2.cmul (((k:ℝ)+1)*(k*(k-1)/2))).add (hR.cmul ((k+1).factorial:ℝ)))).congr fun r => ?_
    have hn := newton_two r.sq k
    simp only [sq_one, sq_two, mul_assoc] at hn
    rw [Nat.factorial_succ (k+1), show ((((k+1+1)*(k+1).factorial : ℕ):ℝ)*el r.sq (k+2)) =
      ((k+1).factorial:ℝ)*(((k:ℝ)+2)*el r.sq (k+2)) by push_cast; ring, hn, Nat.factorial_succ k]
    push_cast
    ring

end Reg

/-- Weight of a function on one level. -/
def level {n : ℕ} (f : Cube n → ℝ) (k : ℕ) := ∑ A ∈ powersetCard k univ, coeff f A^2

/-- Any multiple of an elementary symmetric test bounds a level below. -/
lemma level_test {n : ℕ} (f : Cube n → ℝ) (u : Fin n → ℝ) (k : ℕ) (c : ℝ) :
    2*c*Ex (fun x => f x*el (fun i => u i*sg (x i)) k) - c^2*el (fun i => u i^2) k ≤ level f k := by
  have h : Ex (fun x => f x*el (fun i => u i*sg (x i)) k) =
      ∑ A ∈ powersetCard k univ, (∏ i ∈ A, u i)*coeff f A := by
    unfold el coeff
    simp only [mul_sum, ← Ex_mul_left]
    rw [Ex_sum]
    refine sum_congr rfl fun A _ => Ex_congr fun x => ?_
    rw [prod_mul_distrib, walsh]; ring
  rw [h, el, level, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun A _ => ?_
  rw [prod_pow]
  nlinarith [sq_nonneg (c*(∏ i ∈ A, u i) - coeff f A)]

/-- The Gaussian weight of level k. -/
def gauss (k : ℕ) := k0^2*((k-1).factorial:ℝ)*z0 (k-1)^2/k

/-- Every odd level from three on, for regular strict homogeneous halfspaces. -/
theorem level_low (j : ℕ) (hj : Even j) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Reg, k0 ≤ r.w →
    gauss (j+3) - C*(r.h*r.β) ≤ level r.f (j+3) := by
  obtain ⟨C,hC,h1⟩ := Reg.corr j hj
  obtain ⟨D,hD,h2⟩ := Reg.norm_test (j+3)
  let c := ((j+2).factorial:ℝ)*k0*z0 (j+2)
  have hf : (0:ℝ) < (j+3).factorial := by exact_mod_cast (j+3).factorial_pos
  have hf2 : ((j+3).factorial:ℝ) = ((j:ℝ)+3)*(j+2).factorial := by
    rw [Nat.factorial_succ (j+2)]; push_cast; ring
  refine ⟨2*|c| *C + c^2/(j+3).factorial*D, by positivity, fun r hr => ?_⟩
  have t := level_test r.f r.u (j+3) c
  have a1 := h1 r
  have a2 := h2 r
  have b1 := (abs_le.mp ((abs_mul (2*c) _).le.trans (mul_le_mul_of_nonneg_left a1 (abs_nonneg _)))).1
  have b2 := mul_le_mul_of_nonneg_left (abs_le.mp a2).2 (show 0 ≤ c^2/(j+3).factorial by positivity)
  rw [abs_mul, abs_two] at b1
  change 2*c*Ex (fun x => r.f x*Reg.e (j+3) r x) - c^2*el r.sq (j+3) ≤ _ at t
  have m := mean_hp (j+2)
  have z := z0_rec j
  push_cast at m b2
  have hg : c*Lam gm (hp (j+3)) = gauss (j+3) := by
    unfold gauss
    rw [show j+3-1 = j+2 by omega, eq_div_iff (by positivity)]
    push_cast
    linear_combination c*m
  have hc : c^2/(j+3).factorial = gauss (j+3) := by
    unfold gauss
    rw [show j+3-1 = j+2 by omega, hf2, div_eq_div_iff (by positivity) (by positivity)]
    push_cast; ring
  have hs : c^2/(j+3).factorial*(((j+3).factorial:ℝ)*el r.sq (j+3)) = c^2*el r.sq (j+3) := by
    field_simp
  have hz : 0 ≤ c*(z0 (j+2)*(r.w-k0)) := by
    have : c*(z0 (j+2)*(r.w-k0)) = (j+2).factorial*k0*z0 (j+2)^2*(r.w-k0) := by ring
    rw [this]
    have := sub_nonneg.mpr hr
    have := k0_pos
    positivity
  have hG : ((j:ℝ)+3)*gauss (j+3) = c*k0*z0 (j+2) := by
    unfold gauss; rw [show j+3-1 = j+2 by omega]; push_cast; field_simp
    simp only [c]; ring
  have cancel : 2*c*(r.B*(k0*z0 j/4)) + gauss (j+3)*(((j:ℝ)+3)*((j:ℝ)+3-1)/2*r.B) = 0 := by
    linear_combination r.B*((j:ℝ)+2)/2*hG + c*k0*r.B/2*z
  rw [hc] at b2 hs
  rw [hc]
  unfold Reg.τ at b1 b2
  linarith only [t,b1,b2,hg,hs,hz,cancel]

#print axioms level_low
end
end Halfspace.Noise.Fix
