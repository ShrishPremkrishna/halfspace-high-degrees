import High.FixCube

/-! Every odd absolute moment to second order, by one replacement identity per bit. -/
namespace Halfspace.Noise.Fix
open Real Finset
noncomputable section

/-- sign(x) x^j. -/
def sp (j : ℕ) (x : ℝ) := Real.sign x * x^j

lemma sp_deriv (i : ℕ) (x : ℝ) : HasDerivAt (sp (i+2)) (((i:ℝ)+2)*sp (i+1) x) x := by
  have h := signed_deriv (f := fun x => x^(i+2)) (g := fun x => ((i:ℝ)+2)*x^(i+1))
    (fun x => by simpa using hasDerivAt_pow (i+2) x) (by simp) (by simp) x
  refine h.congr_deriv ?_
  unfold sp; ring

lemma sp_abs (j : ℕ) (x : ℝ) : |sp j x| ≤ |x|^j := by
  rw [← abs_pow]; exact sign_prod_le _ _

lemma sp_lip (j : ℕ) {x y R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |sp (j+1) x - sp (j+1) y| ≤ (j+1)*R^j*|x-y| := by
  have hR := (abs_nonneg x).trans hx
  induction j with
  | zero =>
    have e (z : ℝ) : sp (0+1) z = |z| := by rw [sp, zero_add, pow_one, sign_mul_abs']
    rw [e,e]; simpa using abs_abs_sub_abs_le_abs_sub x y
  | succ j ih =>
    have e : sp (j+1+1) x - sp (j+1+1) y = x*(sp (j+1) x - sp (j+1) y) + (x-y)*sp (j+1) y := by
      unfold sp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hx ih (abs_nonneg _) hR
    have h2 := mul_le_mul_of_nonneg_left ((sp_abs (j+1) y).trans (pow_le_pow_left₀ (abs_nonneg _) hy _)) (abs_nonneg (x-y))
    push_cast
    refine (add_le_add h1 h2).trans_eq ?_
    ring

/-- The trapezoid rule with its cubic term, with constants on the segment only. -/
lemma trap3 {F F1 F2 F3 : ℝ → ℝ} {C : ℝ} (x y : ℝ) (h1 : ∀ z, HasDerivAt F (F1 z) z)
    (h2 : ∀ z, HasDerivAt F1 (F2 z) z) (h3 : ∀ z, HasDerivAt F2 (F3 z) z) (hC : 0 ≤ C)
    (hl : ∀ w, |w-x| ≤ |y-x| → |F3 x - F3 w| ≤ C*|w-x|) :
    |F y - F x - (y-x)/2*(F1 x+F1 y) + (y-x)^3/12*F3 x| ≤ C/2*|y-x|^4 := by
  let T := fun z => F z - F x - (z-x)/2*(F1 x+F1 z) + (z-x)^3/12*F3 x
  let U := fun z => (F1 z-F1 x)/2 - (z-x)/2*F2 z + (z-x)^2/4*F3 x
  have dt (z : ℝ) : HasDerivAt T (U z) z := by
    have hd := (hasDerivAt_id' z).sub_const x
    refine ((((h1 z).sub_const (F x)).sub ((hd.div_const 2).mul ((h2 z).const_add (F1 x)))).add
      (((hd.pow 3).div_const 12).mul_const (F3 x))).congr_deriv ?_
    simp only [U, Nat.cast_ofNat]; ring
  have du (z : ℝ) : HasDerivAt U ((z-x)/2*(F3 x-F3 z)) z := by
    have hd := (hasDerivAt_id' z).sub_const x
    refine ((((h2 z).sub_const (F1 x)).div_const 2).sub ((hd.div_const 2).mul (h3 z)) |>.add
      (((hd.pow 2).div_const 4).mul_const (F3 x))).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have hu (z : ℝ) (hz : |z-x| ≤ |y-x|) : |U z| ≤ C/2*|y-x|^3 := by
    have h := local_mvt (x := x) (y := z) (C := C/2*|y-x|^2) du (fun w hw => by
      have hwy := hw.trans hz
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      calc
        _ ≤ |y-x|/2*(C*|y-x|) := mul_le_mul (by gcongr)
          ((hl w hwy).trans (mul_le_mul_of_nonneg_left hwy hC)) (abs_nonneg _) (by positivity)
        _ = _ := by ring)
    rw [show U x = 0 by simp [U], sub_zero] at h
    rw [pow_succ, ← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have h := local_mvt (x := x) (y := y) dt hu
  rw [show T x = 0 by simp [T], sub_zero, mul_assoc, ← pow_succ] at h
  exact h

/-- The first-order rule, likewise. -/
lemma trap1 {F F1 : ℝ → ℝ} {C : ℝ} (x y : ℝ) (h1 : ∀ z, HasDerivAt F (F1 z) z) (hC : 0 ≤ C)
    (hl : ∀ w, |w-x| ≤ |y-x| → |F1 x - F1 w| ≤ C*|w-x|) :
    |F y - F x - (y-x)/2*(F1 x+F1 y)| ≤ 2*C*|y-x|^2 := by
  have h := local_mvt (x := x) (y := y) (C := C*|y-x|)
    (fun z => (h1 z).sub ((hasDerivAt_id' z).mul_const (F1 x))) fun z hz => by
      rw [one_mul, abs_sub_comm]; exact (hl z hz).trans (mul_le_mul_of_nonneg_left hz hC)
  have h' := mul_le_mul_of_nonneg_left (hl y le_rfl) (abs_nonneg ((y-x)/2))
  rw [← abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h'
  have e : F y - F x - (y-x)/2*(F1 x+F1 y) = (F y - y*F1 x - (F x - x*F1 x)) + (y-x)/2*(F1 x-F1 y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h h').trans ?_)
  nlinarith [mul_nonneg hC (sq_nonneg |y-x|)]

/-- Average over the pair of points that differ in bit i. -/
lemma pair_trap3 {n : ℕ} (u : Fin n → ℝ) (i : Fin n) {F F1 F3 : ℝ → ℝ} (K : Cube n → ℝ)
    (h : ∀ x, |F (lin u (fl i x)) - F (lin u x) - (lin u (fl i x)-lin u x)/2*(F1 (lin u x)+F1 (lin u (fl i x))) +
      (lin u (fl i x)-lin u x)^3/12*F3 (lin u x)| ≤ K x) :
    |Ex (fun x => F (lin u x)*sg (x i)) - u i*Ex (fun x => F1 (lin u x)) +
      u i^3/3*Ex (fun x => F3 (lin u x))| ≤ Ex K := by
  have hav : Ex (fun x => (F1 (lin u x)+F1 (lin u (fl i x)))/2) = Ex (fun x => F1 (lin u x)) := by
    rw [Ex_div, Ex_add, Ex_equiv (fl i) (fun x => F1 (lin u x))]; ring
  rw [← flip_mean i (fun x => F (lin u x)), ← hav, ← Ex_mul_left, ← Ex_mul_left, ← Ex_sub, ← Ex_add]
  refine (abs_Ex_le _).trans (Ex_mono fun x => ?_)
  have ht := h x
  have h0 := (abs_nonneg _).trans ht
  rw [lin_fl, sub_right_comm (lin u x) (2*_) (lin u x), sub_self, zero_sub] at ht
  rw [lin_fl]
  cases e : x i <;> rw [e] at ht <;> norm_num [sg] at ht ⊢ <;>
    rw [abs_le] at ht ⊢ <;> constructor <;> linarith [ht.1,ht.2]

namespace Reg

/-- The signed moments of the rotated form. -/
def M (j : ℕ) (r : Reg) := Ex (fun x => sp j (r.U x))

lemma flip_dist (r : Reg) (i x) : |lin r.u (fl i x) - lin r.u x| = 2*|r.u i| := by
  rw [lin_fl, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_mul, abs_sg, mul_one, abs_two]

/-- On the segment between the two points the form stays within 4(1+|U|). -/
lemma segment (r : Reg) (i x) {w : ℝ} (hw : |w-lin r.u x| ≤ |lin r.u (fl i x)-lin r.u x|) :
    |w| ≤ 4*(1+|r.U x|) := by
  rw [flip_dist] at hw
  have := r.u1 i
  have h := abs_sub_abs_le_abs_sub w (lin r.u x)
  unfold U
  linarith [abs_nonneg (lin r.u x)]

lemma seg_self (r : Reg) (x) : |lin r.u x| ≤ 4*(1+|r.U x|) := by
  unfold U; linarith [abs_nonneg (lin r.u x)]

lemma growth (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Reg, Ex (fun x => (4*(1+|r.U x|))^k) ≤ C := by
  have h : Mo (N := Reg.n) (fun r x => 4*(1+|r.U x|)) (fun _ => 1) :=
    ((Mo.const (c := fun _ => (1:ℝ)) (by simp)).add (moU.dom fun r x => by rw [abs_abs])).cmul 4
  obtain ⟨C,hC,h⟩ := h k
  refine ⟨C, hC, fun r => ?_⟩
  have := h r
  rw [one_pow, mul_one] at this
  simpa only [abs_of_nonneg (show (0:ℝ) ≤ 4*(1+|r.U _|) by positivity)] using this

/-- One bit, to fourth order. -/
lemma bit3 (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Reg) (i : Fin r.n),
    |Ex (fun x => sp (j+4) (r.U x)*sg (x i)) - r.u i*(((j:ℝ)+4)*M (j+3) r) +
      r.u i^3/3*(((j:ℝ)+4)*(j+3)*(j+2)*M (j+1) r)| ≤ C*|r.u i|^4 := by
  obtain ⟨C,hC,h⟩ := growth j
  let c : ℝ := ((j:ℝ)+4)*(j+3)*(j+2)
  have hc : 0 ≤ c := by positivity
  refine ⟨8*(c*(j+1)*C), by positivity, fun r i => ?_⟩
  have t := pair_trap3 r.u i (F := sp (j+4)) (F1 := fun z => ((j:ℝ)+4)*sp (j+3) z)
    (F3 := fun z => c*sp (j+1) z) (fun x => 8*(c*(j+1))*|r.u i|^4*(4*(1+|r.U x|))^j) fun x => by
      have d1 (z : ℝ) : HasDerivAt (sp (j+4)) (((j:ℝ)+4)*sp (j+3) z) z :=
        (sp_deriv (j+2) z).congr_deriv (by push_cast; ring)
      have d2 (z : ℝ) : HasDerivAt (fun z => ((j:ℝ)+4)*sp (j+3) z) (((j:ℝ)+4)*(j+3)*sp (j+2) z) z :=
        ((sp_deriv (j+1) z).const_mul _).congr_deriv (by push_cast; ring)
      have d3 (z : ℝ) : HasDerivAt (fun z => ((j:ℝ)+4)*(j+3)*sp (j+2) z) (c*sp (j+1) z) z :=
        ((sp_deriv j z).const_mul _).congr_deriv (by simp only [c]; ring)
      have h := trap3 (C := c*((j+1)*(4*(1+|r.U x|))^j)) (lin r.u x) (lin r.u (fl i x)) d1 d2 d3
        (by positivity) fun w hw => by
          rw [← mul_sub, abs_mul, abs_of_nonneg hc, abs_sub_comm w]
          exact (mul_le_mul_of_nonneg_left (sp_lip j (r.seg_self x) (r.segment i x hw)) hc).trans_eq (by ring)
      refine h.trans (le_of_eq ?_)
      rw [flip_dist]; ring
  simp only [Ex_mul_left] at t
  refine t.trans ?_
  have := mul_le_mul_of_nonneg_left (h r) (show 0 ≤ 8*(c*(j+1))*|r.u i|^4 by positivity)
  exact this.trans_eq (by ring)

lemma bit1 (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Reg) (i : Fin r.n),
    |Ex (fun x => sp (j+2) (r.U x)*sg (x i)) - r.u i*(((j:ℝ)+2)*M (j+1) r)| ≤ C*|r.u i|^2 := by
  obtain ⟨C,hC,h⟩ := growth j
  refine ⟨8*((j+2)*(j+1)*C), by positivity, fun r i => ?_⟩
  have t := pair_trap3 r.u i (F := sp (j+2)) (F1 := fun z => ((j:ℝ)+2)*sp (j+1) z)
    (F3 := fun _ => 0) (fun x => 8*((j+2)*(j+1))*|r.u i|^2*(4*(1+|r.U x|))^j) fun x => by
      have h := trap1 (C := (j+2)*((j+1)*(4*(1+|r.U x|))^j)) (lin r.u x) (lin r.u (fl i x)) (sp_deriv j)
        (by positivity) fun w hw => by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ j+2), mul_assoc, abs_sub_comm w]
          exact mul_le_mul_of_nonneg_left (sp_lip j (r.seg_self x) (r.segment i x hw)) (by positivity)
      rw [mul_zero, add_zero]
      refine h.trans (le_of_eq ?_)
      rw [flip_dist]; ring
  simp only [Ex_mul_left, Ex_const, mul_zero, add_zero] at t
  refine t.trans ?_
  have := mul_le_mul_of_nonneg_left (h r) (show 0 ≤ 8*(((j:ℝ)+2)*(j+1))*|r.u i|^2 by positivity)
  exact this.trans_eq (by ring)

/-- Summation of a one-bit identity against a linear form. -/
lemma sum_bits (r : Reg) (v : Fin r.n → ℝ) (F : Cube r.n → ℝ) (E e : Fin r.n → ℝ)
    (h : ∀ i, |Ex (fun x => F x*sg (x i)) - E i| ≤ e i) :
    |Ex (fun x => F x*lin v x) - ∑ i, v i*E i| ≤ ∑ i, |v i| *e i := by
  rw [Ex_mul_lin, dot, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

lemma even_zero (i : ℕ) (r : Reg) : M (2*i) r = 0 := by
  have h := Ex_equiv (neg (n := r.n)) (fun x => sp (2*i) (r.U x))
  have e (x : Cube r.n) : sp (2*i) (r.U (neg x)) = -sp (2*i) (r.U x) := by
    change sp (2*i) (lin r.u (neg x)) = _
    rw [lin_neg, sp, sp, Real.sign_neg, pow_mul, neg_sq, ← pow_mul]; unfold U; ring
  simp only [e, Ex_neg] at h
  unfold M; linarith

lemma gm_even : ∀ i, gm (2*i) = 0
  | 0 => rfl
  | i+1 => by rw [show 2*(i+1) = 2*i+2 by ring, gm, gm_even i, mul_zero]

lemma dm_even : ∀ i, dm (2*i) = 0
  | 0 => rfl
  | 1 => rfl
  | i+2 => by
    rw [show 2*(i+2) = 2*i+4 by ring, dm, gm_even, show 2*i+2 = 2*(i+1) by ring, dm_even (i+1)]; ring

lemma sixth (r : Reg) : ∑ i, |r.u i| *|r.u i|^4 ≤ 801*10^11*(r.h*r.β) := by
  have h : ∑ i, |r.u i| *|r.u i|^4 ≤ 801*r.h*r.B := by
    rw [B, mass4, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [show |r.u i|^4 = r.u i^4 by simpa using Even.pow_abs (by decide : Even 4) (r.u i)]
    exact mul_le_mul_of_nonneg_right (r.um i) (by positivity)
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_left r.Bβ (show 0 ≤ 801*r.h by have := r.p.pos.le; positivity)
  linarith

/-- The first moment is the only one whose correction is not universal. -/
lemma first (r : Reg) : |M 1 r - k0| ≤ 8*10^11*r.β := by
  have h := X.mean_error r.u r.hu 0
  have e : M 1 r = Ex (fun x => |lin r.u x + 0|) := by
    unfold M U; congr 1; funext x; rw [add_zero, sp, pow_one, sign_mul_abs']
  rw [Q_zero, ← e] at h
  refine h.trans ?_
  have := r.Bβ
  unfold B mass4 at this
  linarith

theorem second : ∀ j : ℕ, j ≠ 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Reg,
    |M j r - gm j + r.B*dm j| ≤ C*(r.h*r.β) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  rcases Nat.even_or_odd' j with ⟨i,h|h⟩
  · exact ⟨0, le_rfl, fun r => by rw [h, even_zero, gm_even, dm_even]; simp⟩
  match j with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 =>
    obtain ⟨C,hC,h⟩ := cube
    refine ⟨C,hC,fun r => ?_⟩
    have e : M 3 r = Ex (fun x => |r.U x|^3) := by
      unfold M; congr 1; funext x; rw [sp, pow_succ |r.U x|, sq_abs, ← sign_mul_abs' (r.U x)]; ring
    have g : gm 3 = 2*k0 := by simp [gm]; norm_num
    rw [e, g]; exact h r
  | 4 => omega
  | j+5 =>
    obtain ⟨C1,h1,b1⟩ := ih (j+3) (by omega) (by omega)
    obtain ⟨C0,h0,b0⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Reg, |M (j+1) r - gm (j+1)| ≤ C*r.h := by
      have hbh (r : Reg) : r.β ≤ r.h := r.p.beta'
      by_cases h' : j+1 = 1
      · refine ⟨8*10^11, by positivity, fun r => ?_⟩
        rw [h']; exact (first r).trans (mul_le_mul_of_nonneg_left (hbh r) (by positivity))
      · obtain ⟨C,hC,b⟩ := ih (j+1) (by omega) h'
        refine ⟨C+10^11*|dm (j+1)|, by positivity, fun r => ?_⟩
        have k1 := b r
        have k2 : |r.B*dm (j+1)| ≤ 10^11*r.β*|dm (j+1)| := by
          rw [abs_mul, abs_of_nonneg r.B0]; exact mul_le_mul_of_nonneg_right r.Bβ (abs_nonneg _)
        have k3 := mul_le_mul_of_nonneg_left (hbh r) (show 0 ≤ 10^11*|dm (j+1)| by positivity)
        have k4 : C*(r.h*r.β) ≤ C*r.h := by
          refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right r.p.pos.le ?_) hC
          exact (hbh r).trans r.h1
        have k5 := abs_sub (M (j+1) r - gm (j+1) + r.B*dm (j+1)) (r.B*dm (j+1))
        rw [add_sub_cancel_right] at k5
        linarith only [k1,k2,k3,k4,k5]
    obtain ⟨C,hC,b⟩ := bit3 j
    let c : ℝ := ((j:ℝ)+4)*(j+3)*(j+2)
    have hc : 0 ≤ c := by positivity
    refine ⟨C*(801*10^11) + (j+4)*C1 + c*(10^11*C0), by positivity, fun r => ?_⟩
    have s := r.sum_bits r.u (fun x => sp (j+4) (r.U x))
      (fun i => r.u i*(((j:ℝ)+4)*M (j+3) r) - r.u i^3/3*(c*M (j+1) r)) (fun i => C*|r.u i|^4)
      (fun i => (le_of_eq (congrArg abs (by simp only [c]; ring))).trans (b r i))
    have e1 : Ex (fun x => sp (j+4) (r.U x)*lin r.u x) = M (j+5) r := by
      unfold M; congr 1; funext x; unfold sp U; ring
    have e2 : ∑ i, r.u i*(r.u i*(((j:ℝ)+4)*M (j+3) r) - r.u i^3/3*(c*M (j+1) r)) =
        ((j:ℝ)+4)*M (j+3) r - r.B/3*(c*M (j+1) r) := by
      calc
        _ = (∑ i, r.u i^2)*(((j:ℝ)+4)*M (j+3) r) - (∑ i, r.u i^4)/3*(c*M (j+1) r) := by
          rw [sum_mul, sum_div, sum_mul, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by ring
        _ = _ := by rw [r.hu, one_mul]; rfl
    have e3 : ∑ i, |r.u i| *(C*|r.u i|^4) ≤ C*(801*10^11*(r.h*r.β)) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left r.sixth hC)
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [e1, e2] at s
    have k0' := s.trans e3
    have k1 := mul_le_mul_of_nonneg_left (b1 r) (show (0:ℝ) ≤ j+4 by positivity)
    rw [← abs_of_nonneg (show (0:ℝ) ≤ j+4 by positivity), ← abs_mul, abs_of_nonneg (show (0:ℝ) ≤ j+4 by positivity)] at k1
    have k2 : |r.B/3*(c*(M (j+1) r - gm (j+1)))| ≤ c*(10^11*C0)*(r.h*r.β) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by have := r.B0; positivity : 0 ≤ r.B/3), abs_of_nonneg hc]
      calc
        _ ≤ 10^11*r.β*(c*(C0*r.h)) := by
          refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left (b0 r) hc) (by positivity) (by have := r.β0; positivity)
          linarith [r.Bβ, r.B0]
        _ = _ := by ring
    have g1 : gm (j+5) = ((j:ℝ)+4)*gm (j+3) := by rw [show j+5 = (j+3)+2 by ring, gm]; push_cast; ring
    have g2 : dm (j+5) = ((j:ℝ)+4)*dm (j+3) + c/3*gm (j+1) := by
      rw [show j+5 = (j+1)+4 by ring, dm]; push_cast; simp only [c]; ring
    rw [show M (j+5) r - gm (j+5) + r.B*dm (j+5) =
      (M (j+5) r - (((j:ℝ)+4)*M (j+3) r - r.B/3*(c*M (j+1) r))) +
      ((j:ℝ)+4)*(M (j+3) r - gm (j+3) + r.B*dm (j+3)) - r.B/3*(c*(M (j+1) r - gm (j+1))) by
        rw [g1,g2]; ring]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k0' k1)) k2).trans_eq ?_)
    ring

/-- All signed moments to leading order. -/
lemma leading (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Reg, |M j r - gm j| ≤ C*r.h := by
  by_cases h : j = 1
  · refine ⟨8*10^11, by positivity, fun r => ?_⟩
    rw [h]; exact (first r).trans (mul_le_mul_of_nonneg_left r.p.beta' (by positivity))
  obtain ⟨C,hC,b⟩ := second j h
  refine ⟨C+10^11*|dm j|, by positivity, fun r => ?_⟩
  have hb : r.β ≤ r.h := r.p.beta'
  have k2 : |r.B*dm j| ≤ 10^11*r.β*|dm j| := by
    rw [abs_mul, abs_of_nonneg r.B0]; exact mul_le_mul_of_nonneg_right r.Bβ (abs_nonneg _)
  have k3 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 10^11*|dm j| by positivity)
  have k4 : C*(r.h*r.β) ≤ C*r.h :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right r.p.pos.le (hb.trans r.h1)) hC
  have k5 := abs_sub (M j r - gm j + r.B*dm j) (r.B*dm j)
  rw [add_sub_cancel_right] at k5
  linarith only [b r,k2,k3,k4,k5]

#print axioms second
end Reg
end
end Halfspace.Noise.Fix
