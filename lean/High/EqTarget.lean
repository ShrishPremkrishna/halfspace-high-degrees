import High.EqGauss
import Noise.CrossSine

/-! The Gaussian target H_m is at most the lower projection of the smoothed
Gaussian sign, up to o(d ℓ). The cutoff is one up to c/b, far beyond the peak
√k ≤ 1/d of every coefficient. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory
open scoped Nat
noncomputable section

/-- gc without cutoff. -/
def gz (k : ℕ) := 2/π * ∫ t in Set.Ioi (0:ℝ), exp (-t^2/2) * t^(k-1)

lemma gz_int (k : ℕ) : IntegrableOn (fun t : ℝ => exp (-t^2/2) * t^k) (Set.Ioi 0) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num) (s := k)
    (by have : (0:ℝ) ≤ k := k.cast_nonneg
        linarith)
  refine (h.congr (.of_forall fun t => ?_)).integrableOn
  simp only [rpow_natCast]; rw [mul_comm]; congr 2; ring

lemma gz_sq (j : ℕ) : gz (2*j+1)^2 = 2/π * ((2*j-1)‼ : ℝ)^2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (2*j : ℕ)) (b := 1/2) (by norm_num)
    (by have : (0:ℝ) ≤ (2*j:ℕ) := Nat.cast_nonneg _
        linarith) (by norm_num)
  have e : (∫ t in Set.Ioi (0:ℝ), exp (-t^2/2) * t^(2*j)) =
      ∫ x in Set.Ioi (0:ℝ), x^((2*j:ℕ):ℝ) * exp (-(1/2) * x^(2:ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [rpow_natCast, rpow_ofNat]; rw [mul_comm]; congr 2; ring
  have g : ((2*j:ℕ):ℝ)+1 = 2*((j:ℝ)+1/2) := by push_cast; ring
  rw [gz, Nat.add_sub_cancel, e, h, g, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), Gamma_nat_add_half,
    show -(2*((j:ℝ)+1/2))/2 = -((j:ℝ)+1/2) by ring]
  have p : ((1/2:ℝ)^(-((j:ℝ)+1/2)))^2 = 2*(2^j)^2 := by
    have q (x : ℝ) : (1/2:ℝ)^(-x) = 2^x := by
      rw [one_div, inv_rpow (by norm_num), rpow_neg (by norm_num), inv_inv]
    rw [q, ← rpow_natCast, ← rpow_mul (by norm_num),
      show ((j:ℝ)+1/2)*(2:ℕ) = ((2*j+1:ℕ):ℝ) by push_cast; ring, rpow_natCast]
    ring
  have s := sq_sqrt pi_pos.le
  simp only [mul_pow, div_pow, p, s]
  field_simp

/-- The Gaussian weights in the form of the target. -/
lemma H_gz (m : ℕ) : Cutoff.H m = ∑ k ∈ range (m+1) with Odd k, gz k^2 / k.factorial := by
  rw [Cutoff.H, mul_sum]
  refine sum_nbij' (fun j => 2*j+1) (fun k => k/2) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [mem_filter, mem_range] at hj ⊢; exact ⟨by omega, by simp⟩
  · intro k hk; simp only [mem_filter, mem_range] at hk ⊢; obtain ⟨h, r, rfl⟩ := hk; omega
  · intro j _; omega
  · intro k hk; obtain ⟨r, rfl⟩ := (mem_filter.mp hk).2; omega
  · intro j _
    rw [gz_sq, mul_div_assoc]
    congr 1
    have h1 : (((2*j)! : ℕ):ℝ) = 2^j * j ! * (2*j-1)‼ := by
      cases j with
      | zero => simp
      | succ j =>
        have h := Nat.factorial_eq_mul_doubleFactorial (2*j+1)
        rw [show 2*(j+1) = 2*j+1+1 by ring, h, show 2*j+1+1 = 2*(j+1) by ring, Nat.doubleFactorial_two_mul]
        push_cast; rfl
    have h2 : ((2*j).choose j : ℝ) * j ! * j ! = (2*j)! := by
      have := Nat.add_choose_mul_factorial_mul_factorial j j
      rw [← two_mul] at this; exact_mod_cast this
    have hj : ((j ! : ℕ):ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have hf : (((2*j)! : ℕ):ℝ) ≠ 0 := by exact_mod_cast (2*j).factorial_ne_zero
    rw [Nat.factorial_succ, div_eq_div_iff (by positivity) (by positivity)]
    have e4 : (4:ℝ)^j = 2^j*2^j := by rw [← mul_pow]; norm_num
    push_cast
    apply mul_right_cancel₀ (mul_ne_zero hj hj)
    calc _ = (((2*j).choose j : ℝ) * j ! * j !) * ((2*j+1) * (2*j)!) := by ring
      _ = (2*j+1) * (2^j * j ! * (2*j-1)‼)^2 := by rw [h2, h1]; ring
      _ = _ := by rw [e4]; ring

lemma gz_le (k : ℕ) (hk : Odd k) : gz k^2 ≤ k.factorial := by
  obtain ⟨j, rfl⟩ := hk
  have h : ((2*j-1)‼ : ℝ)^2 ≤ (2*j+1).factorial := by
    have mono (i : ℕ) : (2*i-1)‼ ≤ (2*i)‼ := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [show 2*(i+1)-1 = 2*i+1 by omega, show 2*(i+1) = 2*i+2 by ring, Nat.doubleFactorial_add_two]
        cases i with
        | zero => simp
        | succ i =>
          rw [show 2*(i+1)+1 = (2*(i+1)-1)+2 by omega, Nat.doubleFactorial_add_two]
          exact Nat.mul_le_mul (by omega) ih
    have up : (2*j-1)‼ ≤ (2*j+1)‼ := by
      cases j with
      | zero => simp
      | succ i =>
        rw [show 2*(i+1)+1 = (2*(i+1)-1)+2 by omega, Nat.doubleFactorial_add_two]
        exact Nat.le_mul_of_pos_left _ (by omega)
    have a := Nat.mul_le_mul up (mono j)
    rw [← Nat.factorial_eq_mul_doubleFactorial] at a
    rw [sq]; exact_mod_cast a
  rw [gz_sq]
  have p : 2/π ≤ 1 := by rw [div_le_one pi_pos]; exact two_le_pi
  calc _ ≤ 1 * ((2*j-1)‼ : ℝ)^2 := by gcongr
    _ ≤ _ := by rwa [one_mul]

/-- The cutoff changes a coefficient by an exponentially small multiple of √k!. -/
lemma gc_close (q : EndCut) : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ b : ℝ, 0 < b → b ≤ δ → ∀ k : ℕ, 1 ≤ k →
    |gc q b k - gz k| ≤ C * (√(k.factorial) * exp (k/2) * exp (-(δ/b)^2/8)) := by
  obtain ⟨P, _, hP, -, hψ, -, -⟩ := Cross.cut_bounds q
  obtain ⟨δ, hδ, near⟩ := Metric.eventually_nhds_iff.mp q.near
  have J : Integrable fun t : ℝ => exp (-(1/8)*t^2) := integrable_exp_neg_mul_sq (by norm_num)
  have J0 : 0 < ∫ t : ℝ, exp (-(1/8)*t^2) := by rw [integral_gaussian]; positivity
  refine ⟨2/π*(P+1)*∫ t : ℝ, exp (-(1/8)*t^2), δ, by positivity, hδ, fun b hb hbd k hk => ?_⟩
  set F := √(k.factorial) * exp (k/2) * exp (-(δ/b)^2/8) with hF
  have hF0 : 0 < F := by positivity
  have pt (t : ℝ) (ht : 0 < t) : ‖wt q b t * (exp (-t^2/2) * t^k) - exp (-t^2/2) * t^(k-1)‖ ≤
      (P+1) * F * exp (-(1/8)*t^2) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have e : wt q b t * (exp (-t^2/2) * t^(r+1)) - exp (-t^2/2) * t^(r+1-1) =
        (q.ψ (b*t) - 1) * (exp (-t^2/2) * t^r) := by
      rw [wt, Nat.add_sub_cancel]; field_simp; ring
    rw [e, norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < exp (-t^2/2) * t^r)]
    by_cases h : b*t < δ
    · rw [near (by rw [dist_zero_right, norm_eq_abs, abs_of_pos (by positivity)]; exact h)]
      simp only [sub_self, abs_zero, zero_mul]; positivity
    · push Not at h
      have hR : δ/b ≤ t := by rw [div_le_iff₀ hb]; linarith
      have h1 : 1 ≤ t := (by rwa [one_le_div hb] : 1 ≤ δ/b).trans hR
      have hR2 : (δ/b)^2 ≤ t^2 := pow_le_pow_left₀ (by positivity) hR 2
      have a1 : |q.ψ (b*t) - 1| ≤ P+1 := (abs_sub _ _).trans (by rw [abs_one]; linarith [hψ (b*t)])
      have a2 : t^r ≤ √((r+1).factorial) * exp (((r+1:ℕ):ℝ)/2) * exp (t^2/4) := by
        refine (pow_le_pow_right₀ h1 (Nat.le_succ r)).trans ?_
        refine le_of_sq_le_sq ?_ (by positivity)
        have a3 := pow_div_factorial_le_exp _ (show 0 ≤ t^2/2 by positivity) (r+1)
        rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at a3
        have a4 : (2:ℝ)^(r+1) ≤ exp (((r+1:ℕ):ℝ)) := by
          rw [← mul_one (((r+1:ℕ):ℝ)), exp_natCast_mul]
          exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _
        rw [mul_pow, mul_pow, sq_sqrt (by positivity), ← exp_natCast_mul, ← exp_natCast_mul]
        calc _ = (t^2)^(r+1) := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ exp (t^2/2) * (r+1).factorial * 2^(r+1) := a3
          _ ≤ exp (t^2/2) * (r+1).factorial * exp (((r+1:ℕ):ℝ)) := by gcongr
          _ = _ := by
            rw [show ((2:ℕ):ℝ)*(((r+1:ℕ):ℝ)/2) = ((r+1:ℕ):ℝ) by push_cast; ring,
              show ((2:ℕ):ℝ)*(t^2/4) = t^2/2 by push_cast; ring]; ring
      calc _ ≤ (P+1) * (exp (-t^2/2) * (√((r+1).factorial) * exp (((r+1:ℕ):ℝ)/2) * exp (t^2/4))) := by gcongr
        _ = (P+1) * (√((r+1).factorial) * exp (((r+1:ℕ):ℝ)/2)) * exp (-t^2/4) := by
          rw [show -t^2/4 = -t^2/2 + t^2/4 by ring, exp_add]; ring
        _ ≤ (P+1) * (√((r+1).factorial) * exp (((r+1:ℕ):ℝ)/2)) * (exp (-(δ/b)^2/8) * exp (-(1/8)*t^2)) := by
          rw [← exp_add]; gcongr; linarith
        _ = _ := by rw [hF]; ring
  have key := norm_integral_le_of_norm_le ((J.const_mul ((P+1)*F)).integrableOn (s := Set.Ioi 0))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => pt t ht))
  rw [integral_sub (gc_int q hb hk) (gz_int _), integral_const_mul, norm_eq_abs] at key
  rw [gc, gz, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2/π)]
  have le : ∫ t in Set.Ioi (0:ℝ), exp (-(1/8)*t^2) ≤ ∫ t : ℝ, exp (-(1/8)*t^2) :=
    setIntegral_le_integral J (.of_forall fun t => (exp_pos _).le)
  calc _ ≤ 2/π * ((P+1)*F * ∫ t : ℝ, exp (-(1/8)*t^2)) := by
        gcongr; exact key.trans (by gcongr)
    _ = _ := by ring

lemma exp_small {x : ℝ} (hx : 0 < x) : exp (-x) ≤ 24 / x^4 := by
  rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
  have := pow_div_factorial_le_exp _ hx.le 4
  rw [div_le_iff₀ (by positivity)] at this
  norm_num [Nat.factorial] at this ⊢
  linarith

/-- The target is at most the lower projection of the smoothed Gaussian sign. -/
theorem target_le (q : EndCut) {n : ℕ → ℕ} (s : SharpSeq n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, Cutoff.H (s.M j) ≤
      (∑ k ∈ range (s.M j+1) with Odd k, gc q (s.b j) k^2 / k.factorial) + ε * s.scale j := by
  obtain ⟨C, δ, hC, hδ, h⟩ := gc_close q
  let A := 4 * C * (24 * (16/δ^2)^4)
  have hA : 0 < A := by positivity
  have hb0 : Tendsto (fun j => A * s.d j) atTop (𝓝 0) := by simpa using s.d_zero.const_mul A
  filter_upwards [hb0.eventually_le_const hε, s.d_zero.eventually_le_const zero_lt_one,
    s.d_zero.eventually_le_const hδ, s.ell_zero.eventually_le_const (show 0 < δ^2/8 by positivity)]
    with j hj hd1 hdδ hlδ
  have hb := s.b_pos j
  have hd := s.d_pos j
  have hl := s.ell_pos j
  have hl1 := s.ell_le j
  have hbb := s.b_sq j
  have hbd : s.b j ≤ s.d j := mul_le_of_le_one_right hd.le (sqrt_le_one.mpr hl1)
  have hM : (s.M j:ℝ) * s.d j^2 = 1 := by
    have hp : (0:ℝ) < s.M j := by exact_mod_cast (s.odd j).pos
    rw [s.mesh, inv_pow, sq_sqrt hp.le, mul_inv_cancel₀ hp.ne']
  have hM1 : (1:ℝ) ≤ s.M j := by exact_mod_cast (s.odd j).pos
  set E := C * exp (-(δ/s.b j)^2/16) with hE
  have hE0 : 0 < E := by positivity
  have hR : (s.M j:ℝ)/2 ≤ (δ/s.b j)^2/16 := by
    rw [div_pow, hbb, div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    calc _ = 16 * (s.M j * s.d j^2) * s.ell j := by ring
      _ ≤ _ := by rw [hM]; linarith
  have each (k : ℕ) (hk : k ∈ (range (s.M j+1)).filter Odd) :
      gz k^2/k.factorial - gc q (s.b j) k^2/k.factorial ≤ 2*E := by
    obtain ⟨hkM, ho⟩ := mem_filter.mp hk
    have hkM : (k:ℝ) ≤ s.M j := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hkM)
    have hf : (0:ℝ) < k.factorial := by positivity
    have c := h (s.b j) hb (hbd.trans hdδ) k ho.pos
    have c2 : |gc q (s.b j) k - gz k| ≤ E * √(k.factorial) := by
      refine c.trans ?_
      have : exp ((k:ℝ)/2) * exp (-(δ/s.b j)^2/8) ≤ exp (-(δ/s.b j)^2/16) := by
        rw [← exp_add, exp_le_exp]; linarith
      calc _ = C * √(k.factorial) * (exp ((k:ℝ)/2) * exp (-(δ/s.b j)^2/8)) := by ring
        _ ≤ C * √(k.factorial) * exp (-(δ/s.b j)^2/16) := by gcongr
        _ = _ := by rw [hE]; ring
    have u : |gz k| ≤ √(k.factorial) := abs_le_sqrt (gz_le k ho)
    rw [← sub_div, div_le_iff₀ hf]
    have v := mul_le_mul u c2 (abs_nonneg _) (sqrt_nonneg _)
    rw [← abs_mul] at v
    have v2 := neg_abs_le (gz k * (gc q (s.b j) k - gz k))
    have v3 : √(k.factorial:ℝ) * (E * √(k.factorial)) = E * k.factorial := by
      rw [mul_left_comm, mul_self_sqrt hf.le]
    nlinarith [sq_nonneg (gc q (s.b j) k - gz k)]
  have tot := sum_le_sum each
  rw [sum_sub_distrib, ← H_gz, sum_const, nsmul_eq_mul] at tot
  have card : ((#((range (s.M j+1)).filter Odd) : ℕ):ℝ) ≤ 2 * s.M j := by
    have : #((range (s.M j+1)).filter Odd) ≤ s.M j+1 := (card_filter_le _ _).trans (by simp)
    have : ((#((range (s.M j+1)).filter Odd) : ℕ):ℝ) ≤ s.M j+1 := by exact_mod_cast this
    linarith
  have small : E ≤ C * (24 * (16/δ^2)^4) * s.b j^8 := by
    have := exp_small (show 0 < (δ/s.b j)^2/16 by positivity)
    rw [show -((δ/s.b j)^2/16) = -(δ/s.b j)^2/16 by ring] at this
    calc _ ≤ C * (24/((δ/s.b j)^2/16)^4) := by rw [hE]; gcongr
      _ = _ := by field_simp
  have b8 : s.M j * s.b j^8 ≤ s.d j * s.scale j := by
    have e : s.b j^8 = s.d j^8*s.ell j^4 := by
      rw [show s.b j^8 = (s.b j^2)^4 by ring, hbb]; ring
    rw [e]
    calc _ = (s.M j*s.d j^2)*(s.d j^2*s.ell j)*(s.d j^4*s.ell j^3) := by ring
      _ ≤ 1*(s.d j^2*s.ell j)*(1*1) := by
        rw [hM]; gcongr
        · exact pow_le_one₀ hd.le hd1
        · exact pow_le_one₀ hl.le hl1
      _ = _ := by unfold SharpSeq.scale; ring
  have hs := s.scale_pos j
  have fin : 2*(s.M j:ℝ)*(2*E) ≤ ε*s.scale j := by
    calc _ ≤ 2*(s.M j:ℝ)*(2*(C * (24 * (16/δ^2)^4) * s.b j^8)) := by gcongr
      _ = A*(s.M j*s.b j^8) := by simp only [A]; ring
      _ ≤ A*(s.d j*s.scale j) := by gcongr
      _ = A*s.d j*s.scale j := by ring
      _ ≤ _ := by gcongr
  have : ((#((range (s.M j+1)).filter Odd) : ℕ):ℝ)*(2*E) ≤ 2*(s.M j:ℝ)*(2*E) := by gcongr
  linarith

#print axioms target_le
end
end Halfspace.Noise
