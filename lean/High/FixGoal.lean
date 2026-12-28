import High.FixAffine

/-! Each fixed degree: every halfspace with small enough coefficients has strictly
more cumulative weight than the Gaussian sign. No value of the bound comes out. -/
namespace Halfspace.Noise.Fix
open Real Finset
noncomputable section

lemma z0_even (j : ℕ) : z0 (2*j) * (2^j*j.factorial) = (-1)^j := by
  induction j with
  | zero => simp [z0, hp]
  | succ j ih =>
    have h := z0_rec (2*j)
    rw [show 2*(j+1) = 2*j+2 by ring, Nat.factorial_succ]
    push_cast at h ⊢
    linear_combination 2^j*(j.factorial:ℝ)*h - ih

lemma gauss_odd (j : ℕ) : gauss (2*j+1) =
    2/π * (((2*j).choose j : ℝ)/(4^j*(2*(j:ℝ)+1))) := by
  have h := z0_even j
  have hc : ((2*j).choose j : ℝ)*j.factorial*j.factorial = (2*j).factorial := by
    have := Nat.add_choose_mul_factorial_mul_factorial j j
    rw [← two_mul] at this; exact_mod_cast this
  have hf : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have h2 : z0 (2*j)^2*(4^j*j.factorial^2) = 1 := by
    have := congrArg (·^2) h
    simp only [mul_pow] at this
    have e4 : (4:ℝ)^j = (2^j)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e1 : ((-1:ℝ)^j)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e4, this, e1]
  have hz : z0 (2*j)^2 = 1/(4^j*j.factorial^2) := by
    rw [eq_div_iff (by positivity)]; exact h2
  rw [gauss, Nat.add_sub_cancel, hz, k0_sq, ← hc]
  push_cast
  field_simp

lemma gauss_even (j : ℕ) : gauss (2*j+2) = 0 := by
  have h : z0 (2*j+1) = 0 := by
    rw [z0, ← Polynomial.coeff_zero_eq_eval_zero]; exact hp_parity _ _ ⟨j, by ring⟩
  rw [gauss, show 2*j+2-1 = 2*j+1 by omega, h]; simp

lemma co_gauss (k : ℕ) : ((k+1).factorial:ℝ)*co (k+1) 0^2 = gauss (k+1) := by
  have h := co_succ k 0
  have h0 : 2*phi 0 = k0 := by simp [phi]; ring
  rw [h0] at h
  change _ = k0*z0 k at h
  have hk : ((k:ℝ)+1) ≠ 0 := by positivity
  rw [gauss, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  rw [eq_div_iff hk]
  linear_combination (k.factorial:ℝ)*(((k:ℝ)+1)*co (k+1) 0 + k0*z0 k)*h

lemma curve_step (m : ℕ) : curve (m+1) 0 = curve m 0 + gauss (m+1) := by
  rw [curve, sum_range_succ, co_gauss]; rfl

lemma H_curve (m : ℕ) : Cutoff.H m = curve m 0 := by
  induction m with
  | zero => simp [Cutoff.H, curve, co_zero, Q1_zero]
  | succ m ih =>
    rw [curve_step, ← ih]
    obtain ⟨j,h|h⟩ := Nat.even_or_odd' m
    · rw [h, gauss_odd, Cutoff.H, Cutoff.H, ← mul_add]
      congr 1
      rw [show (range (2*j+1+1)).filter (fun i => 2*i+1 ≤ 2*j+1) =
        insert j ((range (2*j+1)).filter (fun i => 2*i+1 ≤ 2*j)) by
          ext i; simp only [mem_filter, mem_range, mem_insert]; omega,
        sum_insert (by simp), add_comm]
    · rw [H_even ⟨j+1, by omega⟩, h, gauss_even, add_zero]

lemma level_nonneg {n : ℕ} (f : Cube n → ℝ) (k : ℕ) : 0 ≤ level f k := sum_nonneg fun _ _ => sq_nonneg _

lemma level_one (r : Reg) : level r.f 1 = W r.a := by
  unfold level W
  rw [powersetCard_one, sum_map]
  exact sum_congr rfl fun i _ => by simp [coeff, walsh, Reg.f]

lemma surplus (r : Reg) (hs : ∀ x, lin r.a x ≠ 0) :
    gauss 1 + 1/10^7*r.β ≤ W r.a ∧ k0 ≤ r.w := by
  have h := regular_halfspaces_3000 r.n r.a r.p.unit (fun i => (r.p.bound i).trans r.p.small) hs
  have hg : gauss 1 = 2/π := by simp [gauss, z0, hp, k0_sq]
  have hb : ∑ i, r.a i^4 = r.β := rfl
  rw [hb] at h
  refine ⟨by rw [hg]; exact h, le_sqrt_of_sq_le ?_⟩
  rw [k0_sq]; linarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 1/10^7) r.β0]

/-- Homogeneous strict signs at one cutoff, with the first-level surplus kept. -/
theorem mass_low (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Reg, (∀ x, lin r.a x ≠ 0) →
    curve (m+1) 0 + 1/10^7*r.β - C*(r.h*r.β) ≤ cMass (m+1) r.f := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, fun r hs => ?_⟩
    rw [mass_level, sum_range_succ, sum_range_succ, range_zero, sum_empty, curve_step, level_one]
    have h0 : curve 0 0 = 0 := by simp [curve, co_zero, Q1_zero]
    rw [h0]; linarith [(surplus r hs).1, level_nonneg r.f 0]
  | succ m ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨D,hD,h'⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ r : Reg, k0 ≤ r.w →
        gauss (m+2) - D*(r.h*r.β) ≤ level r.f (m+2) := by
      obtain ⟨j,hj|hj⟩ := Nat.even_or_odd' m
      · refine ⟨0, le_rfl, fun r _ => ?_⟩
        rw [hj, gauss_even]; linarith [level_nonneg r.f (2*j+2)]
      · obtain ⟨D,hD,h⟩ := level_low (2*j) (by simp)
        exact ⟨D,hD,by rw [hj]; exact h⟩
    refine ⟨C+D, by positivity, fun r hs => ?_⟩
    have e : cMass (m+1+1) r.f = cMass (m+1) r.f + level r.f (m+2) := by
      rw [mass_level, sum_range_succ, ← mass_level]
    rw [curve_step, e]
    linarith [h r hs, h' r (surplus r hs).2]

theorem homogeneous (m : ℕ) : ∃ η : ℝ, 0 < η ∧ η ≤ 1/3000 ∧ ∀ (n : ℕ) (a : Fin n → ℝ),
    ∑ i, a i^2 = 1 → (∀ i, |a i| ≤ η) → (∀ x, lin a x ≠ 0) →
      Cutoff.H (m+1) < cMass (m+1) (fun x => Real.sign (lin a x)) := by
  obtain ⟨C,hC,h⟩ := mass_low m
  refine ⟨min (1/3000) (1/10^8/(C+1)), by positivity, min_le_left _ _, fun n a ha hd hs => ?_⟩
  set η := min (1/3000:ℝ) (1/10^8/(C+1)) with hη
  have hη0 : 0 < η := by positivity
  let r : Reg := ⟨n,a,η,⟨ha,hd,hη0,min_le_left _ _⟩⟩
  have t := h r hs
  have hb : 0 < r.β := mass4_pos a ha
  have hc : C*η ≤ 1/10^8 := by
    have : η ≤ 1/10^8/(C+1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have := mul_le_mul_of_nonneg_right hc hb.le
  rw [H_curve]
  change _ < cMass (m+1) r.f
  change curve (m+1) 0 + 1/10^7*r.β - C*(η*r.β) ≤ _ at t
  linarith

/-- The lift of a small threshold keeps the bound on the coefficients. -/
lemma lift_small {n : ℕ} (a : Fin n → ℝ) (s : ℝ) {δ : ℝ} (ha : ∑ i, a i^2 = 1) (hd : ∀ i, |a i| ≤ δ)
    (h : |s| ≤ δ) (hs : ∀ x, lin a x ≠ s) : ∃ u : Fin (n+1) → ℝ, ∑ i, u i^2 = 1 ∧ (∀ i, |u i| ≤ δ) ∧
      (∀ x, lin u x ≠ 0) ∧ (fun x => Real.sign (lin u x)) = lift (fun x => Real.sign (lin a x-s)) := by
  set v : Fin (n+1) → ℝ := Fin.cons (-s) a with hv
  have hdot : dot v v = 1+s^2 := by rw [hv, dot_cons, dot_self_eq, ha]; ring
  have h1 : 0 < 1+s^2 := by positivity
  set q := (√(1+s^2))⁻¹ with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by linarith [sq_nonneg s]))
  have e : (fun x => Real.sign (lin (q•v) x)) = lift (fun x => Real.sign (lin a x-s)) := by
    rw [lift_sign]; funext x; rw [lin_smul, sign_smul hq0, hv]
  refine ⟨q•v, ?_, ?_, ?_, e⟩
  · rw [← dot_self_eq, dot_smul_left, dot_smul_right, hdot, hq, ← mul_assoc, ← sq, inv_pow, sq_sqrt h1.le,
      inv_mul_cancel₀ h1.ne']
  · intro i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hq0]
    refine (mul_le_of_le_one_left (abs_nonneg _) hq1).trans ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [hv] using h
    · simpa [hv] using hd i
  · intro x hx
    have t := congrFun e x
    rw [hx, Real.sign_zero, lift] at t
    split_ifs at t
    · rcases Real.sign_apply_eq_of_ne_zero _ (sub_ne_zero.mpr (hs (Fin.tail x))) with h|h <;> rw [h] at t <;> norm_num at t
    · rcases Real.sign_apply_eq_of_ne_zero _ (sub_ne_zero.mpr (hs (neg (Fin.tail x)))) with h|h <;> rw [h] at t <;> norm_num at t

/-- **Each fixed degree.** For every m ≥ 1 there is a positive bound on the
coefficients below which every halfspace, any threshold and either tie value,
has C_m > H_m. -/
theorem fixed : Cutoff.Fixed := by
  intro m hm
  obtain ⟨m,rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
  obtain ⟨η,hη,hη',hom⟩ := homogeneous m
  obtain ⟨γ,hγ,gap⟩ := curve_gap (m+1) hη
  obtain ⟨δ,hδ,aff⟩ := mass_affine (m+1) (half_pos hγ)
  refine ⟨min η δ, lt_min hη hδ, fun n a ha hd s b hb => ?_⟩
  obtain ⟨t,_,ht,e⟩ := threshold_shift a s b hb one_pos
  change Cutoff.H (m+1) < cMass (m+1) (threshold a s b)
  rw [e]
  rcases le_total |t| η with h|h
  · obtain ⟨u,hu,hu',hn,he⟩ := lift_small a t ha (fun i => (hd i).trans (min_le_left _ _)) h ht
    refine lt_of_lt_of_le ?_ (lift_mass _ _)
    rw [← he]; exact hom _ u hu hu' hn
  · let r : Reg := ⟨n,a,min η δ,⟨ha,hd,lt_min hη hδ,(min_le_left _ _).trans hη'⟩⟩
    have h1 := aff r (min_le_right _ _) t
    change _ ≤ cMass (m+1) (fun x => Real.sign (lin a x-t)) at h1
    rw [H_curve]
    linarith [gap t h]

#print axioms fixed
end
end Halfspace.Noise.Fix
