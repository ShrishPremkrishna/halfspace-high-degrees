import High.Sharp
import Noise.KernelThreshold

/-! Lifting a threshold moves the even degrees up one. Thus it can only
decrease the cumulative mass. No estimate of m₀ or δ is needed. -/
namespace Halfspace.Noise
open Real Finset Filter Topology
noncomputable section
variable {n : ℕ}

def specPoly (f : Cube n → ℝ) (k : ℕ → ℕ) : Polynomial ℝ :=
  ∑ A : Finset (Fin n), Polynomial.monomial (k A.card) (coeff f A ^ 2)

def prefixSum (m : ℕ) (p : Polynomial ℝ) := ∑ j ∈ range (m+1), p.coeff j

lemma prefix_spec (m : ℕ) (f : Cube n → ℝ) (k : ℕ → ℕ) :
    prefixSum m (specPoly f k) =
      ∑ A : Finset (Fin n) with k A.card ≤ m, coeff f A ^ 2 := by
  simp only [prefixSum, specPoly, Polynomial.finsetSum_coeff]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun A _ => ?_
  simp [Polynomial.coeff_monomial, Finsupp.single_apply]

def move (k : ℕ) := if Even k then k+1 else k

lemma spec_lift (f : Cube n → ℝ) : specPoly (lift f) id = specPoly f move := by
  apply Polynomial.funext
  intro r
  have eval (g : Cube (n+1) → ℝ) : (specPoly g id).eval r = stab r g := by
    simp only [specPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial, id_eq, stab]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [eval, stab_lift]
  simp only [specPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial, stab,
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  by_cases h : Even A.card
  · rw [h.neg_pow, move, ite_eq_left h, pow_succ]; ring
  · rw [(Nat.not_even_iff_odd.mp h).neg_pow, move, ite_eq_right h]; ring

lemma lift_mass (m : ℕ) (f : Cube n → ℝ) : cMass m (lift f) ≤ cMass m f := by
  change (∑ A : Finset (Fin (n+1)) with id A.card ≤ m, coeff (lift f) A ^ 2) ≤ _
  rw [← prefix_spec, spec_lift, prefix_spec]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
  intro A h
  refine mem_filter.mpr ⟨mem_univ _, le_trans ?_ (mem_filter.mp h).2⟩
  unfold move; split <;> omega

/-- Adapted from KernelThreshold.strict_lift. -/
lemma lift_unit (a : Fin n → ℝ) (s : ℝ) (ha : ∑ i, a i ^ 2 = 1) (hs : ∀ x, lin a x ≠ s) :
    ∃ u : Fin (n + 1) → ℝ, (∑ i, u i ^ 2) = 1 ∧
      (∀ x, lin u x ≠ 0) ∧ (fun x => Real.sign (lin u x)) =
        lift (fun x => Real.sign (lin a x - s)) := by
  set v : Fin (n + 1) → ℝ := Fin.cons (-s) a with hv
  have hdot : dot v v = 1 + s ^ 2 := by rw [hv, dot_cons, dot_self_eq, ha]; ring
  have h1 : 0 < 1 + s ^ 2 := by positivity
  have hr := sqrt_pos.2 h1
  set r := (√(1 + s ^ 2))⁻¹ with hrd
  have hr0 : 0 < r := by positivity
  have e : ∑ i, (r • v) i ^ 2 = 1 := by
    rw [← dot_self_eq, dot_smul_left, dot_smul_right, hdot, hrd]
    nth_rw 3 [← mul_self_sqrt h1.le]; field_simp
  have hne : ∀ x, lin (r • v) x ≠ 0 := fun x => by
    rw [lin_smul]
    refine mul_ne_zero hr0.ne' ?_
    have h2 : lin v x = -s * sg (x 0) + lin a (Fin.tail x) := by
      have := lin_cons v (x 0) (Fin.tail x)
      rw [Fin.cons_self_tail] at this
      rw [this]; simp [hv]
    rw [h2]
    cases x 0
    · have := hs (neg (Fin.tail x))
      rw [lin_neg] at this
      simp only [sg]; intro h3; apply this; simp at h3; linarith
    · have := hs (Fin.tail x)
      simp only [sg]; intro h3; apply this; simp at h3; linarith
  refine ⟨r • v,e,hne,?_⟩
  rw [lift_sign]
  funext x
  rw [lin_smul, sign_smul hr0, hv]

lemma H_even {m : ℕ} (h : Even (m+1)) : Cutoff.H (m+1) = Cutoff.H m := by
  obtain ⟨k,hk⟩ := h
  unfold Cutoff.H
  congr 2
  ext j
  simp only [mem_filter, mem_range]
  omega

def OddHigh : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, Odd m → ∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 →
    (∀ x, lin a x ≠ 0) → Cutoff.H m < cMass m (fun x => Real.sign (lin a x))

theorem high_of_odd (h : OddHigh) : Cutoff.High := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k+1, ?_⟩
  intro m hm N a ha s b hb
  obtain ⟨t,_,ht,e⟩ := threshold_shift a s b hb (show (0:ℝ) < 1 by norm_num)
  obtain ⟨u,hu,hn,he⟩ := lift_unit a t ha ht
  change Cutoff.H m < cMass m (threshold a s b)
  rw [e]
  refine lt_of_lt_of_le ?_ (lift_mass _ _)
  rw [← he]
  rcases Nat.even_or_odd m with h|h
  · cases m with
    | zero => omega
    | succ m =>
      rw [H_even h]
      have ho : Odd m := Nat.not_even_iff_odd.mp (by simp_all [Nat.even_add_one])
      refine lt_of_lt_of_le (hk m (by omega) ho _ u hu hn) ?_
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
      intro A hA
      exact mem_filter.mpr ⟨mem_univ _, Nat.le.step (mem_filter.mp hA).2⟩
  · exact hk m (by omega) h _ u hu hn

theorem goal_of_high_fixed (h : Cutoff.High) (f : Cutoff.Fixed) : Cutoff.Goal := by
  obtain ⟨k,hk⟩ := h
  have finite (l : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ m, 1 ≤ m → m ≤ l → Cutoff.AtDegree m δ := by
    induction l with
    | zero => exact ⟨1,one_pos,fun m hm h0 => by omega⟩
    | succ l ih =>
      obtain ⟨δ,hd,ih⟩ := ih
      obtain ⟨ε,he,hl⟩ := f (l+1) (by omega)
      refine ⟨min δ ε,lt_min hd he,?_⟩
      intro m hm hml N a ha hs
      rcases eq_or_lt_of_le hml with rfl|hlt
      · exact hl N a ha fun i => (hs i).trans (min_le_right _ _)
      · exact ih m hm (by omega) N a ha fun i => (hs i).trans (min_le_left _ _)
  obtain ⟨δ,hd,he⟩ := finite k
  refine ⟨k,δ,hd,?_⟩
  intro N a ha s b hb m hm h
  by_cases hkm : k ≤ m
  · exact hk m hkm N a ha s b hb
  exact he m hm (by omega) N a ha (h.resolve_left hkm) s b hb

#print axioms high_of_odd
#print axioms goal_of_high_fixed
end
end Halfspace.Noise
