import High.EqBit
import High.EqAxis
import High.EqFull
import High.Low

/-! The lower half of (4), from the comparison bit by bit. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory Halfspace.Noise.Circle
noncomputable section
variable {n : ℕ → ℕ}

/-- The Gaussian side: H_m against the smoothed Gaussian projection. -/
def Target (q : EndCut) : Prop := ∀ {n : ℕ → ℕ} (s : SharpSeq n) {ε : ℝ}, 0 < ε →
    ∀ᶠ j in atTop, Cutoff.H (s.M j) ≤
      (∑ k ∈ range (s.M j+1) with Odd k, gc q (s.b j) k^2 / k.factorial) + ε * s.scale j

lemma big_quad : Big ⊆ Quad := Set.prod_mono (Set.Ioi_subset_Ioi zero_le_one)
  (Set.Ioi_subset_Ioi zero_le_one)

/-- The strips cost O(a⁴ d) per bit. -/
theorem strip_part (q : EndCut) : ∃ K : ℝ, 0 < K ∧ ∀ s : SharpSeq n, ∀ᶠ j in atTop,
    ∀ i : Fin (n j),
    IntegrableOn (fun z => WW q (s.b j) z * (oddTail (s.M j) (delta (s.a j) i z)).re) (Quad \ Big) ∧
    |∫ z in Quad \ Big, WW q (s.b j) z * (oddTail (s.M j) (delta (s.a j) i z)).re| ≤
      K * (s.a j i^4*s.d j) := by
  obtain ⟨P, -, hP, -, hψ, -⟩ := Cross.cut_bounds q
  have hG0 (z : ℝ × ℝ) : 0 ≤ stripG z := by unfold stripG; positivity
  have hI : 0 ≤ ∫ z, stripG z := integral_nonneg hG0
  refine ⟨P^2*(8*exp 5)*(∫ z, stripG z)+1, by positivity, fun s => ?_⟩
  filter_upwards [axis_bound s, s.d_zero.eventually_le_const one_pos] with j h hd1 i
  have hd := s.d_pos j
  let a := s.a j i
  let C := P^2*(8*exp 5)*(a^4*s.d j^2)
  have hC : 0 ≤ C := by positivity
  have hm : MeasurableSet (Quad \ Big) := quad_meas.diff big_meas
  have hf : Measurable fun z => WW q (s.b j) z * (oddTail (s.M j) (delta (s.a j) i z)).re :=
    (WW_meas q _).mul (tail_cont_re _ (cont_delta (s.a j) i) (diff_delta (s.a j) i)).measurable
  have hp : ∀ z ∈ Quad \ Big, ‖WW q (s.b j) z * (oddTail (s.M j) (delta (s.a j) i z)).re‖ ≤
      C * stripG z := by
    intro z hz
    by_cases hS : Sup (s.b j) z
    swap
    · rw [WW_zero q hS, zero_mul, norm_zero]; exact mul_nonneg hC (hG0 z)
    have t0 : 0 < z.1 := hz.1.1
    have u0 : 0 < z.2 := hz.1.2
    have hor : z.1 ≤ 1 ∨ z.2 ≤ 1 := by
      by_contra hc
      push Not at hc
      exact hz.2 ⟨hc.1, hc.2⟩
    have k := (Complex.abs_re_le_norm _).trans (h i z.1 z.2 t0 u0 hS.1 hS.2 hor)
    have k2 : |WW q (s.b j) z| ≤ P^2/(z.1*z.2) := by
      rw [WW, wt, wt, abs_mul, abs_div, abs_div, abs_of_pos t0, abs_of_pos u0]
      calc _ ≤ P/z.1*(P/z.2) := by gcongr <;> exact hψ _
        _ = _ := by field_simp
    rw [norm_mul, norm_eq_abs, norm_eq_abs]
    refine (mul_le_mul k2 k (abs_nonneg _) (by positivity)).trans_eq ?_
    simp only [C, a]
    field_simp
  have hi := (stripG_int.const_mul C).integrableOn (s := Quad \ Big)
  have hae := (ae_restrict_iff' (μ := volume) hm).mpr (.of_forall hp)
  refine ⟨hi.mono' hf.aestronglyMeasurable hae, ?_⟩
  have h1 := norm_integral_le_of_norm_le hi hae
  rw [norm_eq_abs] at h1
  refine h1.trans ((setIntegral_le_integral (stripG_int.const_mul C)
    (.of_forall fun z => mul_nonneg hC (hG0 z))).trans ?_)
  rw [integral_const_mul]
  have h2 : s.d j^2 ≤ s.d j := by nlinarith only [hd, hd1]
  have h3 : 0 ≤ a^4*s.d j := by positivity
  calc _ = P^2*(8*exp 5)*(∫ z, stripG z)*(a^4*s.d j^2) := by simp only [C]; ring
    _ ≤ P^2*(8*exp 5)*(∫ z, stripG z)*(a^4*s.d j) := by gcongr
    _ ≤ _ := by change _ ≤ _*(a^4*s.d j); linarith

lemma const_main : (2/π)^2*lamb = k0*(2/π)/2 := by
  have h1 : k0*√(2*π) = 2 := by
    rw [k0, ← sqrt_mul (by positivity), show 2/π*(2*π) = 2^2 by field_simp]
    exact sqrt_sq (by norm_num)
  have h2 : k0^2 = 2/π := by rw [k0]; exact sq_sqrt (by positivity)
  rw [lamb]
  calc _ = (2/π)*(k0^2*√(2*π))/4 := by rw [h2]; ring
    _ = (2/π)*(k0*(k0*√(2*π)))/4 := by ring
    _ = _ := by rw [h1]; ring

lemma main_sum (s : SharpSeq n) (j : ℕ) :
    (2/π)^2 * ∑ i, mainBit (s.a j i) (s.d j) = -(2*k0*s.mainTerm j) := by
  rw [s.mainTerm_eq]
  simp only [mainBit, mul_assoc lamb]
  rw [← mul_sum, ← mul_assoc, const_main, ← mul_sum,
    show ∑ i, (s.d j^2*sin (s.a j i/s.d j)^2 - s.a j i^2) =
      -∑ i, (s.a j i^2 - s.d j^2*sin (s.a j i/s.d j)^2) by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring]
  ring

theorem eq4_low (ht : Target Smoothing.cut) : Eq4Low Smoothing.cut := by
  intro n s ε hε
  obtain ⟨K₁, hK₁, h₁⟩ := near_bit Smoothing.cut s
  obtain ⟨K₂, hK₂, h₂⟩ := strip_part (n := n) Smoothing.cut
  obtain ⟨K₃, hK₃, h₃⟩ := full_norm
  have hk := k0_pos
  let c := (2/π)^2
  have hc : 0 < c := by positivity
  let e := ε*k0/4
  have he : 0 < e := by positivity
  let D := c*(K₁+K₂)+K₃
  have hD : 0 < D := by positivity
  filter_upwards [h₁ (e/c) (by positivity), h₂ s, h₃ s, ht s he,
    s.beta_small.eventually_le_const (show 0 < e/D by positivity)] with j f1 f2 f3 f4 f5
  have hd := s.d_pos j
  have hl := s.ell_pos j
  have hb := s.b_pos j
  have hS := s.scale_pos j
  let f (i : Fin (n j)) (z : ℝ × ℝ) := WW Smoothing.cut (s.b j) z *
    (oddTail (s.M j) (delta (s.a j) i z)).re
  have hbig (i : Fin (n j)) : IntegrableOn (f i) Big :=
    big_int Smoothing.cut hb (tail_cont_re _ (cont_delta (s.a j) i) (diff_delta (s.a j) i))
  have hu : Big ∪ (Quad \ Big) = Quad := Set.union_sdiff_cancel big_quad
  have hq (i : Fin (n j)) : IntegrableOn (f i) Quad := by
    rw [← hu]; exact (hbig i).union (f2 i).1
  have hs (i : Fin (n j)) : (∫ z in Quad, f i z) = (∫ z in Big, f i z) + ∫ z in Quad \ Big, f i z := by
    conv_lhs => rw [← hu]
    exact setIntegral_union Set.disjoint_sdiff_right (quad_meas.diff big_meas) (hbig i) (f2 i).1
  have hcomp := comparison (s.a j) (s.unit j) (s.M j) Smoothing.cut hb hq
  -- the bits
  have hbit (i : Fin (n j)) : (∫ z in Quad, f i z) ≤ mainBit (s.a j i) (s.d j) +
      e/c*(s.d j*lossBit (s.a j i) (s.d j)) + (K₁+K₂)*(s.a j i^4*s.d j) := by
    rw [hs i]
    have k1 := (abs_le.mp (f1 i)).2
    have k2 := (abs_le.mp (f2 i).2).2
    change (∫ z in Big, f i z) - _ ≤ _ at k1
    change (∫ z in Quad \ Big, f i z) ≤ _ at k2
    linarith
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hbit i
  have hloss : ∑ i, s.d j*lossBit (s.a j i) (s.d j) = s.scale j := by
    rw [← mul_sum]; rfl
  have hbeta : ∑ i, s.a j i^4*s.d j = s.β j*s.d j := by rw [← sum_mul]; rfl
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hloss, ← mul_sum, hbeta] at hsum
  have hsum2 := mul_le_mul_of_nonneg_left hsum hc.le
  have hm := main_sum s j
  have hQ : ∑ i, QI Smoothing.cut (s.b j) (fun z => (oddTail (s.M j) (delta (s.a j) i z)).re) =
      c*∑ i, ∫ z in Quad, f i z := by rw [mul_sum]; rfl
  -- the fourth powers
  have hβ : s.β j ≤ e/D*s.ell j := (div_le_iff₀ hl).mp f5
  have hβ0 : 0 ≤ s.β j := sum_nonneg fun _ _ => by positivity
  have hbd : s.b j ≤ s.d j := by
    rw [SharpSeq.b]
    exact mul_le_of_le_one_right hd.le (sqrt_le_one.mpr (s.ell_le j))
  have hβd : D*(s.β j*s.d j) ≤ e*s.scale j := by
    calc _ ≤ D*(e/D*s.ell j*s.d j) := by gcongr
      _ = _ := by rw [SharpSeq.scale]; field_simp
  have hβb : K₃*(s.b j*s.β j) ≤ K₃*(s.β j*s.d j) := by
    rw [mul_comm (s.b j)]; gcongr
  -- the full norm
  have hfull : fullG (s.b j) = ∫ x, Smoothing.cut.g (x/s.b j)^2 * gd 0 x := by
    unfold fullG Smoothing.F
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Smoothing.pair, sqrt_one, one_mul, add_zero, sub_zero, ← pow_two]
    rfl
  rw [hfull] at f3
  have f6 := (abs_le.mp f3).1
  change -_ ≤ Ex (fun x => Smoothing.cut.g (lin (s.a j) x/s.b j)^2) - _ at f6
  have hce : c*(e/c*s.scale j) = e*s.scale j := by field_simp
  have key : Cutoff.H (s.M j) + 2*k0*s.mainTerm j - 3*(e*s.scale j) ≤
      cMass (s.M j) (s.smooth Smoothing.cut j) := by
    change _ ≤ cMass (s.M j) (fun x => Smoothing.cut.g (lin (s.a j) x/s.b j))
    rw [hcomp, hQ]
    have e1 : c*(∑ i, mainBit (s.a j i) (s.d j) + e/c*s.scale j + (K₁+K₂)*(s.β j*s.d j)) =
        -(2*k0*s.mainTerm j) + e*s.scale j + c*(K₁+K₂)*(s.β j*s.d j) := by
      rw [← hm, ← hce]; ring
    rw [e1] at hsum2
    have e2 : D*(s.β j*s.d j) = c*(K₁+K₂)*(s.β j*s.d j) + K₃*(s.β j*s.d j) := by
      simp only [D]; ring
    linarith
  rw [SharpSeq.gain, le_div_iff₀ (by positivity)]
  have e3 : e*s.scale j = ε*k0/4*s.scale j := rfl
  have : 0 < ε*k0*s.scale j := by positivity
  rw [e3] at key
  linarith

#print axioms strip_part
#print axioms eq4_low
end
end Halfspace.Noise
