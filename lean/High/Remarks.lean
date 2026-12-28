import High.Final

/-! The remarks of the introduction: the series of (2/π) arcsin r, the size of 1 - H m,
majorities, the infimum of the weight, and the passage from degrees to noise stability. -/
namespace Halfspace.Noise
open Real Finset Filter Topology
noncomputable section

/-! ### The series of arcsin and the numbers H m -/

/-- The coefficient of r^(2j+1) in arcsin r. -/
def ac (j : ℕ) := cb j / (2*(j:ℝ)+1)

lemma ac_pos (j : ℕ) : 0 < ac j := div_pos (cb_pos j) (by positivity)

lemma cb_step (j : ℕ) : cb (j+1) = (2*(j:ℝ)+1)/(2*j+2) * cb j := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]; linarith [cb_succ j]

lemma cb_one (j : ℕ) : cb j ≤ 1 := by
  induction j with
  | zero => simp [cb]
  | succ j ih =>
    rw [cb_step]
    refine mul_le_one₀ ((div_le_one (by positivity)).mpr (by linarith)) (cb_pos j).le ih

lemma arc_error (J : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    0 ≤ arcsin s - ∑ j ∈ range (J+1), ac j * s^(2*j+1) ∧
    arcsin s - ∑ j ∈ range (J+1), ac j * s^(2*j+1) ≤ 2*((J:ℝ)+1)*s^(2*J+1) * (π/2)^2 := by
  let T := arcsin s
  have hT0 : 0 ≤ T := arcsin_nonneg.mpr h0
  have hT1 : T ≤ π/2 := arcsin_le_pi_div_two s
  have hsT : sin T = s := sin_arcsin (by linarith) h1.le
  let M := 2*((J:ℝ)+1)*s^(2*J+1)
  have hM : 0 ≤ M := by positivity
  have hsin (t : ℝ) (ht : t ∈ Set.Icc 0 T) : 0 ≤ sin t ∧ sin t ≤ s :=
    ⟨sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos]),
      hsT ▸ sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1, pi_pos]) hT1 ht.2⟩
  let g := fun t => cos t * ∑ j ∈ range (J+1), cb j * sin t ^ (2*j)
  have hg (t : ℝ) : HasDerivAt g (-(2*((J:ℝ)+1) * cb (J+1) * sin t ^ (2*J+1))) t := by
    have h := cb_deriv (J+1) t
    rw [show 2*(J+1)-1 = 2*J+1 by omega] at h
    push_cast at h; exact h
  have hgc : Continuous g := by unfold g; fun_prop
  have hgd : Differentiable ℝ g := fun t => (hg t).differentiableAt
  have g0 : g 0 = 1 := by
    simp only [g, cos_zero, sin_zero, one_mul]
    rw [sum_eq_single 0 (fun j _ hj => by rw [zero_pow (by omega), mul_zero])
      (fun h => absurd (mem_range.mpr J.succ_pos) h)]
    simp [cb]
  have gu (t : ℝ) (ht : t ∈ Set.Icc 0 T) : g t ≤ 1 := by
    have h := (convex_Icc 0 T).image_sub_le_mul_sub_of_deriv_le hgc.continuousOn
      hgd.differentiableOn (C := 0) (fun x hx => by
        rw [(hg x).deriv]
        have := (hsin x (interior_subset hx)).1
        have := (cb_pos (J+1)).le
        exact neg_nonpos.mpr (by positivity)) 0 ⟨le_rfl, hT0⟩ t ht ht.1
    rw [g0] at h; linarith
  have gl (t : ℝ) (ht : t ∈ Set.Icc 0 T) : 1 - M*T ≤ g t := by
    have h := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv hgc.continuousOn
      hgd.differentiableOn (C := -M) (fun x hx => by
        rw [(hg x).deriv]
        have k := hsin x (interior_subset hx)
        refine neg_le_neg ?_
        calc _ ≤ 2*((J:ℝ)+1) * 1 * s^(2*J+1) := by
              gcongr
              · exact pow_nonneg k.1 _
              · exact cb_one _
              · exact k.1
              · exact k.2
          _ = M := by simp only [M]; ring) 0 ⟨le_rfl, hT0⟩ t ht ht.1
    rw [g0] at h
    have := mul_le_mul_of_nonneg_left ht.2 hM
    linarith
  let p := fun t => t - ∑ j ∈ range (J+1), ac j * sin t ^ (2*j+1)
  have hp (t : ℝ) : HasDerivAt p (1 - g t) t := by
    refine (hasDerivAt_id t).sub ?_
    simp only [g]
    rw [mul_sum]
    refine HasDerivAt.fun_sum fun j _ => ?_
    convert ((hasDerivAt_sin t).pow (2*j+1)).const_mul (ac j) using 1
    unfold ac
    push_cast
    field_simp
  have hpc : Continuous p := by unfold p; fun_prop
  have hpd : Differentiable ℝ p := fun t => (hp t).differentiableAt
  have p0 : p 0 = 0 := by simp [p]
  have pT : p T = arcsin s - ∑ j ∈ range (J+1), ac j * s^(2*j+1) := by simp only [p, hsT]; rfl
  rw [← pT]
  constructor
  · have h := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv hpc.continuousOn
      hpd.differentiableOn (C := 0) (fun x hx => by
        rw [(hp x).deriv]; linarith [gu x (interior_subset hx)]) 0 ⟨le_rfl, hT0⟩ T ⟨hT0, le_rfl⟩ hT0
    rw [p0] at h; linarith
  · have h := (convex_Icc 0 T).image_sub_le_mul_sub_of_deriv_le hpc.continuousOn
      hpd.differentiableOn (C := M*T) (fun x hx => by
        rw [(hp x).deriv]; linarith [gl x (interior_subset hx)]) 0 ⟨le_rfl, hT0⟩ T ⟨hT0, le_rfl⟩ hT0
    rw [p0, sub_zero, sub_zero] at h
    refine h.trans ?_
    rw [mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0 hT1 2) hM

theorem arcsin_series {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    HasSum (fun j => ac j * s^(2*j+1)) (arcsin s) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun j => mul_nonneg (ac_pos j).le (by positivity)]
  rw [← tendsto_add_atTop_iff_nat 1]
  have hs2 : s^2 < 1 := by nlinarith
  have e : Tendsto (fun J : ℕ => 2*((J:ℝ)+1)*s^(2*J+1) * (π/2)^2) atTop (𝓝 0) := by
    have k1 := tendsto_self_mul_const_pow_of_lt_one (sq_nonneg s) hs2
    have k2 := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg s) hs2
    have k := (k1.add k2).const_mul (2*s*(π/2)^2)
    rw [add_zero, mul_zero] at k
    refine k.congr fun J => ?_
    rw [← pow_mul, pow_succ]; ring
  have h := squeeze_zero (fun J => (arc_error J h0 h1).1) (fun J => (arc_error J h0 h1).2) e
  simpa using h.const_sub (arcsin s)

theorem ac_sum : HasSum ac (π/2) := by
  have hs : Summable ac := summable_of_sum_range_le (fun j => (ac_pos j).le) cb_sum_le
  have hu : ∑' j, ac j ≤ π/2 := Real.tsum_le_of_sum_range_le (fun j => (ac_pos j).le) cb_sum_le
  have h0 : 0 ≤ ∑' j, ac j := tsum_nonneg fun j => (ac_pos j).le
  have hl : π/2 ≤ ∑' j, ac j := by
    by_contra hc
    push Not at hc
    let y := (∑' j, ac j + π/2)/2
    have y0 : 0 ≤ y := by positivity
    have y1 : y < π/2 := by simp only [y]; linarith
    have ha : arcsin (sin y) = y := arcsin_sin (by linarith) y1.le
    have s0 : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi y0 (by linarith)
    have s1 : sin y < 1 := by
      rw [← sin_pi_div_two]; exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl y1
    have h := arcsin_series s0 s1
    rw [ha] at h
    have k : y ≤ ∑' j, ac j := hasSum_le
      (fun j => mul_le_of_le_one_right (ac_pos j).le (pow_le_one₀ s0 s1.le)) h hs.hasSum
    simp only [y] at k; linarith
  exact le_antisymm hu hl ▸ hs.hasSum

lemma H_ac (m : ℕ) : Cutoff.H m = 2/π * ∑ j ∈ range ((m+1)/2), ac j := by
  unfold Cutoff.H
  congr 1
  have hr : (range (m+1)).filter (fun j => 2*j+1 ≤ m) = range ((m+1)/2) := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [hr]
  exact sum_congr rfl fun j _ => by unfold ac cb; rw [div_div]

theorem H_mono : Monotone Cutoff.H := fun a b h => by
  rw [H_ac, H_ac]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono (by omega)) fun j _ _ => (ac_pos j).le) (by positivity)

lemma half_top : Tendsto (fun m : ℕ => (m+1)/2) atTop atTop :=
  tendsto_atTop.mpr fun b => (eventually_ge_atTop (2*b)).mono fun m hm => by omega

/-- H m increases to one. -/
theorem H_limit : Tendsto Cutoff.H atTop (𝓝 1) := by
  have h := (ac_sum.tendsto_sum_nat.comp half_top).const_mul (2/π)
  rw [show 2/π*(π/2) = 1 by field_simp] at h
  exact h.congr fun m => (H_ac m).symm

theorem H_values : Cutoff.H 0 = 0 ∧ Cutoff.H 1 = 2/π ∧ Cutoff.H 2 = 2/π ∧
    Cutoff.H 3 = 7/(3*π) ∧ Cutoff.H 4 = 7/(3*π) := by
  have a0 : ac 0 = 1 := by simp [ac, cb]
  have a1 : ac 1 = 1/6 := by norm_num [ac, cb]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [H_ac] <;> norm_num [sum_range_succ, a0, a1] <;> field_simp <;>
    norm_num

/-- The rest of the series after k terms. -/
def rest_ac (k : ℕ) := π/2 - ∑ j ∈ range k, ac j

lemma rest_lower (k : ℕ) : cb k ≤ rest_ac k := by
  have h : ∑ j ∈ range k, ac j + cb k ≤ π/2 := cb_sum_add_le k
  unfold rest_ac; linarith

lemma rest_upper (k : ℕ) : rest_ac k ≤ cb k * ((2*(k:ℝ)+2)/(2*k+1)) := by
  let F := fun k : ℕ => ∑ j ∈ range k, ac j + cb k * ((2*(k:ℝ)+2)/(2*k+1))
  have hF : Antitone F := antitone_nat_of_succ_le fun k => by
    simp only [F]
    rw [sum_range_succ, cb_step, ac]
    push_cast
    have hc := cb_pos k
    have e : cb k * ((2*(k:ℝ)+2)/(2*k+1)) - (cb k/(2*k+1) +
        (2*(k:ℝ)+1)/(2*k+2)*cb k*((2*((k:ℝ)+1)+2)/(2*(k+1)+1))) =
        cb k * (2/((2*k+2)*(2*k+3))) := by field_simp; ring
    have : 0 ≤ cb k * (2/((2*(k:ℝ)+2)*(2*k+3))) := by positivity
    linarith
  have hb : Tendsto (fun k : ℕ => cb k * ((2*(k:ℝ)+2)/(2*k+1))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k => 2*cb k) atTop (𝓝 0) := by simpa using cb_zero.const_mul 2
    refine squeeze_zero (fun k => by have := (cb_pos k).le; positivity) (fun k => ?_) h2
    refine (mul_le_mul_of_nonneg_left ?_ (cb_pos k).le).trans_eq (mul_comm (cb k) 2)
    rw [div_le_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hl : Tendsto F atTop (𝓝 (π/2)) := by simpa using ac_sum.tendsto_sum_nat.add hb
  have := hF.le_of_tendsto hl k
  simp only [F] at this
  unfold rest_ac; linarith

lemma cb_root : Tendsto (fun k : ℕ => cb k * √(2*(k:ℝ)+1)) atTop (𝓝 k0) := by
  have h := (Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)).sqrt
  rw [inv_div] at h
  refine h.congr fun k => ?_
  have hw := Real.Wallis.W_pos k
  have e : (Real.Wallis.W k)⁻¹ = cb k ^ 2 * (2*(k:ℝ)+1) :=
    inv_eq_of_mul_eq_one_right (cb_wallis k)
  rw [e, sqrt_mul (sq_nonneg _), sqrt_sq (cb_pos k).le]

/-- 1 - H m = (1+o(1)) (2/π)^(3/2) m^(-1/2). -/
theorem tail_asymptotic :
    Tendsto (fun m : ℕ => (1 - HighDegree.H (2/π) m) * √(m:ℝ)) atTop (𝓝 ((2/π)^(3/2:ℝ))) := by
  have q : Tendsto (fun k : ℕ => (2*(k:ℝ)+2)/(2*k+1)) atTop (𝓝 1) := by
    have h : Tendsto (fun k : ℕ => 1 + 1/((k:ℝ)+1)) atTop (𝓝 (1+0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_add 1
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun k => ?_) fun k => ?_
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ (k:ℝ)/((k:ℝ)+1) := by positivity
      have e : (1+1/((k:ℝ)+1))*(2*k+1) = 2*k+2 + k/(k+1) := by field_simp; ring
      linarith
  have R : Tendsto (fun k : ℕ => rest_ac k * √(2*(k:ℝ)+1)) atTop (𝓝 k0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le cb_root
      (by simpa using cb_root.mul q) (fun k => ?_) fun k => ?_
    · exact mul_le_mul_of_nonneg_right (rest_lower k) (sqrt_nonneg _)
    · refine (mul_le_mul_of_nonneg_right (rest_upper k) (sqrt_nonneg _)).trans_eq (by ring)
  have g : Tendsto (fun m : ℕ => √((m:ℝ)/(2*(((m+1)/2:ℕ):ℝ)+1))) atTop (𝓝 1) := by
    have h : Tendsto (fun m : ℕ => 1 - 2/((m:ℝ)+2)) atTop (𝓝 (1-0)) := by
      refine Tendsto.const_sub 1 ?_
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h
    have h' : Tendsto (fun m : ℕ => (m:ℝ)/(2*(((m+1)/2:ℕ):ℝ)+1)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun m => ?_) fun m => ?_
      · have k : 2*(((m+1)/2:ℕ):ℝ)+1 ≤ m+2 := by exact_mod_cast (by omega : 2*((m+1)/2)+1 ≤ m+2)
        have e : 1-2/((m:ℝ)+2) = m/(m+2) := by field_simp; ring
        simp only; rw [e]; gcongr
      · have k : (m:ℝ) ≤ 2*(((m+1)/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : m ≤ 2*((m+1)/2)+1)
        exact (div_le_one (by positivity)).mpr k
    simpa using h'.sqrt
  have h := ((R.comp half_top).mul g).const_mul (2/π)
  have e : 2/π*(k0*1) = (2/π)^(3/2:ℝ) := by
    rw [mul_one, k0, sqrt_eq_rpow, show (3/2:ℝ) = 1+1/2 by norm_num, rpow_add (by positivity), rpow_one]
  rw [e] at h
  refine h.congr fun m => ?_
  rw [H_eq, H_ac]
  simp only [Function.comp_apply, rest_ac]
  have hp : 0 < 2*(((m+1)/2:ℕ):ℝ)+1 := by positivity
  rw [mul_assoc (π/2 - _), ← sqrt_mul hp.le, mul_div_cancel₀ _ hp.ne']
  have : 2/π*(π/2) = 1 := by field_simp
  linear_combination √(m:ℝ)*this

/-! ### Summation by parts -/

lemma sum_parts {a : ℕ → ℝ} {s r : ℝ} (ha : ∀ k, 0 ≤ a k) (h0 : 0 ≤ r) (h1 : r < 1)
    (h : HasSum (fun k => a k * r^k) s) :
    HasSum (fun m => r^m * ∑ k ∈ range (m+1), a k) (s/(1-r)) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  have k := hasSum_sum_range_mul_of_summable_norm
    (h.summable.congr fun k => (norm_of_nonneg (mul_nonneg (ha k) (pow_nonneg h0 k))).symm)
    (hg.summable.congr fun k => (norm_of_nonneg (pow_nonneg h0 k)).symm)
  rw [h.tsum_eq, hg.tsum_eq, ← div_eq_mul_inv] at k
  refine k.congr_fun fun m => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hi)), mul_comm]

lemma stab_series {n : ℕ} (f : Cube n → ℝ) (r : ℝ) :
    HasSum (fun k => Fix.level f k * r^k) (stab r f) := by
  have e : stab r f = ∑ k ∈ range (n+1), Fix.level f k * r^k := by
    unfold stab
    rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin]
    refine sum_congr rfl fun k _ => ?_
    rw [Fix.level, sum_mul]
    exact sum_congr rfl fun A hA => by rw [(mem_powersetCard.mp hA).2, mul_comm]
  rw [e]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  rw [Fix.level, powersetCard_eq_empty.mpr (by simp at hk ⊢; omega), sum_empty, zero_mul]

lemma gauss_nonneg (k : ℕ) : 0 ≤ Fix.gauss k := by unfold Fix.gauss; positivity
lemma gauss_zero : Fix.gauss 0 = 0 := by simp [Fix.gauss]

lemma H_gauss (m : ℕ) : Cutoff.H m = ∑ k ∈ range (m+1), Fix.gauss k := by
  induction m with
  | zero => rw [Fix.H_curve]; simp [Fix.curve, Fix.co_zero, Q1_zero, gauss_zero]
  | succ m ih => rw [sum_range_succ, ← ih, Fix.H_curve, Fix.H_curve, Fix.curve_step]

lemma gauss_series {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun k => Fix.gauss k * r^k) (2/π*arcsin r) := by
  have hi : Function.Injective fun j : ℕ => 2*j+1 := fun a b h => by simpa using h
  rw [← hi.hasSum_iff]
  · refine ((arcsin_series h0 h1).mul_left (2/π)).congr_fun fun j => ?_
    simp only [Function.comp_apply]
    rw [Fix.gauss_odd, ac, cb, div_div]; ring
  · intro k hk
    obtain ⟨j, hj|hj⟩ := Nat.even_or_odd' k
    · cases j with
      | zero => simp [hj, gauss_zero]
      | succ j => rw [hj, show 2*(j+1) = 2*j+2 by ring, Fix.gauss_even, zero_mul]
    · exact absurd ⟨j, hj.symm⟩ hk

/-- Noise stability as an average of the comparisons at all degrees. -/
theorem abel_sum {n : ℕ} (f : Cube n → ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun m => r^m * (HighDegree.C m f - HighDegree.H (2/π) m))
      ((stab r f - 2/π*arcsin r)/(1-r)) := by
  have a := sum_parts (fun k => Fix.level_nonneg f k) h0 h1 (stab_series f r)
  have b := sum_parts gauss_nonneg h0 h1 (gauss_series h0 h1)
  rw [sub_div]
  refine (a.sub b).congr_fun fun m => ?_
  rw [C_eq, H_eq, Fix.mass_level, H_gauss]; ring

theorem abel {n : ℕ} (f : Cube n → ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    stab r f - 2/π*arcsin r = (1-r) * ∑' m, r^m * (HighDegree.C m f - HighDegree.H (2/π) m) := by
  rw [(abel_sum f h0 h1).tsum_eq, mul_div_cancel₀ _ (sub_pos.mpr h1).ne']

lemma stab_one {n : ℕ} (a : Fin n → ℝ) {s b : ℝ} (hb : b = 1 ∨ b = -1) :
    stab 1 (HighDegree.half a s b) = 1 := by
  have h := parseval (HighDegree.half a s b) (HighDegree.half a s b)
  rw [Ex_congr (G := fun _ => 1) fun x => by rw [← pow_two]; exact half_sq a hb x, Ex_const] at h
  refine Eq.trans ?_ h.symm
  exact sum_congr rfl fun _ _ => by rw [one_pow, one_mul, pow_two]

/-- The comparison at all degrees implies Gopi's conjecture, for each halfspace. -/
theorem stability_of_degrees {n : ℕ} (a : Fin n → ℝ) {s b : ℝ} (hb : b = 1 ∨ b = -1)
    (h : ∀ m, HighDegree.H (2/π) m ≤ HighDegree.C m (HighDegree.half a s b))
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    2/π*arcsin r ≤ stab r (HighDegree.half a s b) := by
  rcases h1.eq_or_lt with rfl|h1
  · rw [stab_one a hb, arcsin_one]; exact (by field_simp : 2/π*(π/2) = 1).le
  · have k := (abel_sum (HighDegree.half a s b) h0 h1).nonneg fun m =>
      mul_nonneg (pow_nonneg h0 m) (sub_nonneg.mpr (h m))
    have := (div_nonneg_iff.mp k).resolve_right fun h => absurd h.2 (by linarith)
    linarith [this.1]

/-- With small weights the noise stability exceeds (2/π) arcsin r for all 0 < r < 1. -/
theorem stability_small : ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
    ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ δ) → ∀ r : ℝ, 0 < r → r < 1 →
    2/π*arcsin r < stab r (HighDegree.half a s b) := by
  obtain ⟨m₀, δ, hd, h⟩ := main
  refine ⟨δ, hd, fun n a s b hb ha hs r h0 h1 => ?_⟩
  have k := (h n a s b hb).2 ha hs
  have hz : HighDegree.H (2/π) 0 ≤ HighDegree.C 0 (HighDegree.half a s b) := by
    rw [H_eq, H_values.1]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 < (stab r (HighDegree.half a s b) - 2/π*arcsin r)/(1-r) := by
    refine (mul_pos (pow_pos h0 1) (sub_pos.mpr (k 1 le_rfl))).trans_le
      (le_hasSum (abel_sum (HighDegree.half a s b) h0.le h1) 1 fun m _ =>
        mul_nonneg (pow_nonneg h0.le m) (sub_nonneg.mpr ?_))
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · exact hz
    · exact (k m hm).le
  have := (div_pos_iff.mp hp).resolve_right fun h => absurd h.2 (by linarith)
  linarith [this.1]

/-! ### Majorities -/

lemma coeff_perm {n : ℕ} (f : Cube n → ℝ) (σ : Equiv.Perm (Fin n)) (hf : ∀ x, f (x ∘ σ) = f x)
    (A : Finset (Fin n)) : coeff f (A.map σ.toEmbedding) = coeff f A := by
  unfold coeff
  rw [← Ex_equiv (σ.symm.arrowCongr (Equiv.refl Bool)) (fun x => f x * walsh A x)]
  refine Ex_congr fun x => ?_
  have e : (σ.symm.arrowCongr (Equiv.refl Bool)) x = x ∘ σ := by funext i; simp
  rw [e, hf]; simp [walsh]

lemma move_set {n : ℕ} {A B : Finset (Fin n)} (h : A.card = B.card) :
    ∃ σ : Equiv.Perm (Fin n), A.map σ.toEmbedding = B := by
  let e : {x // x ∈ A} ≃ {x // x ∈ B} := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype, eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_map, h])⟩
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  exact e.extendSubtype_mem x hx

namespace Fix
namespace Reg

/-- Equal weights, an odd number of them. -/
def Flat (r : Reg) := Odd r.n ∧ ∃ c, ∀ i, r.a i = c

def Fl : Filter Reg := comap Reg.h (𝓝 0) ⊓ 𝓟 {r | r.Flat}

lemma lim_h : Tendsto Reg.h Fl (𝓝 0) := tendsto_comap.mono_left inf_le_left
lemma ev_flat : ∀ᶠ r in Fl, r.Flat := mem_inf_of_right (mem_principal_self _)

lemma Bd.lim {c δ : Reg → ℝ} (h : Bd c δ) (hd : Tendsto δ Fl (𝓝 0)) : Tendsto c Fl (𝓝 0) := by
  obtain ⟨C, -, h⟩ := h
  exact squeeze_zero_norm h (by simpa using hd.const_mul C)

lemma lim_β : Tendsto Reg.β Fl (𝓝 0) := squeeze_zero (fun r => r.β0) β_h lim_h
lemma lim_τ : Tendsto τ Fl (𝓝 0) := by
  have h := lim_h.mul lim_β
  rw [mul_zero] at h; exact h
lemma lim_B : Tendsto Reg.B Fl (𝓝 0) := bdB.lim lim_β
lemma lim_w : Tendsto (fun r : Reg => r.w - k0) Fl (𝓝 0) := w_close.lim lim_β

lemma coeff_eq {r : Reg} (hr : r.Flat) {A B : Finset (Fin r.n)} (h : A.card = B.card) :
    coeff r.f A = coeff r.f B := by
  obtain ⟨-, c, hc⟩ := hr
  obtain ⟨σ, rfl⟩ := move_set h
  refine (coeff_perm r.f σ (fun x => ?_) A).symm
  have e : lin r.a (x ∘ σ) = lin r.a x := by
    unfold lin
    simp only [hc, Function.comp_apply]
    exact Equiv.sum_comp σ fun i => c * sg (x i)
  simp only [Reg.f, e]

lemma u_const {r : Reg} (hr : r.Flat) : ∃ v, ∀ i, r.u i = v := by
  have h (i j : Fin r.n) : chow r.a i = chow r.a j := by
    have := coeff_eq hr (A := {i}) (B := {j}) (by simp)
    rwa [coeff_single, coeff_single] at this
  rcases isEmpty_or_nonempty (Fin r.n) with hn|⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => hn.elim i⟩
  · refine ⟨r.u i₀, fun i => ?_⟩
    simp only [Reg.u, direction, hat, Pi.smul_apply, h i i₀]

/-- With equal weights the test spans the level. -/
lemma level_exact {r : Reg} (hr : r.Flat) (k : ℕ) :
    level r.f k * el r.sq k = Ex (fun x => r.f x * e k r x)^2 := by
  obtain ⟨v, hv⟩ := u_const hr
  have hX : Ex (fun x => r.f x * e k r x) = ∑ A ∈ powersetCard k univ, v^k * coeff r.f A := by
    unfold e el coeff
    simp only [mul_sum, ← Ex_mul_left]
    rw [Ex_sum]
    refine sum_congr rfl fun A hA => Ex_congr fun x => ?_
    rw [← (mem_powersetCard.mp hA).2, ← prod_const, walsh]
    simp only [y, hv, prod_mul_distrib]; ring
  have hY : el r.sq k = ∑ A ∈ powersetCard k (univ : Finset (Fin r.n)), (v^k)^2 := by
    unfold el
    refine sum_congr rfl fun A hA => ?_
    simp only [sq, hv, prod_const, (mem_powersetCard.mp hA).2]; ring
  rcases (powersetCard k (univ : Finset (Fin r.n))).eq_empty_or_nonempty with h0|⟨B, hB⟩
  · rw [hX, hY, level, h0]; simp
  have hc (A) (hA : A ∈ powersetCard k (univ : Finset (Fin r.n))) : coeff r.f A = coeff r.f B :=
    coeff_eq hr ((mem_powersetCard.mp hA).2.trans (mem_powersetCard.mp hB).2.symm)
  have s1 : ∑ A ∈ powersetCard k univ, coeff r.f A^2 = ∑ _A ∈ powersetCard k univ, coeff r.f B^2 :=
    sum_congr rfl fun A hA => by rw [hc A hA]
  have s2 : ∑ A ∈ powersetCard k univ, v^k * coeff r.f A = ∑ _A ∈ powersetCard k univ, v^k * coeff r.f B :=
    sum_congr rfl fun A hA => by rw [hc A hA]
  rw [hX, hY, level, s1, s2]
  simp only [sum_const, nsmul_eq_mul]; ring

lemma level_even (r : Reg) {k : ℕ} (hk : Even k) : level r.f k = 0 := by
  refine sum_eq_zero fun A hA => ?_
  have h : coeff r.f A = -coeff r.f A := by
    unfold coeff
    conv_lhs => rw [← Ex_equiv neg]
    rw [← Ex_neg]
    refine Ex_congr fun x => ?_
    have e1 : walsh A (neg x) = walsh A x := by
      have : ∀ i, sg (neg x i) = -1 * sg (x i) := fun i => by
        change sg (!x i) = _; cases x i <;> simp [sg]
      unfold walsh
      simp only [this, prod_mul_distrib, prod_const, (mem_powersetCard.mp hA).2, hk.neg_pow, one_pow,
        one_mul]
    rw [e1]; simp only [Reg.f]; rw [lin_neg, Real.sign_neg]; ring
  have : coeff r.f A = 0 := by linarith
  rw [this]; norm_num

lemma lim_level : ∀ k, Tendsto (fun r : Reg => level r.f k) Fl (𝓝 (gauss k))
  | 0 => by
    rw [gauss_zero]; exact tendsto_const_nhds.congr fun r => (level_even r (by simp)).symm
  | 1 => by
    have h : Tendsto (fun r : Reg => r.w) Fl (𝓝 k0) := by simpa using lim_w.add_const k0
    have h2 := h.pow 2
    have hg : gauss 1 = k0^2 := by simp [gauss, z0, hp]
    rw [hg]
    refine h2.congr fun r => ?_
    have hW : 0 ≤ W r.a := sum_nonneg fun _ _ => sq_nonneg _
    rw [level_one, w, sq_sqrt hW]
  | j+2 => by
    rcases Nat.even_or_odd j with hj|hj
    · obtain ⟨i, hi⟩ := hj
      have e : gauss (j+2) = 0 := by rw [hi, ← two_mul, gauss_even]
      rw [e]
      exact tendsto_const_nhds.congr fun r => (level_even r (by rw [hi]; exact ⟨i+1, by ring⟩)).symm
    · obtain ⟨i, rfl⟩ := hj
      have hx := (corr (2*i) (by simp)).lim lim_τ
      have hy := (norm_test (2*i+3)).lim lim_τ
      have a := ((lim_w.const_mul (z0 (2*i+2))).add_const (Lam gm (hp (2*i+3)))).add
        (lim_B.mul_const (k0*z0 (2*i)/4))
      have X : Tendsto (fun r : Reg => Ex (fun x => r.f x * e (2*i+3) r x)) Fl
          (𝓝 (Lam gm (hp (2*i+3)))) := by
        have := hx.add a
        simp only [mul_zero, zero_add, zero_mul, add_zero] at this
        exact this.congr fun r => by ring
      have Y : Tendsto (fun r : Reg => ((2*i+3).factorial:ℝ) * el r.sq (2*i+3)) Fl (𝓝 1) := by
        have := (hy.sub (lim_B.const_mul (((2*i+3:ℕ):ℝ)*(((2*i+3:ℕ):ℝ)-1)/2))).add_const 1
        simp only [mul_zero, sub_zero, zero_add] at this
        exact this.congr fun r => by ring
      have hf : (0:ℝ) < (2*i+3).factorial := by exact_mod_cast (2*i+3).factorial_pos
      have h := ((X.pow 2).const_mul ((2*i+3).factorial:ℝ)).div Y one_ne_zero
      have hg : ((2*i+3).factorial:ℝ) * Lam gm (hp (2*i+3))^2 / 1 = gauss (2*i+3) := by
        have m := mean_hp (2*i+2)
        push_cast at m
        have m' : Lam gm (hp (2*i+3)) = k0*z0 (2*i+2)/(2*(i:ℝ)+3) := by
          rw [eq_div_iff (by positivity)]; linarith
        rw [m', gauss, show 2*i+3-1 = 2*i+2 by omega, Nat.factorial_succ (2*i+2)]
        push_cast; field_simp; ring
      rw [hg] at h
      refine h.congr' ?_
      filter_upwards [ev_flat, Y.eventually_ne one_ne_zero] with r hr hn
      rw [Pi.div_apply, div_eq_iff hn, ← level_exact hr]; ring

theorem lim_mass (m : ℕ) : Tendsto (fun r : Reg => cMass m r.f) Fl (𝓝 (Cutoff.H m)) := by
  simp only [mass_level, H_gauss]
  exact tendsto_finsetSum _ fun k _ => lim_level k

end Reg
end Fix

lemma odd_sum_ne {k : ℕ} (x : Cube (2*k+1)) :
    ∑ i, (1:ℝ) * (if x i then (1:ℝ) else -1) ≠ 0 := by
  have e : ∑ i, (1:ℝ) * (if x i then (1:ℝ) else -1) =
      ((2*(univ.filter fun i => x i = true).card : ℕ):ℝ) - ((2*k+1:ℕ):ℝ) := by
    have h (i : Fin (2*k+1)) : (1:ℝ) * (if x i then (1:ℝ) else -1) = 2*(if x i then 1 else 0) - 1 := by
      split_ifs <;> norm_num
    rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, ← mul_sum, sum_boole]
    simp
  rw [e, sub_ne_zero]
  intro h
  have := Nat.cast_injective h
  omega

/-- H m is the limit of the weight of the majorities. -/
theorem majority_limit (m : ℕ) : Tendsto (fun k : ℕ => HighDegree.C m
    (HighDegree.half (fun _ : Fin (2*k+1) => (1:ℝ)) 0 1)) atTop (𝓝 (HighDegree.H (2/π) m)) := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((3000:ℝ)^2)
  rw [← tendsto_add_atTop_iff_nat K]
  let N (k : ℕ) : ℝ := ((2*(k+K)+1 : ℕ):ℝ)
  have hN (k : ℕ) : (3000:ℝ)^2 ≤ N k := hK.le.trans (by simp only [N]; exact_mod_cast (by omega))
  have hN0 (k : ℕ) : 0 < N k := lt_of_lt_of_le (by norm_num) (hN k)
  let c (k : ℕ) := (√(N k))⁻¹
  have hc (k : ℕ) : 0 < c k := inv_pos.mpr (sqrt_pos.mpr (hN0 k))
  have hc2 (k : ℕ) : c k^2 = (N k)⁻¹ := by simp only [c]; rw [inv_pow, sq_sqrt (hN0 k).le]
  let r (k : ℕ) : Fix.Reg := ⟨2*(k+K)+1, fun _ => c k, c k,
    { unit := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc2]
        exact mul_inv_cancel₀ (hN0 k).ne'
      bound := fun _ => (abs_of_pos (hc k)).le
      pos := hc k
      small := by
        simp only [c]; rw [one_div]
        exact inv_anti₀ (by norm_num) (le_sqrt_of_sq_le (hN k)) }⟩
  have hr : Tendsto r atTop Fix.Reg.Fl := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr (.of_forall fun k =>
      ⟨⟨k+K, rfl⟩, c k, fun _ => rfl⟩)⟩
    change Tendsto c atTop (𝓝 0)
    refine tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_))
    exact tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
  rw [H_eq]
  refine ((Fix.Reg.lim_mass m).comp hr).congr fun k => ?_
  have e : (r k).f = HighDegree.half (fun _ : Fin (2*(k+K)+1) => (1:ℝ)) 0 1 := by
    rw [← half_scale (fun _ => (1:ℝ)) 0 1 (hc k)]
    funext x
    have hx := odd_sum_ne x
    have h1 : ∑ i, c k * (1:ℝ) * (if x i then (1:ℝ) else -1) =
        c k * ∑ i, (1:ℝ) * (if x i then (1:ℝ) else -1) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    unfold HighDegree.half
    rw [ite_eq_right (by rw [mul_zero, h1]; exact mul_ne_zero (hc k).ne' hx), mul_zero, sub_zero]
    simp only [mul_one]; rfl
  simp only [Function.comp_apply]
  rw [e]; rfl

/-- The weights that halfspaces have on the degrees up to m. -/
def values (m : ℕ) : Set ℝ := {y | ∃ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), (b = 1 ∨ b = -1) ∧
  y = HighDegree.C m (HighDegree.half a s b)}

/-- From one degree on, H m is the infimum over all halfspaces, and it is not attained. -/
theorem tail_corollary : ∃ m₀ : ℕ, ∀ m ≥ m₀,
    (∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
      1 - HighDegree.C m (HighDegree.half a s b) < 1 - HighDegree.H (2/π) m) ∧
    IsGLB (values m) (HighDegree.H (2/π) m) ∧ HighDegree.H (2/π) m ∉ values m := by
  obtain ⟨m₀, δ, -, h⟩ := main
  refine ⟨m₀, fun m hm => ⟨fun n a s b hb => sub_lt_sub_left ((h n a s b hb).1 m hm) 1, ⟨?_, ?_⟩, ?_⟩⟩
  · rintro _ ⟨n, a, s, b, hb, rfl⟩
    exact ((h n a s b hb).1 m hm).le
  · intro y hy
    exact ge_of_tendsto' (majority_limit m) fun k => hy ⟨_, _, 0, 1, .inl rfl, rfl⟩
  · rintro ⟨n, a, s, b, hb, e⟩
    exact absurd e ((h n a s b hb).1 m hm).ne

#print axioms H_mono
#print axioms H_limit
#print axioms H_values
#print axioms tail_asymptotic
#print axioms majority_limit
#print axioms tail_corollary
#print axioms abel_sum
#print axioms abel
#print axioms stability_of_degrees
#print axioms stability_small
end
end Halfspace.Noise
