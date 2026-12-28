import High.Mixed
import Noise.CrossGram

/-! Eq11 → Eq6, for every cutoff. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory
noncomputable section
variable {n : ℕ → ℕ}

/-- sin(y/d)/(y/d) as a mean of cosines. -/
def avg (d y : ℝ) := d * ∫ t in (0:ℝ)..(1 / d), cos (t * y)

lemma avg_eq {d y : ℝ} (hy : y ≠ 0) : avg d y = d * (sin (y / d) / y) := by
  have h (t : ℝ) (_ : t ∈ Set.uIcc 0 (1 / d)) : HasDerivAt (fun t => sin (t * y) / y) (cos (t * y)) t := by
    have := ((hasDerivAt_id t).mul_const y).sin.div_const y
    simpa [hy] using this
  rw [avg, intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [div_eq_inv_mul]

lemma avg_sq {d y : ℝ} (hd : 0 < d) (hy : y ≠ 0) :
    avg d y ^ 2 = d * ∫ t in (0:ℝ)..(2 / d), (1 - t * d / 2) * cos (t * y) := by
  have h (t : ℝ) (_ : t ∈ Set.uIcc 0 (2 / d)) :
      HasDerivAt (fun t => (1 - t * d / 2) * (sin (t * y) / y) - d / 2 * (cos (t * y) / y ^ 2))
        ((1 - t * d / 2) * cos (t * y)) t := by
    have h1 := ((hasDerivAt_id t).mul_const y).sin.div_const y
    have h2 := (((hasDerivAt_id t).mul_const y).cos.div_const (y ^ 2)).const_mul (d / 2)
    have h3 := (((hasDerivAt_id t).mul_const d).div_const 2).const_sub 1
    have := (h3.mul h1).sub h2
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  rw [avg_eq hy, intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e : 2 / d * y = 2 * (y / d) := by ring
  rw [e, cos_two_mul, cos_sq']
  simp only [zero_mul, zero_div, sub_zero, sin_zero, cos_zero, mul_zero, zero_sub]
  field_simp
  ring

lemma avg_near {d : ℝ} (hd : 0 < d) (y : ℝ) : |avg d y - 1| ≤ |y| ^ 2 / d ^ 2 ∧ |avg d y| ≤ 1 := by
  have h0 : 0 ≤ 1 / d := by positivity
  have hi (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume 0 (1 / d) := hf.intervalIntegrable _ _
  constructor
  · have e : avg d y - 1 = d * ∫ t in (0:ℝ)..(1 / d), (cos (t * y) - 1) := by
      rw [intervalIntegral.integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)), avg]
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, mul_sub, mul_one_div_cancel hd.ne']
    have k := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1 / d)
      (f := fun t => cos (t * y) - 1) (C := |y| ^ 2 / d ^ 2) (fun t ht => by
        rw [Set.uIoc_of_le h0] at ht
        rw [norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
        have := one_sub_sq_div_two_le_cos (x := t * y)
        have h2 : t ^ 2 ≤ (1 / d) ^ 2 := pow_le_pow_left₀ ht.1.le ht.2 2
        have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg y)
        rw [sq_abs]
        have h4 : (1 / d) ^ 2 * y ^ 2 = y ^ 2 / d ^ 2 := by ring
        nlinarith [sq_nonneg (t * y)])
    rw [e, abs_mul, abs_of_pos hd]
    rw [norm_eq_abs, sub_zero, abs_of_nonneg h0] at k
    calc _ ≤ d * (|y| ^ 2 / d ^ 2 * (1 / d)) := by gcongr
      _ = _ := by field_simp
  · have k := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1 / d)
      (f := fun t => cos (t * y)) (C := 1) (fun t _ => abs_cos_le_one _)
    rw [avg, abs_mul, abs_of_pos hd]
    rw [norm_eq_abs, sub_zero, abs_of_nonneg h0] at k
    calc _ ≤ d * (1 * (1 / d)) := by gcongr
      _ = _ := by field_simp

/-- The Gram value of the localized test: d/κ, with the constant of the paper. -/
lemma gram_limit (s : SharpSeq n) (v : ∀ m, Fin (n m) → ℝ) (hv : s.Test v) :
    Tendsto (fun j => Ex (fun x => (lin (v j) x * avg (s.d j) (s.S j x)) ^ 2) / s.d j) atTop (𝓝 (1 / k0)) := by
  obtain ⟨M, hM⟩ := hv.1.bddAbove_range
  have hM (j : ℕ) : dot (v j) (v j) ≤ M := hM ⟨j, rfl⟩
  have hM0 : 0 ≤ M := (dot_self_nonneg _).trans (hM 0)
  let F (j : ℕ) (t : ℝ) := max 0 (1 - t * s.d j / 2) * Cross.sqM (s.a j) (v j) t
  have hsq (j : ℕ) : Continuous (Cross.sqM (s.a j) (v j)) := by unfold Cross.sqM Ex; fun_prop
  have hF (j : ℕ) : Continuous (F j) := by have := hsq j; fun_prop
  have e (j : ℕ) : Ex (fun x => (lin (v j) x * avg (s.d j) (s.S j x)) ^ 2) / s.d j =
      ∫ t in Set.Ioi (0:ℝ), F j t := by
    have hd := s.d_pos j
    have h2 : 0 ≤ 2 / s.d j := by positivity
    have e1 : ∫ t in Set.Ioi (0:ℝ), F j t = ∫ t in (0:ℝ)..(2 / s.d j), F j t := by
      rw [intervalIntegral.integral_of_le h2]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun z hz => hz.1) ?_
      intro t ht
      have h3 : 2 / s.d j < t := by
        by_contra! h; exact ht.2 ⟨ht.1, h⟩
      rw [div_lt_iff₀ hd] at h3
      simp only [F]
      rw [max_eq_left (by linarith), zero_mul]
    have e2 : ∫ t in (0:ℝ)..(2 / s.d j), F j t =
        ∫ t in (0:ℝ)..(2 / s.d j), ∑ x : Cube (n j), lin (v j) x ^ 2 / 2 ^ (n j) *
          ((1 - t * s.d j / 2) * cos (t * s.S j x)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le h2] at ht
      have h3 := ht.2
      rw [le_div_iff₀ hd] at h3
      simp only [F, Cross.sqM, Ex]
      rw [max_eq_right (by linarith), sum_div, mul_sum]
      exact sum_congr rfl fun x _ => by rw [SharpSeq.S]; ring
    rw [e1, e2, intervalIntegral.integral_finsetSum fun x _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _, Ex, sum_div, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_pow, avg_sq hd (show s.S j x ≠ 0 from s.strict j x)]
    generalize (∫ t in (0:ℝ)..(2 / s.d j), (1 - t * s.d j / 2) * cos (t * s.S j x)) = I
    field_simp
  simp only [e]
  have hl : (1 / k0) = ∫ t in Set.Ioi (0:ℝ), exp (-t ^ 2 / 2) := by
    rw [gauss_int_Ioi, k0, one_div, ← sqrt_inv, inv_div]
  rw [hl]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => exp 1 * M * (32 * exp (-(1 / 32) * t ^ 2)))
    (.of_forall fun j => (hF j).aestronglyMeasurable) ?_
    (((integrable_exp_neg_mul_sq (by norm_num)).const_mul 32).const_mul _).integrableOn ?_
  · have hq := s.ell_zero.sqrt.eventually (ge_mem_nhds (show √0 < 1 / 4 by simp))
    filter_upwards [hq, s.mass_half] with j hj hm
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_)
    have ht : 0 < t := ht
    have hd := s.d_pos j
    simp only [F]
    rw [norm_eq_abs, abs_mul, abs_of_nonneg (le_max_left _ _)]
    rcases le_or_gt (t * s.d j) 2 with h | h
    · have a1 : max 0 (1 - t * s.d j / 2) ≤ 1 := max_le zero_le_one (by nlinarith)
      have a2 := Cross.sqM_bound (s.a j) (v j) (s.unit j) t
      have a3 := Cross.band_mass (t := t) (s.a j) hm (by
        rw [abs_of_pos ht, SharpSeq.b]; nlinarith [mul_pos ht hd])
      have a4 := dot_self_nonneg (v j)
      calc _ ≤ 1 * (exp 1 * M * (1 + t ^ 2) * exp (-(t ^ 2 / 16))) := by
            refine mul_le_mul a1 (a2.trans ?_) (abs_nonneg _) zero_le_one
            gcongr; exact hM j
        _ = exp 1 * M * ((1 + t ^ 2) * exp (-(t ^ 2 / 16))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Cross.lin_exp t) (by positivity)
    · rw [max_eq_left (by linarith), zero_mul]; positivity
  · refine .of_forall fun t => ?_
    have c1 : Tendsto (fun j => max 0 (1 - t * s.d j / 2)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ))).max
        (((s.d_zero.const_mul t).div_const 2).const_sub 1)
      simpa using this
    have c2 := Cross.sqM_tendsto s.a v s.h t s.unit hM s.le s.h_zero hv.2
    have c3 := c2.add (hv.1.const_mul (exp (-t ^ 2 / 2)))
    simp only [sub_add_cancel, zero_add, mul_one] at c3
    simpa [F] using c1.mul c3

/-- The localized test against the projection, at one index. -/
lemma test_index (s : SharpSeq n) (q : EndCut) (j : ℕ) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (v : Fin (n j) → ℝ) (hT : 1 ≤ s.d j * s.top j)
    (one : ∀ t, 0 < t → t ≤ s.top j → q.ψ (s.b j * t) = 1 ∧ s.mu j t ≤ s.M j)
    (edge : ∀ t : ℝ, 0 < t → q.ψ (s.b j * t) ≠ 0 →
      s.edge q j t (fun x => lin v x * cos (t * s.S j x)) ≤ A * peak c (s.top j) t) :
    |Ex (fun x => s.win q j x * project (s.M j) (fun y => lin v y * avg (s.d j) (s.S j y)) x) -
      Ex (fun x => s.win q j x * (lin v x * avg (s.d j) (s.S j x)))| ≤ s.d j * (A * ∫ t, peak c 0 t) := by
  have hd := s.d_pos j
  have h0 : 0 ≤ 1 / s.d j := by positivity
  -- one integral for the difference
  let G (t : ℝ) := Ex (fun x => s.win q j x *
    (project (s.M j) (fun y => lin v y * cos (t * s.S j y)) x - lin v x * cos (t * s.S j x)))
  have rep (t : ℝ) : G t = ∑ x : Cube (n j), (project (s.M j) (s.win q j) x - s.win q j x) * lin v x / 2 ^ (n j) *
      cos (t * s.S j x) := by
    simp only [G, mul_sub, Ex_sub]
    rw [project_self, Ex, Ex, ← sub_div, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun x _ => by ring
  have e : Ex (fun x => s.win q j x * project (s.M j) (fun y => lin v y * avg (s.d j) (s.S j y)) x) -
      Ex (fun x => s.win q j x * (lin v x * avg (s.d j) (s.S j x))) = s.d j * ∫ t in (0:ℝ)..(1 / s.d j), G t := by
    simp only [rep]
    rw [intervalIntegral.integral_finsetSum fun x _ => Continuous.intervalIntegrable (by fun_prop) _ _,
      project_self, Ex, Ex, ← sub_div, ← sum_sub_distrib, sum_div, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul, avg]; ring
  have hpk := peak_integrable hc (s.top j)
  have k := intervalIntegral.norm_integral_le_of_norm_le h0 (f := G) (g := fun t => A * peak c (s.top j) t)
    (.of_forall fun t ht => by
      have htT : t ≤ s.top j := ht.2.trans (by rw [div_le_iff₀ hd]; linarith)
      obtain ⟨o1, o2⟩ := one t ht.1 htT
      refine le_trans ?_ (edge t ht.1 (by rw [o1]; norm_num))
      refine (abs_Ex_le _).trans_eq (Ex_congr fun x => ?_)
      rw [abs_mul, s.win_abs, ite_eq_left o2]) (hpk.const_mul A).intervalIntegrable
  rw [e, abs_mul, abs_of_pos hd]
  gcongr
  refine k.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le h0]
  gcongr
  rw [← peak_integral c (s.top j)]
  exact setIntegral_le_integral hpk (.of_forall fun t => (peak_pos c _ t).le)

/-- Duality for the projected energy, without division. -/
lemma energy_dual {N : ℕ} (m : ℕ) (f g : Cube N → ℝ) (y : ℝ) :
    2 * y * Ex (fun x => f x * project m g x) - y ^ 2 * Ex (fun x => g x ^ 2) ≤ cMass m f := by
  have h := mul_le_mul_of_nonneg_left (cMass_le m g) (sq_nonneg y)
  have k : 2 * y * Ex (fun x => f x * project m g x) - y ^ 2 * cMass m g ≤ cMass m f := by
    rw [projection_inner]
    simp only [cMass, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun A _ => by nlinarith [sq_nonneg (coeff f A - y * coeff g A)]
  linarith

/-- One test function. -/
theorem transverse_one (q : EndCut) (h11 : Eq11 q) {n : ℕ → ℕ} (s : SharpSeq n)
    (v : ∀ m, Fin (n m) → ℝ) (hv : s.Test v) :
    s.Lower (s.energy q) (fun m => s.proj q v m ^ 2 / (2 * s.d m)) := by
  obtain ⟨A, c, hA, hc, hE⟩ := edge_peak h11 s
  obtain ⟨R, hR, hr⟩ := rest_small q
  obtain ⟨C₀, h0, m0⟩ := res_moment q 0
  obtain ⟨C₂, h2, m2⟩ := res_moment q 2
  set L := ∫ t, peak c 0 t with hL
  have hL0 : 0 ≤ L := integral_nonneg fun t => (peak_pos _ _ _).le
  have hk : 0 < k0 := sqrt_pos.mpr (by positivity)
  let Γ (j : ℕ) := Ex (fun x => (lin (v j) x * avg (s.d j) (s.S j x)) ^ 2)
  let r (j : ℕ) := C₀ * (4 * R * s.d j + A * L * s.d j + C₂ * s.ell j) + k0 / 2 * C₀ ^ 2 * |Γ j / s.d j - 1 / k0|
  have hrlim : Tendsto r atTop (𝓝 0) := by
    have g := ((gram_limit s v hv).sub_const (1 / k0)).abs
    have := ((((s.d_zero.const_mul (4 * R)).add (s.d_zero.const_mul (A * L))).add
      (s.ell_zero.const_mul C₂)).const_mul C₀).add (g.const_mul (k0 / 2 * C₀ ^ 2))
    simpa [r, Γ] using this
  intro ε hε
  filter_upwards [hE, s.top_spec, cut_cross q s, s.mass_half, s.d_zero.eventually_le_const zero_lt_one,
    hv.1.eventually_le_const (by norm_num : (1:ℝ) < 4), hrlim.eventually_le_const hε]
    with j hE ⟨hT1, _, _, _⟩ ⟨one, _⟩ hm hd1 hv4 hre
  have hb := s.b_pos j
  have hd := s.d_pos j
  have hl := s.ell_pos j
  have hl1 := s.ell_le j
  have hbb := s.b_sq j
  have hbd := s.b_le_d j
  have m0 := m0 n s j hm (v j) hv4
  have m2 := m2 n s j hm (v j) hv4
  simp only [pow_zero, mul_one, zero_add, pow_one] at m0
  have le_e (x : Cube (n j)) : |lin (v j) x| ≤ exp |lin (v j) x| := by linarith [add_one_le_exp |lin (v j) x|]
  set p := s.proj q v j with hp
  let G := fun x : Cube (n j) => lin (v j) x * avg (s.d j) (s.S j x)
  have k1 := test_index s q j (A := A * s.b j) (by positivity) hc (v j) hT1 one (fun t ht h => (hE t ht h).2 _ hv4)
  have k2 : |Ex (fun x => s.res q j x * project (s.M j) G x) - Ex (fun x => s.win q j x * project (s.M j) G x)| ≤
      R * s.b j ^ 4 * 2 := by
    have k := small_project (s.M j) (fun x => s.res q j x - s.win q j x) G
      (ε := R * s.b j ^ 4) (B := 2) (by positivity) zero_le_two (fun x =>
        (le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg (s.S j x)])).trans (hr n s j x)) (by
        refine (Ex_mono (G := fun x => lin (v j) x ^ 2) fun x => ?_).trans (by rw [Ex_sq]; linarith)
        simp only [G, mul_pow]
        refine mul_le_of_le_one_right (sq_nonneg _) ?_
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (avg_near hd _).2)
    simpa only [sub_mul, Ex_sub] using k
  have k3 : |Ex (fun x => s.win q j x * G x) - Ex (fun x => s.win q j x * lin (v j) x)| ≤
      C₂ * s.b j ^ 3 / s.d j ^ 2 := by
    rw [← Ex_sub]
    refine (abs_Ex_le _).trans ((Ex_mono (G := fun x => 1 / s.d j ^ 2 *
      (|s.res q j x| * |s.S j x| ^ 2 * exp |lin (v j) x|)) fun x => ?_).trans ?_)
    · rw [← mul_sub, abs_mul, s.win_abs, show G x - lin (v j) x = lin (v j) x * (avg (s.d j) (s.S j x) - 1) by
        simp only [G]; ring, abs_mul]
      calc _ ≤ |s.res q j x| * (exp |lin (v j) x| * (|s.S j x| ^ 2 / s.d j ^ 2)) := by
            gcongr
            · exact window_le_res s q j x
            · exact le_e x
            · exact (avg_near hd _).1
        _ = _ := by ring
    · rw [Ex_mul_left]
      calc _ ≤ 1 / s.d j ^ 2 * (C₂ * s.b j ^ (2 + 1)) := by gcongr
        _ = _ := by ring
  have k4 : |Ex (fun x => s.win q j x * lin (v j) x) - p| ≤ R * s.b j ^ 4 * 2 := by
    rw [abs_sub_comm, hp, SharpSeq.proj, ← Ex_sub]
    refine (abs_Ex_le _).trans ((Ex_mono (G := fun x => R * s.b j ^ 4 * |lin (v j) x|) fun x => ?_).trans ?_)
    · rw [← sub_mul, abs_mul]
      gcongr
      exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg (s.S j x)])).trans (hr n s j x)
    · rw [Ex_mul_left]
      gcongr
      refine (Ex_abs_le _).trans ?_
      rw [sqrt_le_left (by norm_num)]; linarith
  have k5 : |p| ≤ C₀ * s.b j := by
    refine (abs_Ex_le _).trans ((Ex_mono fun x => ?_).trans m0)
    rw [abs_mul]; gcongr; exact le_e x
  set Z := Ex (fun x => s.res q j x * project (s.M j) G x) with hZ
  have k6 : |Z - p| ≤ s.b j * (4 * R * s.d j + A * L * s.d j + C₂ * s.ell j) := by
    have t1 := abs_sub_le Z (Ex (fun x => s.win q j x * project (s.M j) G x)) p
    have t2 := abs_sub_le (Ex (fun x => s.win q j x * project (s.M j) G x)) (Ex (fun x => s.win q j x * G x)) p
    have t3 := abs_sub_le (Ex (fun x => s.win q j x * G x)) (Ex (fun x => s.win q j x * lin (v j) x)) p
    have b4 : s.b j ^ 4 ≤ s.b j * s.d j := by
      have : s.b j ^ 3 ≤ s.d j := by
        calc s.b j ^ 3 ≤ s.d j ^ 3 := pow_le_pow_left₀ hb.le hbd 3
          _ ≤ s.d j := pow_le_of_le_one hd.le hd1 (by norm_num)
      calc _ = s.b j * s.b j ^ 3 := by ring
        _ ≤ _ := by gcongr
    have b3 : C₂ * s.b j ^ 3 / s.d j ^ 2 = s.b j * (C₂ * s.ell j) := by
      rw [show s.b j ^ 3 = s.b j * s.b j ^ 2 by ring, hbb]; field_simp
    have b5 := mul_le_mul_of_nonneg_left b4 hR.le
    rw [b3] at k3
    change |Ex (fun x => s.win q j x * project (s.M j) G x) - Ex (fun x => s.win q j x * G x)| ≤ _ at k1
    linarith
  have dual := energy_dual (s.M j) (s.res q j) G (k0 / s.d j * p)
  rw [← hZ] at dual
  change _ - _ * Γ j ≤ _ at dual
  have hs : s.scale j = s.d j * s.ell j := rfl
  -- divide by 2κ and collect
  have en : p * Z / s.d j - k0 * p ^ 2 * Γ j / (2 * s.d j ^ 2) ≤ s.energy q j := by
    rw [SharpSeq.energy, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) dual
    field_simp
  have f1 : |p * (Z - p) / s.d j| ≤ s.scale j * (C₀ * (4 * R * s.d j + A * L * s.d j + C₂ * s.ell j)) := by
    rw [abs_div, abs_mul, abs_of_pos hd]
    calc _ ≤ C₀ * s.b j * (s.b j * (4 * R * s.d j + A * L * s.d j + C₂ * s.ell j)) / s.d j := by gcongr
      _ = s.b j ^ 2 / s.d j * (C₀ * (4 * R * s.d j + A * L * s.d j + C₂ * s.ell j)) := by ring
      _ = _ := by rw [hbb, hs]; field_simp
  have f2 : |k0 * p ^ 2 / (2 * s.d j) * (Γ j / s.d j - 1 / k0)| ≤
      s.scale j * (k0 / 2 * C₀ ^ 2 * |Γ j / s.d j - 1 / k0|) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have : p ^ 2 ≤ (C₀ * s.b j) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) k5 2
    calc _ ≤ k0 * (C₀ * s.b j) ^ 2 / (2 * s.d j) * |Γ j / s.d j - 1 / k0| := by gcongr
      _ = _ := by rw [mul_pow, hbb, hs]; field_simp
  have id : p * Z / s.d j - k0 * p ^ 2 * Γ j / (2 * s.d j ^ 2) =
      p ^ 2 / (2 * s.d j) + p * (Z - p) / s.d j - k0 * p ^ 2 / (2 * s.d j) * (Γ j / s.d j - 1 / k0) := by
    field_simp; ring
  have f3 := mul_le_mul_of_nonneg_left hre (s.scale_pos j).le
  simp only [r, mul_add] at f3 f1
  linarith [neg_abs_le (p * (Z - p) / s.d j), le_abs_self (k0 * p ^ 2 / (2 * s.d j) * (Γ j / s.d j - 1 / k0))]

/-- (11) implies (6), for every cutoff. Two tests are one test in their direction. -/
theorem transverse (q : EndCut) (h11 : Eq11 q) : Eq6 q := by
  refine ⟨fun s v hv => transverse_one q h11 s v hv, fun {n} s v w hv hw ho => ?_⟩
  let p := s.proj q v
  let r := s.proj q w
  let N (m : ℕ) := √(p m ^ 2 + r m ^ 2)
  let α (m : ℕ) := if N m = 0 then 1 else p m / N m
  let β (m : ℕ) := if N m = 0 then 0 else r m / N m
  have hN (m : ℕ) : N m ^ 2 = p m ^ 2 + r m ^ 2 := sq_sqrt (by positivity)
  have hab (m : ℕ) : α m ^ 2 + β m ^ 2 = 1 := by
    simp only [α, β]; split_ifs with h
    · norm_num
    · rw [div_pow, div_pow, ← add_div, ← hN, div_self (pow_ne_zero 2 h)]
  have ha (m : ℕ) : |α m| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [hab m, sq_nonneg (β m)])
  have hb (m : ℕ) : |β m| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [hab m, sq_nonneg (α m)])
  have small {f g : ℕ → ℝ} (hf : ∀ m, |f m| ≤ 1) (hg : Tendsto g atTop (𝓝 0)) :
      Tendsto (fun m => f m * g m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m => |g m|) (fun m => ?_) (by simpa using hg.abs)
    rw [norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf m)
  let u (m : ℕ) := α m • v m + β m • w m
  have hu : s.Test u := by
    constructor
    · have e (m : ℕ) : dot (u m) (u m) = α m * (α m * (dot (v m) (v m) - 1)) + β m * (β m * (dot (w m) (w m) - 1)) +
          2 * (α m * (β m * dot (v m) (w m))) + 1 := by
        simp only [u]
        rw [dot_add_self, dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right, dot_smul_left,
          dot_smul_right]
        linear_combination hab m
      have h1 := small ha (small ha (by simpa using hv.1.sub_const 1))
      have h2 := small hb (small hb (by simpa using hw.1.sub_const 1))
      have h3 := (small ha (small hb ho)).const_mul 2
      have := ((h1.add h2).add h3).add_const 1
      simp only [e]; simpa using this
    · have e (m : ℕ) : dot (u m) (s.a m) = α m * dot (v m) (s.a m) + β m * dot (w m) (s.a m) := by
        simp only [u]; rw [dot_add_left, dot_smul_left, dot_smul_left]
      simp only [e]; simpa using (small ha hv.2).add (small hb hw.2)
  have hp (m : ℕ) : s.proj q u m ^ 2 = p m ^ 2 + r m ^ 2 := by
    have e : s.proj q u m = α m * p m + β m * r m := by
      simp only [SharpSeq.proj, u, p, r, lin_add, lin_smul, ← Ex_mul_left, ← Ex_add]
      exact Ex_congr fun x => by ring
    have h := hN m
    rw [e]; simp only [α, β]; split_ifs with h0
    · rw [h0] at h
      have : r m = 0 := by nlinarith [sq_nonneg (p m), sq_nonneg (r m)]
      rw [this]; ring
    · field_simp
      rw [h]; ring
  have k := transverse_one q h11 s u hu
  intro ε hε
  filter_upwards [k ε hε] with m hm
  rwa [hp] at hm

#print axioms transverse_one
#print axioms transverse
end
end Halfspace.Noise
