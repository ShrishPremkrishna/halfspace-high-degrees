import High.EdgeInt
import Noise.CrossSine

/-! Eq11 → Eq5, for every cutoff. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory
noncomputable section
variable {n : ℕ → ℕ}

lemma cut_bounded (q : EndCut) : ∃ B : ℝ, 0 < B ∧ ∀ x, |q.g x| ≤ B := by
  obtain ⟨C, hC, h⟩ := q.tail 0
  refine ⟨1 + C, by positivity, fun x => ?_⟩
  have k := h x
  rw [pow_zero] at k
  have s1 : |Real.sign x| ≤ 1 := by
    rcases Real.sign_apply_eq x with e | e | e <;> rw [e] <;> norm_num
  have := abs_sub_abs_le_abs_sub (q.g x) (Real.sign x)
  rw [abs_sub_comm (q.g x)] at this
  linarith [abs_nonneg (Real.sign x - q.g x)]

/-- The projected smooth part against a fixed function, as one integral. -/
lemma wave_project {N : ℕ} (q : EndCut) {b : ℝ} (hb : 0 < b) (a : Fin N → ℝ) (w : Cube N → ℝ) (m : ℕ) :
    IntegrableOn (fun t => q.ψ (b * t) * (Ex (fun x => w x * project m (fun y => sin (t * lin a y)) x) / t))
      (Set.Ioi 0) ∧
    Ex (fun x => w x * project m (fun y => q.g (lin a y / b)) x) =
      2 / π * ∫ t in Set.Ioi (0 : ℝ),
        q.ψ (b * t) * (Ex (fun x => w x * project m (fun y => sin (t * lin a y)) x) / t) := by
  have rep (t : ℝ) : q.ψ (b * t) * (Ex (fun x => w x * project m (fun y => sin (t * lin a y)) x) / t) =
      ∑ x : Cube N, project m w x / 2 ^ N * (q.ψ (b * t) * sin (t * lin a x) / t) := by
    rw [project_self, Ex, sum_div, sum_div, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hi (x : Cube N) : IntegrableOn (fun t => project m w x / 2 ^ N *
      (q.ψ (b * t) * sin (t * lin a x) / t)) (Set.Ioi 0) := (Cross.sine_integrable q hb _).const_mul _
  simp only [rep]
  refine ⟨integrable_finsetSum _ fun x _ => hi x, ?_⟩
  rw [integral_finsetSum _ fun x _ => hi x, project_self, Ex, sum_div, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_const_mul, q.sine b hb]
  ring

lemma sin_cube (y : ℝ) : |sin y - y| ≤ |y| ^ 3 := by
  have h (z : ℝ) (hz : 0 ≤ z) : |sin z - z| ≤ z ^ 3 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (sin_le hz))]
    rcases hz.eq_or_lt with rfl | hz
    · simp
    have := sin_gt_sub_cube hz
    have : 0 < z ^ 3 := by positivity
    linarith
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy (a := y)]; exact h y hy
  · have k := h (-y) (by linarith)
    rw [abs_of_nonpos hy (a := y), ← abs_neg]
    rwa [sin_neg, show -sin y - -y = -(sin y - y) by ring] at k

/-- The mixed term at one index: all errors explicit. -/
lemma mixed_index (s : SharpSeq n) (q : EndCut) (j : ℕ) {A P c m : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hc : 0 < c) (hψ : ∀ u, |q.ψ u| ≤ P) (hT : 0 < s.top j)
    (one : ∀ t, 0 < t → t ≤ s.top j → q.ψ (s.b j * t) = 1 ∧ s.mu j t ≤ s.M j)
    (off : ∀ t, 0 < t → s.top j < t → q.ψ (s.b j * t) ≠ 0 → ¬ s.mu j t ≤ s.M j)
    (edge : ∀ t : ℝ, 0 < t → q.ψ (s.b j * t) ≠ 0 →
      s.edge q j t (fun x => sin (t * s.S j x)) / t ≤ A * peak c (s.top j) t)
    (h3 : Ex (fun x => |s.res q j x| * |s.S j x| ^ 3) ≤ m) :
    |Ex (fun x => s.win q j x * project (s.M j) (s.smooth q j) x) -
      2 / π * (s.top j * Ex (fun x => s.win q j x * s.S j x))| ≤
      2 / π * (P * A * (∫ t, peak c 0 t) + s.top j ^ 3 * m) := by
  have hb := s.b_pos j
  obtain ⟨i1, e1⟩ := wave_project q hb (s.a j) (s.win q j) (s.M j)
  have hm : 0 ≤ m := (Ex_nonneg fun x => by positivity).trans h3
  set T := s.top j with hTd
  set Y := Ex (fun x => s.win q j x * s.S j x) with hY
  set W := fun t => Ex (fun x => s.win q j x * project (s.M j) (fun y => sin (t * lin (s.a j) y)) x) with hW
  have ind (r : ℝ) : IntegrableOn ((Set.Ioc 0 T).indicator fun _ => r) (Set.Ioi (0:ℝ)) :=
    ((integrableOn_const (s := Set.Ioc 0 T) (μ := volume) (C := r)
      (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
  have indv (r : ℝ) : ∫ t in Set.Ioi (0:ℝ), (Set.Ioc 0 T).indicator (fun _ => r) t = T * r := by
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self, setIntegral_const,
      volume_real_Ioc_of_le hT.le, smul_eq_mul, sub_zero]
  have hpk := peak_integrable hc T
  -- the exact split of the projected wave
  have split (t : ℝ) (ht : 0 < t) (h0 : q.ψ (s.b j * t) ≠ 0) :
      |W t / t - (if s.mu j t ≤ s.M j then Ex (fun x => s.win q j x * sin (t * s.S j x)) / t else 0)| ≤
        A * peak c T t := by
    refine le_trans ?_ (edge t ht h0)
    have e : W t / t - (if s.mu j t ≤ s.M j then Ex (fun x => s.win q j x * sin (t * s.S j x)) / t else 0) =
        Ex (fun x => s.win q j x * (project (s.M j) (fun y => sin (t * s.S j y)) x -
          if s.mu j t ≤ (s.M j : ℝ) then sin (t * s.S j x) else 0)) / t := by
      simp only [mul_sub, Ex_sub, sub_div]
      congr 1
      split_ifs <;> simp
    rw [e, abs_div, abs_of_pos ht]
    gcongr
    refine (abs_Ex_le _).trans_eq (Ex_congr fun x => ?_)
    rw [abs_mul, s.win_abs]
  have pt (t : ℝ) (ht : 0 < t) : ‖q.ψ (s.b j * t) * (W t / t) - (Set.Ioc 0 T).indicator (fun _ => Y) t‖ ≤
      P * A * peak c T t + (Set.Ioc 0 T).indicator (fun _ => T ^ 2 * m) t := by
    rw [norm_eq_abs]
    have hp := peak_pos c T t
    rcases le_or_gt t T with h | h
    · obtain ⟨o1, o2⟩ := one t ht h
      have hmem : t ∈ Set.Ioc 0 T := ⟨ht, h⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      have k := split t ht (by rw [o1]; norm_num)
      rw [ite_eq_left o2] at k
      have hP1 : 1 ≤ P := by have := hψ (s.b j * t); rwa [o1, abs_one] at this
      have k2 : |Ex (fun x => s.win q j x * sin (t * s.S j x)) / t - Y| ≤ T ^ 2 * m := by
        have e : Ex (fun x => s.win q j x * sin (t * s.S j x)) / t - Y =
            Ex (fun x => s.win q j x * ((sin (t * s.S j x) - t * s.S j x) / t)) := by
          rw [hY, ← Ex_div, ← Ex_sub]
          refine Ex_congr fun x => ?_
          field_simp
        rw [e]
        calc _ ≤ Ex (fun x => t ^ 2 * (|s.res q j x| * |s.S j x| ^ 3)) := by
              refine (abs_Ex_le _).trans (Ex_mono fun x => ?_)
              rw [abs_mul, s.win_abs, abs_div, abs_of_pos ht]
              have a1 := window_le_res s q j x
              have a2 := sin_cube (t * s.S j x)
              rw [abs_mul, abs_of_pos ht] at a2
              calc _ ≤ |s.res q j x| * ((t * |s.S j x|) ^ 3 / t) := by gcongr
                _ = _ := by field_simp
          _ ≤ _ := by
              rw [Ex_mul_left]; gcongr
              exact Ex_nonneg fun x => by positivity
      rw [o1, one_mul]
      have := abs_sub_le (W t / t) (Ex (fun x => s.win q j x * sin (t * s.S j x)) / t) Y
      have : A * peak c T t ≤ P * A * peak c T t := by
        rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hP1
      linarith
    · have hmem : t ∉ Set.Ioc 0 T := fun h' => absurd h'.2 (not_le.mpr h)
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, sub_zero, add_zero]
      by_cases h0 : q.ψ (s.b j * t) = 0
      · rw [h0, zero_mul, abs_zero]; positivity
      · have k := split t ht h0
        rw [ite_eq_right (off t ht h h0), sub_zero] at k
        rw [abs_mul, mul_assoc]
        exact mul_le_mul (hψ _) k (abs_nonneg _) hP
  have key := norm_integral_le_of_norm_le ((hpk.const_mul (P * A)).integrableOn.add (ind (T ^ 2 * m)))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall pt))
  simp only [Pi.add_apply] at key
  rw [integral_sub i1 (ind Y), indv, integral_add (hpk.const_mul (P * A)).integrableOn (ind _), indv,
    integral_const_mul, norm_eq_abs] at key
  have le : ∫ t in Set.Ioi (0:ℝ), peak c T t ≤ ∫ t, peak c 0 t := by
    rw [← peak_integral c T]
    exact setIntegral_le_integral hpk (.of_forall fun t => (peak_pos c T t).le)
  change |Ex (fun x => s.win q j x * project (s.M j) (fun y => q.g (lin (s.a j) y / s.b j)) x) - _| ≤ _
  rw [e1, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
  gcongr
  refine key.trans ?_
  have := mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ P * A)
  linarith [this, show T * (T ^ 2 * m) = T ^ 3 * m by ring]

lemma smooth_mean {q : EndCut} {B : ℝ} (hB : ∀ x, |q.g x| ≤ B) (s : SharpSeq n) (j : ℕ) :
    Ex (fun x => s.smooth q j x ^ 2) ≤ B ^ 2 := by
  refine (Ex_mono (G := fun _ => B ^ 2) fun x => ?_).trans_eq (Ex_const _)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2

lemma SharpSeq.ratio_zero (s : SharpSeq n) : Tendsto (fun j => √(s.β j / s.ell j)) atTop (𝓝 0) := by
  simpa using s.beta_small.sqrt

lemma SharpSeq.b_top (s : SharpSeq n) : Tendsto (fun j => s.b j * s.top j) atTop (𝓝 0) := by
  have h := s.ell_zero.sqrt.mul s.top_limit
  rw [sqrt_zero, zero_mul] at h
  exact h.congr fun j => by rw [SharpSeq.b]; ring

/-- Below the crossing the cutoff is one; above it, inside the support, μ > M. -/
lemma cut_cross (q : EndCut) (s : SharpSeq n) : ∀ᶠ j in atTop,
    (∀ t, 0 < t → t ≤ s.top j → q.ψ (s.b j * t) = 1 ∧ s.mu j t ≤ s.M j) ∧
    (∀ t, 0 < t → s.top j < t → q.ψ (s.b j * t) ≠ 0 → ¬ s.mu j t ≤ s.M j) := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp q.near
  filter_upwards [s.top_spec, s.b_top.eventually_lt_const (lt_min hδ (by norm_num : (0:ℝ) < 1 / 2))]
    with j ⟨_, _, hT, hs⟩ hb
  have b0 := s.b_pos j
  constructor
  · intro t ht htT
    have k : s.b j * t < min δ (1 / 2) := (mul_le_mul_of_nonneg_left htT b0.le).trans_lt hb
    refine ⟨h ?_, ((hs t ht.le ((k.trans_le (min_le_right _ _)).le)).2).mpr htT⟩
    rw [dist_zero_right, norm_eq_abs, abs_of_pos (by positivity)]
    exact k.trans_le (min_le_left _ _)
  · intro t ht htT h0 hm
    have k : s.b j * t < 1 / 100 := by
      by_contra! k; exact h0 (q.support _ (by rwa [abs_of_pos (by positivity)]))
    exact absurd ((hs t ht.le (by linarith)).2.mp hm) (not_le.mpr htT)

/-- (11) implies (5), for every cutoff. -/
theorem mixed (q : EndCut) (h11 : Eq11 q) : Eq5 q := by
  intro n s
  obtain ⟨A, c, hA, hc, hE⟩ := edge_peak h11 s
  obtain ⟨P, _, hP, -, hψ, -, -⟩ := Cross.cut_bounds q
  obtain ⟨B, hB, hg⟩ := cut_bounded q
  obtain ⟨R, hR, hr⟩ := rest_small q
  obtain ⟨C₁, h1, m1⟩ := res_moment q 1
  obtain ⟨C₃, h3, m3⟩ := res_moment q 3
  set L := ∫ t, peak c 0 t with hL
  have hL0 : 0 ≤ L := integral_nonneg fun t => (peak_pos _ _ _).le
  set κ := 2 / π with hκ
  have hκ0 : 0 < κ := by positivity
  have hk : 0 < k0 := sqrt_pos.mpr hκ0
  have hkk : k0 * k0 = κ := mul_self_sqrt hκ0.le
  let r (j : ℕ) := k0⁻¹ * (R * B * s.d j + κ * (P * A * L * (s.d j + √(s.β j / s.ell j)) + 8 * C₃ * s.ell j) +
    κ * C₁ * |s.d j * s.top j - 1| + κ * R * s.d j)
  have hrlim : Tendsto r atTop (𝓝 0) := by
    have t1 := s.top_limit.sub_const 1 |>.abs
    have := (((s.d_zero.const_mul (R * B)).add ((((s.d_zero.add s.ratio_zero).const_mul (P * A * L)).add
      (s.ell_zero.const_mul (8 * C₃))).const_mul κ)).add (t1.const_mul (κ * C₁))).add
      (s.d_zero.const_mul (κ * R)) |>.const_mul k0⁻¹
    simpa [r] using this
  refine squeeze_zero_norm' ?_ hrlim
  filter_upwards [hE, s.top_spec, cut_cross q s, s.mass_half, s.d_zero.eventually_le_const zero_lt_one]
    with j hE ⟨_, hT2, hT, _⟩ ⟨one, off⟩ hm hd1
  have hb := s.b_pos j
  have hd := s.d_pos j
  have hl := s.ell_pos j
  have hl1 := s.ell_le j
  have hbb := s.b_sq j
  have hb4 : s.b j ^ 4 = s.d j ^ 4 * s.ell j ^ 2 := by
    rw [show s.b j ^ 4 = (s.b j ^ 2) ^ 2 by ring, hbb]; ring
  have z0 : dot (0 : Fin (n j) → ℝ) 0 ≤ 4 := by simp
  have m1 := m1 n s j hm 0 z0
  have m3 := m3 n s j hm 0 z0
  simp only [lin_zero, abs_zero, exp_zero, mul_one, pow_one] at m1 m3
  have key := mixed_index s q j (A := A * s.b j * (s.b j + √(s.β j))) (by positivity) hP.le hc hψ hT one off
    (fun t ht h0 => (hE t ht h0).1) m3
  rw [← hL, ← hκ] at key
  set X := Ex (fun x => s.res q j x * project (s.M j) (s.smooth q j) x) with hX
  set X₁ := Ex (fun x => s.win q j x * project (s.M j) (s.smooth q j) x) with hX1
  set U := Ex (fun x => s.res q j x * s.S j x) with hU
  set U₁ := Ex (fun x => s.win q j x * s.S j x) with hU1
  set T := s.top j with hTd
  have e1 : |X - X₁| ≤ R * s.b j ^ 4 * B := by
    have k := small_project (s.M j) (fun x => s.res q j x - s.win q j x) (s.smooth q j)
      (ε := R * s.b j ^ 4) (B := B) (by positivity) hB.le (fun x =>
        (le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg (s.S j x)])).trans (hr n s j x))
      (smooth_mean hg s j)
    simpa only [sub_mul, Ex_sub] using k
  have e2 : |U₁ - U| ≤ R * s.b j ^ 4 := by
    rw [abs_sub_comm, hU, hU1, ← Ex_sub]
    refine (abs_Ex_le _).trans ((Ex_mono (G := fun _ => R * s.b j ^ 4) fun x => ?_).trans_eq (Ex_const _))
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans (hr n s j x)
  have e3 : |U₁| ≤ C₁ * s.b j ^ 2 := by
    refine (abs_Ex_le _).trans ((Ex_mono fun x => ?_).trans m1)
    rw [abs_mul, s.win_abs]
    exact mul_le_mul_of_nonneg_right (window_le_res s q j x) (abs_nonneg _)
  have hsc : s.scale j = s.d j * s.ell j := rfl
  have a1 : |X - X₁| ≤ s.scale j * (R * B * s.d j) := by
    refine e1.trans ?_
    rw [hb4, hsc]
    have : s.d j ^ 2 * s.ell j ≤ 1 := by exact (mul_le_of_le_one_left hl.le (pow_le_one₀ hd.le hd1)).trans hl1
    calc _ = s.d j ^ 2 * s.ell j * (R * B * (s.d j ^ 2 * s.ell j)) := by ring
      _ ≤ 1 * (R * B * (s.d j ^ 2 * s.ell j)) := by gcongr
      _ = _ := by ring
  have a2 : |X₁ - κ * (T * U₁)| ≤ s.scale j *
      (κ * (P * A * L * (s.d j + √(s.β j / s.ell j)) + 8 * C₃ * s.ell j)) := by
    refine key.trans ?_
    have b1 : s.b j * (s.b j + √(s.β j)) = s.scale j * (s.d j + √(s.β j / s.ell j)) := by
      have : √(s.β j) = √(s.β j / s.ell j) * √(s.ell j) := by
        rw [← sqrt_mul' _ hl.le, div_mul_cancel₀ _ hl.ne']
      rw [this, hsc, SharpSeq.b]
      linear_combination (s.d j * (s.d j + √(s.β j / s.ell j))) * mul_self_sqrt hl.le
    have b2 : T ^ 3 * (C₃ * s.b j ^ 4) ≤ s.scale j * (8 * C₃ * s.ell j) := by
      rw [hb4, hsc]
      have : (s.d j * T) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) hT2 3
      calc _ = (s.d j * T) ^ 3 * (C₃ * s.d j * s.ell j ^ 2) := by ring
        _ ≤ 2 ^ 3 * (C₃ * s.d j * s.ell j ^ 2) := by gcongr
        _ = _ := by ring
    calc _ = κ * (P * A * L * (s.b j * (s.b j + √(s.β j))) + T ^ 3 * (C₃ * s.b j ^ 4)) := by ring
      _ ≤ κ * (P * A * L * (s.scale j * (s.d j + √(s.β j / s.ell j))) + s.scale j * (8 * C₃ * s.ell j)) := by
          rw [b1]; gcongr
      _ = _ := by ring
  have a3 : |κ * (T - 1 / s.d j) * U₁| ≤ s.scale j * (κ * C₁ * |s.d j * T - 1|) := by
    rw [show T - 1 / s.d j = (s.d j * T - 1) / s.d j by field_simp, abs_mul, abs_mul,
      abs_of_pos hκ0, abs_div, abs_of_pos hd]
    calc _ ≤ κ * (|s.d j * T - 1| / s.d j) * (C₁ * s.b j ^ 2) := by gcongr
      _ = _ := by rw [hbb, hsc]; field_simp
  have a4 : |κ / s.d j * (U₁ - U)| ≤ s.scale j * (κ * R * s.d j) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ κ / s.d j * (R * s.b j ^ 4) := by gcongr
      _ = s.ell j * (κ * R * s.d j ^ 3 * s.ell j) := by rw [hb4]; field_simp
      _ ≤ 1 * (κ * R * s.d j ^ 3 * s.ell j) := by gcongr
      _ = s.d j * (κ * R * s.d j ^ 2 * s.ell j) := by ring
      _ ≤ 1 * (κ * R * s.d j ^ 2 * s.ell j) := by gcongr
      _ = _ := by rw [hsc]; ring
  have hs := s.scale_pos j
  have eq : s.cross q j - k0 / s.d j * U = k0⁻¹ * ((X - X₁) + (X₁ - κ * (T * U₁)) +
      κ * (T - 1 / s.d j) * U₁ + κ / s.d j * (U₁ - U)) := by
    rw [SharpSeq.cross, ← hX, ← hkk]; field_simp; ring
  rw [norm_eq_abs, abs_div, abs_of_pos hs, div_le_iff₀ hs, eq, abs_mul, abs_of_pos (inv_pos.mpr hk)]
  have tri := (abs_add_le ((X - X₁) + (X₁ - κ * (T * U₁)) + κ * (T - 1 / s.d j) * U₁) (κ / s.d j * (U₁ - U)))
  have tri2 := abs_add_le ((X - X₁) + (X₁ - κ * (T * U₁))) (κ * (T - 1 / s.d j) * U₁)
  have tri3 := abs_add_le (X - X₁) (X₁ - κ * (T * U₁))
  simp only [r]
  rw [mul_assoc k0⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hk).le
  linarith

#print axioms mixed
end
end Halfspace.Noise
