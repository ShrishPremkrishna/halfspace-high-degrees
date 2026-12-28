import High.ElevenCircle

/-! Bound (11). -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory
noncomputable section
variable {n : ℕ → ℕ}

/-- Polynomial factors lose against the damping. -/
lemma absorb : ∃ C : ℝ, 0 < C ∧ ∀ t y : ℝ, 0 ≤ t → 0 ≤ y → y ≤ 2 →
    (1 + t * y) * (1 + 4 * (1 + t) ^ 2 * y ^ 2) * exp (-(t ^ 2 * y ^ 2 / 512)) ≤ C ∧
    (t < 8 ∨ 1 / 24 ≤ y →
      t * (1 + 4 * (1 + t) ^ 2 * y ^ 2) * exp (-(t ^ 2 * y ^ 2 / 512)) ≤ 24 * C) := by
  refine ⟨100 * (1 + 2 * 512 ^ 2), by positivity, fun t y ht hy hy2 => ?_⟩
  set u := t * y with hu
  have hu0 : 0 ≤ u := mul_nonneg ht hy
  set E := exp (-(t ^ 2 * y ^ 2 / 512)) with hE
  have hE0 : 0 < E := exp_pos _
  have hE1 : E ≤ 1 := exp_le_one_iff.mpr (by have : 0 ≤ t ^ 2 * y ^ 2 / 512 := by positivity
                                             linarith)
  have h4 : u ^ 4 * E ≤ 2 * 512 ^ 2 := by
    have k := quadratic_le_exp_of_nonneg (show 0 ≤ u ^ 2 / 512 by positivity)
    have e : E * exp (u ^ 2 / 512) = 1 := by
      rw [hE, ← exp_add, hu, mul_pow, neg_add_cancel, exp_zero]
    have k2 : u ^ 4 ≤ 2 * 512 ^ 2 * exp (u ^ 2 / 512) := by
      have : 0 ≤ u ^ 2 / 512 := by positivity
      nlinarith
    calc
      _ ≤ 2 * 512 ^ 2 * exp (u ^ 2 / 512) * E := by gcongr
      _ = _ := by rw [mul_assoc, mul_comm (exp _), e, mul_one]
  have h5 : 1 + 4 * (1 + t) ^ 2 * y ^ 2 ≤ 17 + 16 * u + 4 * u ^ 2 := by
    have : (1 + t) ^ 2 * y ^ 2 = (y + u) ^ 2 := by rw [hu]; ring
    nlinarith
  have h6 : (1 + u) * (17 + 16 * u + 4 * u ^ 2) ≤ 100 * (1 + u ^ 4) := by
    nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2 - u), sq_nonneg (u ^ 2 - 1), sq_nonneg u]
  have h7 : (1 + u) * (1 + 4 * (1 + t) ^ 2 * y ^ 2) * E ≤ 100 * (1 + 2 * 512 ^ 2) := by
    calc
      _ ≤ 100 * (1 + u ^ 4) * E := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ h6) hE0.le
        gcongr
      _ = 100 * (E + u ^ 4 * E) := by ring
      _ ≤ _ := by gcongr
  refine ⟨h7, fun h => ?_⟩
  have h8 : t ≤ 24 * (1 + u) := by
    rcases h with h | h
    · linarith
    · nlinarith
  calc
    _ ≤ 24 * (1 + u) * (1 + 4 * (1 + t) ^ 2 * y ^ 2) * E := by gcongr
    _ = 24 * ((1 + u) * (1 + 4 * (1 + t) ^ 2 * y ^ 2) * E) := by ring
    _ ≤ _ := by gcongr

lemma mu_le (s : SharpSeq n) (j : ℕ) (t : ℝ) : 0 ≤ s.mu j t ∧ s.mu j t ≤ t ^ 2 := by
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  calc
    _ ≤ ∑ i, t ^ 2 * s.a j i ^ 2 := sum_le_sum fun i _ => by
      have h : sin (t * s.a j i) ^ 2 ≤ (t * s.a j i) ^ 2 := sin_sq_le_sq
      linarith [show (t * s.a j i) ^ 2 = t ^ 2 * s.a j i ^ 2 by ring]
    _ = _ := by rw [← mul_sum, s.unit, mul_one]

lemma rad_loss (s : SharpSeq n) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let R := Circle.rad (1 + t) (s.M j - s.mu j t)
    1 / 2 ≤ R ∧ R ≤ 2 ∧ |R - 1| ≤ 1 / (1 + t) ∧
      exp ((R ^ 2 - 1) / 2 * s.mu j t) / R ^ s.M j ≤
        2 * exp (-|(s.M j : ℝ) - s.mu j t| / (2 * (1 + t))) := by
  intro R
  have hT : 1 ≤ 1 + t := by linarith
  set e := (s.M j : ℝ) - s.mu j t with he
  set σ := Circle.shift (1 + t) e with hσ
  have h1 : |σ| = 1 / (2 * (1 + t)) := Circle.shift_abs (by linarith) e
  have h2 : σ * e = |e| / (2 * (1 + t)) := Circle.shift_mul _ e
  have h3 : |σ| ≤ 1 / 2 := by rw [h1]; gcongr; linarith
  have hR : R = exp σ := rfl
  have r := Circle.radius (t := 0) h3 le_rfl (by simp)
  refine ⟨r.1, r.2.1, (Circle.radial hT e).2, ?_⟩
  have h4 : R ^ 2 - 1 ≤ 2 * σ + (2 * σ) ^ 2 := by
    have k := abs_exp_sub_one_sub_id_le (x := 2 * σ) (by rw [abs_mul, abs_two]; linarith)
    rw [hR, ← exp_natCast_mul]; push_cast
    linarith [(abs_le.mp k).2]
  have h5 : σ ^ 2 * s.mu j t ≤ 1 / 4 := by
    rw [← sq_abs, h1]
    have := (mu_le s j t).2
    calc
      _ ≤ (1 / (2 * (1 + t))) ^ 2 * t ^ 2 := by gcongr
      _ = 1 / 4 * (t / (1 + t)) ^ 2 := by field_simp; ring
      _ ≤ 1 / 4 * 1 := by
        gcongr; exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
      _ = _ := by norm_num
  have h6 : (R ^ 2 - 1) / 2 * s.mu j t ≤ σ * s.mu j t + 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h4 (mu_le s j t).1]
  have h7 : exp (1 / 2) ≤ 2 := (Circle.radius (s := 1/2) (t := 0) (by norm_num) le_rfl (by simp)).2.1
  have hRp : 0 < R := exp_pos σ
  rw [div_le_iff₀ (pow_pos hRp _), show R ^ s.M j = exp (s.M j * σ) by rw [hR, exp_natCast_mul]]
  calc
    _ ≤ exp (σ * s.mu j t + 1 / 2) := exp_le_exp.mpr h6
    _ = exp (1 / 2) * exp (-|e| / (2 * (1 + t))) * exp (s.M j * σ) := by
      rw [← exp_add, ← exp_add]; congr 1
      rw [neg_div, ← h2, he]; ring
    _ ≤ _ := by gcongr

lemma near_one {w : ℂ} {t : ℝ} (ht : 0 ≤ t) (h1 : 1 / 2 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2) (hr : |‖w‖ - 1| ≤ 1 / (1 + t)) :
    ‖w ^ 2 - 1‖ ≤ 3 / (1 + t) + 4 * |w.im| ∧
      (0 ≤ w.re → ‖w - 1‖ ≤ 1 / (1 + t) + 2 * |w.im|) := by
  constructor
  · have e : w ^ 2 - 1 = 2 * Complex.I * w.im * w + ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) := by
      have k : (starRingEnd ℂ) w = w - 2 * Complex.I * w.im := by
        apply Complex.ext <;> simp <;> ring
      have k2 : w * (starRingEnd ℂ) w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [k] at k2
      push_cast at k2 ⊢
      linear_combination k2
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_eq_abs, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      norm_eq_abs, show ‖w‖ ^ 2 - 1 = (‖w‖ - 1) * (‖w‖ + 1) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ ‖w‖ + 1 by positivity)]
    simp only [Complex.norm_ofNat, mul_one]
    have := abs_nonneg w.im
    have a : |‖w‖ - 1| * (‖w‖ + 1) ≤ 1 / (1 + t) * 3 := by gcongr; linarith
    have b : 2 * |w.im| * ‖w‖ ≤ 4 * |w.im| := by nlinarith
    linarith [show 1 / (1 + t) * 3 = 3 / (1 + t) by ring]
  · intro h0
    refine le_of_sq_le_sq ?_ (by positivity)
    have e : ‖w - 1‖ ^ 2 = (‖w‖ - 1) ^ 2 + 2 * (‖w‖ - w.re) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have k : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      linear_combination -k
    have k : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have k2 := Complex.re_le_norm w
    have k3 : ‖w‖ - w.re ≤ 2 * w.im ^ 2 := by nlinarith
    have k4 : (‖w‖ - 1) ^ 2 ≤ (1 / (1 + t)) ^ 2 := by
      rw [← sq_abs (‖w‖ - 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [e]
    nlinarith [sq_abs w.im, abs_nonneg w.im, show 0 ≤ 1 / (1 + t) by positivity,
      mul_nonneg (show 0 ≤ 1 / (1 + t) by positivity) (abs_nonneg w.im)]

lemma bulk_split (s : SharpSeq n) (j : ℕ) (t : ℝ) (w : ℂ) : bulkExp s j t w =
    exp ((‖w‖ ^ 2 - 1) / 2 * s.mu j t) * exp (-(t ^ 2 * |w.im| ^ 2 / 512)) := by
  rw [bulkExp, ← exp_add, sq_abs, ← sub_eq_add_neg]

lemma bulk_neg (s : SharpSeq n) (j : ℕ) (t : ℝ) (w : ℂ) : bulkExp s j t (-w) = bulkExp s j t w := by
  simp [bulkExp]

lemma gen_norm {N : ℕ} (y : Fin N → ℝ) (x : Cube N) (w : ℂ) :
    ‖gen y x w‖ = ∏ i ∈ univ, ‖fac (y i) w (sg (x i))‖ := by rw [gen, norm_prod]

/-- A large sine makes the loss at t at least a multiple of 1/t. -/
lemma loss_large (s : SharpSeq n) (j : ℕ) {t : ℝ} (ht : 0 < t) (i : Fin (n j))
    (h : 1 / 12 ≤ |sin (t * s.a j i)|) : 1 ≤ 144 * t * √(s.lossAt j t) := by
  have h1 : 1 / 12 ≤ |t * s.a j i| := h.trans abs_sin_le_abs
  have h2 : 1 / 144 ≤ t ^ 2 * s.a j i ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) h1 2
    rw [sq_abs, mul_pow] at this; linarith
  have h3 : s.a j i ^ 2 * min 1 (t ^ 2 * s.a j i ^ 2) ≤ s.lossAt j t :=
    single_le_sum (f := fun i => s.a j i ^ 2 * min 1 (t ^ 2 * s.a j i ^ 2))
      (fun _ _ => by positivity) (mem_univ i)
  have h4 : 1 / 144 ≤ min 1 (t ^ 2 * s.a j i ^ 2) := le_min (by norm_num) h2
  have h5 : (1 / (144 * t)) ^ 2 ≤ s.lossAt j t := by
    refine le_trans ?_ h3
    have h6 : 1 / 144 / t ^ 2 ≤ s.a j i ^ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc
      _ = 1 / 144 / t ^ 2 * (1 / 144) := by field_simp
      _ ≤ _ := by gcongr
  have h7 := le_sqrt_of_sq_le h5
  rw [div_le_iff₀ (by positivity)] at h7
  linarith

/-- The sine on the circle, right half. -/
lemma sine_right (q : EndCut) : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ → ℕ) (s : SharpSeq n) (j : ℕ),
    1 / 2 ≤ endMass (s.a j) (2 * s.b j) → ∀ t : ℝ, 0 < t → t * s.b j ≤ 1 / 100 →
    ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → |‖w‖ - 1| ≤ 1 / (1 + t) → 0 ≤ w.re →
    Ex (fun x => s.window q j x * ‖oddGen (fun i => t * s.a j i) x w‖) ≤
      K * s.b j * (t * s.b j + √(s.lossAt j t)) *
        (exp ((‖w‖ ^ 2 - 1) / 2 * s.mu j t) / (1 + 4 * (1 + t) ^ 2 * |w.im| ^ 2)) := by
  obtain ⟨C, hC, hW⟩ := window_prod q
  obtain ⟨A, hA, hab⟩ := absorb
  refine ⟨C * A * 4000, by positivity, ?_⟩
  intro n s j hm t ht htb w h1 h2 hr hre
  have hb := s.b_pos j
  have hL := sqrt_nonneg (s.lossAt j t)
  set L := √(s.lossAt j t) with hLd
  have hy : |w.im| ≤ 2 := (Complex.abs_im_le_norm w).trans h2
  have hy0 := abs_nonneg w.im
  set y := |w.im| with hyd
  obtain ⟨ab1, ab2⟩ := hab t y ht.le hy0 hy
  have hn := (near_one ht.le h1 h2 hr).2 hre
  have p := hW n s j hm t ht.le htb w h1 h2 univ (by simp)
  have p' := hW n s j hm t ht.le htb (-w) (by rwa [norm_neg]) (by rwa [norm_neg]) univ (by simp)
  rw [bulk_neg] at p'
  simp only [← gen_norm (fun i => t * s.a j i)] at p p'
  set Φ := bulkExp s j t w with hΦ
  have hΦ0 : 0 < Φ := bulk_pos _ _ _ _
  set E := exp ((‖w‖ ^ 2 - 1) / 2 * s.mu j t) with hE
  have hE0 : 0 < E := exp_pos _
  set D := 1 + 4 * (1 + t) ^ 2 * y ^ 2 with hD
  have hD0 : 0 < D := by positivity
  have hΦE : Φ = E * exp (-(t ^ 2 * y ^ 2 / 512)) := bulk_split _ _ _ _
  have use1 : (1 + t * y) * Φ ≤ A * (E / D) := by
    rw [mul_div_assoc', le_div_iff₀ hD0, hΦE]; nlinarith
  have win := s.window_nonneg q j
  by_cases hnear : ∀ i, ‖w - 1‖ * |sin (t * s.a j i)| ≤ 1 / 4
  · have h3 : ‖w - 1‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    obtain ⟨e₁, e₂, d1, d2, he⟩ := odd_near (fun i => t * s.a j i) h3 hnear
    have hsum : ∑ i, (t * s.a j i) ^ 2 * min 1 ((t * s.a j i) ^ 2) = t ^ 2 * s.lossAt j t := by
      rw [SharpSeq.lossAt, mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_pow]; ring
    have hl0 : 0 ≤ s.lossAt j t := sum_nonneg fun _ _ => by positivity
    have hd (e : Fin (n j) → ℝ) (d : dot e e ≤ (9 * ‖w - 1‖) ^ 2 *
        ∑ i, (t * s.a j i) ^ 2 * min 1 ((t * s.a j i) ^ 2)) : √(dot e e) ≤ 18 * (1 + t * y) * L := by
      rw [hsum] at d
      have k : √(dot e e) ≤ 9 * ‖w - 1‖ * t * L := by
        refine sqrt_le_iff.mpr ⟨by positivity, d.trans (le_of_eq ?_)⟩
        rw [mul_pow _ L, hLd, sq_sqrt hl0]; ring
      refine k.trans ?_
      have k2 : ‖w - 1‖ * t ≤ 1 + 2 * (t * y) := by
        calc
          _ ≤ (1 / (1 + t) + 2 * y) * t := by gcongr
          _ = t / (1 + t) + 2 * (t * y) := by ring
          _ ≤ _ := by gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
      nlinarith [mul_nonneg ht.le hy0]
    have hlin (x : Cube (n j)) : lin (fun i => t * s.a j i) x = t * lin (s.a j) x := lin_smul (s.a j) t x
    have B := C * s.b j * Φ
    calc
      _ ≤ Ex (fun x => 2 * t * (s.window q j x * (|lin (s.a j) x| * ‖gen (fun i => t * s.a j i) x w‖)) +
          2 * t * (s.window q j x * (|lin (s.a j) x| * ‖gen (fun i => t * s.a j i) x (-w)‖)) +
          (s.window q j x * (|lin e₁ x| * ‖gen (fun i => t * s.a j i) x w‖) +
          s.window q j x * (|lin e₁ x| * ‖gen (fun i => t * s.a j i) x (-w)‖)) +
          (s.window q j x * (|lin e₂ x| * ‖gen (fun i => t * s.a j i) x w‖) +
          s.window q j x * (|lin e₂ x| * ‖gen (fun i => t * s.a j i) x (-w)‖))) := by
        refine Ex_mono fun x => ?_
        have k := he x
        rw [hlin, abs_mul, abs_of_pos ht] at k
        have k2 : ‖w‖ * (t * |lin (s.a j) x|) ≤ 2 * (t * |lin (s.a j) x|) := by gcongr
        calc
          _ ≤ s.window q j x * ((2 * (t * |lin (s.a j) x|) + |lin e₁ x| + |lin e₂ x|) *
              (‖gen (fun i => t * s.a j i) x w‖ + ‖gen (fun i => t * s.a j i) x (-w)‖)) := by
            refine mul_le_mul_of_nonneg_left (k.trans ?_) (win x)
            gcongr
          _ = _ := by ring
      _ ≤ 2 * t * (C * s.b j * Φ * s.b j) + 2 * t * (C * s.b j * Φ * s.b j) +
          (C * s.b j * Φ * (18 * (1 + t * y) * L) + C * s.b j * Φ * (18 * (1 + t * y) * L)) +
          (C * s.b j * Φ * (18 * (1 + t * y) * L) + C * s.b j * Φ * (18 * (1 + t * y) * L)) := by
        simp only [Ex_add, Ex_mul_left]
        have c0 : 0 ≤ C * s.b j * Φ := by positivity
        have f1 := (p.2.2 e₁).trans (mul_le_mul_of_nonneg_left (hd e₁ d1) c0)
        have f2 := (p'.2.2 e₁).trans (mul_le_mul_of_nonneg_left (hd e₁ d1) c0)
        have f3 := (p.2.2 e₂).trans (mul_le_mul_of_nonneg_left (hd e₂ d2) c0)
        have f4 := (p'.2.2 e₂).trans (mul_le_mul_of_nonneg_left (hd e₂ d2) c0)
        have f5 := mul_le_mul_of_nonneg_left p.2.1 (show 0 ≤ 2 * t by positivity)
        have f6 := mul_le_mul_of_nonneg_left p'.2.1 (show 0 ≤ 2 * t by positivity)
        linarith
      _ = C * s.b j * (4 * (t * s.b j) + 72 * L * (1 + t * y)) * Φ := by ring
      _ ≤ C * s.b j * (72 * (t * s.b j + L) * (1 + t * y)) * Φ := by
        have z := mul_nonneg ht.le hy0
        have z2 : 0 ≤ t * s.b j := by positivity
        have : 4 * (t * s.b j) + 72 * L * (1 + t * y) ≤ 72 * (t * s.b j + L) * (1 + t * y) := by
          nlinarith [mul_nonneg z2 z]
        gcongr
      _ = 72 * C * s.b j * (t * s.b j + L) * ((1 + t * y) * Φ) := by ring
      _ ≤ 72 * C * s.b j * (t * s.b j + L) * (A * (E / D)) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ C * s.b j * (t * s.b j + L) * (A * (E / D)) := by positivity
        linarith
  · push Not at hnear
    obtain ⟨i, hi⟩ := hnear
    have hs1 := abs_sin_le_one (t * s.a j i)
    have h3 : ‖w - 1‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have h4 := loss_large s j ht i (by nlinarith [abs_nonneg (sin (t * s.a j i))])
    have h5 : 1 / 4 < ‖w - 1‖ := by nlinarith [norm_nonneg (w - 1)]
    have h6 : t < 8 ∨ 1 / 24 ≤ y := by
      by_contra hcon
      push Not at hcon
      have : 1 / (1 + t) ≤ 1 / 9 := by gcongr; linarith [hcon.1]
      linarith [hcon.2]
    have use2 : t * Φ ≤ 24 * A * (E / D) := by
      rw [mul_div_assoc', le_div_iff₀ hD0, hΦE]; nlinarith [ab2 h6]
    calc
      _ ≤ Ex (fun x => 1 / 2 * (s.window q j x * ‖gen (fun i => t * s.a j i) x w‖) +
          1 / 2 * (s.window q j x * ‖gen (fun i => t * s.a j i) x (-w)‖)) := by
        refine Ex_mono fun x => ?_
        have k : ‖oddGen (fun i => t * s.a j i) x w‖ ≤
            (‖gen (fun i => t * s.a j i) x w‖ + ‖gen (fun i => t * s.a j i) x (-w)‖) / 2 := by
          rw [oddGen, norm_div]
          have : ‖(2 * Complex.I : ℂ)‖ = 2 := by simp
          rw [this]; gcongr; exact norm_sub_le _ _
        calc
          _ ≤ s.window q j x * ((‖gen (fun i => t * s.a j i) x w‖ + ‖gen (fun i => t * s.a j i) x (-w)‖) / 2) :=
            mul_le_mul_of_nonneg_left k (win x)
          _ = _ := by ring
      _ ≤ C * s.b j * Φ := by rw [Ex_add, Ex_mul_left, Ex_mul_left]; linarith [p.1, p'.1]
      _ ≤ C * s.b j * Φ * (144 * t * L) := le_mul_of_one_le_right (by positivity) h4
      _ = 144 * C * s.b j * L * (t * Φ) := by ring
      _ ≤ 144 * C * s.b j * L * (24 * A * (E / D)) := by gcongr
      _ ≤ 144 * C * s.b j * (t * s.b j + L) * (24 * A * (E / D)) := by
        gcongr; exact le_add_of_nonneg_left (by positivity)
      _ ≤ _ := by
        have : 0 ≤ C * s.b j * (t * s.b j + L) * (A * (E / D)) := by positivity
        linarith

lemma oddGen_neg {N : ℕ} (y : Fin N → ℝ) (x : Cube N) (w : ℂ) : oddGen y x (-w) = -oddGen y x w := by
  unfold oddGen; rw [neg_neg]; ring

theorem sine_circle (q : EndCut) : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ → ℕ) (s : SharpSeq n) (j : ℕ),
    1 / 2 ≤ endMass (s.a j) (2 * s.b j) → ∀ t : ℝ, 0 < t → t * s.b j ≤ 1 / 100 →
    ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → |‖w‖ - 1| ≤ 1 / (1 + t) →
    Ex (fun x => s.window q j x * ‖oddGen (fun i => t * s.a j i) x w‖) ≤
      K * s.b j * (t * s.b j + √(s.lossAt j t)) *
        (exp ((‖w‖ ^ 2 - 1) / 2 * s.mu j t) / (1 + 4 * (1 + t) ^ 2 * |w.im| ^ 2)) := by
  obtain ⟨K, hK, h⟩ := sine_right q
  refine ⟨K, hK, fun n s j hm t ht htb w h1 h2 hr => ?_⟩
  rcases le_total 0 w.re with hw | hw
  · exact h n s j hm t ht htb w h1 h2 hr hw
  · have k := h n s j hm t ht htb (-w) (by rwa [norm_neg]) (by rwa [norm_neg]) (by rwa [norm_neg])
      (by rw [Complex.neg_re]; linarith)
    simpa only [oddGen_neg, norm_neg, Complex.neg_im, abs_neg] using k

#print axioms sine_circle
end
end Halfspace.Noise
