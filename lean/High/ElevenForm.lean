import High.ElevenEdge

/-! The cosine with a linear form, and Eq11. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory
noncomputable section
variable {n : ℕ → ℕ}

/-- Where the factor has no zero nearby, inserting a bit is dividing. -/
lemma insert_bit (y : ℝ) {w : ℂ} {X : ℝ} (hX : X * X = 1) (h : ‖w ^ 2 - 1‖ * sin y ^ 2 ≤ 1 / 2) :
    let D : ℂ := 1 + (w ^ 2 - 1) * (sin y : ℂ) ^ 2
    1 / 2 ≤ ‖D‖ ∧ Complex.I * sin y + w * (cos y * X) =
      (w / D * X + Complex.I * (1 - w ^ 2) * (sin y * cos y) / D) * fac y w X := by
  intro D
  have h1 : 1 / 2 ≤ ‖D‖ := by
    have k : ‖(w ^ 2 - 1) * (sin y : ℂ) ^ 2‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, norm_eq_abs, sq_abs]; exact h
    have k2 := norm_sub_norm_le (1:ℂ) (-((w ^ 2 - 1) * (sin y : ℂ) ^ 2))
    rw [norm_neg, norm_one, sub_neg_eq_add] at k2
    linarith
  refine ⟨h1, ?_⟩
  have hD : D ≠ 0 := norm_pos_iff.mp (by linarith)
  have hc : (cos y : ℂ) ^ 2 = 1 - (sin y : ℂ) ^ 2 := by exact_mod_cast cos_sq' y
  have hX' : (X:ℂ) * X = 1 := by exact_mod_cast hX
  have e : w / D * X + Complex.I * (1 - w ^ 2) * (sin y * cos y) / D =
      (w * X + Complex.I * (1 - w ^ 2) * (sin y * cos y)) / D := by ring
  rw [e, div_mul_eq_mul_div, eq_div_iff hD]
  simp only [D, fac, Complex.ofReal_mul]
  have I2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (Complex.I * (sin y : ℂ) * (w ^ 2 - 1)) * hc - (w ^ 2 * Complex.I * (sin y : ℂ)) * hX' -
    ((1 - w ^ 2) * w * (sin y : ℂ) ^ 2 * (cos y : ℂ) * X) * I2

set_option maxHeartbeats 1200000 in
theorem form_circle (q : EndCut) : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ → ℕ) (s : SharpSeq n) (j : ℕ),
    1 / 2 ≤ endMass (s.a j) (2 * s.b j) → ∀ t : ℝ, 0 < t → t * s.b j ≤ 1 / 100 →
    ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → |‖w‖ - 1| ≤ 1 / (1 + t) → ∀ v : Fin (n j) → ℝ, dot v v = 1 →
    Ex (fun x => s.window q j x * ‖formGen (fun i => t * s.a j i) v x w‖) ≤
      K * s.b j * (exp ((‖w‖ ^ 2 - 1) / 2 * s.mu j t) / (1 + 4 * (1 + t) ^ 2 * |w.im| ^ 2)) := by
  obtain ⟨C, hC, hW⟩ := window_prod q
  obtain ⟨A, hA, hab⟩ := absorb
  refine ⟨C * A * 400, by positivity, ?_⟩
  intro n s j hm t ht htb w h1 h2 hr v hv
  have hb := s.b_pos j
  have hy : |w.im| ≤ 2 := (Complex.abs_im_le_norm w).trans h2
  have hy0 := abs_nonneg w.im
  set y := |w.im| with hyd
  obtain ⟨ab1, ab2⟩ := hab t y ht.le hy0 hy
  have hn := (near_one ht.le h1 h2 hr).1
  have p := hW n s j hm t ht.le htb w h1 h2 univ (by simp)
  simp only [← gen_norm (fun i => t * s.a j i)] at p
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
  let sn (i : Fin (n j)) := sin (t * s.a j i)
  let good (i : Fin (n j)) : Prop := ‖w ^ 2 - 1‖ * sn i ^ 2 ≤ 1 / 2
  let Dn (i : Fin (n j)) : ℂ := 1 + (w ^ 2 - 1) * (sn i : ℂ) ^ 2
  classical
  let r (i : Fin (n j)) : ℂ := if good i then v i * (w / Dn i) else 0
  let d (i : Fin (n j)) : ℂ :=
    if good i then v i * (Complex.I * (1 - w ^ 2) * (sn i * cos (t * s.a j i)) / Dn i) else 0
  let P (i : Fin (n j)) (x : Cube (n j)) := ∏ k ∈ univ.erase i, ‖fac (t * s.a j k) w (sg (x k))‖
  have hDn (i : Fin (n j)) (hi : good i) : 1 / 2 ≤ ‖Dn i‖ :=
    (insert_bit (t * s.a j i) (X := 1) (by norm_num) hi).1
  have hr4 (i : Fin (n j)) : ‖r i‖ ≤ 4 * |v i| := by
    simp only [r]
    split_ifs with hi
    · have k := hDn i hi
      rw [norm_mul, norm_div, Complex.norm_real, norm_eq_abs]
      have : ‖w‖ / ‖Dn i‖ ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
      nlinarith [abs_nonneg (v i)]
    · simp
  have hform (g : Fin (n j) → ℝ) (hg : ∀ i, |g i| ≤ ‖r i‖) : √(dot g g) ≤ 4 := by
    refine sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    calc
      _ ≤ ∑ i, 16 * v i ^ 2 := by
        rw [dot_self_eq]
        refine sum_le_sum fun i _ => ?_
        have := pow_le_pow_left₀ (abs_nonneg _) ((hg i).trans (hr4 i)) 2
        rw [sq_abs, mul_pow, sq_abs] at this; linarith
      _ = _ := by rw [← mul_sum, ← dot_self_eq, hv]; norm_num
  have hcs : ∑ i, |v i| * |t * s.a j i| ≤ t := by
    have k := sum_mul_sq_le_sq_mul_sq univ (fun i => |v i|) (fun i => |t * s.a j i|)
    simp only [sq_abs] at k
    rw [← dot_self_eq, hv, one_mul] at k
    have k2 : ∑ i, (t * s.a j i) ^ 2 = t ^ 2 := by
      simp only [mul_pow]; rw [← mul_sum, s.unit, mul_one]
    rw [k2] at k
    exact le_of_sq_le_sq k ht.le
  have hd : ‖∑ i, d i‖ ≤ 2 * (‖w ^ 2 - 1‖ * t) := by
    calc
      _ ≤ ∑ i, 2 * ‖w ^ 2 - 1‖ * (|v i| * |t * s.a j i|) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        simp only [d]
        split_ifs with hi
        · have k := hDn i hi
          rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
            Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs, norm_eq_abs, one_mul,
            norm_sub_rev 1 (w ^ 2)]
          have a1 : |sn i| * |cos (t * s.a j i)| ≤ |t * s.a j i| :=
            (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans abs_sin_le_abs
          have a2 : ‖w ^ 2 - 1‖ * (|sn i| * |cos (t * s.a j i)|) / ‖Dn i‖ ≤
              2 * ‖w ^ 2 - 1‖ * |t * s.a j i| := by
            rw [div_le_iff₀ (by linarith)]
            calc
              _ ≤ ‖w ^ 2 - 1‖ * |t * s.a j i| := by gcongr
              _ = 2 * ‖w ^ 2 - 1‖ * |t * s.a j i| * (1 / 2) := by ring
              _ ≤ _ := by gcongr
          calc
            _ ≤ |v i| * (2 * ‖w ^ 2 - 1‖ * |t * s.a j i|) := by gcongr
            _ = _ := by ring
        · simp only [norm_zero]; positivity
      _ ≤ _ := by rw [← mul_sum]; nlinarith [norm_nonneg (w ^ 2 - 1)]
  have hd2 : ‖∑ i, d i‖ ≤ 8 * (1 + t * y) := by
    refine hd.trans ?_
    have : ‖w ^ 2 - 1‖ * t ≤ 3 + 4 * (t * y) := by
      calc
        _ ≤ (3 / (1 + t) + 4 * y) * t := by gcongr
        _ = 3 * (t / (1 + t)) + 4 * (t * y) := by ring
        _ ≤ 3 * 1 + 4 * (t * y) := by gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
        _ = _ := by ring
    linarith [mul_nonneg ht.le hy0]
  have point (x : Cube (n j)) : ‖formGen (fun i => t * s.a j i) v x w‖ ≤
      (|lin (fun i => (r i).re) x| + |lin (fun i => (r i).im) x| + ‖∑ i, d i‖) *
        ‖gen (fun i => t * s.a j i) x w‖ + ∑ i, if good i then 0 else |v i| * (3 * P i x) := by
    have e (i : Fin (n j)) : (v i : ℂ) * ((Complex.I * sin (t * s.a j i) + w * (cos (t * s.a j i) * sg (x i))) *
        ∏ k ∈ univ.erase i, fac (t * s.a j k) w (sg (x k))) =
        (r i * sg (x i) + d i) * gen (fun i => t * s.a j i) x w +
        (if good i then 0 else (v i : ℂ) * ((Complex.I * sin (t * s.a j i) +
          w * (cos (t * s.a j i) * sg (x i))) * ∏ k ∈ univ.erase i, fac (t * s.a j k) w (sg (x k)))) := by
      by_cases hi : good i
      · simp only [r, d, hi, ite_true, add_zero]
        rw [(insert_bit (t * s.a j i) (sg_mul_self (x i)) hi).2, gen, ← mul_prod_erase univ _ (mem_univ i)]
        ring
      · simp only [r, d, hi, ite_false]; ring
    have e2 : formGen (fun i => t * s.a j i) v x w =
        (((lin (fun i => (r i).re) x : ℂ) + (lin (fun i => (r i).im) x : ℂ) * Complex.I) + ∑ i, d i) *
          gen (fun i => t * s.a j i) x w + ∑ i, (if good i then 0 else (v i : ℂ) *
          ((Complex.I * sin (t * s.a j i) + w * (cos (t * s.a j i) * sg (x i))) *
            ∏ k ∈ univ.erase i, fac (t * s.a j k) w (sg (x k)))) := by
      rw [formGen, sum_congr rfl fun i _ => e i, sum_add_distrib, ← sum_mul, sum_add_distrib]
      congr 3
      simp only [lin]; push_cast
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      nth_rw 1 [← Complex.re_add_im (r i)]; ring
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs]
    · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      split_ifs with hi
      · simp
      · rw [norm_mul, norm_mul, norm_prod, Complex.norm_real, norm_eq_abs]
        have : ‖Complex.I * sin (t * s.a j i) + w * (cos (t * s.a j i) * sg (x i))‖ ≤ 3 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
            Complex.norm_real, norm_eq_abs, norm_eq_abs, norm_eq_abs, abs_sg]
          nlinarith [abs_sin_le_one (t * s.a j i), abs_cos_le_one (t * s.a j i), norm_nonneg w,
            abs_nonneg (cos (t * s.a j i))]
        have := prod_nonneg fun k (_ : k ∈ univ.erase i) => norm_nonneg (fac (t * s.a j k) w (sg (x k)))
        gcongr
  have hbad : (∑ i, if good i then 0 else |v i|) * Φ ≤ 96 * A * (E / D) := by
    by_cases hall : ∀ i, good i
    · simp only [hall, ite_true, sum_const_zero, zero_mul]; positivity
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have w5 : ‖w ^ 2 - 1‖ ≤ 5 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_one]; nlinarith [norm_nonneg w]
    have hsq (i : Fin (n j)) : sn i ^ 2 ≤ 1 := sin_sq_le_one _
    have h6 : t < 8 ∨ 1 / 24 ≤ y := by
      by_contra hcon
      push Not at hcon
      have a : 3 / (1 + t) ≤ 3 / 9 := by gcongr; linarith [hcon.1]
      have b : 1 / 2 < ‖w ^ 2 - 1‖ * sn i₀ ^ 2 := not_le.mp hi₀
      nlinarith [hsq i₀, norm_nonneg (w ^ 2 - 1), hcon.2]
    have hsum : ∑ i, (if good i then 0 else |v i|) ≤ 4 * t := by
      have k (i : Fin (n j)) : (if good i then 0 else |v i|) ≤ 4 * (|v i| * |t * s.a j i|) := by
        split_ifs with hi
        · positivity
        · have b : 1 / 2 < ‖w ^ 2 - 1‖ * sn i ^ 2 := not_le.mp hi
          have b2 : 1 / 10 < sn i ^ 2 := by nlinarith [sq_nonneg (sn i)]
          have b3 : 1 / 4 ≤ |sn i| := by
            by_contra hh
            push Not at hh
            nlinarith [sq_abs (sn i), abs_nonneg (sn i)]
          have b4 : 1 / 4 ≤ |t * s.a j i| := b3.trans abs_sin_le_abs
          nlinarith [abs_nonneg (v i)]
      refine (sum_le_sum fun i _ => k i).trans ?_
      rw [← mul_sum]; linarith
    have use2 : t * Φ ≤ 24 * A * (E / D) := by
      rw [mul_div_assoc', le_div_iff₀ hD0, hΦE]; nlinarith [ab2 h6]
    calc
      _ ≤ 4 * t * Φ := by gcongr
      _ = 4 * (t * Φ) := by ring
      _ ≤ _ := by linarith
  have c0 : 0 ≤ C * s.b j * Φ := by positivity
  have hP (i : Fin (n j)) : Ex (fun x => s.window q j x * P i x) ≤ C * s.b j * Φ :=
    (hW n s j hm t ht.le htb w h1 h2 (univ.erase i) (by simp [compl_erase])).1
  calc
    _ ≤ Ex (fun x => s.window q j x * (|lin (fun i => (r i).re) x| * ‖gen (fun i => t * s.a j i) x w‖) +
        s.window q j x * (|lin (fun i => (r i).im) x| * ‖gen (fun i => t * s.a j i) x w‖) +
        ‖∑ i, d i‖ * (s.window q j x * ‖gen (fun i => t * s.a j i) x w‖) +
        ∑ i, (if good i then 0 else 3 * |v i|) * (s.window q j x * P i x)) := by
      refine Ex_mono fun x => (mul_le_mul_of_nonneg_left (point x) (win x)).trans_eq ?_
      rw [mul_add, mul_sum]
      congr 1
      · ring
      · refine sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
    _ ≤ C * s.b j * Φ * 4 + C * s.b j * Φ * 4 + 8 * (1 + t * y) * (C * s.b j * Φ) +
        ∑ i, (if good i then 0 else 3 * |v i|) * (C * s.b j * Φ) := by
      rw [Ex_add, Ex_add, Ex_add, Ex_mul_left, Ex_sum]
      simp only [Ex_mul_left]
      have f1 := (p.2.2 _).trans (mul_le_mul_of_nonneg_left
        (hform (fun i => (r i).re) fun i => Complex.abs_re_le_norm _) c0)
      have f2 := (p.2.2 _).trans (mul_le_mul_of_nonneg_left
        (hform (fun i => (r i).im) fun i => Complex.abs_im_le_norm _) c0)
      have f3 : ‖∑ i, d i‖ * Ex (fun x => s.window q j x * ‖gen (fun i => t * s.a j i) x w‖) ≤
          8 * (1 + t * y) * (C * s.b j * Φ) := by
        refine (mul_le_mul_of_nonneg_left p.1 (norm_nonneg _)).trans ?_
        gcongr
      have f4 := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (hP i)
        (show 0 ≤ (if good i then 0 else 3 * |v i|) by split_ifs <;> positivity)
      linarith
    _ = C * s.b j * (8 * Φ + 8 * ((1 + t * y) * Φ) + 3 * ((∑ i, if good i then 0 else |v i|) * Φ)) := by
      rw [← sum_mul]
      have : ∑ i, (if good i then 0 else 3 * |v i|) = 3 * ∑ i, if good i then 0 else |v i| := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [this]; ring
    _ ≤ C * s.b j * (8 * (A * (E / D)) + 8 * (A * (E / D)) + 3 * (96 * A * (E / D))) := by
      have : Φ ≤ (1 + t * y) * Φ := le_mul_of_one_le_left hΦ0.le (by linarith [mul_nonneg ht.le hy0])
      gcongr
      exact this.trans use1
    _ ≤ _ := by
      have : 0 ≤ C * s.b j * (A * (E / D)) := by positivity
      linarith

lemma gen_diff {N : ℕ} (y : Fin N → ℝ) (x : Cube N) : Differentiable ℂ (gen y x) := by
  unfold gen fac; fun_prop

lemma oddGen_diff {N : ℕ} (y : Fin N → ℝ) (x : Cube N) : Differentiable ℂ (oddGen y x) := by
  have h := gen_diff y x
  unfold oddGen
  exact (h.sub (h.comp differentiable_neg)).div_const _

lemma formGen_diff {N : ℕ} (y v : Fin N → ℝ) (x : Cube N) : Differentiable ℂ (formGen y v x) := by
  unfold formGen fac; fun_prop

/-- From the circle to the edge, for one test. -/
lemma edge_of_circle (s : SharpSeq n) (q : EndCut) (j : ℕ) {t K : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    (F : Cube (n j) → ℂ → ℂ) (c : Finset (Fin (n j)) → ℂ) (hd : ∀ x, Differentiable ℂ (F x))
    (hF : ∀ x w, F x w = ∑ A, w ^ A.card * (c A * walsh A x))
    (h : ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → |‖w‖ - 1| ≤ 1 / (1 + t) →
      Ex (fun x => s.window q j x * ‖F x w‖) ≤
        K * (exp ((‖w‖ ^ 2 - 1) / 2 * s.mu j t) / (1 + 4 * (1 + t) ^ 2 * |w.im| ^ 2))) :
    s.edge q j t (fun x => (F x 1).re) ≤
      24 * K * exp (-(1 / 2) * |(s.M j : ℝ) - s.mu j t| / (1 + t)) := by
  obtain ⟨r1, r2, r3, r4⟩ := rad_loss s j ht.le
  set e := (s.M j : ℝ) - s.mu j t with he
  set R := Circle.rad (1 + t) e with hR
  have hR0 : 0 < R := by linarith
  have k := circle_tail (fun x => s.window q j x) (s.window_nonneg q j) F hd
    (T := 1 + t) (K := K * (2 * exp (-|e| / (2 * (1 + t))))) (by linarith) (by positivity) e (s.M j) (by
      intro θ
      have hz : ‖Circle.z R θ‖ = R := Circle.z_norm hR0.le θ
      have hi : (Circle.z R θ).im = R * sin θ := by
        rw [Circle.z, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      have p := h (Circle.z R θ) (by rw [hz]; exact r1) (by rw [hz]; exact r2) (by rw [hz]; exact r3)
      rw [hz, hi, sq_abs] at p
      have a : 1 + (1 + t) ^ 2 * sin θ ^ 2 ≤ 1 + 4 * (1 + t) ^ 2 * (R * sin θ) ^ 2 := by
        have : 1 ≤ 4 * R ^ 2 := by nlinarith
        have b : 0 ≤ (1 + t) ^ 2 * sin θ ^ 2 := by positivity
        nlinarith
      calc
        _ ≤ K * (exp ((R ^ 2 - 1) / 2 * s.mu j t) / (1 + 4 * (1 + t) ^ 2 * (R * sin θ) ^ 2)) / R ^ s.M j := by
          gcongr
        _ = K * (exp ((R ^ 2 - 1) / 2 * s.mu j t) / R ^ s.M j) / (1 + 4 * (1 + t) ^ 2 * (R * sin θ) ^ 2) := by
          ring
        _ ≤ _ := by gcongr)
  refine le_trans (Ex_mono fun x => mul_le_mul_of_nonneg_left (edge_poly hF (s.M j) (s.mu j t) x)
    (s.window_nonneg q j x)) (k.trans_eq ?_)
  rw [show -|e| / (2 * (1 + t)) = -(1 / 2) * |e| / (1 + t) by
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring]; ring

/-- Bound (11) of the paper proof, for both tests. -/
theorem eleven (q : EndCut) : Eq11 q := by
  obtain ⟨K₁, h₁, hs⟩ := sine_circle q
  obtain ⟨K₂, h₂, hf⟩ := form_circle q
  refine ⟨1 / 100, by norm_num, q.support, fun {n} s => ⟨24 * (K₁ + K₂), 1 / 2, by positivity,
    by norm_num, ?_⟩⟩
  filter_upwards [s.mass_half] with j hm t ht htb
  have hb := s.b_pos j
  rw [le_div_iff₀ hb] at htb
  intro B
  have hE := exp_pos (-(1 / 2) * |(s.M j : ℝ) - s.mu j t| / (1 + t))
  have hlin (x : Cube (n j)) : lin (fun i => t * s.a j i) x = t * s.S j x := lin_smul (s.a j) t x
  have hA : 0 ≤ t * s.b j + √(s.lossAt j t) := by positivity
  constructor
  · have k := edge_of_circle s q j ht (K := K₁ * s.b j * (t * s.b j + √(s.lossAt j t))) (by positivity)
      (fun x => oddGen (fun i => t * s.a j i) x) _ (fun x => oddGen_diff _ x) (fun x w => oddGen_poly _ x w)
      fun w a b c => hs n s j hm t ht htb w a b c
    have e : (fun x : Cube (n j) => (oddGen (fun i => t * s.a j i) x 1).re) = fun x => sin (t * s.S j x) := by
      funext x; rw [oddGen_one, Complex.ofReal_re, hlin]
    rw [e] at k
    refine k.trans ?_
    calc
      _ = 24 * K₁ * (s.b j * exp (-(1 / 2) * |(s.M j : ℝ) - s.mu j t| / (1 + t)) *
          (t * s.b j + √(s.lossAt j t))) := by ring
      _ ≤ 24 * (K₁ + K₂) * (s.b j * exp (-(1 / 2) * |(s.M j : ℝ) - s.mu j t| / (1 + t)) *
          (t * s.b j + √(s.lossAt j t))) := by gcongr; linarith
      _ = _ := by simp only [B]; ring
  · intro v hv
    have k := edge_of_circle s q j ht (K := K₂ * s.b j) (by positivity)
      (fun x => formGen (fun i => t * s.a j i) v x) _ (fun x => formGen_diff _ _ x)
      (fun x w => formGen_poly _ _ x w) fun w a b c => hf n s j hm t ht htb w a b c v hv
    have e : (fun x : Cube (n j) => (formGen (fun i => t * s.a j i) v x 1).re) =
        fun x => lin v x * cos (t * s.S j x) := by
      funext x
      rw [formGen_one, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hlin]
    rw [e] at k
    refine k.trans ?_
    calc
      _ = 24 * K₂ * (s.b j * exp (-(1 / 2) * |(s.M j : ℝ) - s.mu j t| / (1 + t))) := by ring
      _ ≤ 24 * (K₁ + K₂) * (s.b j * exp (-(1 / 2) * |(s.M j : ℝ) - s.mu j t| / (1 + t))) := by
        gcongr; linarith
      _ = _ := by simp only [B]; ring

#print axioms form_circle
#print axioms eleven
end
end Halfspace.Noise
