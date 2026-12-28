import High.RigidNoise
import Half.Tail

/-! Integrals against dt/t², and the exponential form of the flipped product. -/
namespace Halfspace.Noise
open Real Finset MeasureTheory
noncomputable section
variable {n : ℕ}

/-- Half the energy that the frequency t sees; at most t²/4 for a unit vector. -/
def seen (a : Fin n → ℝ) (t : ℝ) := ∑ i, sin (t * a i / 2) ^ 2

lemma seen_nonneg (a : Fin n → ℝ) (t : ℝ) : 0 ≤ seen a t := sum_nonneg fun _ _ => sq_nonneg _

lemma seen_le (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) (t : ℝ) : seen a t ≤ t ^ 2 / 4 := by
  calc
    _ ≤ ∑ i, t ^ 2 / 4 * a i ^ 2 := sum_le_sum fun i _ => by
      have h : sin (t * a i / 2) ^ 2 ≤ (t * a i / 2) ^ 2 := sin_sq_le_sq
      linarith [show (t * a i / 2) ^ 2 = t ^ 2 / 4 * a i ^ 2 by ring]
    _ = _ := by rw [← mul_sum, ha, mul_one]

lemma seen_continuous (a : Fin n → ℝ) : Continuous (seen a) := by
  unfold seen; fun_prop

/-- A function at most A and at most B t² has a small integral against dt/t². -/
lemma sq_int_bound {g : ℝ → ℝ} {A B T : ℝ} (hg : Continuous g) (hT : 0 < T)
    (h1 : ∀ t, |g t| ≤ A) (h2 : ∀ t, |g t| ≤ B * t ^ 2) :
    IntegrableOn (fun t => g t / t ^ 2) (Set.Ioi 0) ∧
      |∫ t in Set.Ioi (0:ℝ), g t / t ^ 2| ≤ B * T + A / T := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (h1 0)
  have hB : 0 ≤ B := by have := (abs_nonneg _).trans (h2 1); linarith
  have hi : IntegrableOn (fun t => g t / t ^ 2) (Set.Ioi 0) :=
    div_sq_integrable (C := max A B) hg (fun t => (h1 t).trans (le_max_left _ _))
      fun t => (h2 t).trans (by gcongr; exact le_max_right _ _)
  refine ⟨hi, ?_⟩
  rw [← Set.Ioc_union_Ioi_eq_Ioi hT.le, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Set.Ioc_subset_Ioi_self) (hi.mono_set (Set.Ioi_subset_Ioi hT.le))]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have h : ‖∫ t in Set.Ioc 0 T, g t / t ^ 2‖ ≤ B * volume.real (Set.Ioc 0 T) :=
      norm_setIntegral_le_of_norm_le_const (by simp) fun t ht => by
        rw [norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t), div_le_iff₀ (pow_pos ht.1 2)]
        exact h2 t
    simpa [hT.le] using h
  · rw [div_eq_mul_one_div A T, ← inv_sq_int hT, ← integral_const_mul]
    have h : ∀ᵐ t ∂volume.restrict (Set.Ioi T), ‖g t / t ^ 2‖ ≤ A * (1 / t ^ 2) := ?_
    · exact norm_integral_le_of_norm_le ((inv_sq_integrable hT).const_mul A) h
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    rw [norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t), mul_one_div]
    gcongr; exact h1 t

lemma exp_neg_le {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := quadratic_le_exp_of_nonneg hx
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h1 : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h h1, sq_nonneg (x ^ 2)]

/-- With 1 - 2d² = e^(-2c), the flipped product is e^(-2c seen) up to c² t². -/
lemma flip_exp (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {c d : ℝ} (hc : 0 ≤ c)
    (hd : 1 - 2 * d ^ 2 = exp (-2 * c)) (t : ℝ) :
    |flipCF a d t - exp (-2 * c * seen a t)| ≤ 2 ∧
      |flipCF a d t - exp (-2 * c * seen a t)| ≤ c ^ 2 * t ^ 2 := by
  have h1 : d ^ 2 ≤ c := by linarith [add_one_le_exp (-2 * c)]
  have h2 : c - c ^ 2 ≤ d ^ 2 := by
    have := exp_neg_le (show 0 ≤ 2 * c by linarith)
    rw [show -(2 * c) = -2 * c by ring] at this
    nlinarith
  have h3 : d ^ 2 ≤ 1 / 2 := by linarith [exp_pos (-2 * c)]
  let y (i : Fin n) := 1 - cos (t * a i)
  have hy (i : Fin n) : 0 ≤ y i ∧ y i ≤ 2 := by
    constructor <;> simp only [y] <;> linarith [cos_le_one (t * a i), neg_one_le_cos (t * a i)]
  have e : exp (-2 * c * seen a t) = ∏ i, exp (-(c * y i)) := by
    rw [← exp_sum, seen, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [y]
    rw [show t * a i = 2 * (t * a i / 2) by ring, cos_two_mul, cos_sq']
    rw [show 2 * (t * a i / 2) / 2 = t * a i / 2 by ring]
    ring
  have hf (i : Fin n) : |1 - d ^ 2 * y i| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [(hy i).1, (hy i).2, sq_nonneg d]
  have hg (i : Fin n) : |exp (-(c * y i))| ≤ 1 := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (hy i).1))
  constructor
  · have k1 : |flipCF a d t| ≤ 1 := by
      unfold flipCF
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hf i
    have k2 : |exp (-2 * c * seen a t)| ≤ 1 := by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc (seen_nonneg a t)])
    exact (abs_sub _ _).trans (by linarith)
  · rw [e]
    refine (abs_prod_sub_prod univ _ _ hf hg).trans ?_
    calc
      _ ≤ ∑ i, c ^ 2 * (t ^ 2 * a i ^ 2) := sum_le_sum fun i _ => by
        have k1 := (hy i).1
        have k2 := (hy i).2
        have k3 := exp_neg_le (mul_nonneg hc k1)
        have k4 := add_one_le_exp (-(c * y i))
        have k5 : 2 * y i ≤ t ^ 2 * a i ^ 2 := by
          have := (abs_le.mp (one_sub_cos_le (t * a i))).2
          simp only [y]; linarith [show (t * a i) ^ 2 = t ^ 2 * a i ^ 2 by ring]
        have k6 : |1 - d ^ 2 * y i - exp (-(c * y i))| ≤ c ^ 2 * (2 * y i) := by
          rw [abs_le]
          constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 k1, mul_le_mul_of_nonneg_right h2 k1,
            mul_nonneg (mul_nonneg (sq_nonneg c) k1) (sub_nonneg.mpr k2), mul_nonneg (sq_nonneg c) k1]
        exact k6.trans (mul_le_mul_of_nonneg_left k5 (sq_nonneg c))
      _ = _ := by rw [← mul_sum, ← mul_sum, ha, mul_one]

/-- The exponential kernel. -/
def ker (a : Fin n → ℝ) (c : ℝ) := ∫ t in Set.Ioi (0:ℝ), (1 - exp (-2 * c * seen a t)) / t ^ 2

lemma ker_integrable (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun t => (1 - exp (-2 * c * seen a t)) / t ^ 2) (Set.Ioi 0) ∧
      ∀ T : ℝ, 0 < T → ker a c ≤ c / 2 * T + 1 / T := by
  have h (t : ℝ) : 0 ≤ 1 - exp (-2 * c * seen a t) := by
    rw [sub_nonneg, exp_le_one_iff]; nlinarith [mul_nonneg hc (seen_nonneg a t)]
  have hb (T : ℝ) (hT : 0 < T) := sq_int_bound (g := fun t => 1 - exp (-2 * c * seen a t)) (A := 1)
    (B := c / 2) (by have := seen_continuous a; fun_prop) hT
    (fun t => by rw [abs_of_nonneg (h t)]; linarith [exp_pos (-2 * c * seen a t)])
    fun t => by
      rw [abs_of_nonneg (h t)]
      nlinarith [add_one_le_exp (-2 * c * seen a t), mul_le_mul_of_nonneg_left (seen_le a ha t) hc]
  exact ⟨(hb 1 one_pos).1, fun T hT => (le_abs_self _).trans (hb T hT).2⟩

lemma flip_continuous (a : Fin n → ℝ) (d : ℝ) : Continuous (flipCF a d) := by
  unfold flipCF; fun_prop

/-- Steps 2 and 3 together. -/
theorem stab_two_sided (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) (s : ℝ)
    (hs : ∀ x, lin a x ≠ s) {h : ℝ} (hp : 0 < h) (hu : h ≤ 1 / 2) (hl : ∀ i, |a i| ≤ h)
    {c : ℝ} (hc : 0 ≤ c) :
    |(1 - stab (exp (-2 * c)) (fun x => Real.sign (lin a x - s))) / 2 -
      radialSlope s * (2 / π * ker a c)| ≤ 4 * c + 4200 * h * √c := by
  rcases hc.eq_or_lt with rfl | hc0
  · have e : stab 1 (fun x => Real.sign (lin a x - s)) = 1 := by
      have h := parseval (fun x => Real.sign (lin a x - s)) (fun x => Real.sign (lin a x - s))
      have h1 (x : Cube n) : Real.sign (lin a x - s) * Real.sign (lin a x - s) = 1 := by
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr (hs x)) with k | k
        · rw [Real.sign_of_neg k]; norm_num
        · rw [Real.sign_of_pos k]; norm_num
      simp only [h1, ← sq] at h
      rw [Ex_const] at h
      simp only [stab, one_pow, one_mul]; exact h.symm
    simp [ker, e]
  have hd1 : 0 < (1 - exp (-2 * c)) / 2 := by
    have : exp (-2 * c) < 1 := exp_lt_one_iff.mpr (by linarith)
    linarith
  set d := √((1 - exp (-2 * c)) / 2) with hdd
  have hd : 0 < d := sqrt_pos.mpr hd1
  have hds : 1 - 2 * d ^ 2 = exp (-2 * c) := by rw [hdd, sq_sqrt hd1.le]; ring
  have hd2 : d ^ 2 ≤ c := by linarith [add_one_le_exp (-2 * c)]
  have hd3 : d ≤ √c := le_sqrt_of_sq_le hd2
  have hd4 : d ^ 2 ≤ 1 := by linarith [exp_pos (-2 * c)]
  have h1 := flip_two_sided a ha s hs hp hu hl hd hd4
  rw [hds] at h1
  obtain ⟨ki, kb⟩ := sq_int_bound (g := fun t => flipCF a d t - exp (-2 * c * seen a t))
    (T := 1 / c) (by have := seen_continuous a; have := flip_continuous a d; fun_prop) (by positivity)
    (fun t => (flip_exp a ha hc hds t).1) fun t => (flip_exp a ha hc hds t).2
  have e1 : ∫ t in Set.Ioi (0:ℝ), (1 - flipCF a d t) / t ^ 2 = ker a c -
      ∫ t in Set.Ioi (0:ℝ), (flipCF a d t - exp (-2 * c * seen a t)) / t ^ 2 := by
    rw [ker, ← integral_sub (ker_integrable a ha hc).1 ki]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by dsimp only; ring)
  set E := ∫ t in Set.Ioi (0:ℝ), (flipCF a d t - exp (-2 * c * seen a t)) / t ^ 2
  have kb' : |E| ≤ 3 * c := kb.trans_eq (by field_simp; norm_num)
  have h2 := radialSlope_bounds s
  have h3 := two_div_pi_bounds
  have h4 : |radialSlope s * (2 / π * E)| ≤ 3 * c := by
    rw [abs_mul, abs_mul, abs_of_pos h2.1, abs_of_pos (by linarith [h3.1])]
    calc
      _ ≤ 1 * (1 * (3 * c)) := by gcongr; exacts [h2.2, h3.2]
      _ = _ := by ring
  rw [e1] at h1
  have h5 : 4200 * h * d ≤ 4200 * h * √c := by gcongr
  calc
    _ = |((1 - stab (exp (-2 * c)) (fun x => Real.sign (lin a x - s))) / 2 -
      radialSlope s * (2 / π * (ker a c - E))) - radialSlope s * (2 / π * E)| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

#print axioms stab_two_sided
end
end Halfspace.Noise
