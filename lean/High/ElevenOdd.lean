import High.ElevenPoly

/-! The odd part is small before any contour is chosen. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

lemma sinh_bound (u : ℂ) : ‖Complex.exp u - Complex.exp (-u)‖ ≤
    2 * ‖u‖ * (‖Complex.exp u‖ + ‖Complex.exp (-u)‖) := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (s * u)) (Complex.exp (s * u) * u) s := by
    have h := ((hasDerivAt_id (s:ℂ)).mul_const u).cexp.comp_ofReal
    simpa using h
  have hb (s : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1) :
      ‖Complex.exp (s * u) * u‖ ≤ (‖Complex.exp u‖ + ‖Complex.exp (-u)‖) * ‖u‖ := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_exp, Complex.norm_exp, Complex.norm_exp, Complex.re_ofReal_mul, Complex.neg_re]
    rcases le_total 0 u.re with h | h
    · exact (exp_le_exp.mpr (by nlinarith [hs.2])).trans (le_add_of_nonneg_right (exp_pos _).le)
    · exact (exp_le_exp.mpr (by nlinarith [hs.1])).trans (le_add_of_nonneg_left (exp_pos _).le)
  have h := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb (Set.left_mem_Icc.mpr (by norm_num))
    (Set.right_mem_Icc.mpr (by norm_num))
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul] at h
  refine h.trans (le_of_eq ?_)
  norm_num; ring

/-- Near w = 1 (or for small x) the factors at X and -X are G exp(±iζ), ζ near w x. -/
lemma bit_phase (x : ℝ) {w : ℂ} (hw : ‖w - 1‖ ≤ 3) (h : ‖w - 1‖ * |sin x| ≤ 1 / 4) :
    ∃ G ζ : ℂ, fac x w 1 = G * Complex.exp (Complex.I * ζ) ∧
      fac x w (-1) = G * Complex.exp (-(Complex.I * ζ)) ∧
      ‖ζ - w * x‖ ≤ 9 * ‖w - 1‖ * (|x| * min 1 (x ^ 2)) := by
  set q : ℂ := (w - 1) * sin x with hq
  have hqn : ‖q‖ = ‖w - 1‖ * |sin x| := by rw [hq, norm_mul, Complex.norm_real, norm_eq_abs]
  have hq4 : ‖q‖ ≤ 1 / 4 := by rw [hqn]; exact h
  set u₁ : ℂ := Complex.I * q * Complex.exp (-(x * Complex.I)) with hu₁
  set u₂ : ℂ := -(Complex.I * q * Complex.exp (x * Complex.I)) with hu₂
  have n₁ : ‖u₁‖ = ‖q‖ := by
    rw [hu₁, norm_mul, norm_mul, Complex.norm_I, one_mul, ← neg_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have n₂ : ‖u₂‖ = ‖q‖ := by
    rw [hu₂, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have nz {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) : 1 + u ≠ 0 := by
    intro h0
    have : ‖u‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0]; simp
    linarith
  set l₁ := Complex.log (1 + u₁) with hl₁
  set l₂ := Complex.log (1 + u₂) with hl₂
  have e₁ : Complex.exp l₁ = 1 + u₁ := Complex.exp_log (nz (n₁.trans_le hq4))
  have e₂ : Complex.exp l₂ = 1 + u₂ := Complex.exp_log (nz (n₂.trans_le hq4))
  have ex : Complex.exp (x * Complex.I) = cos x + sin x * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have ex' : Complex.exp (-(x * Complex.I)) = cos x - sin x * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_neg,
      Complex.sin_neg]; ring
  have em : Complex.exp (x * Complex.I) * Complex.exp (-(x * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have I2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  refine ⟨Complex.exp ((l₁ + l₂) / 2), x + (l₁ - l₂) / (2 * Complex.I), ?_, ?_, ?_⟩
  · have a : (l₁ + l₂) / 2 + Complex.I * (x + (l₁ - l₂) / (2 * Complex.I)) = x * Complex.I + l₁ := by
      field_simp; ring
    rw [← Complex.exp_add, a, Complex.exp_add, e₁, hu₁, mul_add, mul_one,
      show Complex.exp (x * Complex.I) * (Complex.I * q * Complex.exp (-(x * Complex.I))) =
        Complex.I * q * (Complex.exp (x * Complex.I) * Complex.exp (-(x * Complex.I))) by ring, em, ex, hq]
    simp only [fac]; push_cast; ring
  · have a : (l₁ + l₂) / 2 + -(Complex.I * (x + (l₁ - l₂) / (2 * Complex.I))) = -(x * Complex.I) + l₂ := by
      field_simp; ring
    rw [← Complex.exp_add, a, Complex.exp_add, e₂, hu₂, mul_add, mul_one,
      show Complex.exp (-(x * Complex.I)) * -(Complex.I * q * Complex.exp (x * Complex.I)) =
        -(Complex.I * q * (Complex.exp (x * Complex.I) * Complex.exp (-(x * Complex.I)))) by ring, em, ex', hq]
    simp only [fac]; push_cast; ring
  · have hs : |sin x| ≤ |x| := abs_sin_le_abs
    have a : (x:ℂ) + (l₁ - l₂) / (2 * Complex.I) - w * x = (l₁ - l₂) / (2 * Complex.I) - (w - 1) * x := by ring
    rw [a]
    have h2I : ‖(2 * Complex.I : ℂ)‖ = 2 := by simp
    rcases le_total 1 (x ^ 2) with hx | hx
    · rw [min_eq_left hx, mul_one]
      have b₁ := Complex.norm_log_one_add_half_le_self (z := u₁) (by rw [n₁]; linarith)
      have b₂ := Complex.norm_log_one_add_half_le_self (z := u₂) (by rw [n₂]; linarith)
      rw [n₁] at b₁; rw [n₂] at b₂
      have c₁ : ‖(l₁ - l₂) / (2 * Complex.I)‖ ≤ 3 / 2 * ‖q‖ := by
        rw [norm_div, h2I, div_le_iff₀ two_pos]
        exact (norm_sub_le _ _).trans (by linarith)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, norm_eq_abs]
      have : ‖q‖ ≤ ‖w - 1‖ * |x| := by rw [hqn]; gcongr
      nlinarith [mul_nonneg (norm_nonneg (w - 1)) (abs_nonneg x)]
    · rw [min_eq_right hx]
      have hx3 : |x| * x ^ 2 = |x| ^ 3 := by rw [← sq_abs x]; ring
      rw [hx3]
      have T (u : ℂ) (hu : ‖u‖ = ‖q‖) : ‖Complex.log (1 + u) - (u - u ^ 2 / 2)‖ ≤ ‖q‖ ^ 3 / 2 := by
        have k := Complex.norm_log_sub_logTaylor_le 2 (z := u) (by rw [hu]; linarith)
        have e : Complex.logTaylor (2 + 1) u = u - u ^ 2 / 2 := by
          simp [Complex.logTaylor_succ, Complex.logTaylor_zero]; ring
        rw [e, hu] at k
        refine k.trans ?_
        have : (1 - ‖q‖)⁻¹ ≤ 4 / 3 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
        norm_num
        nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ ‖q‖ ^ 3 by positivity),
          show 0 ≤ ‖q‖ ^ 3 by positivity]
      have k₁ := T u₁ n₁
      have k₂ := T u₂ n₂
      have m : (l₁ - l₂) / (2 * Complex.I) - (w - 1) * x =
          ((l₁ - (u₁ - u₁ ^ 2 / 2)) - (l₂ - (u₂ - u₂ ^ 2 / 2))) / (2 * Complex.I) +
          ((w - 1) * ((sin x * cos x - x : ℝ) : ℂ) - q ^ 2 * ((sin x * cos x : ℝ) : ℂ)) := by
        have d1 : u₁ - u₂ = 2 * Complex.I * (q * cos x) := by rw [hu₁, hu₂, ex, ex']; ring
        have d2 : u₁ ^ 2 - u₂ ^ 2 = 2 * Complex.I * (2 * q ^ 2 * (sin x * cos x)) := by
          rw [hu₁, hu₂, ex, ex']
          linear_combination (-4 * q ^ 2 * cos x * sin x * Complex.I) * I2
        have d3 : ((u₁ - u₁ ^ 2 / 2) - (u₂ - u₂ ^ 2 / 2)) / (2 * Complex.I) =
            q * cos x - q ^ 2 * (sin x * cos x) := by
          rw [show (u₁ - u₁ ^ 2 / 2) - (u₂ - u₂ ^ 2 / 2) = (u₁ - u₂) - (u₁ ^ 2 - u₂ ^ 2) / 2 by ring, d1, d2]
          field_simp
        have d4 : (l₁ - l₂) / (2 * Complex.I) =
            ((l₁ - (u₁ - u₁ ^ 2 / 2)) - (l₂ - (u₂ - u₂ ^ 2 / 2))) / (2 * Complex.I) +
            ((u₁ - u₁ ^ 2 / 2) - (u₂ - u₂ ^ 2 / 2)) / (2 * Complex.I) := by ring
        rw [d4, d3, hq]; push_cast; ring
      rw [m]
      set D := ‖w - 1‖ with hD
      have hD0 : 0 ≤ D := norm_nonneg _
      have x0 := abs_nonneg x
      have qx : ‖q‖ ≤ D * |x| := by rw [hqn]; gcongr
      have t1 : ‖((l₁ - (u₁ - u₁ ^ 2 / 2)) - (l₂ - (u₂ - u₂ ^ 2 / 2))) / (2 * Complex.I)‖ ≤ ‖q‖ ^ 3 / 2 := by
        rw [norm_div, h2I, div_le_iff₀ two_pos]
        exact (norm_sub_le _ _).trans (by linarith)
      have t2 : |sin x * cos x - x| ≤ |x| ^ 3 := by
        have k := abs_sin_sub_le (2 * x)
        rw [sin_two_mul, abs_mul, abs_two, show 2 * sin x * cos x - 2 * x = 2 * (sin x * cos x - x) by ring,
          abs_mul, abs_two] at k
        nlinarith [show 0 ≤ |x| ^ 3 by positivity]
      have t3 : |sin x * cos x| ≤ |x| := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)).trans hs
      have q2 : ‖q‖ ^ 2 ≤ 3 * D * x ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg q) qx 2
        rw [mul_pow, sq_abs] at this
        nlinarith [mul_nonneg hD0 (sq_nonneg x)]
      have q3 : ‖q‖ ^ 3 ≤ 9 * D * |x| ^ 3 := by
        have := pow_le_pow_left₀ (norm_nonneg q) qx 3
        rw [mul_pow] at this
        have d3 : D ^ 3 ≤ 9 * D := by nlinarith [mul_nonneg hD0 hD0]
        nlinarith [mul_le_mul_of_nonneg_right d3 (show 0 ≤ |x| ^ 3 by positivity)]
      have t4 : ‖q ^ 2 * ((sin x * cos x : ℝ) : ℂ)‖ ≤ 3 * D * |x| ^ 3 := by
        rw [norm_mul, norm_pow, Complex.norm_real, norm_eq_abs]
        calc
          _ ≤ 3 * D * x ^ 2 * |x| := by gcongr
          _ = _ := by rw [← hx3]; ring
      have t5 : ‖(w - 1) * ((sin x * cos x - x : ℝ) : ℂ)‖ ≤ D * |x| ^ 3 := by
        rw [norm_mul, Complex.norm_real, norm_eq_abs]; gcongr
      refine (norm_add_le _ _).trans ?_
      have t6 := norm_sub_le ((w - 1) * ((sin x * cos x - x : ℝ) : ℂ)) (q ^ 2 * ((sin x * cos x : ℝ) : ℂ))
      nlinarith [mul_nonneg hD0 (show 0 ≤ |x| ^ 3 by positivity)]

/-- The odd part against the two moduli: linear in S and in a form of size |w-1|. -/
theorem odd_near (y : Fin n → ℝ) {w : ℂ} (hw : ‖w - 1‖ ≤ 3) (h : ∀ i, ‖w - 1‖ * |sin (y i)| ≤ 1 / 4) :
    ∃ e₁ e₂ : Fin n → ℝ, dot e₁ e₁ ≤ (9 * ‖w - 1‖) ^ 2 * ∑ i, y i ^ 2 * min 1 (y i ^ 2) ∧
      dot e₂ e₂ ≤ (9 * ‖w - 1‖) ^ 2 * ∑ i, y i ^ 2 * min 1 (y i ^ 2) ∧ ∀ x,
      ‖oddGen y x w‖ ≤ (‖w‖ * |lin y x| + |lin e₁ x| + |lin e₂ x|) *
        (‖gen y x w‖ + ‖gen y x (-w)‖) := by
  choose G ζ h1 h2 h3 using fun i => bit_phase (y i) hw (h i)
  let e (i : Fin n) : ℂ := ζ i - w * y i
  have hsize (i : Fin n) : ‖e i‖ ^ 2 ≤ (9 * ‖w - 1‖) ^ 2 * (y i ^ 2 * min 1 (y i ^ 2)) := by
    have k := pow_le_pow_left₀ (norm_nonneg _) (h3 i) 2
    refine k.trans ?_
    rw [mul_pow, mul_pow |y i|, sq_abs]
    have m0 : 0 ≤ min 1 (y i ^ 2) := le_min zero_le_one (sq_nonneg _)
    have m1 : min 1 (y i ^ 2) ^ 2 ≤ min 1 (y i ^ 2) := by nlinarith [min_le_left 1 (y i ^ 2)]
    gcongr
  refine ⟨fun i => (e i).re, fun i => (e i).im, ?_, ?_, fun x => ?_⟩
  · rw [dot_self_eq, mul_sum]
    refine sum_le_sum fun i _ => le_trans ?_ (hsize i)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  · rw [dot_self_eq, mul_sum]
    refine sum_le_sum fun i _ => le_trans ?_ (hsize i)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  let W : ℂ := ∑ i, (sg (x i) : ℂ) * ζ i
  have p1 : gen y x w = (∏ i, G i) * Complex.exp (Complex.I * W) := by
    simp only [gen, W, mul_sum, Complex.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rcases sg_or (x i) with k | k <;> rw [k]
    · rw [h1]; simp
    · rw [h2]; congr 2; push_cast; ring
  have p2 : gen y x (-w) = (∏ i, G i) * Complex.exp (-(Complex.I * W)) := by
    simp only [gen, W, mul_sum, ← sum_neg_distrib, Complex.exp_sum, ← prod_mul_distrib, fac_neg]
    refine prod_congr rfl fun i _ => ?_
    rcases sg_or (x i) with k | k <;> rw [k]
    · rw [h2]; congr 2; push_cast; ring
    · rw [neg_neg, h1]; congr 2; push_cast; ring
  have hW : ‖W‖ ≤ ‖w‖ * |lin y x| + |lin (fun i => (e i).re) x| + |lin (fun i => (e i).im) x| := by
    have d : W = w * (lin y x : ℂ) + ((lin (fun i => (e i).re) x : ℂ) +
        (lin (fun i => (e i).im) x : ℂ) * Complex.I) := by
      simp only [W, lin]; push_cast
      rw [mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have : e i = (e i).re + (e i).im * Complex.I := (Complex.re_add_im _).symm
      have z : ζ i = w * y i + e i := by simp only [e]; ring
      rw [z]; nth_rw 1 [this]; ring
    rw [d]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, norm_eq_abs, add_assoc]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs]
  have hd : ‖oddGen y x w‖ = ‖∏ i, G i‖ * ‖Complex.exp (Complex.I * W) - Complex.exp (-(Complex.I * W))‖ / 2 := by
    rw [oddGen, p1, p2, ← mul_sub, norm_div, norm_mul]; simp
  have k := sinh_bound (Complex.I * W)
  rw [norm_mul, Complex.norm_I, one_mul] at k
  rw [hd, p1, p2, norm_mul, norm_mul, ← mul_add]
  set E := ‖Complex.exp (Complex.I * W)‖ + ‖Complex.exp (-(Complex.I * W))‖
  have hE : 0 ≤ E := by positivity
  calc
    _ ≤ ‖∏ i, G i‖ * (2 * ‖W‖ * E) / 2 := by gcongr
    _ = ‖W‖ * (‖∏ i, G i‖ * E) := by ring
    _ ≤ _ := by gcongr

#print axioms odd_near
end
end Halfspace.Noise
