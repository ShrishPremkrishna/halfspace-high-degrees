import High.EqStrip
import High.EqTele

/-! The choice of the radius near the axes, and the integral over the strips. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory Halfspace.Noise.Circle
noncomputable section
variable {n : ℕ → ℕ}

def stripG (z : ℝ × ℝ) := (z.1^2+z.2^2)^2 * exp (-(z.1^2+z.2^2)/64)

lemma stripG_int : Integrable stripG := by
  have h (k : ℕ) : Integrable (fun t : ℝ => t^k * exp (-t^2/64)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1/64) (by norm_num) (s := k)
      (by have : (0:ℝ) ≤ k := k.cast_nonneg
          linarith)
    refine h.congr (.of_forall fun t => ?_)
    simp only
    rw [rpow_natCast]; congr 2; ring
  refine (((h 4).mul_prod (h 0)).add (((h 2).mul_prod (h 2)).const_mul 2)).add
    ((h 0).mul_prod (h 4)) |>.congr (.of_forall fun z => ?_)
  simp only [Pi.add_apply, stripG]
  rw [show -(z.1^2+z.2^2)/64 = -z.1^2/64 + -z.2^2/64 by ring, exp_add]; ring

/-- Scalar part: one frequency at most 1, radius σ/(64 P). -/
lemma radius_choice {t u σ : ℝ} {m : ℕ} (ht : 0 < t) (hu : 0 < u) (hs : σ^2 = m)
    (hσ : 64*exp 2 ≤ σ) (hm : 4 ≤ m) (h : t ≤ 1 ∨ u ≤ 1) :
    ∃ R : ℝ, 2 ≤ R ∧ R^2 * exp (4*(R*(t*u))) / R^m ≤
      exp 5 * (σ^2)⁻¹ * (t*u) * exp ((t^2+u^2)/64) := by
  let P := min t 1 * min u 1
  let S := max 1 (max t u)
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have he2 : 2 ≤ exp 2 := by linarith [add_one_le_exp (2:ℝ)]
  have hP : 0 < P := by positivity
  have hP1 : P ≤ 1 := (mul_le_of_le_one_left (by positivity) (min_le_right _ _)).trans (min_le_right _ _)
  have hPt : P ≤ t*u := mul_le_mul (min_le_left _ _) (min_le_left _ _) (by positivity) ht.le
  have hS1 : 1 ≤ S := le_max_left _ _
  have hSt : t*u ≤ P*S := by
    rcases h with h|h
    · have e : P = t * min u 1 := by change min t 1 * _ = _; rw [min_eq_left h]
      rw [e, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht.le
      rcases le_total u 1 with h'|h'
      · rw [min_eq_left h']; exact le_mul_of_one_le_right hu.le hS1
      · rw [min_eq_right h', one_mul]; exact (le_max_right _ _).trans (le_max_right _ _)
    · have e : P = u * min t 1 := by change _ * min u 1 = _; rw [min_eq_left h, mul_comm]
      rw [e, mul_comm t, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hu.le
      rcases le_total t 1 with h'|h'
      · rw [min_eq_left h']; exact le_mul_of_one_le_right ht.le hS1
      · rw [min_eq_right h', one_mul]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hS2 : S^2 ≤ 1+t^2+u^2 := by
    rcases max_choice 1 (max t u) with e|e
    · change (max 1 (max t u))^2 ≤ _; rw [e]; nlinarith only [sq_nonneg t, sq_nonneg u]
    · change (max 1 (max t u))^2 ≤ _; rw [e]
      rcases max_choice t u with e|e <;> rw [e] <;> nlinarith only [sq_nonneg t, sq_nonneg u]
  let R := σ/(64*P)
  have hR0 : 0 < R := by positivity
  have hR : exp 2 ≤ R := by
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ exp 2 * (64*1) := by gcongr
      _ ≤ _ := by linarith
  refine ⟨R, he2.trans hR, ?_⟩
  have h1 : 4*(R*(t*u)) ≤ (t^2+u^2)/64 + 1/64 + m/16 := by
    have : R*(t*u) ≤ σ*S/64 := by
      calc _ ≤ R*(P*S) := by gcongr
        _ = _ := by simp only [R]; field_simp
    nlinarith only [this, hS2, hs, sq_nonneg (S-2*σ)]
  have h2 : R^2/R^m ≤ P * exp (-(2*((m:ℝ)-2))) * exp 2 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    have e : R^2/R^(4+r) = R⁻¹ * (R⁻¹)^(r+1) := by
      rw [inv_pow]; field_simp; ring
    rw [e]
    have k1 : R⁻¹ ≤ exp (-2) := by rw [exp_neg]; exact inv_anti₀ (exp_pos _) hR
    have k2 : R⁻¹ ≤ P := by
      rw [show R⁻¹ = P*(64/σ) by simp only [R]; field_simp]
      refine mul_le_of_le_one_right hP.le ((div_le_one hσ0).mpr ?_)
      nlinarith only [hσ, he2]
    refine (mul_le_mul k2 (pow_le_pow_left₀ (by positivity) k1 (r+1)) (by positivity) hP.le).trans_eq ?_
    have k3 : exp (-2)^(r+1) = exp (-(2*(((4+r:ℕ):ℝ)-2))) * exp 2 := by
      rw [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring
    rw [k3]; exact (mul_assoc _ _ _).symm
  rw [mul_div_right_comm]
  have h3 : σ^2 ≤ exp (m:ℝ) := by rw [hs]; linarith [add_one_le_exp (m:ℝ)]
  have h4 : exp (-(m:ℝ)) ≤ (σ^2)⁻¹ := by rw [exp_neg]; exact inv_anti₀ (by positivity) h3
  calc R^2/R^m * exp (4*(R*(t*u)))
      ≤ (P * exp (-(2*((m:ℝ)-2))) * exp 2) * exp ((t^2+u^2)/64 + 1/64 + m/16) := by gcongr
    _ = P * exp (6+1/64 - 2*(m:ℝ) + m/16) * exp ((t^2+u^2)/64) := by
        rw [show 6+1/64-2*(m:ℝ)+m/16 = -(2*((m:ℝ)-2)) + 2 + (1/64+m/16) by ring,
          show (t^2+u^2)/64 + 1/64 + (m:ℝ)/16 = (1/64+m/16) + (t^2+u^2)/64 by ring,
          exp_add _ (1/64+(m:ℝ)/16), exp_add _ (2:ℝ), exp_add (1/64+(m:ℝ)/16)]; ring
    _ ≤ (t*u) * (exp 5 * exp (-(m:ℝ))) * exp ((t^2+u^2)/64) := by
        have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
        rw [← exp_add]
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        exact mul_le_mul hPt (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
    _ ≤ (t*u) * (exp 5 * (σ^2)⁻¹) * exp ((t^2+u^2)/64) := by gcongr
    _ = _ := by ring

theorem axis_bound (s : SharpSeq n) : ∀ᶠ j in atTop, ∀ i : Fin (n j), ∀ t u : ℝ, 0 < t → 0 < u →
    s.b j*t ≤ 1/2 → s.b j*u ≤ 1/2 → (t ≤ 1 ∨ u ≤ 1) →
    ‖oddTail (s.M j) (delta (s.a j) i (t,u))‖ ≤
      8*exp 5 * (s.a j i^4 * s.d j^2) * ((t*u) * stripG (t,u)) := by
  have hroot : Tendsto (fun j => √(s.M j:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp s.grows)
  filter_upwards [retained s, hroot.eventually_ge_atTop (64*exp 2), s.grows.eventually_ge_atTop 4]
    with j hr hσ hm i t u ht hu hb hb' h
  have hs : (√(s.M j:ℝ))^2 = s.M j := sq_sqrt (Nat.cast_nonneg _)
  have hd : s.d j^2 = ((√(s.M j:ℝ))^2)⁻¹ := by rw [s.mesh, inv_pow]
  obtain ⟨R, hR, hc⟩ := radius_choice ht hu hs hσ hm h
  have hmass := split_mass (s.a j) i
  rw [s.unit] at hmass
  have ha1 : s.a j i^2 ≤ 1 := by
    have h1 := after_nonneg (s.a j) i
    have h2 : 0 ≤ ∑ k ∈ before i, s.a j k^2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hah : s.a j i^2 ≤ s.h j^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (s.le j i) 2
  have hlight := hr (before i) (after (s.a j) i) (by linarith [sq_nonneg (s.h j)])
  let X := 8*R^2*(s.a j i^4*(t^2+u^2)^2) * exp (2*(R*(t*u))) *
    exp (-(t^2+u^2)/32 + 2*(R*(t*u)))
  have hX : ‖oddTail (s.M j) (delta (s.a j) i (t,u))‖ ≤ X / R^s.M j := by
    refine tail_big hR (by positivity) _ (diff_delta _ _ _) fun w hw => ?_
    rw [delta, norm_mul]
    refine mul_le_mul (bit_big hR ht.le hu.le ha1 hw) ?_ (norm_nonneg _) (by positivity)
    exact Q_big (by linarith) ht.le hu.le (after_nonneg _ _) (s.a j) (before i) (lights s j)
      (fun k hk => ⟨light_freq s ht.le hb hk, light_freq s hu.le hb' hk⟩)
      (by linarith [sq_nonneg (s.a j i)]) hlight hw
  refine hX.trans ?_
  have e : X / R^s.M j = 8*(s.a j i^4*(t^2+u^2)^2) * exp (-(t^2+u^2)/32) *
      (R^2 * exp (4*(R*(t*u))) / R^s.M j) := by
    simp only [X]
    rw [show 4*(R*(t*u)) = 2*(R*(t*u)) + 2*(R*(t*u)) by ring, exp_add, exp_add]; ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_
  rw [hd, stripG, show -(t^2+u^2)/64 = -(t^2+u^2)/32 + (t^2+u^2)/64 by ring, exp_add]; ring

#print axioms axis_bound
end
end Halfspace.Noise
