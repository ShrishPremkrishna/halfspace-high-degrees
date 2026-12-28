import High.Localization
import High.ElevenCircle
import Noise.NearWalsh

/-! What (5) and (6) share: the integral of (11) over the frequencies, and
the moments of the residual inside and outside |S| ≤ 1. -/
namespace Halfspace.Noise
open Real Finset Filter Topology MeasureTheory
noncomputable section
variable {n : ℕ → ℕ}

def SharpSeq.full (s : SharpSeq n) : Circle.Hybrid s where
  I _ := univ
  p _ := 0
  l _ := 0
  nonneg _ := le_rfl
  order _ := le_rfl
  lower j := by
    have := s.unit j
    simp only [Circle.variance, this]; nlinarith [sq_nonneg (s.h j)]
  upper j := by simp [Circle.variance, s.unit j]

lemma SharpSeq.full_mu (s : SharpSeq n) (j : ℕ) (t : ℝ) : s.full.μ j t = s.mu j t := by
  simp [Circle.Hybrid.μ, Circle.mean, SharpSeq.full, SharpSeq.mu, mul_comm]

/-- The frequency at which μ = M. -/
def SharpSeq.top (s : SharpSeq n) (j : ℕ) := s.full.center j

lemma SharpSeq.top_limit (s : SharpSeq n) : Tendsto (fun j => s.d j * s.top j) atTop (𝓝 1) :=
  s.full.center_limit

/-- One crossing, and linear growth of the exponent of (11) away from it. -/
lemma SharpSeq.top_spec (s : SharpSeq n) : ∀ᶠ j in atTop,
    1 ≤ s.d j * s.top j ∧ s.d j * s.top j ≤ 2 ∧ 0 < s.top j ∧
    ∀ t : ℝ, 0 ≤ t → s.b j * t ≤ 1 / 2 →
      |t - s.top j| / 32 ≤ |(s.M j : ℝ) - s.mu j t| / (1 + t) ∧ (s.mu j t ≤ s.M j ↔ t ≤ s.top j) := by
  filter_upwards [s.full.center_spec, s.full.center_large, s.full.separation] with j h hc hs
  refine ⟨h.1, h.2.1, by unfold top; linarith, fun t ht hb => ?_⟩
  have k := hs t ht hb
  rw [s.full_mu] at k
  refine ⟨?_, k.2⟩
  have e : |t ^ 2 - s.full.center j ^ 2| = |t - s.full.center j| * (t + s.full.center j) := by
    rw [show t ^ 2 - s.full.center j ^ 2 = (t - s.full.center j) * (t + s.full.center j) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ t + s.full.center j)]
  rw [div_le_div_iff₀ (by norm_num) (by linarith), abs_sub_comm (s.M j : ℝ)]
  have := k.1
  rw [e] at this
  unfold top
  nlinarith [abs_nonneg (t - s.full.center j)]

/-- The localization weight. Its integral does not depend on the index. -/
def peak (c T t : ℝ) := exp (-(c / 32) * |t - T|)

lemma peak_pos (c T t : ℝ) : 0 < peak c T t := exp_pos _

lemma peak_integrable {c : ℝ} (hc : 0 < c) (T : ℝ) : Integrable (peak c T) := by
  have h : Integrable fun x : ℝ => exp (-(c / 32) * |x|) := by
    have k : IntegrableOn (fun x : ℝ => exp (-(c / 32) * |x|)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(c / 32) < 0) 0).congr_fun
        (fun x hx => by beta_reduce; rw [abs_of_pos hx]) measurableSet_Ioi
    have k2 : IntegrableOn (fun x : ℝ => exp (-(c / 32) * |x|)) (Set.Iic 0) :=
      (integrableOn_exp_mul_Iic (by linarith : 0 < c / 32) 0).congr_fun
        (fun x hx => by beta_reduce; rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ))]
    exact k2.union k
  exact h.comp_sub_right T

lemma peak_integral (c T : ℝ) : ∫ t, peak c T t = ∫ t, peak c 0 t := by
  have := integral_sub_right_eq_self (μ := volume) (fun x : ℝ => exp (-(c / 32) * |x|)) T
  simpa [peak] using this

/-- Bound (11), divided by t for the sine, as a multiple of the weight. -/
theorem edge_peak {q : EndCut} (h11 : Eq11 q) (s : SharpSeq n) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ j in atTop, ∀ t : ℝ, 0 < t → q.ψ (s.b j * t) ≠ 0 →
      s.edge q j t (fun x => sin (t * s.S j x)) / t ≤
        C * s.b j * (s.b j + √(s.β j)) * peak c (s.top j) t ∧
      ∀ v : Fin (n j) → ℝ, dot v v ≤ 4 →
        s.edge q j t (fun x => lin v x * cos (t * s.S j x)) ≤ C * s.b j * peak c (s.top j) t := by
  obtain ⟨c₀, h0, hz, h⟩ := h11
  obtain ⟨C, c, hC, hc, h⟩ := h s
  refine ⟨2 * C, c, by positivity, hc, ?_⟩
  filter_upwards [h, s.top_spec] with j h ⟨_, _, _, hs⟩ t ht hψ
  have hb := s.b_pos j
  have hbt : 0 < s.b j * t := by positivity
  have h1 : s.b j * t < c₀ := by
    by_contra! k; exact hψ (hz _ (by rwa [abs_of_pos hbt]))
  have h2 : s.b j * t < 1 / 100 := by
    by_contra! k; exact hψ (q.support _ (by rwa [abs_of_pos hbt]))
  have k := h t ht (by rw [le_div_iff₀ hb]; linarith)
  have hp := (hs t ht.le (by linarith)).1
  have e : exp (-c * |(s.M j : ℝ) - s.mu j t| / (1 + t)) ≤ peak c (s.top j) t := by
    rw [peak, exp_le_exp, mul_div_assoc]
    have := mul_le_mul_of_nonneg_left hp hc.le
    linarith
  have hpk := peak_pos c (s.top j) t
  constructor
  · have l : √(s.lossAt j t) ≤ t * √(s.β j) := by
      rw [← sqrt_sq ht.le, ← sqrt_mul (sq_nonneg t), sqrt_sq ht.le]
      apply sqrt_le_sqrt
      unfold SharpSeq.lossAt SharpSeq.β
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      calc _ ≤ s.a j i ^ 2 * (t ^ 2 * s.a j i ^ 2) := by gcongr; exact min_le_right _ _
        _ = _ := by ring
    rw [div_le_iff₀ ht]
    refine k.1.trans ?_
    calc _ ≤ C * s.b j * peak c (s.top j) t * (t * s.b j + t * √(s.β j)) := by gcongr
      _ ≤ 2 * (C * s.b j * peak c (s.top j) t * (t * s.b j + t * √(s.β j))) :=
        le_mul_of_one_le_left (by positivity) one_le_two
      _ = _ := by ring
  · intro v hv
    have B0 : 0 ≤ C * s.b j * peak c (s.top j) t := by positivity
    rcases (dot_self_nonneg v).eq_or_lt with hv0 | hv0
    · rw [(dot_self_eq_zero v).mp hv0.symm]
      have : s.edge q j t (fun x => lin 0 x * cos (t * s.S j x)) = 0 := by
        simp [SharpSeq.edge, project, coeff, Ex]
      rw [this]; linarith
    · set r := √(dot v v) with hr
      have hr0 : 0 < r := sqrt_pos.mpr hv0
      have hr2 : r ≤ 2 := by rw [hr, sqrt_le_left (by norm_num)]; linarith
      have hrr : r * r = dot v v := mul_self_sqrt hv0.le
      have k2 := k.2 (r⁻¹ • v) (by rw [dot_smul_left, dot_smul_right, ← hrr]; field_simp)
      have e2 : s.edge q j t (fun x => lin v x * cos (t * s.S j x)) =
          r * s.edge q j t (fun x => lin (r⁻¹ • v) x * cos (t * s.S j x)) := by
        have hF : (fun x => lin v x * cos (t * s.S j x)) =
            fun x => r * (lin (r⁻¹ • v) x * cos (t * s.S j x)) := by
          funext x; rw [lin_smul]; field_simp
        rw [hF]
        unfold SharpSeq.edge
        rw [← Ex_mul_left]
        refine Ex_congr fun x => ?_
        have hp : project (s.M j) (fun x => r * (lin (r⁻¹ • v) x * cos (t * s.S j x))) x =
            r * project (s.M j) (fun x => lin (r⁻¹ • v) x * cos (t * s.S j x)) x := by
          simp only [project, coeff, mul_assoc r, Ex_mul_left, mul_sum]
        rw [hp, show (if s.mu j t ≤ (s.M j : ℝ) then r * (lin (r⁻¹ • v) x * cos (t * s.S j x)) else 0) =
          r * (if s.mu j t ≤ (s.M j : ℝ) then (lin (r⁻¹ • v) x * cos (t * s.S j x)) else 0) by
            split_ifs <;> simp, ← mul_sub, abs_mul, abs_of_pos hr0]
        ring
      rw [e2]
      calc _ ≤ 2 * (C * s.b j * peak c (s.top j) t) := by
            refine mul_le_mul hr2 (k2.trans ?_) ?_ (by norm_num)
            · gcongr
            · exact Ex_nonneg fun x => mul_nonneg (s.window_nonneg q j x) (abs_nonneg _)
        _ = _ := by ring

/-- The residual on the event |S| ≤ 1. -/
def SharpSeq.win (s : SharpSeq n) (q : EndCut) (j : ℕ) (x : Cube (n j)) :=
  if |s.S j x| ≤ 1 then s.res q j x else 0

lemma SharpSeq.win_abs (s : SharpSeq n) (q : EndCut) (j : ℕ) (x : Cube (n j)) :
    |s.win q j x| = s.window q j x := by
  unfold SharpSeq.win SharpSeq.window; split_ifs <;> simp

lemma SharpSeq.b_le_d (s : SharpSeq n) (j : ℕ) : s.b j ≤ s.d j :=
  mul_le_of_le_one_right (s.d_pos j).le (sqrt_le_one.mpr (s.ell_le j))

/-- Outside |S| ≤ 1 the residual is tiny. -/
lemma rest_small (q : EndCut) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ → ℕ) (s : SharpSeq n) (j : ℕ) (x : Cube (n j)),
    |s.res q j x - s.win q j x| * (1 + |s.S j x|) ≤ C * s.b j ^ 4 := by
  obtain ⟨C, hC, h⟩ := window_weight q 4
  refine ⟨2 * C, by positivity, fun n s j x => ?_⟩
  have hb := s.b_pos j
  unfold SharpSeq.win
  split_ifs with h1
  · rw [sub_self, abs_zero, zero_mul]; positivity
  · push Not at h1
    rw [sub_zero]
    have k := (h n s j x).trans (div_le_self hC.le (by linarith [sq_nonneg |lin (s.a j) x / s.b j|]))
    change |s.res q j x| * (1 + |s.S j x / s.b j| ^ 4) ≤ C at k
    rw [abs_div, abs_of_pos hb, div_pow] at k
    have hr := abs_nonneg (s.res q j x)
    have k2 : |s.res q j x| * |s.S j x| ^ 4 ≤ C * s.b j ^ 4 := by
      rw [← div_le_iff₀ (by positivity), mul_div_assoc]; nlinarith
    have k3 : |s.S j x| ≤ |s.S j x| ^ 4 := le_self_pow₀ h1.le (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left k3 hr, mul_le_mul_of_nonneg_left h1.le hr]

/-- Moments of the residual, with a bounded linear form. -/
lemma res_moment (q : EndCut) (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ → ℕ) (s : SharpSeq n) (j : ℕ),
    1 / 2 ≤ endMass (s.a j) (2 * s.b j) → ∀ v : Fin (n j) → ℝ, dot v v ≤ 4 →
    Ex (fun x => |s.res q j x| * |s.S j x| ^ k * exp |lin v x|) ≤ C * s.b j ^ (k + 1) := by
  obtain ⟨C, hC, h⟩ := window_weight q k
  refine ⟨C * (64 * exp (exp 4 * 4 / 2) * √(π / 2)), by positivity, fun n s j hm v hv => ?_⟩
  have hb := s.b_pos j
  have t := tilted_abs_cauchy (s.a j) v 0 hb hm hv
  simp only [sub_zero] at t
  calc _ ≤ Ex (fun x => C * s.b j ^ k * (exp |lin v x| / (1 + |lin (s.a j) x / s.b j| ^ 2))) := by
        refine Ex_mono fun x => ?_
        have e : |s.S j x| ^ k = s.b j ^ k * |lin (s.a j) x / s.b j| ^ k := by
          rw [← mul_pow, abs_div, abs_of_pos hb, mul_div_cancel₀ _ hb.ne']; rfl
        have k1 : |s.res q j x| * |lin (s.a j) x / s.b j| ^ k ≤ C / (1 + |lin (s.a j) x / s.b j| ^ 2) :=
          (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans (h n s j x)
        rw [e]
        calc _ = s.b j ^ k * (|s.res q j x| * |lin (s.a j) x / s.b j| ^ k) * exp |lin v x| := by ring
          _ ≤ s.b j ^ k * (C / (1 + |lin (s.a j) x / s.b j| ^ 2)) * exp |lin v x| := by gcongr
          _ = _ := by ring
    _ ≤ C * s.b j ^ k * (64 * exp (exp 4 * 4 / 2) * √(π / 2) * s.b j) := by
        rw [Ex_mul_left]; gcongr
    _ = _ := by ring

lemma project_self {N : ℕ} (m : ℕ) (f g : Cube N → ℝ) :
    Ex (fun x => g x * project m f x) = Ex (fun x => project m g x * f x) := by
  rw [projection_inner, ← Ex_congr fun x => mul_comm (f x) (project m g x), projection_inner]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma cMass_le {N : ℕ} (m : ℕ) (f : Cube N → ℝ) : cMass m f ≤ Ex (fun x => f x ^ 2) := by
  have h := parseval f f
  simp only [← sq] at h
  rw [h]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

/-- A small bounded function against a projection. -/
lemma small_project {N : ℕ} (m : ℕ) (r f : Cube N → ℝ) {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hr : ∀ x, |r x| ≤ ε) (hf : Ex (fun x => f x ^ 2) ≤ B ^ 2) :
    |Ex (fun x => r x * project m f x)| ≤ ε * B := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [projection_inner, mul_pow]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [mul_comm]
  refine mul_le_mul ((cMass_le m r).trans ?_) ((cMass_le m f).trans hf)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  refine (Ex_mono (G := fun _ => ε ^ 2) fun x => ?_).trans_eq (Ex_const _)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hr x) 2

#print axioms edge_peak
end
end Halfspace.Noise
