import High.Boundary

namespace Halfspace.Noise.Circle
open Real Finset Filter Topology
noncomputable section
variable {n : ℕ → ℕ} {s : SharpSeq n}

lemma small_sin_sq {x : ℝ} (hx : |x| ≤ 1) : x^2/4 ≤ sin x^2 := by
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ |x|/2) (sin_half (abs_nonneg _) hx) 2
  have h' : sin |x| ^ 2 = sin x ^ 2 := by
    rcases abs_choice x with e|e <;> simp [e]
  rw [h', div_pow,sq_abs] at h
  norm_num at h
  exact h

namespace Hybrid
variable (g : Hybrid s)

lemma mean_lower : ∀ᶠ j in atTop, ∀ t : ℝ, 0 ≤ t → s.b j*t ≤ 1/2 →
    t^2/16 ≤ g.μ j t := by
  filter_upwards [retained s] with j h t ht hb
  have hv := h (g.I j) (g.p j) (g.lower j)
  let U := (g.I j).filter fun i => i ∈ lights s j
  have hn : ∑ i ∈ U, (s.a j i*t)^2/4 ≤ ∑ i ∈ g.I j, sin (s.a j i*t)^2 := by
    refine le_trans (sum_le_sum fun i hi => small_sin_sq (x := s.a j i*t) ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    rw [abs_mul,abs_of_nonneg ht]
    exact light_freq s ht hb (mem_filter.mp hi).2
  simp only [mul_pow, ← sum_div,← sum_mul,U] at hn
  unfold μ mean
  linarith only [hn,mul_le_mul_of_nonneg_right hv (sq_nonneg t),
    mul_le_mul_of_nonneg_right (g.order j) (sq_nonneg t), mul_nonneg (g.weight j) (sq_nonneg t)]

lemma center_large : ∀ᶠ j in atTop, 1 ≤ g.center j := by
  filter_upwards [g.center_spec, s.d_zero.eventually_le_const zero_lt_one] with j h hd
  apply le_of_mul_le_mul_left _ (s.d_pos j)
  linarith [h.1]

lemma separation : ∀ᶠ j in atTop, ∀ t : ℝ, 0 ≤ t → s.b j*t ≤ 1/2 →
    |t^2-g.center j^2| ≤ 32 * |g.μ j t - s.M j| ∧
    (g.μ j t ≤ s.M j ↔ t ≤ g.center j) := by
  filter_upwards [g.center_spec,g.center_large,g.mean_lower,
    (error_zero s).eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with j h hc hl he t ht hb
  have hd := s.d_pos j
  rcases le_or_gt (s.d j*t) 8 with h8|h8
  · have e := g.mean_diff j (t := t) (u := g.center j)
      (by rwa [abs_of_nonneg (by positivity)])
      (by rw [abs_of_nonneg (by linarith [h.1])]; linarith [h.2.1])
    rw [h.2.2] at e
    have k := e.trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))
    constructor
    · have b := abs_sub_abs_le_abs_sub (t^2-g.center j^2) (g.μ j t - s.M j)
      rw [abs_sub_comm (t^2-g.center j^2)] at b
      linarith only [b,k,abs_nonneg (g.μ j t - s.M j)]
    · constructor
      · intro hμ
        by_contra! hf
        have hp : 0 < t^2-g.center j^2 := by nlinarith
        rw [abs_of_pos hp] at k
        linarith [(abs_le.mp k).1]
      · intro htc
        have hp : t^2-g.center j^2 ≤ 0 := by nlinarith
        rw [abs_of_nonpos hp] at k
        linarith [(abs_le.mp k).2]
  · have hm : 64 * (s.M j:ℝ) < t^2 := by
      apply lt_of_mul_lt_mul_left _ (sq_nonneg (s.d j))
      rw [mul_left_comm, s.mesh_sq, ← mul_pow]
      nlinarith
    have htc : g.center j < t := lt_of_mul_lt_mul_left (by linarith [h.2.1]) hd.le
    have hm' : (s.M j:ℝ) < g.μ j t := by linarith [hl t ht hb, sq_nonneg t]
    rw [abs_of_nonneg (by nlinarith : 0 ≤ t^2-g.center j^2),
      abs_of_pos (sub_pos.mpr hm'),iff_of_false hm'.not_ge htc.not_ge]
    exact ⟨by linarith [hl t ht hb,sq_nonneg (g.center j)],Iff.rfl⟩

end Hybrid

def envelope (x y : ℝ) := exp (6147 - (|x| + |y|)/65536)

lemma loc_scalar {t u c e : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hc : 1 ≤ c)
    (he : |t^2-c^2| ≤ 32 * |e|) : E t u e ≤ envelope (t-c) (u-c) := by
  have hT : 0 < T t u := by unfold T; positivity
  have he0 : 0 ≤ |e| / T t u := by positivity
  have h : |t-c| ≤ 96 * (|e| / T t u) + |t-u| := by
    rcases le_or_gt |t-u| (t+c) with h|h
    · have he' : |t-c| * (t+c) ≤ 32 * |e| := by
        rw [← abs_of_nonneg (by linarith : 0 ≤ t+c),← abs_mul,show (t-c)*(t+c) = t^2-c^2 by ring]
        exact he
      have h' : T t u ≤ 3*(t+c) := by unfold T; linarith [(abs_le.mp h).1]
      refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
      rw [← mul_div_assoc, le_div_iff₀ hT]
      linarith only [mul_le_mul_of_nonneg_left h' (abs_nonneg (t-c)),he']
    · have hk : |t-c| ≤ t+c := abs_le.mpr ⟨by linarith,by linarith⟩
      linarith
  have hy : |u-c| ≤ |t-u| + |t-c| := by
    rw [abs_sub_comm t u]
    exact abs_sub_le _ _ _
  have hk := sq_nonneg (|t-u|-1)
  rw [sub_sq,sq_abs] at hk
  rw [E,envelope, exp_le_exp,show |e|/(2*T t u) = (|e|/T t u)/2 by ring]
  linarith only [hk,hy,h,he0,sq_nonneg (t-u)]

lemma Hybrid.localize (g : Hybrid s) :
    ∀ᶠ j in atTop, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → s.b j*t ≤ 1/2 →
      E t u (s.M j - g.μ j t) ≤ envelope (t-g.center j) (u-g.center j) := by
  filter_upwards [g.separation,g.center_large] with j he hc t u ht hu hb
  apply loc_scalar ht hu hc
  rw [abs_sub_comm (s.M j:ℝ)]
  exact (he t ht hb).1

#print axioms Hybrid.localize
end
end Halfspace.Noise.Circle
