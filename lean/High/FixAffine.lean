import High.FixLevel
import High.Reduction
import Noise.AssembleShift

/-! Thresholds away from zero. The same tests give the Gaussian value up to an
error that vanishes with the largest coefficient, uniformly in the threshold. -/
namespace Halfspace.Noise.Fix
open Real Finset
noncomputable section

lemma majorant (p : Polynomial ℝ) : ∃ Q : Polynomial ℝ, (∀ x, 0 ≤ Q.eval x) ∧
    ∀ x y : ℝ, |y| ≤ |x| → |p.eval y| * |x| ≤ Q.eval x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,h0,h⟩ := hp
    obtain ⟨Q,h0',h'⟩ := hq
    refine ⟨P+Q, fun x => by rw [Polynomial.eval_add]; exact add_nonneg (h0 x) (h0' x), fun x y hy => ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_add]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg x)).trans ?_
    linarith [h x y hy, h' x y hy]
  | monomial j c =>
    refine ⟨Polynomial.C |c| * (1+(Polynomial.X^(j+1))^2), fun x => by simp; positivity, fun x y hy => ?_⟩
    simp only [Polynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, abs_mul, abs_pow]
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy j) (abs_nonneg x)
    rw [← pow_succ] at h1
    have h2 : |x|^(j+1) ≤ 1+(x^(j+1))^2 := by
      rw [← abs_pow, ← sq_abs (x^(j+1))]; nlinarith [sq_nonneg (|x^(j+1)|-1), abs_nonneg (x^(j+1))]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)

def clip (R x : ℝ) := max (-R) (min R x)

lemma clip_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clip R x| ≤ R := by
  rw [abs_le, clip]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clip_lip (R x y : ℝ) : |clip R x - clip R y| ≤ |x-y| := by
  unfold clip
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

lemma clip_eq {R x : ℝ} (h : |x| ≤ R) : clip R x = x := by
  have := abs_le.mp h; rw [clip, min_eq_right this.2, max_eq_right this.1]

lemma clip_le {R x : ℝ} (hR : 0 ≤ R) (h : R < |x|) : |clip R x| ≤ |x| := (clip_abs hR x).trans h.le

lemma clip_poly (p : Polynomial ℝ) {R : ℝ} (hR : 0 ≤ R) : ∃ K : ℝ, 0 ≤ K ∧
    Lip (fun x => p.eval (clip R x)) K ∧ ∀ x, |p.eval (clip R x)| ≤ K := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn p.continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (Polynomial.derivative p).continuous.continuousOn
  have hm (x : ℝ) : clip R x ∈ Set.Icc (-R) R := abs_le.mp (clip_abs hR x)
  refine ⟨|A|+|B|, by positivity, fun x y => ?_, fun x => ?_⟩
  · have h := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (p.hasDerivAt z).hasDerivWithinAt) (fun z hz => (hB z hz).trans (le_abs_self B)) (hm y) (hm x)
    simp only [norm_eq_abs] at h
    refine h.trans ?_
    exact (mul_le_mul_of_nonneg_left (clip_lip R x y) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg A]) (abs_nonneg _))
  · have := hA _ (hm x); rw [norm_eq_abs] at this; linarith [le_abs_self A, abs_nonneg B]

lemma clip_err {p Q : Polynomial ℝ} (h0 : ∀ x, 0 ≤ Q.eval x)
    (h : ∀ x y : ℝ, |y| ≤ |x| → |p.eval y| * |x| ≤ Q.eval x) {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |p.eval x - p.eval (clip R x)| ≤ 2/R*Q.eval x := by
  rcases le_or_gt |x| R with hx|hx
  · rw [clip_eq hx, sub_self, abs_zero]; have := h0 x; positivity
  have h1 := h x x le_rfl
  have h2 := h x (clip R x) (clip_le hR.le hx)
  refine (abs_sub _ _).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hR]
  have h3 := mul_le_mul_of_nonneg_left hx.le (add_nonneg (abs_nonneg (p.eval x)) (abs_nonneg (p.eval (clip R x))))
  linarith

/-- Unit vectors in all dimensions. -/
structure Unit' where
  n : ℕ
  a : Fin n → ℝ
  unit : ∑ i, a i^2 = 1

lemma sign_poly (p : Polynomial ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i^2 = 1 → (∀ i, |a i| ≤ δ) → ∀ s : ℝ,
      |Ex (fun x => Real.sign (lin a x-s)*p.eval (lin a x)) - Eg (fun x => Real.sign (x-s)*p.eval x)| ≤ ε := by
  obtain ⟨Q,h0,h⟩ := majorant p
  have mo : Mo (N := Unit'.n) (fun v => lin v.a) (fun _ => 1) :=
    Mo.lin (fun _ => zero_le_one) fun v => by rw [dot_self_eq, v.unit]; norm_num
  obtain ⟨C,hC,hm⟩ := (mo.poly Q).mean
  let G := Eg (fun x => Q.eval x)
  have hG : 0 ≤ G := MeasureTheory.integral_nonneg fun x => mul_nonneg (h0 x) (phi_pos x).le
  let R := 4*(C+G+1)/ε
  have hR : 0 < R := by positivity
  obtain ⟨K,hK,hl,hb⟩ := clip_poly p hR.le
  let q := fun x => p.eval (clip R x)
  refine ⟨ε/(2*(47*K+1)), by positivity, fun n a ha hd s => ?_⟩
  set δ := ε/(2*(47*K+1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hd1 (g : ℝ → ℝ) (x : ℝ) : |Real.sign (x-s)*g x| ≤ |g x| := sign_prod_le _ _
  have e1 : |Ex (fun x => Real.sign (lin a x-s)*p.eval (lin a x)) -
      Ex (fun x => Real.sign (lin a x-s)*q (lin a x))| ≤ 2/R*C := by
    rw [← Ex_sub]
    refine (abs_Ex_le _).trans ((Ex_mono (G := fun x => 2/R*Q.eval (lin a x)) fun x => ?_).trans ?_)
    · rw [← mul_sub]; exact (sign_prod_le _ _).trans (clip_err h0 h hR _)
    · rw [Ex_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := hm ⟨n,a,ha⟩
      rw [mul_one] at this
      exact (Ex_mono fun x => le_abs_self _).trans this
  have hq := (hl.signedAt s).gint hK
  have hs1 : GInt (fun x => Real.sign (x-s)) := by simpa using sign_gint 1 s
  have split (x : ℝ) : Real.sign (x-s)*q x = Real.sign (x-s)*(q x-q s)+q s*Real.sign (x-s) := by ring
  have hqg : GInt (fun x => Real.sign (x-s)*q x) := by
    unfold GInt at hq hs1 ⊢
    refine (hq.add (hs1.const_mul (q s))).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; rw [split]; ring
  have e2 : |Eg (fun x => Real.sign (x-s)*q x) - Eg (fun x => Real.sign (x-s)*p.eval x)| ≤ 2/R*G := by
    have i1 := sign_gint p s
    have i2 := gint_poly Q
    unfold GInt at hqg i1 i2
    simp only [Eg, G]
    rw [← MeasureTheory.integral_sub hqg i1, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.abs_integral_le_integral_abs.trans (MeasureTheory.integral_mono
      (hqg.sub i1).abs (i2.const_mul _) fun x => ?_)
    dsimp only
    rw [← sub_mul, ← mul_sub, abs_mul, abs_of_pos (phi_pos x), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((sign_prod_le _ _).trans ?_) (phi_pos x).le
    rw [abs_sub_comm]; exact clip_err h0 h hR x
  have e3 : |Ex (fun x => Real.sign (lin a x-s)*q (lin a x)) - Eg (fun x => Real.sign (x-s)*q x)| ≤ 47*K*δ := by
    have a1 := stein_comparison n a ha _ _ hK (hl.signedAt s)
    have a2 : ∑ i, |a i|^3 ≤ δ := (sum_abs_cube a ha).trans (sqrt_le_iff.mpr ⟨hδ0.le, X.fourth_le a ha hd⟩)
    have a3 := mul_le_mul (hb s) (affine_sign_mean ha hδ0 hd s) (abs_nonneg _) hK
    rw [← abs_mul] at a3
    have eg : Eg (fun x => Real.sign (x-s)*q x) = Eg (fun x => Real.sign (x-s)*(q x-q s)) +
        q s*Eg (fun x => Real.sign (x-s)) := by
      unfold GInt at hq hs1
      simp only [Eg]
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add hq (hs1.const_mul _)]
      congr 1; funext x; rw [split]; ring
    have ex : Ex (fun x => Real.sign (lin a x-s)*q (lin a x)) =
        Ex (fun x => Real.sign (lin a x-s)*(q (lin a x)-q s)) + q s*Ex (fun x => Real.sign (lin a x-s)) := by
      rw [← Ex_mul_left, ← Ex_add]; exact Ex_congr fun x => split _
    rw [eg, ex, add_sub_add_comm, ← mul_sub]
    refine (abs_add_le _ _).trans ((add_le_add (a1.trans (mul_le_mul_of_nonneg_left a2 (by positivity))) a3).trans_eq ?_)
    ring
  have b1 : 2/R*C+2/R*G ≤ ε/2 := by
    simp only [R]
    rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    field_simp; linarith
  have b2 : 47*K*δ ≤ ε/2 := by
    rw [hδ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]; nlinarith [mul_nonneg hK hε.le]
  rw [abs_le] at e1 e2 e3 ⊢
  constructor <;> linarith [e1.1,e1.2,e2.1,e2.2,e3.1,e3.2]

namespace Reg
def Y (r : Reg) := lin r.a

lemma moY : Mo (N := Reg.n) (fun r => r.Y) (fun _ => 1) :=
  Mo.lin (fun _ => zero_le_one) fun r => by rw [dot_self_eq, r.p.unit]; norm_num

lemma UV (r : Reg) (x) : r.U x - r.Y x = r.V x := by unfold U Y V; rw [lin_sub]

lemma mo_poly_diff (p : Polynomial ℝ) :
    Mo (N := Reg.n) (fun r x => p.eval (r.U x) - p.eval (r.Y x)) σ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).dom fun r x => le_of_eq (congrArg abs ?_)
    rw [Polynomial.eval_add, Polynomial.eval_add]; ring
  | monomial j c =>
    have h : Mo (N := Reg.n) (fun r x => r.U x^j - r.Y x^j) σ := by
      induction j with
      | zero => exact (Mo.nil σ0).dom fun r x => by simp
      | succ j ih =>
        have h1 := moU.mul ih (fun _ => zero_le_one) σ0
        have h2 := moV.mul (moY.pow (fun _ => zero_le_one) j) σ0 (fun _ => pow_nonneg zero_le_one j)
        simp only [one_mul, one_pow, mul_one] at h1 h2
        refine (h1.add h2).dom fun r x => le_of_eq (congrArg abs ?_)
        rw [← UV]; ring
    refine (h.cmul c).dom fun r x => le_of_eq (congrArg abs ?_)
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]; ring

lemma close (k : ℕ) : Mo (N := Reg.n) (fun r x => e k r x - (hp k).eval (r.Y x)) Reg.h := by
  have hσh (r : Reg) : r.h*r.σ ≤ 1*r.h := by rw [one_mul]; exact mul_le_of_le_one_right r.hp0 r.σ1
  have h1 := (moErr k).mono (ε := Reg.h) hβ0 zero_le_one fun r => by
    rw [one_mul]; exact mul_le_of_le_one_right r.hp0 (r.β_h.trans r.h1)
  have h2 := (moZ.mul (moP (Polynomial.derivative^[3] (hp k))) hσ0 (fun _ => zero_le_one)).mono (ε := Reg.h)
    (fun r => by rw [mul_one]; exact r.hσ0) zero_le_one fun r => by rw [mul_one]; exact hσh r
  have h3 := (moB.mul (moP (Polynomial.derivative^[4] (hp k))) β0 (fun _ => zero_le_one)).mono (ε := Reg.h)
    (fun r => by rw [mul_one]; exact r.β0) zero_le_one fun r => by rw [mul_one, one_mul]; exact r.β_h
  have h4 := (mo_poly_diff (hp k)).mono (ε := Reg.h) σ0 zero_le_one fun r => by rw [one_mul]; exact r.σh
  refine (((h1.add (h2.cmul (1/3))).sub (h3.cmul (1/4))).add h4).dom fun r x => le_of_eq (congrArg abs ?_)
  unfold err main ev; ring

lemma norm_close (k : ℕ) : Bd (fun r => (k.factorial:ℝ)*el r.sq k - 1) Reg.h := by
  have h1 := (norm_test k).mono (ε := Reg.h) zero_le_one fun r => by
    rw [one_mul]; exact mul_le_of_le_one_right r.hp0 (r.β_h.trans r.h1)
  have h2 := (bdB.mono (ε := Reg.h) zero_le_one fun r => by rw [one_mul]; exact r.β_h).cmul (-((k:ℝ)*(k-1)/2))
  exact (h1.add h2).congr fun r => by ring

end Reg

lemma co_bound (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s, |co k s| ≤ K := by
  refine ⟨∫ x, |(hp k).eval x*phi x|, MeasureTheory.integral_nonneg fun _ => abs_nonneg _, fun s => ?_⟩
  have h1 := sign_gint (hp k) s
  have h2 := gint_poly (hp k)
  unfold GInt at h1 h2
  refine MeasureTheory.abs_integral_le_integral_abs.trans (MeasureTheory.integral_mono h1.abs h2.abs fun x => ?_)
  dsimp only
  rw [mul_assoc]; exact sign_prod_le _ _

lemma level_affine (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ r : Reg, r.h ≤ δ → ∀ s : ℝ,
    (k.factorial:ℝ)*co k s^2 - ε ≤ level (fun x => Real.sign (lin r.a x-s)) k := by
  obtain ⟨K,hK,hco⟩ := co_bound k
  obtain ⟨C,hC,h1⟩ := (Reg.close k).mean
  obtain ⟨D,hD,h2⟩ := Reg.norm_close k
  let F : ℝ := k.factorial
  have hF : 0 < F := by simp only [F]; exact_mod_cast k.factorial_pos
  obtain ⟨δ,hδ,h3⟩ := sign_poly (hp k) (ε := ε/(4*(F*K+1))) (by positivity)
  let L := 2*F*K*C+F*K^2*D
  have hL : 0 ≤ L := by positivity
  refine ⟨min δ (ε/(2*(L+1))), by positivity, fun r hr s => ?_⟩
  have hr1 := hr.trans (min_le_left _ _)
  have hr2 := hr.trans (min_le_right _ _)
  let f := fun x => Real.sign (lin r.a x-s)
  let c := F*co k s
  have hc : |c| ≤ F*K := by
    rw [abs_mul, abs_of_pos hF]; exact mul_le_mul_of_nonneg_left (hco s) hF.le
  have t := level_test f r.u k c
  change 2*c*Ex (fun x => f x*Reg.e k r x) - c^2*el r.sq k ≤ _ at t
  have b1 : |Ex (fun x => f x*Reg.e k r x) - Ex (fun x => f x*(hp k).eval (lin r.a x))| ≤ C*r.h := by
    rw [← Ex_sub]
    refine (abs_Ex_le _).trans ((Ex_mono fun x => ?_).trans (h1 r))
    rw [← mul_sub]; exact sign_prod_le _ _
  have b2 := h3 r.n r.a r.p.unit (fun i => (r.p.bound i).trans hr1) s
  change |_ - co k s| ≤ _ at b2
  have b3 := h2 r
  have b12 := (abs_sub_le _ _ _).trans (add_le_add b1 b2)
  have m1 := mul_le_mul hc b12 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at m1
  have hq : c^2/F ≤ F*K^2 := by
    rw [div_le_iff₀ hF, ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hc 2).trans_eq (by ring)
  have m2 : |c^2/F*(F*el r.sq k-1)| ≤ F*K^2*(D*r.h) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ c^2/F by positivity)]
    exact mul_le_mul hq b3 (abs_nonneg _) (by positivity)
  have hs : c^2/F*(F*el r.sq k) = c^2*el r.sq k := by field_simp
  have hc2 : c^2/F = F*co k s^2 := by simp only [c]; field_simp
  have k1 : F*K*(ε/(4*(F*K+1))) ≤ ε/4 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [mul_nonneg hF.le hK]
  have k2 : L*r.h ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_left hr2 hL).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  have m1' := (abs_le.mp m1).1
  have m2' := (abs_le.mp m2).2
  have hcc : c*co k s = F*co k s^2 := by simp only [c]; ring
  simp only [L] at k2
  change F*co k s^2 - ε ≤ _
  linarith only [t,m1',m2',hs,hc2,k1,k2,hcc]

lemma mass_level {n : ℕ} (m : ℕ) (f : Cube n → ℝ) : cMass m f = ∑ k ∈ range (m+1), level f k := by
  unfold cMass level
  rw [← sum_fiberwise_of_maps_to (t := range (m+1)) (g := fun A : Finset (Fin n) => A.card)
    (fun A hA => by simpa [Nat.lt_succ_iff] using hA)]
  refine sum_congr rfl fun k hk => sum_congr ?_ fun _ _ => rfl
  ext A
  have := mem_range.mp hk
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  omega

theorem mass_affine (m : ℕ) : ∀ {ε : ℝ}, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : Reg, r.h ≤ δ → ∀ s : ℝ,
    curve m s - ε ≤ cMass m (fun x => Real.sign (lin r.a x-s)) := by
  simp only [mass_level, curve]
  generalize m+1 = l
  induction l with
  | zero => intro ε hε; exact ⟨1, one_pos, fun r _ s => by simp [hε.le]⟩
  | succ l ih =>
    intro ε hε
    obtain ⟨δ,hδ,h1⟩ := ih (half_pos hε)
    obtain ⟨δ',hδ',h2⟩ := level_affine l (half_pos hε)
    refine ⟨min δ δ', lt_min hδ hδ', fun r hr s => ?_⟩
    rw [sum_range_succ, sum_range_succ]
    linarith [h1 r (hr.trans (min_le_left _ _)) s, h2 r (hr.trans (min_le_right _ _)) s]

#print axioms mass_affine
end
end Halfspace.Noise.Fix
