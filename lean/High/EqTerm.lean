import High.Parity

/-! Linear algebra of the coefficient functional, and its value on the two
generating functions: finite products of bits and the Gaussian factor. -/
namespace Halfspace.Noise.Circle
open Real Finset MeasureTheory
noncomputable section
variable {N : ℕ}

lemma term_zero (k : ℕ) : term k (fun _ => 0) = 0 := by simp [term]

lemma term_add (k : ℕ) {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) :
    term k (fun w => F w + G w) = term k F + term k G := by
  unfold term
  rw [iteratedDeriv_fun_add hF.contDiff.contDiffAt hG.contDiff.contDiffAt, add_div]

lemma term_mul (k : ℕ) (c : ℂ) {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    term k (fun w => c * F w) = c * term k F := by
  have h := iteratedDeriv_const_smul (n := k) (x := (0:ℂ)) hF.contDiff.contDiffAt c
  unfold term
  rw [show (fun w => c * F w) = c • F from rfl, h, smul_eq_mul, mul_div_assoc]

lemma term_sum {ι : Type*} (s : Finset ι) (k : ℕ) {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ s, Differentiable ℂ (F i)) :
    term k (fun w => ∑ i ∈ s, F i w) = ∑ i ∈ s, term k (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [term_zero]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [term_add k (hF i (mem_insert_self _ _))
      (Differentiable.fun_sum fun j hj => hF j (mem_insert_of_mem hj)),
      ih fun j hj => hF j (mem_insert_of_mem hj)]

lemma term_pow (k j : ℕ) : term k (fun w => w^j) = if j = k then 1 else 0 := by
  unfold term
  rw [iteratedDeriv_fun_pow_zero]
  rcases eq_or_ne j k with rfl|h
  · simp [Nat.factorial_ne_zero]
  · simp [h, h.symm]

/-- Sum of the coefficients of odd order at most m. -/
def low (m : ℕ) (F : ℂ → ℂ) := ∑ k ∈ range (m+1) with Odd k, term k F

def oddPart (F : ℂ → ℂ) := (F 1 - F (-1))/2

lemma low_eq (m : ℕ) (F : ℂ → ℂ) : low m F = oddPart F - oddTail m F := by
  have e : low m F = ((∑ k ∈ range (m+1), 1^k * term k F) -
      ∑ k ∈ range (m+1), (-1)^k * term k F)/2 := by
    rw [low, sum_filter, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [h.neg_one_pow]; ring
    · rw [(Nat.not_odd_iff_even.mp h).neg_one_pow]; ring
  rw [e]; unfold oddPart oddTail tail; ring

lemma oddTail_eq (m : ℕ) (F : ℂ → ℂ) : oddTail m F = oddPart F - low m F := by
  rw [low_eq]; ring

lemma oddTail_add (m : ℕ) {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) :
    oddTail m (fun w => F w + G w) = oddTail m F + oddTail m G := by
  simp only [oddTail_eq, low, oddPart, term_add _ hF hG, sum_add_distrib]; ring

lemma oddTail_mul (m : ℕ) (c : ℂ) {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    oddTail m (fun w => c * F w) = c * oddTail m F := by
  simp only [oddTail_eq, low, oddPart, term_mul _ c hF, ← mul_sum]; ring

lemma oddTail_sum {ι : Type*} (s : Finset ι) (m : ℕ) {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ s, Differentiable ℂ (F i)) :
    oddTail m (fun w => ∑ i ∈ s, F i w) = ∑ i ∈ s, oddTail m (F i) := by
  simp only [oddTail_eq, low, oddPart, sum_sub_distrib, ← sum_div, term_sum s _ hF]
  rw [sum_comm]

/-- The bits: coefficient k is the sum over the sets of size k. -/
lemma term_bits (c s : Fin N → ℝ) (k : ℕ) :
    term k (fun w => ∏ i, ((c i:ℂ) + w * (s i:ℂ))) =
      ((∑ A : Finset (Fin N) with A.card = k, (∏ i ∈ A, s i) * ∏ i ∈ univ \ A, c i : ℝ) : ℂ) := by
  have e (w : ℂ) : ∏ i, ((c i:ℂ) + w * (s i:ℂ)) =
      ∑ A : Finset (Fin N), (((∏ i ∈ A, s i) * ∏ i ∈ univ \ A, c i : ℝ):ℂ) * w^A.card := by
    simp only [add_comm (Complex.ofReal (c _))]
    rw [prod_add, powerset_univ]
    refine sum_congr rfl fun A _ => ?_
    rw [prod_mul_distrib, prod_const]; push_cast; ring
  simp only [e]
  have hp (j : ℕ) : Differentiable ℂ (fun w : ℂ => w^j) := differentiable_id.pow j
  rw [term_sum (F := fun (A : Finset (Fin N)) (w : ℂ) =>
    (((∏ i ∈ A, s i) * ∏ i ∈ univ \ A, c i : ℝ):ℂ) * w^A.card) _ k (fun A _ => (hp _).const_mul _)]
  simp only [fun j c => term_mul k c (hp j), term_pow, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, Complex.ofReal_sum]

lemma term_gauss (k : ℕ) (t u : ℝ) :
    term k (B 1 1 t u) = ((exp (-t^2/2) * t^k * (exp (-u^2/2) * u^k) / k.factorial : ℝ) : ℂ) := by
  have e : B 1 1 t u = fun w => ((exp (-t^2/2) * exp (-u^2/2) : ℝ):ℂ) *
      Complex.exp (((t*u:ℝ):ℂ) * w) := by
    funext w
    rw [B, ← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [e, term_mul _ _ (by fun_prop), term, iteratedDeriv_cexp_const_mul]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  push_cast; ring

lemma arc_cont {Y : Type*} [TopologicalSpace Y] (k : ℕ) {G : Y → ℂ} {θ : Y → ℝ}
    (hG : Continuous G) (hθ : Continuous θ) : Continuous fun y => G y / z 1 (θ y) ^ k := by
  have hz : Continuous (z 1) := by unfold z; fun_prop
  have h0 (y : Y) : z 1 (θ y) ^ k ≠ 0 :=
    pow_ne_zero _ (norm_pos_iff.mp (by rw [z_norm zero_le_one]; exact one_pos))
  exact hG.div ((hz.comp hθ).pow k) h0

/-- Joint continuity gives continuity of every coefficient. -/
lemma term_cont {X : Type*} [TopologicalSpace X] (k : ℕ) {F : X → ℂ → ℂ}
    (hc : Continuous (Function.uncurry F)) (hd : ∀ x, Differentiable ℂ (F x)) :
    Continuous fun x => term k (F x) := by
  have e (x : X) : term k (F x) = (2*π:ℂ)⁻¹ * ∫ θ : ℝ in -π..π, F x (z 1 θ) / z 1 θ ^ k := by
    rw [← capture_eq one_pos k (hd x), angle one_pos]
  simp only [e]
  refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x (θ:ℝ) => F x (z 1 θ) / z 1 θ ^ k) ?_ _ _)
  have hz : Continuous (z 1) := by unfold z; fun_prop
  exact arc_cont (Y := X × ℝ) (G := fun y => F y.1 (z 1 y.2)) k
    (hc.comp (continuous_fst.prodMk (hz.comp continuous_snd))) continuous_snd

lemma oddTail_cont {X : Type*} [TopologicalSpace X] (m : ℕ) {F : X → ℂ → ℂ}
    (hc : Continuous (Function.uncurry F)) (hd : ∀ x, Differentiable ℂ (F x)) :
    Continuous fun x => oddTail m (F x) := by
  simp only [oddTail_eq, low, oddPart]
  have h (w : ℂ) : Continuous fun x => F x w := hc.comp (continuous_id.prodMk continuous_const)
  exact (((h 1).sub (h (-1))).div_const _).sub (continuous_finsetSum _ fun k _ => term_cont k hc hd)

lemma low_cont {X : Type*} [TopologicalSpace X] (m : ℕ) {F : X → ℂ → ℂ}
    (hc : Continuous (Function.uncurry F)) (hd : ∀ x, Differentiable ℂ (F x)) :
    Continuous fun x => low m (F x) :=
  continuous_finsetSum _ fun k _ => term_cont k hc hd

lemma swap_cont {H : ℝ → ℝ → ℂ} (h : Continuous (Function.uncurry H)) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, H x y = ∫ y in c..d, ∫ x in a..b, H x y := by
  apply intervalIntegral_intervalIntegral_swap
  have hK : IsCompact (Set.uIcc a b ×ˢ Set.uIcc c d) := isCompact_uIcc.prod isCompact_uIcc
  have hi : IntegrableOn (Function.uncurry H) (Set.uIcc a b ×ˢ Set.uIcc c d) :=
    h.continuousOn.integrableOn_compact hK
  exact hi.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

lemma term_angle (k : ℕ) {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    term k G = ∫ θ : ℝ in -π..π, (2*π:ℂ)⁻¹ * (G (z 1 θ) / z 1 θ ^ k) := by
  rw [← capture_eq one_pos k hG, angle one_pos, intervalIntegral.integral_const_mul]

/-- A coefficient of an average is the average of the coefficients. -/
lemma term_swap (k : ℕ) {F : ℝ → ℂ → ℂ} (hc : Continuous (Function.uncurry F))
    (hd : ∀ v, Differentiable ℂ (F v)) (hi : Differentiable ℂ fun w => ∫ v in (0:ℝ)..1, F v w) :
    term k (fun w => ∫ v in (0:ℝ)..1, F v w) = ∫ v in (0:ℝ)..1, term k (F v) := by
  have hz : Continuous (z 1) := by unfold z; fun_prop
  let H (θ v : ℝ) : ℂ := (2*π:ℂ)⁻¹ * (F v (z 1 θ) / z 1 θ ^ k)
  have hH : Continuous (Function.uncurry H) :=
    continuous_const.mul (arc_cont (Y := ℝ × ℝ) (G := fun y => F y.2 (z 1 y.1)) k
      (hc.comp (continuous_snd.prodMk (hz.comp continuous_fst))) continuous_fst)
  have h1 : term k (fun w => ∫ v in (0:ℝ)..1, F v w) = ∫ θ in -π..π, ∫ v in (0:ℝ)..1, H θ v := by
    rw [term_angle k hi]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [H, intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
  have h2 : (∫ v in (0:ℝ)..1, term k (F v)) = ∫ v in (0:ℝ)..1, ∫ θ in -π..π, H θ v :=
    intervalIntegral.integral_congr fun v _ => term_angle k (hd v)
  rw [h1, h2]
  exact swap_cont hH _ _ _ _

#print axioms term_bits
#print axioms term_swap
end
end Halfspace.Noise.Circle
