import High.ElevenFactor
import High.TailBounds

/-! Projections on low degrees as coefficients in w. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

lemma walsh_ortho (A B : Finset (Fin n)) :
    Ex (fun x => walsh A x * walsh B x) = if A = B then 1 else 0 := by
  have e (x : Cube n) : walsh A x * walsh B x =
      ∏ i, ((if i ∈ A then sg (x i) else 1) * (if i ∈ B then sg (x i) else 1)) := by
    rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter]; rfl
  simp only [e]
  rw [Ex_prod fun i c => (if i ∈ A then sg c else 1) * (if i ∈ B then sg c else 1)]
  split_ifs with h
  · subst h
    refine prod_eq_one fun i _ => ?_
    by_cases h : i ∈ A <;> simp [h, sg]
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ A ↔ i ∈ B) := by
      by_contra k; push Not at k; exact h (Finset.ext k)
    refine prod_eq_zero (mem_univ i) ?_
    by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp [h1, h2, sg] at hi ⊢

/-- The projection of a real part. -/
lemma project_re (c : Finset (Fin n) → ℂ) (m : ℕ) (x : Cube n) :
    project m (fun y => (∑ A, c A * walsh A y : ℂ).re) x =
      (∑ A : Finset (Fin n) with A.card ≤ m, c A * walsh A x : ℂ).re := by
  have h (A : Finset (Fin n)) : coeff (fun y => (∑ B, c B * walsh B y : ℂ).re) A = (c A).re := by
    unfold coeff
    have e (y : Cube n) : (∑ B, c B * walsh B y : ℂ).re * walsh A y =
        ∑ B, (c B).re * (walsh B y * walsh A y) := by
      rw [Complex.re_sum, sum_mul]
      exact sum_congr rfl fun B _ => by rw [Complex.re_mul_ofReal]; ring
    simp only [e, Ex_sum, Ex_mul_left, walsh_ortho]
    simp
  rw [project, Complex.re_sum]
  exact sum_congr rfl fun A _ => by rw [h, Complex.re_mul_ofReal]

/-- A product of linear factors in w, by degree. -/
lemma prod_poly (p r : Fin n → ℂ) (w : ℂ) (x : Cube n) :
    ∏ i, (p i + w * (r i * sg (x i))) =
      ∑ A : Finset (Fin n), w ^ A.card * ((∏ i ∈ A, r i) * ∏ i ∈ Aᶜ, p i) * walsh A x := by
  have h := prod_add (fun i => w * (r i * (sg (x i) : ℂ))) p univ
  rw [powerset_univ] at h
  rw [prod_congr rfl fun i _ => add_comm (p i) _, h]
  refine sum_congr rfl fun A _ => ?_
  rw [prod_mul_distrib, prod_const, prod_mul_distrib, walsh, ← compl_eq_univ_sdiff]
  push_cast; ring

lemma term_pow (m k : ℕ) (c : ℂ) :
    Circle.term m (fun w => w ^ k * c) = if m = k then c else 0 := by
  unfold Circle.term
  have h : iteratedDeriv m (fun w : ℂ => w ^ k * c) 0 = (iteratedDeriv m (fun w : ℂ => w ^ k) 0) * c := by
    simp only [mul_comm _ c]
    exact iteratedDeriv_const_mul_field c _
  rw [h, iteratedDeriv_fun_pow_zero]
  split_ifs with hk
  · subst hk
    have : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    field_simp
  · simp

/-- The first terms of a polynomial given by degree. -/
lemma term_sum {F : ℂ → ℂ} {U : Finset (Fin n) → ℂ} (hF : ∀ w, F w = ∑ A, w ^ A.card * U A) (m : ℕ) :
    ∑ k ∈ range (m + 1), (1:ℂ) ^ k * Circle.term k F = ∑ A : Finset (Fin n) with A.card ≤ m, U A := by
  have h (k : ℕ) : Circle.term k F = ∑ A, if k = A.card then U A else 0 := by
    rw [funext hF, Circle.term, iteratedDeriv_fun_sum fun A _ => by fun_prop, sum_div]
    exact sum_congr rfl fun A _ => term_pow k A.card (U A)
  simp only [one_pow, one_mul, h]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_ite_eq']
  simp only [mem_range, Nat.lt_succ_iff]

/-- The error of a sharp projection is at most a tail of the generating function. -/
lemma edge_poly {F : Cube n → ℂ → ℂ} {c : Finset (Fin n) → ℂ}
    (hF : ∀ x w, F x w = ∑ A, w ^ A.card * (c A * walsh A x)) (m : ℕ) (μ : ℝ) (x : Cube n) :
    |project m (fun y => (F y 1).re) x - if μ ≤ (m:ℝ) then (F x 1).re else 0| ≤
      ‖Circle.tail m 1 (F x) - (if (m:ℝ) - μ < 0 then F x 1 else 0)‖ := by
  have h1 : (fun y => (F y 1).re) = fun y => (∑ A, c A * walsh A y : ℂ).re := by
    funext y; rw [hF]; simp only [one_pow, one_mul]
  have h2 : project m (fun y => (F y 1).re) x =
      (∑ A : Finset (Fin n) with A.card ≤ m, c A * walsh A x : ℂ).re := by
    rw [h1, project_re]
  rw [h2, Circle.tail, term_sum (hF x) m]
  set L := ∑ A : Finset (Fin n) with A.card ≤ m, c A * (walsh A x : ℂ)
  by_cases h : μ ≤ (m:ℝ)
  · rw [ite_eq_left h, ite_eq_right (by linarith), sub_zero, abs_sub_comm, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  · rw [ite_eq_right h, ite_eq_left (by linarith [not_le.mp h]), sub_zero, sub_sub_cancel_left, norm_neg]
    exact Complex.abs_re_le_norm _

/-- The generating function of exp(i y·X) by degree. -/
def gen (y : Fin n → ℝ) (x : Cube n) (w : ℂ) : ℂ := ∏ i, fac (y i) w (sg (x i))

def genC (y : Fin n → ℝ) (A : Finset (Fin n)) : ℂ :=
  (∏ i ∈ A, Complex.I * (sin (y i) : ℂ)) * ∏ i ∈ Aᶜ, (cos (y i) : ℂ)

lemma gen_poly (y : Fin n → ℝ) (x : Cube n) (w : ℂ) :
    gen y x w = ∑ A, w ^ A.card * (genC y A * walsh A x) := by
  have h := prod_poly (fun i => (cos (y i) : ℂ)) (fun i => Complex.I * (sin (y i) : ℂ)) w x
  unfold gen genC
  rw [prod_congr rfl fun i _ => show fac (y i) w (sg (x i)) =
    (cos (y i) : ℂ) + w * (Complex.I * (sin (y i) : ℂ) * sg (x i)) by unfold fac; push_cast; ring, h]
  exact sum_congr rfl fun A _ => by ring

lemma fac_one (y : ℝ) {X : ℝ} (hX : X = 1 ∨ X = -1) :
    fac y 1 X = Complex.exp ((X * y : ℝ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases hX with rfl | rfl <;> simp [fac] <;> ring

lemma fac_neg (y : ℝ) (w : ℂ) (X : ℝ) : fac y (-w) X = fac y w (-X) := by
  unfold fac; push_cast; ring

lemma sg_or (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

lemma gen_one (y : Fin n → ℝ) (x : Cube n) : gen y x 1 = Complex.exp ((lin y x : ℝ) * Complex.I) := by
  unfold gen
  rw [prod_congr rfl fun i _ => fac_one (y i) (sg_or (x i)), ← Complex.exp_sum, ← sum_mul,
    ← Complex.ofReal_sum]
  congr 3
  exact sum_congr rfl fun i _ => mul_comm _ _

lemma gen_neg_one (y : Fin n → ℝ) (x : Cube n) :
    gen y x (-1) = Complex.exp (-((lin y x : ℝ) * Complex.I)) := by
  unfold gen
  rw [prod_congr rfl fun i _ => (fac_neg (y i) 1 (sg (x i))).trans
    (fac_one (y i) (by rcases sg_or (x i) with h | h <;> simp [h])), ← Complex.exp_sum, ← sum_mul,
    ← Complex.ofReal_sum, ← neg_mul, ← Complex.ofReal_neg]
  congr 3
  rw [lin, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The generating function of sin(y·X). -/
def oddGen (y : Fin n → ℝ) (x : Cube n) (w : ℂ) : ℂ := (gen y x w - gen y x (-w)) / (2 * Complex.I)

lemma oddGen_poly (y : Fin n → ℝ) (x : Cube n) (w : ℂ) :
    oddGen y x w = ∑ A, w ^ A.card *
      ((genC y A * (1 - (-1) ^ A.card) / (2 * Complex.I)) * walsh A x) := by
  rw [oddGen, gen_poly, gen_poly, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun A _ => ?_
  rw [neg_pow]; ring

lemma oddGen_one (y : Fin n → ℝ) (x : Cube n) : oddGen y x 1 = (sin (lin y x) : ℂ) := by
  rw [oddGen, gen_one, gen_neg_one, Complex.ofReal_sin, Complex.sin]
  rw [neg_mul]
  field_simp
  rw [Complex.I_sq]; ring

/-- The generating function of (v·X) exp(i y·X). -/
def formGen (y v : Fin n → ℝ) (x : Cube n) (w : ℂ) : ℂ :=
  ∑ i, (v i : ℂ) * ((Complex.I * sin (y i) + w * (cos (y i) * sg (x i))) *
    ∏ j ∈ univ.erase i, fac (y j) w (sg (x j)))

def formC (y v : Fin n → ℝ) (A : Finset (Fin n)) : ℂ :=
  ∑ i, (v i : ℂ) * ((∏ j ∈ A, if j = i then (cos (y j) : ℂ) else Complex.I * sin (y j)) *
    ∏ j ∈ Aᶜ, if j = i then Complex.I * sin (y j) else (cos (y j) : ℂ))

lemma formGen_poly (y v : Fin n → ℝ) (x : Cube n) (w : ℂ) :
    formGen y v x w = ∑ A, w ^ A.card * (formC y v A * walsh A x) := by
  have h (i : Fin n) : (Complex.I * sin (y i) + w * (cos (y i) * sg (x i))) *
      ∏ j ∈ univ.erase i, fac (y j) w (sg (x j)) = ∑ A : Finset (Fin n), w ^ A.card *
        ((∏ j ∈ A, if j = i then (cos (y j) : ℂ) else Complex.I * sin (y j)) *
          ∏ j ∈ Aᶜ, if j = i then Complex.I * sin (y j) else (cos (y j) : ℂ)) * walsh A x := by
    rw [← prod_poly, ← mul_prod_erase univ _ (mem_univ i)]
    congr 1
    · simp
    · refine prod_congr rfl fun j hj => ?_
      simp only [(mem_erase.mp hj).1, ite_false, fac]
      push_cast; ring
  unfold formGen formC
  simp only [h, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun A _ => sum_congr rfl fun i _ => by ring

lemma formGen_one (y v : Fin n → ℝ) (x : Cube n) :
    formGen y v x 1 = lin v x * Complex.exp ((lin y x : ℝ) * Complex.I) := by
  have h (i : Fin n) : Complex.exp ((lin y x : ℝ) * Complex.I) =
      fac (y i) 1 (sg (x i)) * ∏ j ∈ univ.erase i, fac (y j) 1 (sg (x j)) := by
    rw [← gen_one, gen, ← mul_prod_erase univ _ (mem_univ i)]
  rw [lin, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have key : Complex.I * (sin (y i) : ℂ) + 1 * ((cos (y i) : ℂ) * (sg (x i) : ℂ)) =
      (sg (x i) : ℂ) * fac (y i) 1 (sg (x i)) := by
    have h2 : (sg (x i) : ℂ) * (sg (x i) : ℂ) = 1 := by exact_mod_cast sg_mul_self (x i)
    unfold fac; push_cast
    linear_combination (-Complex.I * Complex.sin (y i)) * h2
  rw [h i, Complex.ofReal_mul, key]; ring

#print axioms edge_poly
#print axioms oddGen_one
#print axioms formGen_one
#print axioms project_re
#print axioms prod_poly
end
end Halfspace.Noise
