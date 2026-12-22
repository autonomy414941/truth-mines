module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Completion
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Scalar Schwinger functions in a scaling limit

The growth weight and derivative order are those of Osterwalder--Schrader II,
(2.1) and (4.1). Reflection positivity specifies a genuine Hermitian
semidefinite form; the physical test space uses the existing OS radical
completion independently of a measured realization. No Wightman
reconstruction is asserted in this module.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology ContDiff SchwartzMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
variable {I L : Type*} {l : Filter I} [l.NeBot]
variable {S : I → Family L} {F : Family L}

theorem vacuum_normalization_passes (h : PointwiseScaleConvergence S l F)
    (h0 : ∀ (w : Fin 0 → L) (f : Test 0), ∀ᶠ i in l, S i 0 w f = f 0) :
    ∀ (w : Fin 0 → L) (f : Test 0), F 0 w f = f 0 :=
  fun w f => tendsto_nhds_unique (eval_limit h 0 w f)
    (tendsto_const_nhds.congr' ((h0 w f).mono fun _ hi => hi.symm))

/-- The actual separated, connected pair of whole smeared Schwinger blocks. -/
noncomputable def separatedMoment (S : Family L)
    {n k : ℕ} (v : Fin n → L) (w : Fin k → L) (f : Test n) (g : Test k)
    (a : Euclidean4) : ℂ :=
  S (n + k) (Fin.append v w) (combineTests f (translationTest k a g)) - S n v f * S k w g

/-- All-order clustering passes with a common vanishing envelope for each
pair of tests. No exponential envelope for arbitrary Schwartz tails is
required, and no temporal-only estimate is silently used for spacetime clustering. -/
theorem clustering_passes (h : PointwiseScaleConvergence S l F)
    {n k : ℕ} (v : Fin n → L) (w : Fin k → L) (f : Test n) (g : Test k)
    (bound : Euclidean4 → ℝ)
    (hbound₀ : Tendsto bound (Filter.comap (fun a : Euclidean4 => ‖a‖) atTop) (𝓝 0))
    (hbd : ∀ a : Euclidean4, ∀ᶠ i in l, ‖separatedMoment (S i) v w f g a‖ ≤ bound a) :
    Tendsto (separatedMoment F v w f g) (Filter.comap (fun a : Euclidean4 => ‖a‖) atTop) (𝓝 0) := by
  have hFinal (a : Euclidean4) : ‖separatedMoment F v w f g a‖ ≤ bound a := by
    have hh : Tendsto (fun i => separatedMoment (S i) v w f g a) l
        (𝓝 (separatedMoment F v w f g a)) :=
      (eval_limit h (n + k) (Fin.append v w) (combineTests f (translationTest k a g))).sub
        ((eval_limit h n v f).mul (eval_limit h k w g))
    exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto _).comp hh) tendsto_const_nhds (hbd a)
  rw [Metric.tendsto_nhds]
  intro ε heps
  filter_upwards [(Metric.tendsto_nhds.mp hbound₀) ε heps] with a hε
  rw [Real.dist_eq, sub_zero] at hε
  rw [dist_eq_norm, sub_zero]
  exact (hFinal a).trans_lt ((le_abs_self _).trans_lt hε)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- A unit coordinate axis in the real spacetime coordinates of an ordered tuple. -/
noncomputable def coordinateAxis {n : ℕ} (a : Fin n × Fin 4) : Fin n → Euclidean4 :=
  Function.update 0 a.1 (EuclideanSpace.single a.2 1)

theorem norm_coordinateAxis_le {n : ℕ} (a : Fin n × Fin 4) : ‖coordinateAxis a‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  by_cases h : j = a.1
  · subst j
    simp [coordinateAxis, EuclideanSpace.single, PiLp.norm_single]
  · simp [coordinateAxis, Function.update_of_ne h]

private theorem norm_coordinateDeriv_le {n j : ℕ} (f : Test n)
    (x : Fin n → Euclidean4) (w : Fin j → Fin n × Fin 4) :
    ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) x (fun i => coordinateAxis (w i))‖ ≤
      ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) x‖ := by
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin j => (1 : ℝ))
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_coordinateAxis_le _))

/-- The polynomial weight of OS II (2.1): the square root of one plus the
sum of squares of all Euclidean coordinates, to the selected order. -/
noncomputable def osWeight {n : ℕ} (k : ℕ) (x : Fin n → Euclidean4) : ℝ :=
  Real.sqrt (1 + ∑ a : Fin n, ‖x a‖ ^ 2) ^ k

private theorem osWeight_le {n : ℕ} (k : ℕ) (x : Fin n → Euclidean4) :
    osWeight k x ≤ (1 + (n : ℝ)) ^ k * (max 1 ‖x‖) ^ k := by
  let r := max (1 : ℝ) ‖x‖
  have hr : 1 ≤ r := le_max_left _ _
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hsum : (∑ a : Fin n, ‖x a‖ ^ 2) ≤ (n : ℝ) * r ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin n, r ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x i).trans (le_max_right _ _)) _
      _ = _ := by simp [nsmul_eq_mul]
  have hR : Real.sqrt (1 + ∑ a : Fin n, ‖x a‖ ^ 2) ≤ (1 + (n : ℝ)) * r := by
    apply (Real.sqrt_le_left (mul_nonneg (by positivity) hr0)).2
    calc
      _ ≤ 1 + (n : ℝ) * r ^ 2 := add_le_add_right hsum 1
      _ ≤ (1 + (n : ℝ)) * r ^ 2 := by
        have h₁ : 1 ≤ r ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hr 2
        nlinarith
      _ ≤ ((1 + (n : ℝ)) * r) ^ 2 := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
        nlinarith
  unfold osWeight
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hR _

/-- A concrete presentation of the OS II (2.1) norm on all field tuples,
with coordinate derivatives represented by words of length up to k. For a
smooth test, the value is independent of the ordering of repeated mixed
partials. The order-zero derivative is included. -/
noncomputable def osGrowthNorm {n : ℕ} (k : ℕ) (f : Test n) : ℝ :=
  sSup {r : ℝ | ∃ (j : ℕ), j ≤ k ∧ ∃ (x : Fin n → Euclidean4)
    (w : Fin j → Fin n × Fin 4), r =
      osWeight k x * ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) x
        (fun i => coordinateAxis (w i))‖}

private theorem osGrowthValues_bdd {n : ℕ} (k : ℕ) (f : Test n) :
    BddAbove {r : ℝ | ∃ (j : ℕ), j ≤ k ∧ ∃ (x : Fin n → Euclidean4)
      (w : Fin j → Fin n × Fin 4), r =
        osWeight k x * ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) x
          (fun i => coordinateAxis (w i))‖} := by
  let M (j : ℕ) := (1 + (n : ℝ)) ^ k *
    (SchwartzMap.seminorm ℂ 0 j f + SchwartzMap.seminorm ℂ k j f)
  refine ⟨∑ j ∈ Finset.range (k + 1), M j, ?_⟩
  rintro r ⟨j, hj, x, w, rfl⟩
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => by positivity : ∀ a ∈ Finset.range (k + 1), 0 ≤ M a)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have hw : 0 ≤ osWeight k x := pow_nonneg (Real.sqrt_nonneg _) _
  refine (mul_le_mul_of_nonneg_left (norm_coordinateDeriv_le f x w) hw).trans ?_
  refine (mul_le_mul_of_nonneg_right (osWeight_le k x) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  dsimp only [M]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hx : ‖x‖ ≤ 1
  · rw [max_eq_left hx, one_pow, one_mul]
    exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f j x).trans
      (le_add_of_nonneg_right (apply_nonneg _ _))
  · rw [max_eq_right (le_of_not_ge hx)]
    exact (SchwartzMap.le_seminorm ℂ k j f x).trans
      (le_add_of_nonneg_left (apply_nonneg _ _))

theorem osGrowthNorm_ge_weightedDerivative {n j k : ℕ} (f : Test n)
    (hj : j ≤ k) (x : Fin n → Euclidean4) (w : Fin j → Fin n × Fin 4) :
    osWeight k x * ‖iteratedFDeriv ℝ j (f : (Fin n → Euclidean4) → ℂ) x
      (fun i => coordinateAxis (w i))‖ ≤ osGrowthNorm k f :=
  le_csSup (osGrowthValues_bdd k f) ⟨j, hj, x, w, rfl⟩

theorem exact_os75_growth_passes {I L : Type*} {l : Filter I} [l.NeBot]
    {S : I → Family L} {F : Family L} (h : PointwiseScaleConvergence S l F)
    (s : ℕ) (A b : ℝ)
    (hbd : ∀ n w (f : Test n), ∀ᶠ i in l, ‖S i n w f‖ ≤
      A * (n.factorial : ℝ) ^ b * osGrowthNorm (n * s) f) :
    ∀ n w (f : Test n), ‖F n w f‖ ≤
      A * (n.factorial : ℝ) ^ b * osGrowthNorm (n * s) f := by
  intro n w f
  exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto _).comp (eval_limit h n w f))
    tendsto_const_nhds (hbd n w f)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- One genuine ordered positive-time scalar Schwinger test, at arbitrary arity. -/
structure PositiveWord (L : Type*) where
  degree : ℕ
  labels : Fin degree → L
  test : Test degree
  future : PositiveOrdered test

/-- Finite formal sums of such test generators. Linearity relations among
tests are annihilated by the physical form and hence by OS quantization. -/
abbrev TestPolynomial (L : Type*) := PositiveWord L →₀ ℂ

noncomputable def realizePolynomial {L V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : PositiveWord L → V) : TestPolynomial L →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ v

theorem realizePolynomial_single {L V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : PositiveWord L → V) (x : PositiveWord L) (a : ℂ) :
    realizePolynomial v (Finsupp.single x a) = a • v x :=
  Finsupp.linearCombination_single ℂ a x

noncomputable def schwingerKernel {L : Type*} (F : Family L)
    (x y : PositiveWord L) : ℂ :=
  F (x.degree + y.degree) (Fin.append x.labels y.labels) (reflectedTestPair timeFlip x.test y.test)

/-- The Schwinger form is conjugate linear in its first test polynomial and
linear in the second. Its entries are actual reflected Schwartz products. -/
noncomputable def schwingerPair {L : Type*} (F : Family L) (p q : TestPolynomial L) : ℂ :=
  star (realizePolynomial (fun x => star (realizePolynomial (schwingerKernel F x) q)) p)

theorem schwingerPair_eq_sum {L : Type*} (F : Family L) (p q : TestPolynomial L) :
    schwingerPair F p q =
      p.sum (fun x a => q.sum (fun y b => star a * b * schwingerKernel F x y)) := by
  classical
  simp only [schwingerPair, realizePolynomial, Finsupp.linearCombination_apply,
    Finsupp.sum, smul_eq_mul, star_sum, star_mul, star_star, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ring

/-- OS reflection positivity on the full positive-time test algebra.
Hermiticity is explicit: nonnegativity of real parts alone would not
exclude a nonreal diagonal, such as 1+i. -/
structure ReflectionPositiveSchwinger {L : Type*} (F : Family L) : Prop where
  hermitian : ∀ p q : TestPolynomial L, star (schwingerPair F q p) = schwingerPair F p q
  nonnegative : ∀ p : TestPolynomial L, 0 ≤ (schwingerPair F p p).re

theorem ReflectionPositiveSchwinger.real_diagonal {L : Type*} {F : Family L}
    (h : ReflectionPositiveSchwinger F) (p : TestPolynomial L) :
    (schwingerPair F p p).im = 0 := by
  have he := congrArg Complex.im (h.hermitian p p)
  rw [Complex.star_def, Complex.conj_im] at he
  linarith

theorem schwingerKernel_tendsto {I L : Type*} {l : Filter I}
    {S : I → Family L} {F : Family L} (h : PointwiseScaleConvergence S l F)
    (x y : PositiveWord L) :
    Tendsto (fun i => schwingerKernel (S i) x y) l (𝓝 (schwingerKernel F x y)) :=
  eval_limit h _ _ _

theorem schwingerPair_tendsto {I L : Type*} {l : Filter I}
    {S : I → Family L} {F : Family L} (h : PointwiseScaleConvergence S l F)
    (p q : TestPolynomial L) :
    Tendsto (fun i => schwingerPair (S i) p q) l (𝓝 (schwingerPair F p q)) := by
  simp only [schwingerPair_eq_sum, Finsupp.sum]
  apply tendsto_finsetSum
  intro x hx
  apply tendsto_finsetSum
  intro y hy
  exact tendsto_const_nhds.mul (schwingerKernel_tendsto h x y)

/-- Evaluation of a polynomial pairing on a Hilbert realization. -/
theorem realizePolynomial_inner_sum {L H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : PositiveWord L → H) (p q : TestPolynomial L) :
    inner ℂ (realizePolynomial v p) (realizePolynomial v q) =
      p.sum (fun x a => q.sum (fun y b => star a * b * inner ℂ (v x) (v y))) := by
  classical
  simp only [realizePolynomial, Finsupp.linearCombination_apply, Finsupp.sum,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm (s := q.support) (t := p.support)]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  change q y * (star (p x) * inner ℂ (v x) (v y)) = star (p x) * q y * inner ℂ (v x) (v y)
  ring

/-- Agreement on all single Schwartz words extends to the complete
finite-sum form, not just to diagonals of selected single channels. -/
theorem schwingerPair_eq_inner {L H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : Family L} (v : PositiveWord L → H)
    (h : ∀ x y, schwingerKernel F x y = inner ℂ (v x) (v y))
    (p q : TestPolynomial L) :
    schwingerPair F p q = inner ℂ (realizePolynomial v p) (realizePolynomial v q) := by
  simp only [schwingerPair_eq_sum, realizePolynomial_inner_sum, h]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open UniformSpace
open scoped NNReal

/-- Translate the test (rather than its argument) in the future time direction. -/
noncomputable def timeVector (t : ℝ) : Euclidean4 := EuclideanSpace.single 0 t

@[simp] theorem timeVector_time (t : ℝ) : timeVector t 0 = t := by
  simp [timeVector, EuclideanSpace.single]

theorem translationTest_future {n : ℕ} (t : ℝ≥0) {f : Test n} (hf : PositiveOrdered f) :
    PositiveOrdered (translationTest n (-timeVector t) f) := by
  let σ : (Fin n → Euclidean4) ≃ₜ (Fin n → Euclidean4) :=
    Homeomorph.addRight (fun _ : Fin n => -timeVector t)
  have he : (translationTest n (-timeVector t) f : (Fin n → Euclidean4) → ℂ) =
      (f : (Fin n → Euclidean4) → ℂ) ∘ σ := by
    funext x
    exact translationTest_apply n (-timeVector t) f x
  intro x hx
  rw [he, tsupport_comp_eq_preimage] at hx
  have hc := hf (σ x) hx
  have ht (j : Fin n) : (σ x j) 0 = (x j) 0 - (t : ℝ) := by
    change (x j + -timeVector t) 0 = _
    simp [sub_eq_add_neg]
  refine ⟨fun j => ?_, fun j k hjk => ?_⟩
  · have hh := hc.1 j
    rw [ht j] at hh
    exact lt_of_le_of_lt t.property (sub_pos.mp hh)
  · have hh := hc.2 hjk
    change (σ x j) 0 < (σ x k) 0 at hh
    rw [ht j, ht k] at hh
    change (x j) 0 < (x k) 0
    linarith

noncomputable def advanceWord {L : Type*} (t : ℝ≥0) (f : PositiveWord L) : PositiveWord L where
  degree := f.degree
  labels := f.labels
  test := translationTest f.degree (-timeVector t) f.test
  future := translationTest_future t f.future

/-- The scalar one on the empty tuple. -/
noncomputable def vacuumTest : Test 0 where
  toFun := fun _ => 1
  smooth' := contDiff_const
  decay' k j := by
    let z : Fin 0 → Euclidean4 := 0
    refine ⟨‖z‖ ^ k * ‖iteratedFDeriv ℝ j (fun _ : Fin 0 → Euclidean4 => (1 : ℂ)) z‖, ?_⟩
    intro x
    rw [Subsingleton.elim x z]

@[simp] theorem vacuumTest_apply (x : Fin 0 → Euclidean4) : vacuumTest x = 1 := rfl

noncomputable def vacuumWord (L : Type*) : PositiveWord L where
  degree := 0
  labels := Fin.elim0
  test := vacuumTest
  future := fun _ _ => ⟨fun j => Fin.elim0 j, fun {j} => Fin.elim0 j⟩

theorem vacuumKernel_of_normalization {L : Type*} (F : Family L)
    (h : ∀ (w : Fin 0 → L) (f : Test 0), F 0 w f = f 0) :
    schwingerKernel F (vacuumWord L) (vacuumWord L) = 1 := by
  simp only [schwingerKernel, vacuumWord]
  exact (h (Fin.append (m := 0) (n := 0) Fin.elim0 Fin.elim0)
    (reflectedTestPair timeFlip vacuumTest vacuumTest)).trans (by
      exact (reflectedTestPair_apply timeFlip vacuumTest vacuumTest
        (0 : Fin (0 + 0) → Euclidean4)).trans (by simp))

theorem advanceWord_vacuum {L : Type*} (t : ℝ≥0) : advanceWord t (vacuumWord L) = vacuumWord L := by
  have ht : translationTest 0 (-timeVector t) vacuumTest = vacuumTest := by
    ext x
    simp
  have hh (f g : Test 0) (hf : PositiveOrdered f) (hg : PositiveOrdered g) (he : f = g) :
      (PositiveWord.mk 0 (Fin.elim0 : Fin 0 → L) f hf) = PositiveWord.mk 0 Fin.elim0 g hg := by
    subst g
    rfl
  exact hh _ _ _ _ ht

theorem realizePolynomial_map {L V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (A : V →ₗ[ℂ] W) (v : PositiveWord L → V) (p : TestPolynomial L) :
    A (realizePolynomial v p) = realizePolynomial (fun x => A (v x)) p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single x a => rw [realizePolynomial_single, realizePolynomial_single, map_smul]

noncomputable def advancePolynomial {L : Type*} (t : ℝ≥0) :
    TestPolynomial L →ₗ[ℂ] TestPolynomial L :=
  realizePolynomial (fun x => Finsupp.single (advanceWord t x) 1)

theorem realizePolynomial_advance {L V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : PositiveWord L → V) (t : ℝ≥0) (p : TestPolynomial L) :
    realizePolynomial v (advancePolynomial t p) =
      realizePolynomial (fun x => v (advanceWord t x)) p := by
  rw [advancePolynomial, realizePolynomial_map]
  simp_rw [realizePolynomial_single, one_smul]

/-- The canonical Schwinger form does not require a measured realization.
Use `FormDomain.PhysicalHilbert` for the completed radical quotient. -/
@[instance_reducible] noncomputable def schwingerForm {L : Type*} (F : Family L)
    (h : ReflectionPositiveSchwinger F) : PreInnerProductSpace.Core ℂ (TestPolynomial L) where
  inner := schwingerPair F
  conj_inner_symm p q := h.hermitian p q
  re_inner_nonneg p := h.nonnegative p
  add_left p q r := by
    simp only [schwingerPair, map_add, star_add]
  smul_left p q c := by
    simp only [schwingerPair, map_smul, smul_eq_mul, star_mul]
    change star (realizePolynomial (fun x => star (realizePolynomial (schwingerKernel F x) q)) p) *
      star c = star c * _
    ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

theorem realized_Gram_limit {I L H : Type*} {l : Filter I}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {G : I → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    (p : ∀ i, PositiveWord L → G i) (q : PositiveWord L → H)
    (hc : ∀ x y, Tendsto (fun i => inner ℂ (p i x) (p i y)) l (𝓝 (inner ℂ (q x) (q y))))
    (x y : TestPolynomial L) :
    Tendsto (fun i => inner ℂ (realizePolynomial (p i) x) (realizePolynomial (p i) y)) l
      (𝓝 (inner ℂ (realizePolynomial q x) (realizePolynomial q y))) := by
  simp_rw [realizePolynomial_inner_sum, Finsupp.sum]
  apply tendsto_finsetSum
  intro x hx
  apply tendsto_finsetSum
  intro y hy
  exact tendsto_const_nhds.mul (hc x y)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- Genuine scalar Euclidean Schwinger data, with the OS II growth bound.
These conditions do not assert Wightman reconstruction in Lean. For several
scalar labels the same distributions are tested after simultaneously
permuting the labels and the spacetime slots. -/
structure ScalarOsterwalderSchrader {L : Type*} (F : Family L) : Prop where
  normalized : ∀ (w : Fin 0 → L) (f : Test 0), F 0 w f = f 0
  linear_growth : ∃ (s : ℕ) (A b : ℝ), 0 < s ∧ 0 < A ∧ 0 ≤ b ∧
    ∀ n w (f : Test n), ‖F n w f‖ ≤ A * (n.factorial : ℝ) ^ b * osGrowthNorm (n * s) f
  translations : ∀ n (w : Fin n → L) (f : Test n) (a : Euclidean4),
    F n w f = F n w (translationTest n a f)
  rotations : ∀ n (w : Fin n → L) (f : Test n) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4),
    LinearMap.det R.toLinearEquiv.toLinearMap = 1 → F n w f = F n w (rotateTest n R f)
  reflected : ReflectionPositiveSchwinger F
  permutations : ∀ n (w : Fin n → L) (f : Test n) (p : Equiv.Perm (Fin n)),
    F n w f = F n (w ∘ p) (permutationTest n p f)
  clustering : ∀ {n k : ℕ} (v : Fin n → L) (w : Fin k → L) (f : Test n) (g : Test k),
    Tendsto (separatedMoment F v w f g) (Filter.comap (fun a : Euclidean4 => ‖a‖) atTop) (𝓝 0)

/-- Exact uniform estimates and asymptotically restored symmetries of the
cutoffs. Pointwise distributional convergence itself is not asserted to
provide these estimates, nontriviality, or a limiting law. -/
structure ScalarSchwingerScaleEstimates {I L : Type*} (l : Filter I)
    (S : I → Family L) : Prop where
  normalized : ∀ (w : Fin 0 → L) (f : Test 0), ∀ᶠ i in l, S i 0 w f = f 0
  linear_growth : ∃ (s : ℕ) (A b : ℝ), 0 < s ∧ 0 < A ∧ 0 ≤ b ∧
    ∀ n w (f : Test n), ∀ᶠ i in l, ‖S i n w f‖ ≤
      A * (n.factorial : ℝ) ^ b * osGrowthNorm (n * s) f
  translations : ∀ n (w : Fin n → L) (f : Test n) (a : Euclidean4),
    Tendsto (fun i => S i n w f - S i n w (translationTest n a f)) l (𝓝 0)
  rotations : ∀ n (w : Fin n → L) (f : Test n) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4),
    LinearMap.det R.toLinearEquiv.toLinearMap = 1 →
      Tendsto (fun i => S i n w f - S i n w (rotateTest n R f)) l (𝓝 0)
  permutations : ∀ n (w : Fin n → L) (f : Test n) (p : Equiv.Perm (Fin n)),
    ∀ᶠ i in l, S i n w f = S i n (w ∘ p) (permutationTest n p f)
  clustering : ∀ {n k : ℕ} (v : Fin n → L) (w : Fin k → L) (f : Test n) (g : Test k),
    ∃ bound : Euclidean4 → ℝ,
      Tendsto bound (Filter.comap (fun a : Euclidean4 => ‖a‖) atTop) (𝓝 0) ∧
      ∀ a : Euclidean4, ∀ᶠ i in l, ‖separatedMoment (S i) v w f g a‖ ≤ bound a

/-- Full scalar Schwinger axioms on the limiting distributions. Reflection
positivity is supplied independently by the actual reflected lattice tests. -/
theorem scalar_OS_of_scale_estimates {I L : Type*} {l : Filter I} [l.NeBot]
    {S : I → Family L} {F : Family L} (hlim : PointwiseScaleConvergence S l F)
    (h : ScalarSchwingerScaleEstimates l S) (hpos : ReflectionPositiveSchwinger F) :
    ScalarOsterwalderSchrader F where
  normalized := vacuum_normalization_passes hlim h.normalized
  linear_growth := by
    obtain ⟨s, A, b, hs, hA, hb, hbd⟩ := h.linear_growth
    exact ⟨s, A, b, hs, hA, hb, exact_os75_growth_passes hlim s A b hbd⟩
  translations := translation_recovery hlim h.translations
  rotations := fun n w f R hR => symmetry_defect_passes hlim w w f _
    (h.rotations n w f R hR)
  reflected := hpos
  permutations := manifestPermutation_passes hlim h.permutations
  clustering := by
    intro n k v w f g
    obtain ⟨bound, h₀, hbd⟩ := h.clustering v w f g
    exact clustering_passes hlim v w f g bound h₀ hbd

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {L H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {F : Family L} (hp : ReflectionPositiveSchwinger F) (v : PositiveWord L → H)
variable (h : ∀ x y, schwingerKernel F x y = inner ℂ (v x) (v y))

/-- Isometric realization of the genuine Schwinger semidefinite form. -/
noncomputable def schwingerDomainIsometry : FormDomain (schwingerForm F hp) →ₗᵢ[ℂ] H where
  toLinearMap := realizePolynomial v
  norm_map' x := by
    let p : TestPolynomial L := x
    have hx := inner_self_eq_norm_sq (𝕜 := ℂ) x
    change (schwingerPair F p p).re = ‖x‖ ^ 2 at hx
    rw [schwingerPair_eq_inner v h] at hx
    have hq := inner_self_eq_norm_sq (𝕜 := ℂ) (realizePolynomial v p)
    change (inner ℂ (realizePolynomial v p) (realizePolynomial v p)).re = _ at hq
    change ‖realizePolynomial v p‖ = ‖x‖
    nlinarith [norm_nonneg x, norm_nonneg (realizePolynomial v p)]

variable [CompleteSpace H]

noncomputable def schwingerEmbedding :
    FormDomain.PhysicalHilbert (schwingerForm F hp) →ₗᵢ[ℂ] H :=
  (schwingerDomainIsometry hp v h).fromCompletion

theorem schwingerEmbedding_q (p : TestPolynomial L) :
    schwingerEmbedding hp v h (FormDomain.quantize (schwingerForm F hp) p) =
      realizePolynomial v p :=
  LinearIsometry.fromCompletion_apply_coe _ (show FormDomain (schwingerForm F hp) from p)

/-- If the sampled Schwinger polynomials are dense, their OS completion
is the entire measured physical Hilbert space, not a selected cyclic subspace. -/
noncomputable def schwingerCompletionEquiv (hDense : DenseRange (realizePolynomial v)) :
    FormDomain.PhysicalHilbert (schwingerForm F hp) ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (schwingerEmbedding hp v h) (by
    have hClosed := (schwingerEmbedding hp v h).isometry.isClosedEmbedding.isClosed_range
    have hs : Set.range (realizePolynomial v) ⊆ Set.range (schwingerEmbedding hp v h) := by
      rintro x ⟨p, rfl⟩
      exact ⟨FormDomain.quantize (schwingerForm F hp) p, schwingerEmbedding_q hp v h p⟩
    have hd := Dense.mono hs hDense
    intro x
    have hx := hd x
    rwa [hClosed.closure_eq] at hx)

theorem schwingerCompletionEquiv_q (hDense : DenseRange (realizePolynomial v)) (p : TestPolynomial L) :
    schwingerCompletionEquiv hp v h hDense (FormDomain.quantize (schwingerForm F hp) p) =
      realizePolynomial v p :=
  schwingerEmbedding_q hp v h p

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
