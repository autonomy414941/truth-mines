/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.RowAction
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Translated
public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm
public import TruthMines.Core.NumberTheory.Arith.Thesis.Zeta
public import TruthMines.Core.NumberTheory.Arith.Thesis.Standard
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Group.LIntegral

/-! # The adelic vector Fourier transform under matrix row actions

Recovered from the number-field mirabolic Eisenstein development. The adelic
determinant modulus and scalar center below are the canonical Core and Mathlib ones. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic
private theorem localRowScaleRight_preserves_integer {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (w : FinPlace K) (a : (Place.fin w).Completionˣ) (g : PlaceGL n (Place.fin w))
    (ha : a ∈ (Place.fin w).subgroup) (hg : g ∈ placeGLSubgroup n (Place.fin w))
    (x : FiniteVector (Fin n) w) (hx : x ∈ integerVec (Fin n) K (Place.fin w)) :
    localRowScaleRight (Place.fin w) a g x ∈ integerVec (Fin n) K (Place.fin w) := by
  rw [placeGLSubgroup, integralSubgroup_eq_matrix_units] at hg
  have ha_sub : (a : (Place.fin w).Completion) ∈ (Place.fin w).subring :=
    ((Place.mem_subgroup_subring (Place.fin w) a).mp ha).1
  apply (AddSubgroup.mem_pi _).mpr
  intro j _
  rw [localRowScaleRight_apply]
  refine (Place.fin w).subring.mul_mem ha_sub ?_
  exact (Place.fin w).subring.sum_mem fun i _ =>
    (Place.fin w).subring.mul_mem ((AddSubgroup.mem_pi _).mp hx i (Set.mem_univ _)) (hg.1 i j)

private theorem localRowScaleRight_preserves_basic {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (w : FinPlace K) (a : (Place.fin w).Completionˣ) (g : PlaceGL n (Place.fin w))
    (ha : a ∈ (Place.fin w).subgroup) (hg : g ∈ placeGLSubgroup n (Place.fin w))
    (x : FiniteVector (Fin n) w) :
    basicVec (Fin n) w (localRowScaleRight (Place.fin w) a g x) = basicVec (Fin n) w x := by
  have he : localRowScaleRight (Place.fin w) a g x ∈ integerVec (Fin n) K (Place.fin w) ↔
      x ∈ integerVec (Fin n) K (Place.fin w) := by
    constructor
    · intro hx
      have hm := localRowScaleRight_preserves_integer w a⁻¹ g⁻¹
        ((Place.fin w).subgroup.inv_mem ha) ((placeGLSubgroup n (Place.fin w)).inv_mem hg) _ hx
      rw [← localRowScaleRight_symm, ContinuousLinearEquiv.symm_apply_apply] at hm
      exact hm
    · exact localRowScaleRight_preserves_integer w a g ha hg x
  unfold basicVec
  by_cases hx : x ∈ integerVec (Fin n) K (Place.fin w)
  · rw [indicator_of_mem hx, indicator_of_mem (he.mpr hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt he.mp hx)]

/-- Global adelic row-scaling action `x ↦ t • (x ᵥ* g)` on `Fin n → Adele K`. -/
def rowScaleRight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) (x : Fin n → Adele K) : Fin n → Adele K :=
  fun j => Idele.toAdele t * (x ᵥ* g.val) j

@[simp] theorem rowScaleRight_zero {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) :
    rowScaleRight t g 0 = 0 := by
  ext j
  simp [rowScaleRight]

@[simp] theorem rowScaleRight_one_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (x : Fin n → Adele K) :
    rowScaleRight 1 1 x = x := by
  ext j
  simp [rowScaleRight]

theorem rowScaleRight_place {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) (x : Fin n → Adele K) (v : Place K) :
    (fun j : Fin n => rowScaleRight t g x j v) =
      localRowScaleRight v (t v) (adelicGLEval n v g) (fun j => x j v) := by
  funext j
  change (Adele.eval v) (Idele.toAdele t * (∑ i : Fin n, x i * g.val i j)) =
    ((t v : v.Completionˣ) : v.Completion) *
      (∑ i : Fin n, x i v * (adelicGLEval n v g).val i j)
  rw [map_mul, _root_.map_sum]
  rfl

private def archRowScaleRight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) :
    ArchVector (Fin n) K ≃L[ℝ] ArchVector (Fin n) K :=
  (LinearEquiv.piCongrRight fun w : InfinitePlace K =>
    (localRowScaleRight (Place.inf w) (t (Place.inf w))
      (adelicGLEval n (Place.inf w) g)).toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv

private def rowScaleRightTest {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) (T : RestrictedTest (Fin n) K) :
    RestrictedTest (Fin n) K where
  arch := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (archRowScaleRight t g) T.arch
  fin w := T.fin w ∘ localRowScaleRight (Place.fin w) (t (Place.fin w))
    (adelicGLEval n (Place.fin w) g)
  finite_test w := ⟨(T.finite_test w).1.comp_continuous (localRowScaleRight _ _ _).continuous,
    (T.finite_test w).2.comp_homeomorph (localRowScaleRight _ _ _).toHomeomorph⟩
  standard := by
    have hT : ∀ᶠ w : FinPlace K in cofinite, t (Place.fin w) ∈ (Place.fin w).subgroup :=
      Place.eventually_iff_fin.mp (Idele.eventually_mem t)
    have hG : ∀ᶠ w : FinPlace K in cofinite,
        adelicGLEval n (Place.fin w) g ∈ placeGLSubgroup n (Place.fin w) :=
      Place.eventually_iff_fin.mp (adelicGLToPlaces g).2
    filter_upwards [T.standard, hT, hG] with w hw ht hg
    funext x
    exact (congrFun hw _).trans (localRowScaleRight_preserves_basic w _ _ ht hg x)

private theorem rowScaleRightTest_eval {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) (T : RestrictedTest (Fin n) K) (x : Fin n → Adele K) :
    (rowScaleRightTest t g T).eval x = T.eval (rowScaleRight t g x) := by
  simp only [RestrictedTest.eval, restrictedTensor, toLocal_apply, rowScaleRightTest,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
  congr 1
  · congr 1
    funext w
    exact (rowScaleRight_place t g x (Place.inf w)).symm
  · apply finprod_congr
    intro w
    exact congrArg (T.fin w) (rowScaleRight_place t g x (Place.fin w)).symm

/-- `SchwartzBruhat (Fin n) K` is closed under right `AdelicGL n K` row-translation and
`Idele K` scaling. -/
theorem schwartzBruhat_rowScaleRight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) :
    (fun x => Φ (rowScaleRight t g x)) ∈ SchwartzBruhat (Fin n) K := by
  refine Submodule.span_induction
    (p := fun f _ => (fun x => f (rowScaleRight t g x)) ∈ SchwartzBruhat (Fin n) K)
    ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨T, rfl⟩
    have he : (fun x => T.eval (rowScaleRight t g x)) = (rowScaleRightTest t g T).eval :=
      funext fun x => (rowScaleRightTest_eval t g T x).symm
    rw [he]
    exact Submodule.subset_span ⟨_, rfl⟩
  · exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ h₁ h₂
    exact Submodule.add_mem _ h₁ h₂
  · intro c f _ hf
    exact Submodule.smul_mem _ c hf

private theorem dot_localRowScaleRight_symm {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (a : v.Completionˣ) (g : PlaceGL n v)
    (y z : Fin n → v.Completion) :
    (∑ i : Fin n, y i * (localRowScaleRight v a g).symm z i) =
      ∑ j : Fin n, localRowScaleRight v a⁻¹ (glContragredient g) y j * z j := by
  simp only [localRowScaleRight_symm, localRowScaleRight_apply, glContragredient_val,
    Matrix.vecMul, dotProduct, Matrix.transpose_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem localVecFourier_rowScaleRight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (a : v.Completionˣ) (g : PlaceGL n v)
    (f : (Fin n → v.Completion) → ℂ) (y : Fin n → v.Completion) :
    localVecFourier v (f ∘ localRowScaleRight v a g) y =
      ((localRowScaleMod v a g : ℂ))⁻¹ *
        localVecFourier v f (localRowScaleRight v a⁻¹ (glContragredient g) y) := by
  let e := (localRowScaleRight v a g).toHomeomorph.toMeasurableEquiv
  let y' := localRowScaleRight v a⁻¹ (glContragredient g) y
  let F : (Fin n → v.Completion) → ℂ := fun z => f z * v.psi (-(∑ j : Fin n, y' j * z j))
  have hpt : ∀ x : Fin n → v.Completion,
      f (localRowScaleRight v a g x) * v.psi (-(∑ i : Fin n, y i * x i)) = F (e x) := by
    intro x
    change f (localRowScaleRight v a g x) * v.psi (-(∑ i : Fin n, y i * x i)) =
      f (localRowScaleRight v a g x) * v.psi (-(∑ j : Fin n, y' j * localRowScaleRight v a g x j))
    congr 2
    congr 1
    have hx : x = (localRowScaleRight v a g).symm (localRowScaleRight v a g x) :=
      ((localRowScaleRight v a g).symm_apply_apply x).symm
    conv_lhs => rw [hx]
    exact dot_localRowScaleRight_symm v a g y (localRowScaleRight v a g x)
  calc localVecFourier v (f ∘ localRowScaleRight v a g) y
      = ∫ x, F (e x) ∂localVectorMeasure (Fin n) K v := by
        unfold localVecFourier
        exact integral_congr_ae (.of_forall hpt)
    _ = ∫ z, F z ∂((localVectorMeasure (Fin n) K v).map e) :=
        (integral_map_equiv e F).symm
    _ = ((localRowScaleMod v a g : ℂ))⁻¹ * localVecFourier v f y' := by
        have hmap : (localVectorMeasure (Fin n) K v).map e =
            ENNReal.ofReal ((localRowScaleMod v a g)⁻¹) • localVectorMeasure (Fin n) K v :=
          map_localVectorMeasure_rowScaleRight v a g
        rw [hmap, integral_smul_measure,
          ENNReal.toReal_ofReal (inv_nonneg.mpr (localRowScaleMod_pos v a g).le),
          Complex.real_smul, Complex.ofReal_inv]
        rfl

private theorem pi_nnreal_smul_aux {A : Type*} [Fintype A] {X : A → Type*}
    [∀ a, MeasurableSpace (X a)] (ν : ∀ a, Measure (X a)) [∀ a, SigmaFinite (ν a)]
    (c : A → ℝ≥0) :
    Measure.pi (fun a => c a • ν a) = (∏ a, c a) • Measure.pi ν := by
  refine Measure.pi_eq fun s _ => ?_
  change ((↑(∏ a, c a) : ℝ≥0∞) * Measure.pi ν (Set.pi Set.univ s)) =
    ∏ a, (c a : ℝ≥0∞) * ν a (s a)
  rw [Measure.pi_pi, ENNReal.ofNNReal_finsetProd, Finset.prod_mul_distrib]

private theorem archVectorFourier_rowScaleRight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K)
    (A : ArchVector (Fin n) K → ℂ) (y : ArchVector (Fin n) K) :
    archVectorFourier (Fin n) K (A ∘ archRowScaleRight t g) y =
      ((∏ w : InfinitePlace K,
          localRowScaleMod (Place.inf w) (t (Place.inf w))
            (adelicGLEval n (Place.inf w) g) : ℝ) : ℂ)⁻¹ *
        archVectorFourier (Fin n) K A
          (fun w => localRowScaleRight (Place.inf w) (t (Place.inf w))⁻¹
            (glContragredient (adelicGLEval n (Place.inf w) g)) (y w)) := by
  let e := (archRowScaleRight t g).toHomeomorph.toMeasurableEquiv
  let y' : ArchVector (Fin n) K := fun w =>
    localRowScaleRight (Place.inf w) (t (Place.inf w))⁻¹
      (glContragredient (adelicGLEval n (Place.inf w) g)) (y w)
  let F : ArchVector (Fin n) K → ℂ := fun z =>
    A z * Thesis.phase (-(∑ w : InfinitePlace K, ∑ j : Fin n,
      Place.Infinity.localTrace w (z w j * y' w j)))
  have hpt : ∀ x : ArchVector (Fin n) K,
      A (archRowScaleRight t g x) * Thesis.phase (-(∑ w : InfinitePlace K, ∑ i : Fin n,
        Place.Infinity.localTrace w (x w i * y w i))) = F (e x) := by
    intro x
    change A (archRowScaleRight t g x) * Thesis.phase (-(∑ w : InfinitePlace K, ∑ i : Fin n,
      Place.Infinity.localTrace w (x w i * y w i))) =
      A (archRowScaleRight t g x) * Thesis.phase (-(∑ w : InfinitePlace K, ∑ j : Fin n,
        Place.Infinity.localTrace w (archRowScaleRight t g x w j * y' w j)))
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    have h1 : (∑ i : Fin n, x w i * y w i) =
        ∑ i : Fin n, y w i *
          (localRowScaleRight (Place.inf w) (t (Place.inf w))
            (adelicGLEval n (Place.inf w) g)).symm (archRowScaleRight t g x w) i := by
      have hsymm : (localRowScaleRight (Place.inf w) (t (Place.inf w))
          (adelicGLEval n (Place.inf w) g)).symm (archRowScaleRight t g x w) = x w :=
        (localRowScaleRight (Place.inf w) (t (Place.inf w))
          (adelicGLEval n (Place.inf w) g)).symm_apply_apply (x w)
      rw [hsymm]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : (∑ i : Fin n, Place.Infinity.localTrace w (x w i * y w i)) =
        Place.Infinity.localTrace w (∑ i : Fin n, x w i * y w i) :=
      (_root_.map_sum (Place.Infinity.localTrace w) _ _).symm
    have h3 : (∑ j : Fin n, Place.Infinity.localTrace w
          (archRowScaleRight t g x w j * y' w j)) =
        Place.Infinity.localTrace w
          (∑ j : Fin n, y' w j * archRowScaleRight t g x w j) := by
      rw [← _root_.map_sum]
      exact congrArg (Place.Infinity.localTrace w)
        (Finset.sum_congr rfl fun j _ => mul_comm _ _)
    rw [h2, h3, h1, dot_localRowScaleRight_symm]
  have hmap : (archVectorMeasure (Fin n) K).map e =
      ENNReal.ofReal (∏ w : InfinitePlace K,
        (localRowScaleMod (Place.inf w) (t (Place.inf w))
          (adelicGLEval n (Place.inf w) g))⁻¹) • archVectorMeasure (Fin n) K := by
    let c (w : InfinitePlace K) : ℝ :=
      (localRowScaleMod (Place.inf w) (t (Place.inf w))
        (adelicGLEval n (Place.inf w) g))⁻¹
    have hc_nn : ∀ w, 0 ≤ c w := fun w => inv_nonneg.mpr (localRowScaleMod_pos _ _ _).le
    let cnn (w : InfinitePlace K) : ℝ≥0 := (c w).toNNReal
    have hsmul_eq : ∀ w : InfinitePlace K,
        (localVectorMeasure (Fin n) K (Place.inf w)).map
          (localRowScaleRight (Place.inf w) (t (Place.inf w)) (adelicGLEval n (Place.inf w) g)) =
        cnn w • localVectorMeasure (Fin n) K (Place.inf w) := by
      intro w
      rw [map_localVectorMeasure_rowScaleRight]
      refine Measure.ext fun S _ => ?_
      rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
        ENNReal.ofReal]
    have hmp := measurePreserving_pi
      (fun w : InfinitePlace K => localVectorMeasure (Fin n) K (Place.inf w))
      (fun w : InfinitePlace K => cnn w • localVectorMeasure (Fin n) K (Place.inf w))
      (f := fun w xw => localRowScaleRight (Place.inf w) (t (Place.inf w))
        (adelicGLEval n (Place.inf w) g) xw)
      (fun w => ⟨(localRowScaleRight _ _ _).continuous.measurable, hsmul_eq w⟩)
    unfold archVectorMeasure
    calc (Measure.pi fun w : InfinitePlace K => localVectorMeasure (Fin n) K (Place.inf w)).map e
        = Measure.pi (fun w : InfinitePlace K =>
            cnn w • localVectorMeasure (Fin n) K (Place.inf w)) := hmp.map_eq
      _ = (∏ w : InfinitePlace K, cnn w) •
            Measure.pi (fun w : InfinitePlace K => localVectorMeasure (Fin n) K (Place.inf w)) :=
          pi_nnreal_smul_aux _ cnn
      _ = ENNReal.ofReal (∏ w : InfinitePlace K, c w) •
            Measure.pi (fun w : InfinitePlace K => localVectorMeasure (Fin n) K (Place.inf w)) := by
          have hcoe : ((∏ w : InfinitePlace K, cnn w : ℝ≥0) : ℝ≥0∞) =
              ENNReal.ofReal (∏ w : InfinitePlace K, c w) := by
            rw [ENNReal.ofReal]
            congr 1
            apply NNReal.eq
            rw [NNReal.coe_prod, Real.coe_toNNReal _ (Finset.prod_nonneg fun w _ => hc_nn w)]
            exact Finset.prod_congr rfl fun w _ => Real.coe_toNNReal (c w) (hc_nn w)
          refine Measure.ext fun S _ => ?_
          rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
            hcoe]
  calc archVectorFourier (Fin n) K (A ∘ archRowScaleRight t g) y
      = ∫ x, F (e x) ∂archVectorMeasure (Fin n) K := by
        unfold archVectorFourier
        exact integral_congr_ae (.of_forall hpt)
    _ = ∫ z, F z ∂((archVectorMeasure (Fin n) K).map e) :=
        (integral_map_equiv e F).symm
    _ = ((∏ w : InfinitePlace K,
            localRowScaleMod (Place.inf w) (t (Place.inf w))
              (adelicGLEval n (Place.inf w) g) : ℝ) : ℂ)⁻¹ *
          archVectorFourier (Fin n) K A y' := by
        rw [hmap, integral_smul_measure,
          ENNReal.toReal_ofReal (Finset.prod_nonneg fun w _ =>
            inv_nonneg.mpr (localRowScaleMod_pos _ _ _).le),
          Complex.real_smul, Finset.prod_inv_distrib, Complex.ofReal_inv]
        rfl

private theorem finprod_localRowScaleMod {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) :
    Function.HasFiniteMulSupport
        (fun v : Place K => localRowScaleMod v (t v) (adelicGLEval n v g)) ∧
      (∏ᶠ v : Place K, localRowScaleMod v (t v) (adelicGLEval n v g)) =
        (Idele.moduleCharacter t) ^ n * (Global.determinantModulus _ _) g := by
  have ht_fin : Function.HasFiniteMulSupport
      (fun v : Place K => v.moduleCharacter (t v : v.Completion) ^ n) := by
    refine (Idele.finite_moduleCharacter t).subset fun v hv => ?_
    rw [Function.mem_mulSupport] at hv ⊢
    intro h1
    apply hv
    rw [h1, one_pow]
  have hd_fin : Function.HasFiniteMulSupport
      (fun v : Place K => v.moduleCharacter ((adelicGLDetIdele g v : v.Completionˣ) : v.Completion)) :=
    Idele.finite_moduleCharacter (adelicGLDetIdele g)
  have heq : (fun v : Place K => localRowScaleMod v (t v) (adelicGLEval n v g)) =
      fun v : Place K =>
        v.moduleCharacter (t v : v.Completion) ^ n *
          v.moduleCharacter ((adelicGLDetIdele g v : v.Completionˣ) : v.Completion) := by
    funext v
    unfold localRowScaleMod
    rw [adelicGLDetIdele_val_place]
  rw [heq]
  refine ⟨ht_fin.mul hd_fin, ?_⟩
  rw [finprod_mul_distrib ht_fin hd_fin, ← finprod_pow (Idele.finite_moduleCharacter t),
    ← Idele.moduleCharacter_def t, ← Idele.moduleCharacter_def (adelicGLDetIdele g)]
  rfl

/-- Exact global Fourier Jacobian on `SchwartzBruhat (Fin n) K` under `rowScaleRight t g`:
`(Φ ∘ rowScaleRight t g)^∧ (y) = (|t|^n |det g|)⁻¹ Φ̂(rowScaleRight t⁻¹ (glContragredient g) y)`. -/
theorem vecFourier_rowScaleRight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) :
    vecFourier (Fin n) K (fun x => Φ (rowScaleRight t g x)) =
      fun y => (((Idele.moduleCharacter t) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
        vecFourier (Fin n) K Φ (rowScaleRight t⁻¹ (glContragredient g) y) := by
  have hadd : ∀ {f₁ f₂ : (Fin n → Adele K) → ℂ},
      Integrable f₁ (dxVec (Fin n) K) → Integrable f₂ (dxVec (Fin n) K) →
      vecFourier (Fin n) K (f₁ + f₂) = vecFourier (Fin n) K f₁ + vecFourier (Fin n) K f₂ := by
    intro f₁ f₂ hf₁ hf₂
    funext y
    let p (x : Fin n → Adele K) := Adele.psi (-(∑ i, y i * x i))
    have hp : AEStronglyMeasurable p (dxVec (Fin n) K) :=
      (Adele.continuous_psi.comp ((continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_apply i)).neg)).aestronglyMeasurable
    have h₁ : Integrable (fun x => f₁ x * p x) (dxVec (Fin n) K) :=
      hf₁.mono (hf₁.1.mul hp) (.of_forall fun x => by simp [p])
    have h₂ : Integrable (fun x => f₂ x * p x) (dxVec (Fin n) K) :=
      hf₂.mono (hf₂.1.mul hp) (.of_forall fun x => by simp [p])
    change (∫ x, (f₁ x + f₂ x) * p x ∂dxVec (Fin n) K) = _
    simp only [add_mul]
    exact integral_add h₁ h₂
  have hsmul : ∀ (c : ℂ) (f : (Fin n → Adele K) → ℂ),
      vecFourier (Fin n) K (c • f) = c • vecFourier (Fin n) K f := by
    intro c f
    funext y
    simp [vecFourier, smul_eq_mul, mul_assoc, integral_const_mul]
  refine Submodule.span_induction
    (p := fun f _ =>
      vecFourier (Fin n) K (fun x => f (rowScaleRight t g x)) =
        fun y => (((Idele.moduleCharacter t) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
          vecFourier (Fin n) K f (rowScaleRight t⁻¹ (glContragredient g) y))
    ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨T, rfl⟩
    funext y
    have hev : (fun x => T.eval (rowScaleRight t g x)) = (rowScaleRightTest t g T).eval :=
      funext fun x => (rowScaleRightTest_eval t g T x).symm
    rw [hev, (rowScaleRightTest t g T).fourier_eval y]
    dsimp only [rowScaleRightTest]
    have harch_coe :
        (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (archRowScaleRight t g) T.arch) :
          ArchVector (Fin n) K → ℂ) = (⇑T.arch ∘ archRowScaleRight t g) := rfl
    rw [harch_coe, archVectorFourier_rowScaleRight]
    simp_rw [localVecFourier_rowScaleRight]
    obtain ⟨hmod_fin, hmod_eq⟩ := finprod_localRowScaleMod t g
    have hfin_inv : Function.HasFiniteMulSupport
        (fun w : FinPlace K =>
          ((localRowScaleMod (Place.fin w) (t (Place.fin w))
            (adelicGLEval n (Place.fin w) g) : ℂ))⁻¹) := by
      have h1 : ∀ᶠ w : FinPlace K in cofinite,
          localRowScaleMod (Place.fin w) (t (Place.fin w))
            (adelicGLEval n (Place.fin w) g) = 1 :=
        Place.eventually_iff_fin.mp hmod_fin
      exact h1.mono fun w hw => by simp [hw]
    have hfin_four : Function.HasFiniteMulSupport
        (fun w : FinPlace K =>
          localVecFourier (Place.fin w) (T.fin w)
            (localRowScaleRight (Place.fin w) (t (Place.fin w))⁻¹
              (glContragredient (adelicGLEval n (Place.fin w) g))
              (fun i => y i (Place.fin w)))) := by
      let y' := rowScaleRight t⁻¹ (glContragredient g) y
      have hy' : ∀ w : FinPlace K,
          localRowScaleRight (Place.fin w) (t (Place.fin w))⁻¹
            (glContragredient (adelicGLEval n (Place.fin w) g))
            (fun i => y i (Place.fin w)) = fun i => y' i (Place.fin w) := by
        intro w
        rw [← adelicGLEval_glContragredient]
        exact (rowScaleRight_place t⁻¹ (glContragredient g) y (Place.fin w)).symm
      simp_rw [hy']
      have hy'_int : ∀ᶠ w : FinPlace K in cofinite,
          (fun i => y' i (Place.fin w)) ∈ integerVec (Fin n) K (Place.fin w) :=
        Place.eventually_iff_fin.mp (toLocal (Fin n) K y').2
      filter_upwards [T.hat.standard, hy'_int] with w hw hx
      change T.hat.fin w (fun i => y' i (Place.fin w)) = 1
      rw [hw]
      exact indicator_of_mem hx _
    rw [finprod_mul_distrib hfin_inv hfin_four]
    have hmod_split :
        (((Idele.moduleCharacter t) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ =
          ((∏ w : InfinitePlace K,
              localRowScaleMod (Place.inf w) (t (Place.inf w))
                (adelicGLEval n (Place.inf w) g) : ℝ) : ℂ)⁻¹ *
            ∏ᶠ w : FinPlace K,
              ((localRowScaleMod (Place.fin w) (t (Place.fin w))
                (adelicGLEval n (Place.fin w) g) : ℂ))⁻¹ := by
      rw [← hmod_eq, Place.finprod_split hmod_fin, Complex.ofReal_mul, mul_inv]
      congr 1
      have hfin_real : Function.HasFiniteMulSupport
          (fun w : FinPlace K =>
            localRowScaleMod (Place.fin w) (t (Place.fin w))
              (adelicGLEval n (Place.fin w) g)) :=
        Place.eventually_iff_fin.mp hmod_fin
      change (Complex.ofRealHom (∏ᶠ w : FinPlace K,
        localRowScaleMod (Place.fin w) (t (Place.fin w))
          (adelicGLEval n (Place.fin w) g)))⁻¹ = _
      rw [map_finprod Complex.ofRealHom hfin_real, finprod_inv_distrib]
      rfl
    rw [hmod_split, T.fourier_eval (rowScaleRight t⁻¹ (glContragredient g) y)]
    have harch_y :
        (fun w : InfinitePlace K =>
          localRowScaleRight (Place.inf w) (t (Place.inf w))⁻¹
            (glContragredient (adelicGLEval n (Place.inf w) g))
            (fun i => y i (Place.inf w))) =
        fun w i => rowScaleRight t⁻¹ (glContragredient g) y i (Place.inf w) := by
      funext w
      rw [← adelicGLEval_glContragredient]
      exact (rowScaleRight_place t⁻¹ (glContragredient g) y (Place.inf w)).symm
    have hfin_y :
        (∏ᶠ w : FinPlace K,
          localVecFourier (Place.fin w) (T.fin w)
            (localRowScaleRight (Place.fin w) (t (Place.fin w))⁻¹
              (glContragredient (adelicGLEval n (Place.fin w) g))
              (fun i => y i (Place.fin w)))) =
        ∏ᶠ w : FinPlace K,
          localVecFourier (Place.fin w) (T.fin w)
            (fun i => rowScaleRight t⁻¹ (glContragredient g) y i (Place.fin w)) := by
      apply finprod_congr
      intro w
      congr 1
      rw [← adelicGLEval_glContragredient]
      exact (rowScaleRight_place t⁻¹ (glContragredient g) y (Place.fin w)).symm
    rw [harch_y, hfin_y]
    ring
  · funext y
    simp [vecFourier]
  · intro f₁ f₂ hf₁ hf₂ h₁ h₂
    have h₁' := schwartzBruhat_integrable (schwartzBruhat_rowScaleRight t g hf₁)
    have h₂' := schwartzBruhat_integrable (schwartzBruhat_rowScaleRight t g hf₂)
    have hadd₁ := hadd h₁' h₂'
    have hadd₂ := hadd (schwartzBruhat_integrable hf₁) (schwartzBruhat_integrable hf₂)
    funext y
    change vecFourier (Fin n) K ((fun x => f₁ (rowScaleRight t g x)) +
      (fun x => f₂ (rowScaleRight t g x))) y = _
    rw [hadd₁, Pi.add_apply, h₁, h₂, hadd₂, Pi.add_apply, mul_add]
  · intro c f _ hf
    funext y
    change vecFourier (Fin n) K (c • fun x => f (rowScaleRight t g x)) y = _
    rw [hsmul, hsmul, Pi.smul_apply, Pi.smul_apply, hf]
    dsimp only [smul_eq_mul]
    ring

end TruthMines.Core.NumberTheory.Automorphic
