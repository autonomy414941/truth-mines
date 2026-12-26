-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Poisson
public import TruthMines.Core.NumberTheory.Automorphic.AdelicGroup.RestrictedProduct

/-! # Adelic left and right translates in matrix Poisson summation

The genuine adelic general linear group acts on the full Schwartz–Bruhat
class. At almost every finite place both translating matrices are in the
existing integral group, so the standard matrix test remains unchanged.
-/

@[expose] public section

open Filter MeasureTheory NumberField Set Matrix
open TruthMines.Core.NumberTheory.Arith
open scoped Classical ENNReal RestrictedProduct SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

private abbrev uncurryEntries (F : Type*) [Field F] :
    (Fin n × Fin n → F) ≃ₗ[F] Matrix (Fin n) (Fin n) F :=
  (LinearEquiv.curry F F (Fin n) (Fin n)).trans (Matrix.ofLinearEquiv F)

private def localTranslate (v : Place K) (g h : PlaceGL n v) :
    (Fin n × Fin n → v.Completion) ≃L[v.Completion]
      (Fin n × Fin n → v.Completion) :=
  let e := uncurryEntries (n := n) v.Completion
  let l := (g⁻¹).mulLeftLinearEquiv v.Completion (Matrix (Fin n) (Fin n) v.Completion)
  let r := h.mulRightLinearEquiv v.Completion
  (((e.trans l).trans r).trans e.symm).toContinuousLinearEquiv

private lemma localTranslate_apply (v : Place K) (g h : PlaceGL n v)
    (z : Fin n × Fin n → v.Completion) (p : Fin n × Fin n) :
    localTranslate v g h z p = ((g⁻¹ : PlaceGL n v).val *
      uncurryEntries v.Completion z * h.val) p.1 p.2 := rfl

private lemma localTranslate_inv (v : Place K) (g h : PlaceGL n v) (z : Fin n × Fin n → v.Completion) :
    localTranslate v g⁻¹ h⁻¹ (localTranslate v g h z) = z := by
  ext p
  simp only [localTranslate_apply, inv_inv]
  let A := uncurryEntries v.Completion z
  have hm : g.val * ((g⁻¹ : PlaceGL n v).val * A * h.val) * (h⁻¹ : PlaceGL n v).val = A := by
    calc
      _ = (g.val * (g⁻¹ : PlaceGL n v).val) * A * (h.val * (h⁻¹ : PlaceGL n v).val) := by
        simp only [mul_assoc]
      _ = A := by rw [Units.mul_inv g, Units.mul_inv h, one_mul, mul_one]
  exact congrArg (fun X : Matrix (Fin n) (Fin n) v.Completion => X p.1 p.2) hm

private lemma localTranslate_integer (w : FinPlace K) (g h : PlaceGL n (Place.fin w))
    (hg : g ∈ placeGLSubgroup n (Place.fin w)) (hh : h ∈ placeGLSubgroup n (Place.fin w))
    (x : FiniteVector (Fin n × Fin n) w)
    (hx : x ∈ integerVec (Fin n × Fin n) K (Place.fin w)) :
    localTranslate (Place.fin w) g h x ∈ integerVec (Fin n × Fin n) K (Place.fin w) := by
  rw [placeGLSubgroup, integralSubgroup_eq_matrix_units] at hg hh
  have hx' : uncurryEntries (Place.fin w).Completion x ∈ (Place.fin w).subring.matrix :=
    fun i j => (AddSubgroup.mem_pi _).mp hx (i,j) (Set.mem_univ _)
  have hm := (Place.fin w).subring.matrix.mul_mem
    ((Place.fin w).subring.matrix.mul_mem hg.2 hx') hh.1
  apply (AddSubgroup.mem_pi _).mpr
  intro p _
  rw [localTranslate_apply]
  exact hm p.1 p.2

private lemma translate_preserves_basic (w : FinPlace K) (g h : PlaceGL n (Place.fin w))
    (hg : g ∈ placeGLSubgroup n (Place.fin w)) (hh : h ∈ placeGLSubgroup n (Place.fin w))
    (x : FiniteVector (Fin n × Fin n) w) :
    basicVec (Fin n × Fin n) w (localTranslate (Place.fin w) g h x) =
      basicVec (Fin n × Fin n) w x := by
  have he : localTranslate (Place.fin w) g h x ∈ integerVec (Fin n × Fin n) K (Place.fin w) ↔
      x ∈ integerVec (Fin n × Fin n) K (Place.fin w) := by
    constructor
    · intro hx
      have hm := localTranslate_integer w g⁻¹ h⁻¹
        ((placeGLSubgroup n (Place.fin w)).inv_mem hg)
        ((placeGLSubgroup n (Place.fin w)).inv_mem hh) _ hx
      rwa [localTranslate_inv] at hm
    · exact localTranslate_integer w g h hg hh x
  unfold basicVec
  by_cases hx : x ∈ integerVec (Fin n × Fin n) K (Place.fin w)
  · rw [indicator_of_mem hx, indicator_of_mem (he.mpr hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt he.mp hx)]

/-- The usual bi-translate, using the true general linear group over the adele ring. -/
def matrixTranslate (g h : AdelicGL n K) (X : MatrixAdeles n K) : MatrixAdeles n K :=
  (g⁻¹ : AdelicGL n K).val * X * h.val

@[no_expose] def archTranslate (g h : AdelicGL n K) :
    ArchVector (Fin n × Fin n) K ≃L[ℝ] ArchVector (Fin n × Fin n) K :=
  (LinearEquiv.piCongrRight fun w : InfinitePlace K =>
    (localTranslate (Place.inf w) (adelicGLEval n (Place.inf w) g)
      (adelicGLEval n (Place.inf w) h)).toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv

theorem archTranslate_apply (g h : AdelicGL n K)
    (x : ArchVector (Fin n × Fin n) K) (w : InfinitePlace K) (p : Fin n × Fin n) :
    archTranslate g h x w p = ((adelicGLEval n (Place.inf w) g⁻¹).val *
      Matrix.of (fun i j => x w (i,j)) *
      (adelicGLEval n (Place.inf w) h).val) p.1 p.2 := by
  change localTranslate (Place.inf w) (adelicGLEval n (Place.inf w) g)
    (adelicGLEval n (Place.inf w) h) (x w) p = _
  rw [localTranslate_apply,map_inv]
  rfl

theorem archTranslate_symm (g h : AdelicGL n K) :
    (archTranslate g h).symm=archTranslate g⁻¹ h⁻¹ := by
  ext x w p
  change ((archTranslate g h).symm x) w p = localTranslate _ _ _ (x w) p
  have he := localTranslate_inv (Place.inf w) (adelicGLEval n (Place.inf w) g)
    (adelicGLEval n (Place.inf w) h) (((archTranslate g h).symm x) w)
  have hx : localTranslate (Place.inf w) (adelicGLEval n (Place.inf w) g)
    (adelicGLEval n (Place.inf w) h) (((archTranslate g h).symm x) w) = x w := by
    exact congrFun ((archTranslate g h).apply_symm_apply x) w
  rw [hx,←map_inv,←map_inv] at he
  exact (congrFun he p).symm

theorem continuous_archTranslate :
    Continuous (fun z : AdelicGL n K × AdelicGL n K =>
      (archTranslate z.1 z.2).toContinuousLinearMap) := by
  apply continuous_clm_apply.mpr
  intro x
  apply continuous_pi
  intro w
  apply continuous_pi
  intro p
  simp only [ContinuousLinearEquiv.coe_coe,archTranslate_apply]
  have hg : Continuous (adelicGLEval n (Place.inf w) : AdelicGL n K → PlaceGL n (Place.inf w)) :=
    (RestrictedProduct.continuous_eval (Place.inf w)).comp
      (adelicGLRestrictedProductEquiv n K).continuous
  exact (((Units.continuous_val.comp (hg.comp continuous_fst.inv)).mul continuous_const).mul
    (Units.continuous_val.comp (hg.comp continuous_snd))).matrix_elem p.1 p.2

private def translateTest (g h : AdelicGL n K) (T : RestrictedTest (Fin n × Fin n) K) :
    RestrictedTest (Fin n × Fin n) K where
  arch := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (archTranslate g h) T.arch
  fin w := T.fin w ∘ localTranslate (Place.fin w) (adelicGLEval n (Place.fin w) g)
    (adelicGLEval n (Place.fin w) h)
  finite_test w := ⟨(T.finite_test w).1.comp_continuous (localTranslate _ _ _).continuous,
    (T.finite_test w).2.comp_homeomorph (localTranslate _ _ _).toHomeomorph⟩
  standard := by
    have hG : ∀ᶠ w : FinPlace K in cofinite, adelicGLEval n (Place.fin w) g ∈
        placeGLSubgroup n (Place.fin w) := Place.eventually_iff_fin.mp (adelicGLToPlaces g).2
    have hH : ∀ᶠ w : FinPlace K in cofinite, adelicGLEval n (Place.fin w) h ∈
        placeGLSubgroup n (Place.fin w) := Place.eventually_iff_fin.mp (adelicGLToPlaces h).2
    filter_upwards [T.standard,hG,hH] with w hw hg hh
    funext x
    exact (congrFun hw _).trans (translate_preserves_basic w _ _ hg hh x)

private lemma translate_place (g h : AdelicGL n K) (X : MatrixAdeles n K) (v : Place K) :
    (fun p : Fin n × Fin n => matrixTranslate g h X p.1 p.2 v) =
      localTranslate v (adelicGLEval n v g) (adelicGLEval n v h)
        (fun p : Fin n × Fin n => X p.1 p.2 v) := by
  funext p
  simp only [matrixTranslate, localTranslate_apply, ← map_inv]
  let e := Adele.eval v
  have hm : ((g⁻¹ : AdelicGL n K).val * X * h.val).map e =
      ((g⁻¹ : AdelicGL n K).val.map e * X.map e * h.val.map e) := by
    rw [Matrix.map_mul, Matrix.map_mul]
  exact congrArg (fun A : Matrix (Fin n) (Fin n) v.Completion => A p.1 p.2) hm

private lemma translate_eval (g h : AdelicGL n K) (T : RestrictedTest (Fin n × Fin n) K)
    (X : MatrixAdeles n K) :
    (translateTest g h T).eval (matrixEntries n K X) = T.eval (matrixEntries n K (matrixTranslate g h X)) := by
  simp only [RestrictedTest.eval, restrictedTensor, toLocal_apply, translateTest,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
  congr 1
  · congr 1
    funext w
    exact (translate_place g h X (Place.inf w)).symm
  · apply finprod_congr
    intro w
    exact congrArg (T.fin w) (translate_place g h X (Place.fin w)).symm

theorem matrixSchwartzBruhat_translate (g h : AdelicGL n K)
    {Φ : MatrixAdeles n K → ℂ} (hΦ : MatrixSchwartzBruhat n K Φ) :
    MatrixSchwartzBruhat n K (Φ ∘ matrixTranslate g h) := by
  let e := matrixEntries n K
  let trans (f : (Fin n × Fin n → Adele K) → ℂ) :
      (Fin n × Fin n → Adele K) → ℂ := fun x => f (e (matrixTranslate g h (e.symm x)))
  suffices hy : trans (fun x => Φ (e.symm x)) ∈ SchwartzBruhat (Fin n × Fin n) K by
    simpa [MatrixSchwartzBruhat, trans] using hy
  refine Submodule.span_induction (p := fun f _ => trans f ∈ SchwartzBruhat (Fin n × Fin n) K)
    ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨T,rfl⟩
    have he : trans T.eval = (translateTest g h T).eval := by
      funext x
      simpa [trans,e] using (translate_eval g h T (e.symm x)).symm
    rw [he]
    exact Submodule.subset_span ⟨_,rfl⟩
  · exact Submodule.zero_mem _
  · intro f k _ _ hf hk
    exact Submodule.add_mem _ hf hk
  · intro c f _ hf
    exact Submodule.smul_mem _ c hf

/-- Both rational matrix sums are absolutely convergent for arbitrary adelic
left/right translates, with the Fourier transform taken using the trace pairing. -/
theorem matrix_translate_poisson (g h : AdelicGL n K)
    {Φ : MatrixAdeles n K → ℂ} (hΦ : MatrixSchwartzBruhat n K Φ) :
    (Summable fun X : Matrix (Fin n) (Fin n) K =>
      ‖(Φ ∘ matrixTranslate g h) (X.map (algebraMap K (Adele K)))‖) ∧
    (Summable fun X : Matrix (Fin n) (Fin n) K =>
      ‖matrixFourier n K (Φ ∘ matrixTranslate g h) (X.map (algebraMap K (Adele K)))‖) ∧
    (∑' X : Matrix (Fin n) (Fin n) K, (Φ ∘ matrixTranslate g h) (X.map (algebraMap K (Adele K)))) =
    ∑' X : Matrix (Fin n) (Fin n) K, matrixFourier n K (Φ ∘ matrixTranslate g h)
      (X.map (algebraMap K (Adele K))) :=
  matrix_poisson n K _ (matrixSchwartzBruhat_translate g h hΦ)

end

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

end
