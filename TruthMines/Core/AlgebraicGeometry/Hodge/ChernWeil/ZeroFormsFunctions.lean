module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.BundleSplitting
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.TensorCurvature
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Zero-forms and native smooth scalar functions

The geometric smoothness of a zero-form is exactly actual smoothness as
a complex-valued function on the manifold. Entrywise correspondence
then identifies smooth idempotent form matrices with idempotents over
the native ring of smooth complex-valued functions.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Set
open scoped BigOperators ContDiff Manifold Topology
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A genuine smooth zero-form evaluates to a manifold-smooth complex function. -/
theorem contMDiff_zeroForm_eval (a : SmoothForm E M 0) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x => evalDegreeZero x a) := by
  intro x
  let f : M → ℂ := fun y => evalDegreeZero y a
  let L : (E [⋀^Fin 0]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : L ∘ chartForm a.field x = f ∘ (chartAt E x).symm := by
    funext y
    change chartForm a.field x y (0 : Fin 0 → E) = f ((chartAt E x).symm y)
    rw [chartForm_apply]
    unfold f
    rw [evalDegreeZero_apply]
    congr 1
    exact Subsingleton.elim _ _
  have hlocal : ContDiffOn ℝ ∞ (f ∘ (chartAt E x).symm) (chartAt E x).target := by
    rw [← hL]
    exact (L.contDiff.contDiffOn (s := Set.univ)).comp (SmoothForm.smooth_chart a x) (fun _ _ => mem_univ _)
  have hm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E x) (chartAt E x).source :=
    contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := x)
  have hp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f (chartAt E x).source := by
    refine ((contMDiffOn_iff_contDiffOn.mpr hlocal).comp hm (chartAt E x).mapsTo).congr ?_
    intro y hy
    simp only [Function.comp_apply, (chartAt E x).left_inv hy]
  exact hp.contMDiffAt ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))

/-- Native complex-valued smooth functions are exactly the genuine smooth
forms in degree zero. -/
def smoothZeroFormEquiv :
    SmoothForm E M 0 ≃ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun a := ⟨fun x => evalDegreeZero x a, contMDiff_zeroForm_eval a⟩
  invFun f := smoothZeroFormOfFunction f f.contMDiff
  left_inv a := by
    apply SmoothForm.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    rw [smoothZeroFormOfFunction_apply]
    change evalDegreeZero x a = _
    rw [evalDegreeZero_apply]
    congr 1
    exact Subsingleton.elim _ _
  right_inv f := by
    ext x
    change evalDegreeZero x (smoothZeroFormOfFunction f f.contMDiff) = _
    rw [evalDegreeZero_apply, smoothZeroFormOfFunction_apply]

/-- Multiplication and addition on complex values are smooth over the
underlying real model. -/
instance contMDiffRingComplexReal (n : ℕ∞ω) : ContMDiffRing 𝓘(ℝ, ℂ) n ℂ where
  contMDiff_add := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (show ContDiff ℝ n (fun p : ℂ × ℂ => p.1 + p.2) from contDiff_fst.add contDiff_snd).contMDiff
  contMDiff_mul := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (show ContDiff ℝ n (fun p : ℂ × ℂ => p.1 * p.2) from contDiff_fst.mul contDiff_snd).contMDiff

/-- Pointwise addition is addition of zero-form fields. -/
theorem smoothZeroFormEquiv_add (a b : SmoothForm E M 0) :
    smoothZeroFormEquiv (a + b) = smoothZeroFormEquiv a + smoothZeroFormEquiv b := by
  ext x
  exact map_add (evalDegreeZero x) a b

/-- Wedge in degree zero is pointwise multiplication. -/
theorem smoothZeroFormEquiv_wedge [FiniteDimensional ℝ E] (a b : SmoothForm E M 0) :
    smoothZeroFormEquiv (a.wedge b) = smoothZeroFormEquiv a * smoothZeroFormEquiv b := by
  ext x
  exact evalDegreeZero_wedge x a b


/-- The constant unit form corresponds to the constant unit function. -/
theorem smoothZeroFormEquiv_one [FiniteDimensional ℝ E] :
    smoothZeroFormEquiv (constantZeroForm (E := E) (M := M) 1) = 1 := by
  obtain ⟨a, ha⟩ := (smoothZeroFormEquiv (E := E) (M := M)).surjective 1
  have h : (constantZeroForm (E := E) (M := M) 1).wedge a = a :=
    constantZeroForm_wedge_one_left a
  have hh := congrArg smoothZeroFormEquiv h
  rw [smoothZeroFormEquiv_wedge, ha, mul_one] at hh
  exact hh

/-- Entrywise correspondence for rectangular matrices of smooth zero-forms. -/
def smoothZeroMatrixEquiv (ι κ : Type*) :
    Matrix ι κ (SmoothForm E M 0) ≃ Matrix ι κ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun A := A.map smoothZeroFormEquiv
  invFun B := B.map smoothZeroFormEquiv.symm
  left_inv A := by ext1 i j; simp only [Matrix.map_apply, Equiv.symm_apply_apply]
  right_inv B := by ext1 i j; simp only [Matrix.map_apply, Equiv.apply_symm_apply]

private def smoothZeroFormToFunctionAddHom :
    SmoothForm E M 0 →+ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun := smoothZeroFormEquiv
  map_zero' := by ext x; exact map_zero (evalDegreeZero x)
  map_add' := smoothZeroFormEquiv_add

/-- Matrix wedge multiplication of zero-forms is ordinary matrix
multiplication over the actual smooth function ring. -/
theorem smoothZeroMatrixEquiv_wedge [FiniteDimensional ℝ E]
    {ι κ ν : Type*} [Fintype κ] (A : Matrix ι κ (SmoothForm E M 0)) (B : Matrix κ ν (SmoothForm E M 0)) :
    smoothZeroMatrixEquiv ι ν (SmoothFormMatrix.wedge A B) =
      smoothZeroMatrixEquiv ι κ A * smoothZeroMatrixEquiv κ ν B := by
  ext1 i j
  change smoothZeroFormToFunctionAddHom (SmoothFormMatrix.wedge A B i j) = _
  rw [SmoothFormMatrix.wedge_apply, map_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact smoothZeroFormEquiv_wedge (A i k) (B k j)



/-- Entrywise conversion preserves the native matrix zero. -/
theorem smoothZeroMatrixEquiv_zero (ι κ : Type*) :
    smoothZeroMatrixEquiv ι κ (0 : Matrix ι κ (SmoothForm E M 0)) = 0 := by
  ext1 i j
  change smoothZeroFormToFunctionAddHom 0 = 0
  exact map_zero _

/-- Entrywise conversion commutes with finite reindexing. -/
theorem smoothZeroMatrixEquiv_reindex
    {ι κ ι' κ' : Type*} (e : ι ≃ ι') (f : κ ≃ κ') (P : Matrix ι κ (SmoothForm E M 0)) :
    smoothZeroMatrixEquiv ι' κ' (Matrix.reindex e f P) =
      Matrix.reindex e f (smoothZeroMatrixEquiv ι κ P) := by
  ext1 i j
  rfl

/-- Entrywise conversion preserves native matrix blocks. -/
theorem smoothZeroMatrixEquiv_blocks
    {ι κ ν μ : Type*} (A : Matrix ι κ (SmoothForm E M 0)) (B : Matrix ι μ (SmoothForm E M 0))
    (C : Matrix ν κ (SmoothForm E M 0)) (D : Matrix ν μ (SmoothForm E M 0)) :
    smoothZeroMatrixEquiv (ι ⊕ ν) (κ ⊕ μ) (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (smoothZeroMatrixEquiv ι κ A) (smoothZeroMatrixEquiv ι μ B)
        (smoothZeroMatrixEquiv ν κ C) (smoothZeroMatrixEquiv ν μ D) := by
  ext1 i j
  cases i <;> cases j <;> rfl

/-- The geometric wedge Kronecker product becomes the usual Kronecker
product over the actual smooth function ring. -/
theorem smoothZeroMatrixEquiv_kronecker [FiniteDimensional ℝ E]
    {ι κ ν μ : Type*} (A : Matrix ι κ (SmoothForm E M 0)) (B : Matrix ν μ (SmoothForm E M 0)) :
    smoothZeroMatrixEquiv (ι × ν) (κ × μ) (SmoothFormMatrix.wedgeKronecker A B) =
      Matrix.kronecker (smoothZeroMatrixEquiv ι κ A) (smoothZeroMatrixEquiv ν μ B) := by
  ext1 i j
  rw [Matrix.kronecker, Matrix.kroneckerMap_apply]
  change smoothZeroFormEquiv (SmoothFormMatrix.wedgeKronecker A B i j) =
    smoothZeroFormEquiv (A i.1 j.1) * smoothZeroFormEquiv (B i.2 j.2)
  rw [SmoothFormMatrix.wedgeKronecker_apply, smoothZeroFormEquiv_wedge]


end
end TruthMines.Core.AlgebraicGeometry.Hodge
