module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.MatrixProjectiveImage
public import TruthMines.Core.Geometry.Hodge.ChernWeil.SmoothTensorBundle
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

/-!
# Direct sums and tensors of projective matrix images

The standard block and Kronecker operations on matrices give the actual
product and tensor product of the corresponding modules.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Hodge

open Matrix
open scoped Kronecker TensorProduct BigOperators
noncomputable section

variable {R : Type*} [CommRing R]

private def conjugateRange {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (e : A ≃ₗ[R] B) (f : A →ₗ[R] A) (g : B →ₗ[R] B)
    (h : e.toLinearMap.comp f = g.comp e.toLinearMap) : f.range ≃ₗ[R] g.range := by
  have hr : f.range.map e.toLinearMap = g.range := by
    rw [← LinearMap.range_comp, h]
    exact LinearMap.range_comp_of_range_eq_top g (LinearMap.range_eq_top.mpr e.surjective)
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective f.range).trans (LinearEquiv.ofEq _ _ hr)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The image of a block sum is the actual module direct sum of the images. -/
@[no_expose] def fromBlocks_imageEquivProd (p : Matrix ι ι R) (q : Matrix κ κ R) :
    (Matrix.toLin' (fromBlocks p 0 0 q)).range ≃ₗ[R] (Matrix.toLin' p).range × (Matrix.toLin' q).range := by
  let e := LinearEquiv.sumArrowLequivProdArrow ι κ R R
  let PL := Matrix.toLin' p
  let QL := Matrix.toLin' q
  have h : e.toLinearMap.comp (Matrix.toLin' (fromBlocks p 0 0 q)) =
      (PL.prodMap QL).comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    change e ((fromBlocks p 0 0 q) *ᵥ x) = (p *ᵥ (x ∘ Sum.inl), q *ᵥ (x ∘ Sum.inr))
    rw [fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    rfl
  let X := conjugateRange e (Matrix.toLin' (fromBlocks p 0 0 q)) (PL.prodMap QL) h
  exact X.trans ((LinearEquiv.ofEq _ _ (LinearMap.range_prodMap PL QL)).trans
    (Submodule.prodEquiv PL.range QL.range))

/-- Relabeling finite coordinates gives a genuine linear equivalence
of the represented images. -/
@[no_expose] def reindex_imageEquiv (e : ι ≃ κ) (p : Matrix ι ι R) :
    (Matrix.toLin' (Matrix.reindex e e p)).range ≃ₗ[R] (Matrix.toLin' p).range := by
  let f := LinearEquiv.funCongrLeft R R e.symm
  have h : f.toLinearMap.comp (Matrix.toLin' p) =
      (Matrix.toLin' (Matrix.reindex e e p)).comp f.toLinearMap := by
    apply LinearMap.ext
    intro x
    funext i
    change (∑ j, p (e.symm i) j * x j) =
      ∑ j, p (e.symm i) (e.symm j) * x (e.symm j)
    exact (e.symm.sum_comp (fun j => p (e.symm i) j * x j)).symm
  exact (conjugateRange f (Matrix.toLin' p) (Matrix.toLin' (Matrix.reindex e e p)) h).symm

omit [Fintype ι] [DecidableEq ι] in
private theorem tensorCoordinates_pure (u : ι → R) (v : κ → R) :
    tensorCoordinates ι κ (u ⊗ₜ[R] v) = fun p : ι × κ => u p.1 * v p.2 := by
  funext p
  rcases p with ⟨i, j⟩
  exact tensorCoordinates_tmul u v i j

omit [DecidableEq ι] [DecidableEq κ] in
private theorem kronecker_mulVec_pure (p : Matrix ι ι R) (q : Matrix κ κ R) (u : ι → R) (v : κ → R) :
    (p ⊗ₖ q) *ᵥ (fun t => u t.1 * v t.2) = fun t => (p *ᵥ u) t.1 * (q *ᵥ v) t.2 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem tCoords_intertwines (p : Matrix ι ι R) (q : Matrix κ κ R) :
    (tensorCoordinates (R := R) ι κ).toLinearMap.comp (TensorProduct.map (Matrix.toLin' p) (Matrix.toLin' q)) =
      (Matrix.toLin' (p ⊗ₖ q)).comp (tensorCoordinates (R := R) ι κ).toLinearMap := by
  apply TensorProduct.ext
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  change tensorCoordinates ι κ (TensorProduct.map (Matrix.toLin' p) (Matrix.toLin' q) (u ⊗ₜ[R] v)) =
    Matrix.toLin' (p ⊗ₖ q) (tensorCoordinates ι κ (u ⊗ₜ[R] v))
  rw [TensorProduct.map_tmul, tensorCoordinates_pure, tensorCoordinates_pure]
  simpa only [Matrix.toLin'_apply] using (kronecker_mulVec_pure p q u v).symm

private theorem splitImage_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Matrix ι ι R} (hp : p * p = p) :
    (Matrix.toLin' p).rangeRestrict.comp (Matrix.toLin' p).range.subtype = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  obtain ⟨y, hy⟩ := x.property
  change Matrix.toLin' p x.val = x.val
  rw [← hy, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hp]

/-- The image of the Kronecker idempotent is the actual tensor of its
finite projective images. -/
@[no_expose] def kronecker_imageEquivTensor {p : Matrix ι ι R} {q : Matrix κ κ R}
    (hp : p * p = p) (hq : q * q = q) :
    (Matrix.toLin' (p ⊗ₖ q)).range ≃ₗ[R] (Matrix.toLin' p).range ⊗[R] (Matrix.toLin' q).range := by
  let PL := Matrix.toLin' p
  let QL := Matrix.toLin' q
  let mk := TensorProduct.mapIncl PL.range QL.range
  let r := TensorProduct.map PL.rangeRestrict QL.rangeRestrict
  have h : r.comp mk = LinearMap.id := by
    rw [← TensorProduct.map_comp, splitImage_id hp, splitImage_id hq, TensorProduct.map_id]
  have hi : Function.Injective mk := LinearMap.injective_of_comp_eq_id _ _ h
  have hr : LinearMap.range (TensorProduct.map PL QL) = LinearMap.range mk := by
    rw [TensorProduct.range_map, TensorProduct.range_mapIncl]
  exact ((conjugateRange (tensorCoordinates ι κ) (TensorProduct.map PL QL) (Matrix.toLin' (p ⊗ₖ q))
    (tCoords_intertwines p q)).symm.trans (LinearEquiv.ofEq _ _ hr)).trans
    (LinearEquiv.ofInjective mk hi).symm

end
end TruthMines.Core.Geometry.Hodge
