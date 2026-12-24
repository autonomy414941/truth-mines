module

public import TruthMines.Core.Geometry.Hodge.HKR.RightEndpointContraction
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Homology.Embedding.Basic

/-! # The right endpoint contraction survives a complex coefficient

First place bar degree n in cohomological degree -n. Tensor its
actual contraction with the identity of the coefficient complex using the
total-complex sign. This argument needs neither flat terms nor a chosen
uniform bound on a resolution of the coefficient. -/
@[expose] public noncomputable section
open CategoryTheory MonoidalCategory HomologicalComplex AlgebraicTopology
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open SignedBar
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- Right-linear contraction before any coefficient is selected. -/
abbrev rightLinearExtra := SimplicialObject.Augmented.ExtraDegeneracy.ofIso
  (rightBarAugmentedIso A).symm ((rightUnderExtra A).map (underModuleFunctor A))

abbrev rightBarCochain :=
  (AlternatingFaceMapComplex.obj (rightRestrictedAugmented A).left).extend ComplexShape.embeddingDownNat

abbrev rightPointCochain :=
  (((ChainComplex.single₀ _).obj (rightRestrictedAugmented A).right).extend ComplexShape.embeddingDownNat)

/-- Reindex the actual contracting homotopy, not just its induced
isomorphism of homology. -/
def rightBarCochainContraction : HomotopyEquiv (rightBarCochain A) (rightPointCochain A) := by
  let z := (rightLinearExtra A).homotopyEquiv
  let e := ComplexShape.embeddingDownNat
  refine ⟨extendMap z.hom e, extendMap z.inv e, ?_, ?_⟩
  · simpa using z.homotopyHomInvId.extend e
  · simpa using z.homotopyInvHomId.extend e

/-- An arbitrary complex can be inserted without a new convergence or
acyclicity assumption. The kernel is the first index of the signed total,
so this is the kernel-before-coefficient tensor convention. -/
def rightTotalCoefficientContraction (M : CochainComplex (ModuleCat.{u} A) ℤ) :
    HomotopyEquiv (mapBifunctor (rightBarCochain A) M (curriedTensor _) (.up ℤ))
      (mapBifunctor (rightPointCochain A) M (curriedTensor _) (.up ℤ)) := by
  let F := curriedTensor (ModuleCat.{u} A)
  let G := (F.map₂HomologicalComplex (.up ℤ) (.up ℤ) (.up ℤ)).flip.obj M
  let z := rightBarCochainContraction A
  refine ⟨G.map z.hom, G.map z.inv, ?_, ?_⟩
  · change Homotopy (G.map z.hom ≫ G.map z.inv) (𝟙 (G.obj (rightBarCochain A)))
    rw [← G.map_comp, ← G.map_id]
    exact mapBifunctorMapHomotopy₁ z.homotopyHomInvId (𝟙 M) F (.up ℤ)
  · change Homotopy (G.map z.inv ≫ G.map z.hom) (𝟙 (G.obj (rightPointCochain A)))
    rw [← G.map_comp, ← G.map_id]
    exact mapBifunctorMapHomotopy₁ z.homotopyInvHomId (𝟙 M) F (.up ℤ)

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
