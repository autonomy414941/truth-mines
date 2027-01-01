/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveBundleColumns
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveProjectiveLine

/-! # Compatibility with the existing binary projective line

The standard one-dimensional fibre uses precisely the binary Proj already used
for Chow groups of curves. We identify both its structural morphism and its
positive twisting sheaf, not the negative ideal of a marked section. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
universe u v w

set_option maxHeartbeats 200000

/-- Flag coordinates of the projective line, with the new coordinate first. -/
def binaryIndex : StandardFlag.Index.{u} 1 ≃ Bool where
  toFun := fun o ↦ (show Option PUnit from o).isSome
  invFun := fun b ↦ if b then some PUnit.unit else none
  left_inv := by rintro (_ | ⟨⟩) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Reindex the standard polynomial grading by a change of coordinates. -/
def reindexPolynomial {I : Type v} {J : Type w} (k : Type u) [CommRing k] (e : I ≃ J) :
    homogeneous k I →+*ᵍ homogeneous k J where
  __ := (MvPolynomial.renameEquiv k e).toRingEquiv.toRingHom
  map_mem := fun {n} {p} (h : p ∈ homogeneous k I n) ↦
    MvPolynomial.IsHomogeneous.rename_isHomogeneous h

private theorem reindex_inverse {I : Type v} {J : Type w} (k : Type u) [CommRing k] (e : I ≃ J) :
    (reindexPolynomial k e.symm).comp (reindexPolynomial k e) = GradedRingHom.id _ := by
  apply DFunLike.ext; intro p; exact (MvPolynomial.renameEquiv k e).symm_apply_apply p

variable (k : Type u) [Field k]

/-- An isomorphism from the established binary model to the flag's P¹. -/
def binaryLineIso : ChowPush.ProjectiveLine.lineScheme k ≅ scheme (StandardFlag.Index 1) k where
  hom := Proj.map (reindexPolynomial k binaryIndex.{u})
    (quotient_irrelevant _ (MvPolynomial.renameEquiv k binaryIndex.{u}).surjective)
  inv := Proj.map (reindexPolynomial k binaryIndex.{u}.symm)
    (quotient_irrelevant _ (MvPolynomial.renameEquiv k binaryIndex.{u}.symm).surjective)
  hom_inv_id := by
    have h := reindex_inverse k binaryIndex.{u}.symm
    change (reindexPolynomial k binaryIndex.{u}).comp (reindexPolynomial k binaryIndex.{u}.symm) = _ at h
    simp only [← Proj.map_comp,h,Proj.map_id]
  inv_hom_id := by simp only [← Proj.map_comp,reindex_inverse,Proj.map_id]

/-- The binary comparison preserves the given field structure. -/
theorem binaryLineIso_projection :
    (binaryLineIso k).hom ≫ projection (StandardFlag.Index 1) k = ChowPush.ProjectiveLine.toBase k := by
  apply projMap_over_scalars
  intro r; exact (MvPolynomial.renameEquiv k binaryIndex.{u}).commutes r

/-- The bundle formula restricts to the positive twist on the binary Proj;
the earlier marked-section ideal computes the opposite hyperplane sign. -/
def binaryLineTwistIso :
    (Scheme.Modules.pullback (binaryLineIso k).hom).obj (twistOne (StandardFlag.Index 1) k) ≅
      ProjTwist.moduleSheaf (ChowPush.ProjectiveLine.grading k) 1 := by
  let f := reindexPolynomial k binaryIndex.{u}
  let hf := quotient_irrelevant f (MvPolynomial.renameEquiv k binaryIndex.{u}).surjective
  let a := coordinate (StandardFlag.Index 1) k
  have hc : ⨆ i : StandardFlag.Index 1, Proj.basicOpen (ChowPush.ProjectiveLine.grading k) (f (a i).val) = ⊤ := by
    change (⨆ i : StandardFlag.Index 1, (Proj.map f hf) ⁻¹ᵁ openChart k i) = ⊤
    rw [← Scheme.Hom.preimage_iSup,cover k,Scheme.Hom.preimage_top]
  exact @asIso (ChowPush.ProjectiveLine.lineScheme k).Modules _ _ _ (ProjTwist.mapPullback f hf 1)
    (ProjTwist.isIso_mapPullback_of_cover f hf 1 a hc)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
