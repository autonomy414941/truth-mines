/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Extending a module homomorphism from a basis of opens

An additive map given on a topological basis extends to a sheaf morphism.
Linearity is local on the target sheaf, so checking it on that basis suffices. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChartDescent
universe u v
variable {X : Scheme.{u}} {I : Type v} (B : I → X.Opens) (hB : Opens.IsBasis (Set.range B))
  (M N : X.Modules)
  (t : (inducedFunctor B).op ⋙ M.presheaf ⟶ (inducedFunctor B).op ⋙ N.presheaf)
  (ht : ∀ (i : I) (r : Γ(X,B i)) (z : Γ(M,B i)), t.app (op i) (r • z) = r • (show Γ(N,B i) from t.app (op i) z))

def extendAdditive : M.presheaf ⟶ N.presheaf :=
  TopCat.Sheaf.restrictHomEquivHom M.presheaf ⟨N.presheaf,N.isSheaf⟩ hB t

theorem extendAdditive_app (i : I) : (extendAdditive B hB M N t).app (op (B i)) = t.app (op i) :=
  TopCat.Sheaf.extend_hom_app M.presheaf ⟨N.presheaf,N.isSheaf⟩ hB t i

include ht in
theorem extendAdditive_smul (W : X.Opens) (r : Γ(X,W)) (z : Γ(M,W)) :
    (extendAdditive B hB M N t).app (op W) (r • z) =
      r • (extendAdditive B hB M N t).app (op W) z := by
  let F : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  let U (i : {i : I // B i ≤ W}) := B i.val
  let j (i : {i : I // B i ≤ W}) : U i ⟶ W := homOfLE i.property
  have hc : W ≤ ⨆ i, U i := by
    intro x hx
    obtain ⟨A,⟨i,rfl⟩,hi,le⟩ := Opens.isBasis_iff_nbhd.mp hB hx
    exact Opens.mem_iSup.mpr ⟨⟨i,le⟩,hi⟩
  apply F.eq_of_locally_eq' U W j hc
  intro i
  let a := extendAdditive B hB M N t
  have ha (y : Γ(M,W)) : N.presheaf.map (j i).op (a.app (op W) y) =
      a.app (op (U i)) (M.presheaf.map (j i).op y) :=
    congrArg (fun f : Γ(M,W) ⟶ Γ(N,U i) ↦ f y) (a.naturality (j i).op).symm
  change N.presheaf.map (j i).op (a.app (op W) (r • z)) =
    N.presheaf.map (j i).op (r • a.app (op W) z)
  rw [ha,Scheme.Modules.map_smul,Scheme.Modules.map_smul,ha]
  change (extendAdditive B hB M N t).app (op (B i.val)) _ = _ • (extendAdditive B hB M N t).app (op (B i.val)) _
  rw [extendAdditive_app]
  exact ht i.val _ _

/-- A compatible collection of genuinely linear maps on a basis is sufficient
to define a morphism on the full ringed space, with no affine hypothesis. -/
def moduleMapOfBasis : M ⟶ N where
  val.app W := ModuleCat.homMk ((extendAdditive B hB M N t).app W) (fun r ↦ by
    ext z
    exact (extendAdditive_smul B hB M N t ht W.unop r z).symm)
  val.naturality := by
    intro V W f
    ext z
    exact congrArg (fun g : Γ(M,V.unop) ⟶ Γ(N,W.unop) ↦ g z) ((extendAdditive B hB M N t).naturality f)

theorem moduleMapOfBasis_app (i : I) : (moduleMapOfBasis B hB M N t ht).app (B i) = t.app (op i) :=
  extendAdditive_app B hB M N t i

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChartDescent
