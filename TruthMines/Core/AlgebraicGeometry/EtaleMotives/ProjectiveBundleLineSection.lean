/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RankOneProjectiveQuotient
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectivePushNormalization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeProjectiveQuotient
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeQuotientTwist
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! # Line quotient sections of the true projective bundle -/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (localBasis)
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
universe u
variable {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

instance rankOne_projection_isIso (E : X.Modules) (h : HasLocalFrames E 1) :
    IsIso (projection E 1 h) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _) fun x ↦ ?_
  obtain ⟨_,⟨U,rfl⟩,hx,_⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_framedAffines E 1 h) (Opens.mem_top x)
  refine ⟨U.val.val,hx,?_⟩
  let p := projection E 1 h
  let c := (affineChart_isPullback E 1 h U).flip
  have hi : IsIso (localProjection E 1 U) := by
    unfold localProjection
    rw [←frameIso_projection (localBasis E 1 (le_refl U))]
    infer_instance
  change IsIso (p ∣_ U.val.val)
  let j := (pullbackRestrictIsoRestrict p U.val.val).inv
  change IsIso (j ≫ pullback.snd p U.val.val.ι)
  rw [← c.isoPullback_inv_snd]
  infer_instance

/-- An actual quotient to a line gives a closed section of its projective bundle. -/
def sectionOfQuotient {E L : X.Modules} {d : ℕ} (he : HasLocalFrames E d)
    (hl : HasLocalFrames L 1) (q : E ⟶ L) [Epi q] :
    X ⟶ projectivization E d he :=
  inv (projection L 1 hl) ≫ Quotient.map he hl q

instance {E L : X.Modules} {d : ℕ} (he : HasLocalFrames E d) (hl : HasLocalFrames L 1) (q : E ⟶ L) [Epi q] :
    IsClosedImmersion (sectionOfQuotient he hl q) := by unfold sectionOfQuotient; infer_instance

@[reassoc (attr := simp)] theorem sectionOfQuotient_over {E L : X.Modules} {d : ℕ}
    (he : HasLocalFrames E d) (hl : HasLocalFrames L 1) (q : E ⟶ L) [Epi q] :
    sectionOfQuotient he hl q ≫ projection E d he = 𝟙 X := by
  rw [sectionOfQuotient,Category.assoc,Quotient.map_over,IsIso.inv_hom_id]

/-- The tautological line restricts to the quotient line itself, with no chosen frame. -/
def sectionOfQuotient_twist {E L : X.Modules} {d : ℕ} (he : HasLocalFrames E d)
    (hl : HasLocalFrames L 1) (q : E ⟶ L) [Epi q] [IsAffineHom (pullback.diagonal (terminal.from X))] :
    (Scheme.Modules.pullback (sectionOfQuotient he hl q)).obj (twist E d he 1) ≅ L := by
  let p := projection L 1 hl
  let j := Quotient.map he hl q
  let A := Scheme.Modules.pullback (inv p)
  calc
    _ ≅ A.obj ((Scheme.Modules.pullback j).obj (twist E d he 1)) :=
      ((Scheme.Modules.pullbackComp (inv p) j).app _).symm
    _ ≅ A.obj (twist L 1 hl 1) := A.mapIso (Quotient.twistIso he hl q)
    _ ≅ A.obj ((Scheme.Modules.pullback p).obj L) := A.mapIso (asIso (tautologicalQuotient L 1 hl)).symm
    _ ≅ (Scheme.Modules.pullback (inv p ≫ p)).obj L := (Scheme.Modules.pullbackComp (inv p) p).app _
    _ ≅ L := by rw [IsIso.inv_hom_id]; exact (Scheme.Modules.pullbackId _).app L

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
