/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliSpecialization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ProperSpecialization

/-! # The iterated normal cone inside the common Vistoli corner
The face need not be the deformation of a pulled-back centre. There is
always a closed comparison; it is an isomorphism off the remaining boundary. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open SingularTame Vistoli ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {Z : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Z]
variable (s : Z ⟶ Spec (.of k)) [LocallyOfFiniteType s] (A B : Z.IdealSheafData)
local notation "pA" => globalToOriginal A
local notation "pB" => globalToOriginal B
local notation "iA" => globalConeInclusion A
local notation "iB" => globalConeInclusion B
local notation "qB" => (iB) ≫ (pB)
local notation "K" => A.comap (qB)
local notation "F" => pullback (pA) (qB)
local notation "W" => vistoliFamily A B
local notation "C" => vistoliCorner A B

/-- The actual iterated deformation mapped into the second zero face. -/
def vistoliFaceComparison : globalDeformation (K) ⟶ F :=
  comparison (qB) A ≫ (pullbackSymmetry (qB) (pA)).hom

instance : IsClosedImmersion (vistoliFaceComparison A B) := by unfold vistoliFaceComparison; infer_instance

@[simp, reassoc] theorem vistoliFaceComparison_fst :
    vistoliFaceComparison A B ≫ pullback.fst (pA) (qB) = ChangeAmbient.morphism (qB) A := by
  simp [vistoliFaceComparison]
@[simp, reassoc] theorem vistoliFaceComparison_snd :
    vistoliFaceComparison A B ≫ pullback.snd (pA) (qB) = globalToOriginal (K) := by
  simp [vistoliFaceComparison]

/-- Closed inclusion of the iterated cone in the true product of normal cones. -/
def vistoliIteratedConeInclusion : globalNormalCone (K) ⟶ C :=
  coneAmbientComparison (qB) A ≫ (pullbackSymmetry (qB) ((iA) ≫ (pA))).hom

instance : IsClosedImmersion (vistoliIteratedConeInclusion A B) := by unfold vistoliIteratedConeInclusion; infer_instance

@[simp, reassoc] theorem vistoliIteratedConeInclusion_fst :
    vistoliIteratedConeInclusion A B ≫ pullback.fst ((iA) ≫ (pA)) (qB) = coneMap (qB) A := by
  simp [vistoliIteratedConeInclusion,coneAmbientComparison]
@[simp, reassoc] theorem vistoliIteratedConeInclusion_snd :
    vistoliIteratedConeInclusion A B ≫ pullback.snd ((iA) ≫ (pA)) (qB) =
      globalConeInclusion (K) ≫ globalToOriginal (K) := by
  simp [vistoliIteratedConeInclusion,coneAmbientComparison]

theorem vistoliIteratedConeInclusion_over :
    vistoliIteratedConeInclusion A B ≫ vistoliCornerInclusion A B =
    globalConeInclusion (K) ≫ vistoliFaceComparison A B ≫ fromRight (pA) (pB) (iB) := by
  apply pullback.hom_ext <;> simp [Category.assoc,vistoliIteratedConeInclusion_fst_assoc,vistoliIteratedConeInclusion_snd_assoc,vistoliFaceComparison_snd_assoc]

local notation "f" => vistoliFaceComparison A B
local notation "p" => productInclusion (K) ((qB) ≫ s)
local notation "jA" => productInclusion A s
local notation "jF" => fromLeft (pA) (qB) (jA)

/-- The open part of the face really is the product of the second cone with
the still nonzero first parameter. -/
def vistoliPuncturedFaceIso :
    pullback ((qB) ≫ s) (torusBase k) ≅ pullback ((jA) ≫ (pA)) (qB) :=
  ((productMap_projectionCartesian (qB) s A).isoPullback) ≪≫
    (pullback.congrHom (productInclusion_toOriginal s A).symm rfl)

@[simp, reassoc] theorem vistoliPuncturedFaceIso_fst :
    (vistoliPuncturedFaceIso s A B).hom ≫ pullback.fst ((jA) ≫ (pA)) (qB) = productMap (qB) s A := by
  simp [vistoliPuncturedFaceIso]
@[simp, reassoc] theorem vistoliPuncturedFaceIso_snd :
    (vistoliPuncturedFaceIso s A B).hom ≫ pullback.snd ((jA) ≫ (pA)) (qB) = pullback.fst ((qB) ≫ s) (torusBase k) := by
  simp [vistoliPuncturedFaceIso]

theorem vistoliFaceComparison_torus :
    (vistoliPuncturedFaceIso s A B).hom ≫ (jF) = (p) ≫ (f) := by
  apply pullback.hom_ext
  · simp [Category.assoc,vistoliPuncturedFaceIso_fst_assoc,productMap_inclusion]
  · simp [Category.assoc]

theorem vistoliFaceComparison_torus_cartesian :
    IsPullback (vistoliPuncturedFaceIso s A B).hom (p) (jF) (f) := by
  apply IsPullback.of_right _ (vistoliFaceComparison_torus s A B) (leftSquare (pA) (qB) (jA)).flip
  rw [vistoliPuncturedFaceIso_fst,vistoliFaceComparison_fst]
  exact productMap_inclusionCartesian (qB) s A

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation