/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorBundleOpenChart
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeTautologicalQuotient
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComposedModuleSectionPullback

/-! # The marked hyperplane on the projective completion of a vector bundle

Its marked degree-one section is intrinsic: it is the scalar summand of
the augmented sheaf under the actual tautological quotient, not a chartwise
choice of scalar multiple of the hyperplane. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {X : Scheme.{u}} (E : X.Modules) (c : ℕ) (hE : HasLocalFrames E c)
  [IsAffineHom (pullback.diagonal (terminal.from X))]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "A" => augmented E
local notation "ha" => augmented_hasLocalFrames E c hE
local notation "π" => Relative.projection A (c+1) ha

def scalarSummandOne (U : X.Opens) : Γ(A,U) :=
  (biprod.inr : SheafOfModules.unit X.ringCatSheaf ⟶ augmented E).app U (1 : Γ(X,U))

omit [IsAffineHom (pullback.diagonal (terminal.from X))] in
theorem scalarSummandOne_restrict {U V : X.Opens} (i : V ≤ U) :
    (augmented E).presheaf.map (homOfLE i).op (scalarSummandOne E U) = scalarSummandOne E V := by
  let b : SheafOfModules.unit X.ringCatSheaf ⟶ augmented E := biprod.inr
  refine (hom_on_restricted_section b i (1 : Γ(X,U))).symm.trans ?_
  apply congrArg (fun z : Γ(X,V) ↦ (Scheme.Modules.Hom.app (X := X) b V) z)
  exact (X.presheaf.map (homOfLE i).op).hom.map_one

omit [IsAffineHom (pullback.diagonal (terminal.from X))] in
theorem scalarSummandOne_coordinates (U : X.Opens) :
    (augmentedSections E U).symm (0,1) = scalarSummandOne E U := by
  change (biprod.inl : E ⟶ augmented E).val.app (op U) 0 + _ = _
  rw [map_zero,zero_add]
  rfl

/-- The distinguished global section of the genuine tautological O(1). -/
def tautologicalTime : Γ(Relative.twist A (c+1) ha 1,⊤) :=
  (tautologicalAdjoint A (c+1) ha).app ⊤ (scalarSummandOne E ⊤)

/-- In every affine frame the distinguished section is exactly the polynomial
section of the scalar coordinate, including its normalization. -/
theorem tautologicalTime_component (U : FramedAffine A (c+1)) :
    let W := vertical A (c+1) ha U
    component A (c+1) ha U W
      ((Relative.twist A (c+1) ha 1).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op
        (tautologicalTime E c hE)) =
      rawSection A (c+1) ha U W ((augmentedSections E U.val.val).symm (0,1)) := by
  dsimp only
  let F := tautologicalAdjoint A (c+1) ha
  have h := hom_on_restricted_section F (show U.val.val ≤ ⊤ from le_top) (scalarSummandOne E ⊤)
  dsimp only [F] at h
  rw [scalarSummandOne_restrict,tautologicalAdjoint_app] at h
  rw [scalarSummandOne_coordinates]
  exact (congrArg (component A (c+1) ha U (vertical A (c+1) ha U)) h.symm).trans
    (basisComponent_eval A (c+1) ha U _)
end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
