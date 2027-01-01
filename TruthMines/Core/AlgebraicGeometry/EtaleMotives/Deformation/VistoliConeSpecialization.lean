/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliFaceLiftGlue
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliSuccessiveFaces

/-! # The two-centre specialization, computed by successive normal cones
The comparison of the second deformation with a face need only be a closed
immersion. The proof is carried out on the corner and never supposes the
formation of an associated graded ring commutes with a nonflat pullback. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open SingularTame Vistoli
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
local notation "sB" => (qB) ≫ s
local notation "K" => A.comap (qB)
local notation "jA" => productInclusion A s
local notation "jS" => fromLeft (pA) (pB) (jA)
local notation "jF" => fromLeft (pA) (qB) (jA)
local notation "p" => (jA) ≫ (pA)
local notation "S" => pullback (p) (pB)
local notation "P" => pullback (p) (qB)
local notation "F" => pullback (pA) (qB)
local notation "m" => fromRight (pA) (pB) (iB)
local notation "l" => fromLeft (pA) (qB) (iA)
local notation "d" => fromRight (p) (pB) (iB)
local notation "c" => vistoliCornerInclusion A B
local notation "w" => pullback.fst (pA) (pB) ≫ (pA) ≫ s
local notation "Δ" => CycleDimensionFunction.ofField (w)
local notation "δ" => (Δ).onClosed (m)
local notation "ε" => ((Δ).onOpen (jS)).onClosed (d)
local instance vistoliConeSpecializationInst42 : _root_.AlgebraicGeometry.IsNoetherian F := noetherian_of_immersion (m)
local instance vistoliConeSpecializationInst43 : _root_.AlgebraicGeometry.IsNoetherian S := noetherian_of_immersion (jS)
local instance vistoliConeSpecializationInst44 : _root_.AlgebraicGeometry.IsNoetherian P := noetherian_of_immersion (d)

private theorem restrictCompatible_eq_iff {X U : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
    [_root_.AlgebraicGeometry.IsNoetherian U] (j : U ⟶ X) [IsOpenImmersion j] (δ₀ : CycleDimensionFunction X)
    (δU : CycleDimensionFunction U) (n : ℤ) (hU : ∀ z,δ₀.dim (j z)=δU.dim z)
    (a b : ChowGroup δ₀ n) :
    openChowRestrictCompatible j δ₀ δU n hU a = openChowRestrictCompatible j δ₀ δU n hU b ↔
    openChowRestrict j δ₀ n a = openChowRestrict j δ₀ n b := by
  have e : δ₀.onOpen j = δU := CycleDimensionFunction.ext hU
  subst δU
  rfl

private theorem face_restrict_eq (n : ℤ) (xB : ChowGroup (.ofField (sB)) n)
    (y : ChowGroup (.ofField ((pB) ≫ s)) (n+1)) (ey : xB = specializeAmbientClass s B n y)
    (z : ChowGroup Δ (n+1+1)) (hz : openChowRestrict (jS) Δ _ z = vistoliStripPull s A B (n+1) y)
    (v : ChowGroup (.ofField (globalToOriginal (K) ≫ (sB))) (n+1))
    (hv : openChowRestrict (productInclusion (K) (sB)) _ _ v = pullToPunctured (sB) (K) n xB) :
    openChowRestrict (jF) δ _ (vistoliAmbientToFace s A B Δ (n+1) z) =
      openChowRestrict (jF) δ _ (vistoliPushIteratedLift s A B (n+1) v) := by
  let q := vistoliAmbientToFace s A B Δ (n+1) z
  let q' := vistoliPushIteratedLift s A B (n+1) v
  have hq : vistoliRestrictFace s A B (n+1) q = vistoliStripConePull s A B n xB := by
    change vistoliRestrictFace s A B (n+1) (vistoliAmbientToFace s A B Δ (n+1) z) = _
    rw [vistoliRestrictFace_cut,hz,vistoliCutOnStrip_flat]
    exact congrArg (vistoliStripConePull s A B n) ey.symm
  have hq' : vistoliRestrictFace s A B (n+1) q' = vistoliStripConePull s A B n xB := by
    change vistoliRestrictFace s A B (n+1) (vistoliPushIteratedLift s A B (n+1) v) = _
    rw [vistoliRestrictFace_closedLift,hv,vistoliTorusTransport_pull]
  exact (restrictCompatible_eq_iff (jF) δ ε (n+1)
    (openClosedSquareDim Δ (m) (jS) (d) (jF) (vistoliStrip_face_over s A B)) q q').mp (hq.trans hq'.symm)

private theorem successive_apply (n : ℤ) (z : ChowGroup Δ (n+1+1)) :
    vistoliSuccessiveFaceCuts s A B n z =
      vistoliNormalizeCorner s A B n (vistoliFaceToCorner s A B δ n (vistoliAmbientToFace s A B Δ (n+1) z)) :=
  rfl

set_option maxHeartbeats 1000000 in
theorem vistoliCommonSpecialization_iterated (n : ℤ) (x : ChowGroup (.ofField s) n) :
    vistoliCommonSpecialization s A B n x =
      vistoliNormalizeCorner s A B n (vistoliPushIteratedCone s A B n
        (specializationToNormalCone (sB) (K) n (specializationToNormalCone s B n x))) := by
  let xB := specializationToNormalCone s B n x
  obtain ⟨y,hy,ey⟩ := specializationToNormalCone_exists_lift s B n x
  obtain ⟨z,hz⟩ := openChowRestrict_surjective (jS) Δ (n+1+1) (vistoliStripPull s A B (n+1) y)
  obtain ⟨v,hv,ev⟩ := specializationToNormalCone_exists_lift (sB) (K) n xB
  have hh := face_restrict_eq s A B n xB y ey z hz v hv
  have face := vistoliOuterCut_congr_open s A B n _ _ hh
  have e₁ := vistoliCommonSpecialization_byFaces s A B n x z
    (vistoliStripLift_isTotalLift s A B n x y hy z hz)
  have e₂ := vistoliOuterCut_closedLift s A B n v
  change vistoliCommonSpecialization s A B n x = vistoliNormalizeCorner s A B n
    (vistoliPushIteratedCone s A B n (specializationToNormalCone (sB) (K) n xB))
  exact (e₁.trans (successive_apply s A B n z)).trans (congrArg (vistoliNormalizeCorner s A B n) (face.trans
    (e₂.trans (congrArg (vistoliPushIteratedCone s A B n) ev.symm))))

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
