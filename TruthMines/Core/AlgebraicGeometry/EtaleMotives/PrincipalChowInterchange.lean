/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.OrderedScalarCycles

/-! # Intrinsic commutation of iterated principal Cartier maps
We transport the genuinely composable supported Chow maps along the canonical
isomorphism to the common zero scheme. The target is not ambient Chow. -/
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
attribute [local instance] topOpenNonempty
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] {k : Type u} [Field k]
local notation "Z(" a ")" => sectionZeroScheme scalarLineRankOne (scalarLineSection a)
local notation "j(" a ")" => sectionZeroImmersion scalarLineRankOne (scalarLineSection a)
local instance (a : Γ(X,⊤)) : _root_.AlgebraicGeometry.IsNoetherian (Z(a)) := noetherian_of_immersion (j(a))
variable (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (a b : Γ(X,⊤))
local notation "r" => (j(b)).appTop a
variable {D : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian D]
variable (i : D ⟶ X) [IsClosedImmersion i]
variable (e : Z((j(b)).appTop a) ≅ D) (hf : e.hom ≫ i = j((j(b)).appTop a) ≫ j(b))

/-- Two existing principal supported Chow maps, in order, followed only by
transport along an isomorphism over the ambient scheme. -/
def orderedPrincipalChowCap (δ : CycleDimensionFunction X) (n : ℤ) :
    ChowGroup δ (n+1+1) →+ ChowGroup (δ.onClosed i) n :=
  (closedChowPushCompatible e.hom ((δ.onClosed (j(b))).onClosed (j(r))) (δ.onClosed i) n
    (fun z ↦ congrArg δ.dim (congrArg (fun g : Z(r) ⟶ X ↦ g z) hf))).comp
    ((principalSupportChowCap r (j(b) ≫ s) (δ.onClosed (j(b))) n).comp
      (principalSupportChowCap b s δ (n+1)))

theorem orderedPrincipalChowCap_mk (δ : CycleDimensionFunction X) (n : ℤ) (c : degreeCycles δ (n+1+1)) :
    orderedPrincipalChowCap s a b i e hf δ n (QuotientAddGroup.mk c) =
      supportedDoubleCut i a b δ n c := by
  let B : Z(b) ↪ X := ⟨j(b),(j(b)).isClosedEmbedding.injective⟩
  let A : Z(r) ↪ Z(b) := ⟨j(r),(j(r)).isClosedEmbedding.injective⟩
  let H : Z(r) ↪ D := ⟨e.hom,e.hom.injective⟩
  let J : D ↪ X := ⟨i,i.isClosedEmbedding.injective⟩
  let C := scalarCut b c.val
  let z : degreeCycles (δ.onClosed (j(b))) (n+1) :=
    restrictGraded _ δ (n+1) B (fun _ ↦ rfl) (gradedScalarCut b δ (n+1) c)
  have h1 : principalSupportChowCap b s δ (n+1) (QuotientAddGroup.mk c) = QuotientAddGroup.mk z := by
    rw [principalSupportChowCap_mk, scalarSupportCap_representation]
    rfl
  unfold orderedPrincipalChowCap
  simp only [AddMonoidHom.comp_apply,h1,principalSupportChowCap_mk,scalarSupportCap_representation]
  apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences (δ.onClosed i) n))
  apply Subtype.ext
  change cycleExtend H (cycleRestrict A (scalarCut r (cycleRestrict B C))) = cycleRestrict J (scalarCut a C)
  have hC : cycleExtend B (cycleRestrict B C) = C := scalarCut_extend_restrict b c.val
  have hD : scalarCut a C = cycleExtend B (scalarCut r (cycleRestrict B C)) := by
    conv_lhs => rw [←hC]
    exact scalarCut_closed (j(b)) a _
  rw [hD]
  ext x
  obtain ⟨y,rfl⟩ := e.hom.surjective x
  change cycleExtend H _ (H y) = cycleExtend B _ (i (e.hom y))
  rw [cycleExtend_apply_image,show i (e.hom y) = (j(b)) ((j(r)) y) from congrArg (fun g : Z(r) ⟶ X ↦ g y) hf]
  change _ = cycleExtend B _ (B ((j(r)) y))
  rw [cycleExtend_apply_image]
  rfl

/-- Exchanging the two generators of the ideal does not change its scheme,
including its scheme structure. -/
def jointZeroSwapIso : (jointZeroIdeal b a).subscheme ≅ (jointZeroIdeal a b).subscheme where
  hom := Scheme.IdealSheafData.inclusion (show jointZeroIdeal a b ≤ jointZeroIdeal b a by rw [jointZeroIdeal,jointZeroIdeal,sup_comm])
  inv := Scheme.IdealSheafData.inclusion (show jointZeroIdeal b a ≤ jointZeroIdeal a b by rw [jointZeroIdeal,jointZeroIdeal,sup_comm])
  hom_inv_id := by apply (cancel_mono (jointZeroIdeal b a).subschemeι).mp; simp
  inv_hom_id := by apply (cancel_mono (jointZeroIdeal a b).subschemeι).mp; simp

@[reassoc (attr := simp)] theorem jointZeroSwapIso_over :
    (jointZeroSwapIso a b).hom ≫ (jointZeroIdeal a b).subschemeι = (jointZeroIdeal b a).subschemeι :=
  Scheme.IdealSheafData.inclusion_subschemeι _

/-- The two principal supported Cartier operations commute as homomorphisms
from the actual Chow group into the Chow group of the joint zero scheme.
Neither equation nor their pair needs to be a regular sequence. -/
theorem principalSupportChowCap_comm (δ : CycleDimensionFunction X) (n : ℤ) :
    let I := (jointZeroIdeal a b).subschemeι
    letI := noetherian_of_immersion I
    orderedPrincipalChowCap s a b I (orderedScalarZeroIso a b) (orderedScalarZeroIso_over a b) δ n =
      orderedPrincipalChowCap s b a I ((orderedScalarZeroIso b a) ≪≫ jointZeroSwapIso a b)
        (by simp [I]) δ n := by
  let I := (jointZeroIdeal a b).subschemeι
  letI := noetherian_of_immersion I
  dsimp only
  apply AddMonoidHom.ext
  intro z
  induction z using QuotientAddGroup.induction_on with
  | _ c =>
    rw [orderedPrincipalChowCap_mk,orderedPrincipalChowCap_mk]
    exact DFunLike.congr_fun (supportedDoubleCut_comm s a b δ n) c

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame