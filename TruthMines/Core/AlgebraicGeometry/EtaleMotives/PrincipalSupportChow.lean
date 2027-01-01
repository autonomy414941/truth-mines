/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ScalarSupportRepresentative
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ScalarCutClosed
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ConstantLineChowCap
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalSupportRelation

/-! # The supported intersection by a regular function descends to integral Chow groups -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
attribute [local instance] topOpenNonempty
variable (t : Γ(X,⊤))
local notation "hO" => scalarLineRankOne (X := X)
local notation "v" => scalarLineSection t
local notation "D" => sectionZeroScheme hO v
local notation "j" => sectionZeroImmersion hO v

def gradedScalarCut (δ : CycleDimensionFunction X) (n : ℤ) : degreeCycles δ (n+1) →+ degreeCycles δ n :=
  ((scalarCut t).comp (degreeCycles δ (n+1)).subtype).codRestrict (degreeCycles δ n) (fun c ↦ by
    apply cycle_mem_of_pointBasisOne ((degreeCycles δ n).comap (scalarCut t)) c.val
    intro x hx
    change scalarCut t (pointBasisOne X x) ∈ degreeCycles δ n
    rw [scalarCut_point]
    apply IntegralSubscheme.divisor_mem
    rw [pointClosure_generic]
    exact (mem_degreeCycles _ _ _).mp c.prop x hx)

theorem scalarSupportCap_representation (δ : CycleDimensionFunction X) (n : ℤ) :
    zeroSupportCycleCap hO v δ n = (QuotientAddGroup.mk' (rationalEquivalences (δ.onClosed j) n)).comp
      ((restrictGraded (δ.onClosed j) δ n ⟨j,(j).isClosedEmbedding.injective⟩ (fun _ ↦ rfl)).comp (gradedScalarCut t δ n)) := by
  apply degreeHom_ext_on_points
  intro x hx
  rw [zeroSupportCycleCap_point hO v δ n x hx, scalarSupport_degreeRepresentative]
  apply congrArg (QuotientAddGroup.mk' (rationalEquivalences (δ.onClosed j) _))
  apply Subtype.ext
  change cycleRestrict _ (scalarBranchCycle t x) = cycleRestrict _ (scalarCut t (pointBasisOne X x))
  rw [scalarCut_point]

private theorem restrict_section_square (W : IntegralSubscheme X) (c : AlgebraicCycle W.carrier ℤ) :
    let i := W.inclusion
    let hN := isRankOneSchemeModule_pullback i hO
    let vW := pullModuleSection i _ ⊤ v
    let ι := sectionZeroImmersion hN vW
    let wD := zeroIntersectionToSupport hO v W
    cycleRestrict ⟨j,(j).isClosedEmbedding.injective⟩
      (cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ c) =
      cycleExtend ⟨wD,wD.isClosedEmbedding.injective⟩ (cycleRestrict ⟨ι,ι.isClosedEmbedding.injective⟩ c) := by
  let i := W.inclusion
  let hN := isRankOneSchemeModule_pullback i hO
  let vW := pullModuleSection i _ ⊤ v
  let E := sectionZeroScheme hN vW
  let ι := sectionZeroImmersion hN vW
  let wD := zeroIntersectionToSupport hO v W
  have hr : Set.range wD = (j) ⁻¹' Set.range i := by
    change Set.range (((pullback.snd i (j)) : _ → _) ∘ ((sectionZeroBaseChangeIso i hO v).hom : _ → _)) = _
    rw [Set.range_comp,(sectionZeroBaseChangeIso i hO v).hom.surjective.range_eq,Set.image_univ,Scheme.Pullback.range_snd]
  dsimp only
  ext z
  by_cases hz : z ∈ Set.range wD
  · obtain ⟨e,rfl⟩ := hz
    change cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ c ((j) (wD e)) =
      cycleExtend ⟨wD,wD.isClosedEmbedding.injective⟩ (cycleRestrict ⟨ι,ι.isClosedEmbedding.injective⟩ c) (wD e)
    rw [show (j) (wD e) = i (ι e) from congrArg (fun m : E ⟶ X ↦ m e) (zeroIntersectionToSupport_fac hO v W)]
    exact (cycleExtend_apply_image (X := W.carrier) (Y := X) _ c (ι e)).trans
      (cycleExtend_apply_image (X := E) (Y := D) ⟨wD,wD.isClosedEmbedding.injective⟩
        (cycleRestrict ⟨ι,ι.isClosedEmbedding.injective⟩ c) e).symm
  · change cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ c ((j) z) =
      cycleExtend ⟨wD,wD.isClosedEmbedding.injective⟩ _ z
    exact (cycleExtend_apply_outside (X := W.carrier) (Y := X) _ _ (fun h ↦ hz (hr ▸ h))).trans
      (cycleExtend_apply_outside (X := E) (Y := D) _ _ hz).symm

variable {k : Type u} [Field k] (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s]

include s in
/-- For every integral closed presentation in any algebraic scheme, a principal divisor
is annihilated in the Chow group of the genuine zero scheme. -/
theorem scalarSupportCap_principal (δ : CycleDimensionFunction X) (n : ℤ) (W : IntegralSubscheme X)
    (hd : δ.dim (W.inclusion (genericPoint W.carrier)) = n+1+1) (f : W.carrier.functionFieldˣ) :
    zeroSupportCycleCap hO v δ n (W.divisorInDegree δ (n+1) hd f.val) = 0 := by
  let i := W.inclusion
  let hN := isRankOneSchemeModule_pullback i hO
  let vW := pullModuleSection i _ ⊤ v
  let E := sectionZeroScheme hN vW
  let ι := sectionZeroImmersion hN vW
  let wD := zeroIntersectionToSupport hO v W
  let δW := δ.onClosed i
  let tW := i.appTop t
  let eE : E ↪ W.carrier := ⟨ι,ι.isClosedEmbedding.injective⟩
  let eD : E ↪ D := ⟨wD,wD.isClosedEmbedding.injective⟩
  have hex : ∃ c ∈ rationalEquivalences (δW.onClosed ι) n, c.val = cycleRestrict eE (scalarCut tW (principalCycle f.val)) := by
    by_cases ht : tW = 0
    · refine ⟨0,AddSubgroup.zero_mem _,?_⟩
      rw [ht,scalarCut_zero,map_zero]; rfl
    · have hr : Set.range ι = (W.carrier.basicOpen tW : Set W.carrier)ᶜ := by
        change Set.range (sectionZeroIdeal hN vW).subschemeι = _
        rw [Scheme.IdealSheafData.range_subschemeι,pulled_scalar_ideal i t]
        change W.carrier.zeroLocus (U := ⊤) (Ideal.span {tW} : Ideal Γ(W.carrier,⊤)) = _
        rw [W.carrier.zeroLocus_span,W.carrier.zeroLocus_singleton]
      have H := horizontal_restriction_isRelation (i ≫ s) ι tW ht f hr δW
      have hn : δW.dim (genericPoint W.carrier)-2 = n := by change δ.dim (W.inclusion _) - 2 = n; omega
      rw [hn] at H
      simpa only [scalarCut_principal] using H
  obtain ⟨c,hc,he⟩ := hex
  have hzero : (QuotientAddGroup.mk' (rationalEquivalences (δW.onClosed ι) n)) c = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hc
  let push := closedChowPushCompatible wD (δW.onClosed ι) (δ.onClosed j) n (supportDim_inter hO v W δ)
  have hz := congrArg push hzero
  rw [map_zero] at hz
  rw [scalarSupportCap_representation]
  apply Eq.trans _ hz
  apply congrArg (QuotientAddGroup.mk' (rationalEquivalences (δ.onClosed j) n))
  apply Subtype.ext
  change cycleRestrict ⟨j,(j).isClosedEmbedding.injective⟩
    (scalarCut t (cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ (principalCycle f.val))) = cycleExtend eD c.val
  rw [scalarCut_closed,he]
  exact restrict_section_square t W _

/-- Support-valued cap with a principal Cartier equation. No regularity or smoothness,
proper support, reducedness of the zero scheme, or separability of the base field
is assumed. In fact the formula also works for a zero divisor. -/
def principalSupportChowCap (δ : CycleDimensionFunction X) (n : ℤ) :
    ChowGroup δ (n+1) →+ ChowGroup (δ.onClosed j) n :=
  ChowGroup.lift δ (n+1) (zeroSupportCycleCap hO v δ n) (fun W hd f hf ↦
    scalarSupportCap_principal t s δ n W hd (Units.mk0 f hf))

@[simp] theorem principalSupportChowCap_mk (δ : CycleDimensionFunction X) (n : ℤ) (c : degreeCycles δ (n+1)) :
    principalSupportChowCap t s δ n (QuotientAddGroup.mk c) = zeroSupportCycleCap hO v δ n c := rfl

/-- The scalar section has trivial restriction line. Its supported Gysin homomorphism
annihilates the classes pushed from the fibre, in the Chow group of that fibre itself. -/
theorem principalSupportChowCap_self (δ : CycleDimensionFunction X) (n : ℤ) :
    (principalSupportChowCap t s δ n).comp (closedChowPush j δ (n+1)) = 0 := by
  apply AddMonoidHom.ext
  intro a
  induction a using QuotientAddGroup.induction_on with
  | _ c =>
    exact DFunLike.congr_fun (zeroSupportCycleCap_self_of_frame hO v δ n (schemeUnitPullback j).symm) c

/-- Forgetting support instead gives the first Chern class of the trivial line,
hence zero on the ambient Chow group. This is distinct from self-intersection. -/
theorem principalSupportChowCap_push (δ : CycleDimensionFunction X) (n : ℤ) :
    (closedChowPush j δ n).comp (principalSupportChowCap t s δ n) = 0 := by
  apply AddMonoidHom.ext
  intro a
  induction a using QuotientAddGroup.induction_on with
  | _ c =>
    have eq := (zeroSupportCycleCap_push hO v δ n).trans
      (lineBundleCapCycles_of_globalFrame δ n (Iso.refl (SheafOfModules.unit X.ringCatSheaf)))
    exact DFunLike.congr_fun eq c

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
