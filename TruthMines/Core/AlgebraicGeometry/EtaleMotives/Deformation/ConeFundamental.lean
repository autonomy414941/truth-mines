/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ChowSpecialization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.IntegralFamily
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalSupportFundamental
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorPresentation

/-! # The specialization of the fundamental cycle -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {F : Type u} [Field F] {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
  (base : X ⟶ Spec (.of F)) [LocallyOfFiniteType base] (I : X.IdealSheafData)
local notation "T" => globalDeformation I
local notation "C" => globalNormalCone I
local notation "i" => globalConeInclusion I
local notation "j" => productInclusion I base
local notation "t" => timeSection I
local notation "hO" => scalarLineRankOne (X := T)
local notation "v" => scalarLineSection (t)
local notation "D" => sectionZeroScheme (hO) (v)
local notation "e" => coneTimeZeroIso I
local notation "sT" => globalToOriginal I ≫ base

instance centerProjection_locallyOfFiniteType : LocallyOfFiniteType (normalConeToCenter I) := by
  have : LocallyOfFiniteType (normalConeToCenter I ≫ I.subschemeι) := by rw [normalConeToCenter_ambient]; infer_instance
  exact locallyOfFiniteType_of_comp _ I.subschemeι

/-- The cone's intrinsic grading can equivalently be read over its center. -/
theorem intrinsicConeGrading_overCenter :
    CycleDimensionFunction.ofField ((i) ≫ sT) =
      CycleDimensionFunction.ofField (normalConeToCenter I ≫ I.subschemeι ≫ base) :=
  ofField_congr (by rw [← Category.assoc,← normalConeToCenter_ambient,Category.assoc])

include base in
theorem timeSection_ne_zero [IsIntegral X] : t ≠ 0 := by
  intro ht
  have h := zero_range_product base I
  rw [SingularTame.scalarZero_range,ht,Scheme.basicOpen_zero] at h
  have y := genericPoint (↑(pullback base (torusBase F) : Scheme.{u}))
  have hy : (j) y ∈ (Set.range (j))ᶜ := h ▸ (by simp : (j) y ∈ ((⊥ : (globalDeformation I).Opens) : Set T)ᶜ)
  exact hy ⟨y,rfl⟩

/-- Under the canonical isomorphism the time-zero fundamental cycle is
transported with its intrinsic scheme-theoretic generic lengths. -/
theorem timeZero_extend_fundamental :
    cycleExtend (X := D) (Y := C) ⟨(e).inv,(e).inv.isClosedEmbedding.injective⟩ (fundamentalCycle D) =
      fundamentalCycle C := by
  ext x
  obtain ⟨d,rfl⟩ := (e).inv.surjective x
  exact (cycleExtend_apply_image (X := D) (Y := C) ⟨(e).inv,(e).inv.isClosedEmbedding.injective⟩ (fundamentalCycle D) d).trans (fundamentalCycle_iso_apply (e).symm d).symm

/-- The fundamental class of the whole deformation specializes to the fundamental
cycle of the scheme-theoretic normal cone, including its multiplicities. -/
theorem productChowSpecialization_fundamental_of_cut (hcut : SingularTame.scalarCut (t) (fundamentalCycle T) =
      closedSubschemeCycle (sectionZeroIdeal (hO) (v))) (δ : CycleDimensionFunction T) (n : ℤ)
    (ht : fundamentalCycle T ∈ degreeCycles δ (n+1)) :
    ∃ hc : fundamentalCycle C ∈ degreeCycles (δ.onClosed (i)) n,
      productChowSpecialization base I δ n (openChowRestrict (j) δ (n+1)
        (QuotientAddGroup.mk (⟨fundamentalCycle T,ht⟩ : degreeCycles δ (n+1)))) =
        QuotientAddGroup.mk (⟨fundamentalCycle C,hc⟩ : degreeCycles (δ.onClosed (i)) n) := by
  obtain ⟨hd,eq⟩ := SingularTame.principalSupportChowCap_fundamental_of_cut (t) (sT) hcut δ n ht
  rw [productChowSpecialization_restrict,eq]
  let a := extendGraded (δ.onClosed (sectionZeroImmersion (hO) (v))) (δ.onClosed (i)) n
    ⟨(e).inv,(e).inv.isClosedEmbedding.injective⟩
    (fun x ↦ congrArg (fun f : D ⟶ T ↦ δ.dim (f x)) (coneTimeZeroIso_inv_fac I))
    ⟨fundamentalCycle D,hd⟩
  have h : a.val = fundamentalCycle C := timeZero_extend_fundamental I
  exact ⟨h ▸ a.prop, congrArg (QuotientAddGroup.mk' _) (Subtype.ext h)⟩

theorem productChowSpecialization_fundamental [IsIntegral X] (δ : CycleDimensionFunction T) (n : ℤ)
    (ht : fundamentalCycle T ∈ degreeCycles δ (n+1)) :
    ∃ hc : fundamentalCycle C ∈ degreeCycles (δ.onClosed (i)) n,
      productChowSpecialization base I δ n (openChowRestrict (j) δ (n+1)
        (QuotientAddGroup.mk (⟨fundamentalCycle T,ht⟩ : degreeCycles δ (n+1)))) =
        QuotientAddGroup.mk (⟨fundamentalCycle C,hc⟩ : degreeCycles (δ.onClosed (i)) n) := by
  letI := integralDeformation base I
  exact productChowSpecialization_fundamental_of_cut base I (SingularTame.scalarCut_fundamental (t) (timeSection_ne_zero base I)) δ n ht

local notation "G" => pullback base (torusBase F)
local notation "π" => pullback.fst base (torusBase F)
local notation "Δ" => CycleDimensionFunction.ofField (sT)

theorem fundamental_flatPull_product (n : ℤ)
    (hx : fundamentalCycle X ∈ degreeCycles (.ofField base) n) :
    ∃ hu : fundamentalCycle (G) ∈ degreeCycles ((Δ).onOpen (j)) (n+1),
      pullToPunctured base I n (QuotientAddGroup.mk (⟨fundamentalCycle X,hx⟩ : degreeCycles (.ofField base) n)) =
        QuotientAddGroup.mk (⟨fundamentalCycle (G),hu⟩ : degreeCycles ((Δ).onOpen (j)) (n+1)) := by
  let f := (j) ≫ sT
  have over : (π) ≫ base = f := by dsimp only [f]; rw [← Category.assoc,productInclusion_toOriginal]
  let x : degreeCycles (.ofField base) n := ⟨fundamentalCycle X,hx⟩
  let a := fiberPullGradedCompatible (π) base f over (productProjection_pureOne F base) n (n+1) rfl x
  have eq : a.val = fundamentalCycle (G) := fiberPullCycle_fundamental (π)
  have ha : fundamentalCycle (G) ∈ degreeCycles (.ofField f) (n+1) := eq ▸ a.prop
  have eδ := ofField_onOpen (j) (sT)
  have hu : fundamentalCycle (G) ∈ degreeCycles ((Δ).onOpen (j)) (n+1) := eδ.symm ▸ ha
  refine ⟨hu,?_⟩
  change specializationChowRegrade eδ.symm (n+1) (QuotientAddGroup.mk a) = _
  have ea : a = ⟨fundamentalCycle (G),ha⟩ := Subtype.ext eq
  rw [ea]
  exact specializationChowRegrade_mk eδ.symm _ _ _ _

theorem specializationToNormalCone_fundamental_of_cut (n : ℤ)
    (hx : fundamentalCycle X ∈ degreeCycles (.ofField base) n)
    (ht : fundamentalCycle T ∈ degreeCycles (Δ) (n+1))
    (hcut : SingularTame.scalarCut (t) (fundamentalCycle T) = closedSubschemeCycle (sectionZeroIdeal (hO) (v))) :
    ∃ hc : fundamentalCycle C ∈ degreeCycles (.ofField ((i) ≫ sT)) n,
      specializationToNormalCone base I n (QuotientAddGroup.mk (⟨fundamentalCycle X,hx⟩ : degreeCycles (.ofField base) n)) =
        QuotientAddGroup.mk (⟨fundamentalCycle C,hc⟩ : degreeCycles (.ofField ((i) ≫ sT)) n) := by
  obtain ⟨hu,hp⟩ := fundamental_flatPull_product base I n hx
  let a : degreeCycles (Δ) (n+1) := ⟨fundamentalCycle T,ht⟩
  let b : degreeCycles ((Δ).onOpen (j)) (n+1) := ⟨fundamentalCycle (G),hu⟩
  have emb : openGradedRestrict (j) (Δ) (n+1) a = b := by
    apply Subtype.ext
    ext y
    change fundamentalCycle T ((j) y) = fundamentalCycle (G) y
    exact (fiberPullCycle_apply_open (j) _ y).symm.trans (congrArg (fun g : AlgebraicCycle (G) ℤ ↦ g y)
      (fiberPullCycle_fundamental (j)))
  obtain ⟨hc,hs⟩ := productChowSpecialization_fundamental_of_cut base I hcut (Δ) n ht
  have hq : openChowRestrict (j) (Δ) (n+1) (QuotientAddGroup.mk a) = QuotientAddGroup.mk b :=
    congrArg (QuotientAddGroup.mk' _) emb
  have eδ := ofField_onClosed (i) (sT)
  have hcf : fundamentalCycle C ∈ degreeCycles (.ofField ((i) ≫ sT)) n := eδ ▸ hc
  refine ⟨hcf,?_⟩
  change intrinsicConeGrading base I n (productChowSpecialization base I (Δ) n (pullToPunctured base I n _)) = _
  rw [hp,← hq,hs]
  exact specializationChowRegrade_mk eδ _ _ _ _

/-- Fulton §5.2 on the fundamental class: specializing the ambient integral
scheme gives its entire normal cone with its actual generic multiplicities. -/
theorem specializationToNormalCone_fundamental [IsIntegral X] (n : ℤ)
    (hx : fundamentalCycle X ∈ degreeCycles (.ofField base) n) :
    ∃ hc : fundamentalCycle C ∈ degreeCycles (.ofField ((i) ≫ sT)) n,
      specializationToNormalCone base I n (QuotientAddGroup.mk (⟨fundamentalCycle X,hx⟩ : degreeCycles (.ofField base) n)) =
        QuotientAddGroup.mk (⟨fundamentalCycle C,hc⟩ : degreeCycles (.ofField ((i) ≫ sT)) n) := by
  letI := integralDeformation base I
  obtain ⟨hu,hp⟩ := fundamental_flatPull_product base I n hx
  have ht : fundamentalCycle T ∈ degreeCycles (Δ) (n+1) := by
    rw [fundamentalCycle_eq_pointBasisOne]
    apply pointBasisOne_mem_degree
    have hy := (mem_degreeCycles _ _ _).mp hu (genericPoint (↑(G : Scheme.{u}))) (by rw [fundamentalCycle_eq_pointBasisOne]; simp [pointBasisOne_apply])
    change (Δ).dim ((j) (genericPoint (↑(G : Scheme.{u})))) = n+1 at hy
    rwa [genericPoint_eq_of_isOpenImmersion] at hy
  exact specializationToNormalCone_fundamental_of_cut base I n hx ht
    (SingularTame.scalarCut_fundamental (t) (timeSection_ne_zero base I))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
