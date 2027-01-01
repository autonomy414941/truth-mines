/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ClosureSpecialization

/-! # Specialization of every integral closed subvariety -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {F : Type u} [Field F] {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
  (base : X ⟶ Spec (CommRingCat.of F)) [LocallyOfFiniteType base] (I : X.IdealSheafData)
  (V : IntegralSubscheme X)
local notation "j" => productInclusion I base
local notation "i" => globalConeInclusion I
local notation "T" => globalDeformation I
local notation "C" => globalNormalCone I
local notation "G" => pullback base (torusBase F)
local notation "sV" => V.inclusion ≫ base
local notation "P" => pullback (sV) (torusBase F)
local notation "π" => pullback.fst base (torusBase F)
local notation "πV" => pullback.fst (sV) (torusBase F)
local notation "sT" => globalToOriginal I ≫ base
local notation "Δ" => CycleDimensionFunction.ofField (sT)

/-- The actual inclusion of V × Gₘ into X × Gₘ. -/
def integralProductInclusion : P ⟶ G :=
  pullback.lift ((πV) ≫ V.inclusion) (pullback.snd _ _) (by rw [Category.assoc,pullback.condition])

theorem integralProductCartesian : IsPullback (integralProductInclusion base V) (πV) (π) V.inclusion := by
  apply IsPullback.of_right (t := (IsPullback.of_hasPullback base (torusBase F)).flip)
  · rw [show integralProductInclusion base V ≫ pullback.snd base (torusBase F) = _ from pullback.lift_snd ..]
    exact (IsPullback.of_hasPullback (sV) (torusBase F)).flip
  · exact pullback.lift_fst ..

instance : IsClosedImmersion (integralProductInclusion base V) :=
  MorphismProperty.of_isPullback (integralProductCartesian base V).flip (inferInstance : IsClosedImmersion V.inclusion)

local instance : _root_.AlgebraicGeometry.IsNoetherian V.carrier := noetherian_of_immersion V.inclusion

/-- Generic point of the actual closed product V × Gₘ in the punctured deformation. -/
def puncturedSubvarietyPoint : ↑(G : Scheme.{u}) :=
  integralProductInclusion base V (genericPoint (↑(P : Scheme.{u})))

private theorem fiberPull_subvariety :
    fiberPullCycle (π) (pointBasisOne X (V.inclusion (genericPoint V.carrier))) =
      pointBasisOne (G) (puncturedSubvarietyPoint base V) := by
  let g := integralProductInclusion base V
  have h := fiberPullCycle_closed_square (integralProductCartesian base V) (fundamentalCycle V.carrier)
  rw [fundamentalCycle_eq_pointBasisOne V.carrier,cycleExtend_pointBasisOne] at h
  rw [← fundamentalCycle_eq_pointBasisOne V.carrier,fiberPullCycle_fundamental,
    fundamentalCycle_eq_pointBasisOne,cycleExtend_pointBasisOne] at h
  exact h

/-- For every integral closed V the specialization of [V] is the fundamental cycle
of the time-zero intersection with the closure of its genuine product V × Gₘ, as
a class **on the cone**. Both the closure and the time-zero scheme structure enter
the construction; reduced support is not substituted. -/
theorem specializationToNormalCone_subvariety (n : ℤ)
    (hv : (CycleDimensionFunction.ofField base).dim (V.inclusion (genericPoint V.carrier)) = n) :
    ∃ hc : closureTimeCycle base I (puncturedSubvarietyPoint base V) ∈ degreeCycles (.ofField ((i) ≫ sT)) n,
      specializationToNormalCone base I n (QuotientAddGroup.mk (⟨pointBasisOne X (V.inclusion (genericPoint V.carrier)),
        pointBasisOne_mem_degree _ _ _ hv⟩ : degreeCycles (.ofField base) n)) =
      QuotientAddGroup.mk (⟨closureTimeCycle base I (puncturedSubvarietyPoint base V),hc⟩ : degreeCycles (.ofField ((i) ≫ sT)) n) := by
  let x := V.inclusion (genericPoint V.carrier)
  let y := puncturedSubvarietyPoint base V
  let f := (j) ≫ sT
  let a : degreeCycles (.ofField base) n := ⟨pointBasisOne X x,pointBasisOne_mem_degree _ _ _ hv⟩
  have over : (π) ≫ base = f := by dsimp only [f]; rw [←Category.assoc,productInclusion_toOriginal]
  let b := fiberPullGradedCompatible (π) base f over (productProjection_pureOne F base) n (n+1) rfl a
  have eq : b.val = pointBasisOne (G) y := fiberPull_subvariety base V
  have hf : pointBasisOne (G) y ∈ degreeCycles (.ofField f) (n+1) := eq ▸ b.prop
  have eδ := ofField_onOpen (j) (sT)
  have hu : pointBasisOne (G) y ∈ degreeCycles ((Δ).onOpen (j)) (n+1) := eδ.symm ▸ hf
  have hy := (mem_degreeCycles _ _ _).mp hu y (by simp [pointBasisOne_apply])
  let b' : degreeCycles ((Δ).onOpen (j)) (n+1) := ⟨pointBasisOne (G) y,hu⟩
  have hp : pullToPunctured base I n (QuotientAddGroup.mk a) = QuotientAddGroup.mk b' := by
    change specializationChowRegrade eδ.symm (n+1) (QuotientAddGroup.mk b) = _
    rw [show b = ⟨pointBasisOne (G) y,hf⟩ from Subtype.ext eq]
    exact specializationChowRegrade_mk eδ.symm _ _ _ _
  obtain ⟨hc,hp'⟩ := productChowSpecialization_point base I y (Δ) n hy
  have η := ofField_onClosed (i) (sT)
  have hcf : closureTimeCycle base I y ∈ degreeCycles (.ofField ((i) ≫ sT)) n := η ▸ hc
  refine ⟨hcf,?_⟩
  change intrinsicConeGrading base I n (productChowSpecialization base I (Δ) n (pullToPunctured base I n (QuotientAddGroup.mk a))) = _
  rw [hp,hp']
  exact specializationChowRegrade_mk η _ _ _ _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
