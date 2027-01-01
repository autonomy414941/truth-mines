/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.ProperSegre

/-! # Purity of the completed normal cone

Every component of the exceptional Cartier divisor of the time blowup
has the expected dimension, even when its generic local rings have
nilpotents. No flatness of the center and no reduction is assumed. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup
open ChowPush SingularTame ProjectiveSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Z : Scheme.{u}} {K : Type u} [Field K]

/-- The actual zero scheme of an effective Cartier immersion in a pure
finite-type ambient is pure of codimension one. -/
theorem pureFieldDimension_effective [AlgebraicGeometry.IsNoetherian X]
    (b : Z ⟶ X) [IsClosedImmersion b] (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] {d : ℕ} (hp : PureFieldDimension s (d+1)) (hb : IsEffectiveCartierIdeal b.ker) :
    PureFieldDimension (b ≫ s) d := by
  let := noetherian_of_immersion b
  intro η
  let x := b η.val
  have hn : closedSubschemeCycle b.ker x ≠ 0 := by
    rw [closedSubschemeCycle_kernel]
    change cycleExtend ⟨b,b.isClosedEmbedding.injective⟩ (fundamentalCycle Z) (b η.val) ≠ 0
    have atη : cycleExtend (X := Z) (Y := X) ⟨b,b.isClosedEmbedding.injective⟩ (fundamentalCycle Z) (b η.val) =
        fundamentalCycle Z η.val := cycleExtend_apply_image (X := Z) (Y := X) ⟨b,b.isClosedEmbedding.injective⟩ (fundamentalCycle Z) η.val
    rw [atη,fundamentalCycle_apply,ite_eq_left η.prop]
    exact_mod_cast (genericMultiplicity_pos η.prop).ne'
  obtain ⟨V,hV⟩ := hb
  let i := V.idx x
  let j := V.f i
  obtain ⟨y,hy⟩ := V.covers x
  obtain ⟨a,_,ha⟩ := hV i
  let t := (Scheme.ΓSpecIso (V.X i)).inv a
  let := noetherian_of_immersion j
  have hJ : b.ker.comap j = Scheme.IdealSheafData.ofIdealTop (Ideal.span {t}) := principal_on_spec b.ker j a ha
  have hr := germ_regular_of_effective_principal t (hJ ▸ (show IsEffectiveCartierIdeal b.ker from ⟨V,hV⟩).comap_flat j)
  have hsp : PureFieldDimension (j ≫ s) (d+1) := by
    simpa only [Nat.add_zero] using pureFieldDimension_flat j s hp (pureDimension_openOverField j s)
  have hcycle := scalarCut_fundamental_of_regular (j ≫ s) hsp t (fun z ↦ regular_component_ne t z (hr z.val)) hr
  rw [principalSectionZeroIdeal,←hJ,←flatPull_closedSubschemeCycle] at hcycle
  have hnon : scalarCut t (fundamentalCycle (Spec (V.X i))) y ≠ 0 := by
    rw [hcycle,fiberPullCycle_apply_open,show j y = x from hy]; exact hn
  let δ := CycleDimensionFunction.ofField (j ≫ s)
  have hd : fundamentalCycle (Spec (V.X i)) ∈ degreeCycles δ ((d:ℤ)+1) :=
    fundamentalCycle_mem_of_genericDegree _ _ (fun z ↦ by simpa using hsp z)
  have hd' := (mem_degreeCycles δ (d:ℤ) _).mp (gradedScalarCut t δ (d:ℤ) ⟨_,hd⟩).prop y hnon
  have eo := congrArg (fun D : CycleDimensionFunction (Spec (V.X i)) ↦ D.dim y) (ofField_onOpen j s)
  have ec := congrArg (fun D : CycleDimensionFunction Z ↦ D.dim η.val) (ofField_onClosed b s)
  change (CycleDimensionFunction.ofField s).dim (j y) = δ.dim y at eo
  change (CycleDimensionFunction.ofField s).dim x = (CycleDimensionFunction.ofField (b ≫ s)).dim η.val at ec
  rw [show j y=x from hy] at eo
  exact ec.symm.trans (eo.trans hd')

namespace AtInfinity
open NormalDeformation
variable (I : X.IdealSheafData) (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s]
  [IsSeparated s]
local notation "π" => exceptionalToOldCenter I
local notation "B" => I.map (axisZero X)
local notation "π₀" => affineTimeBase X
omit [IsSeparated s] in
/-- The projective completion P(C⊕1) of the intrinsic normal cone has
the ambient dimension, for an arbitrary closed center. -/
theorem completed_normal_pure {d : ℕ} (hp : PureFieldDimension s d) :
    letI := noetherianOverField s
    letI := completionProper I
    PureFieldDimension (π ≫ I.subschemeι ≫ s) d := by
  let := noetherianOverField s
  let := noetherianOverField (π₀ ≫ s)
  let := noetherianProjectionProper B
  let := noetherianOverField (projection B ≫ π₀ ≫ s)
  let := completionProper I
  let v := (affineExceptionalIso I).inv
  let sZ := π ≫ I.subschemeι ≫ s
  let sB := divisorInBlowup B ≫ projection B ≫ π₀ ≫ s
  let := noetherianOverField sZ
  let := noetherianOverField sB
  have hv : v ≫ sB = sZ := by
    dsimp only [v,sB,sZ]
    rw [←affineExceptional_overField I s,Iso.inv_hom_id_assoc]
  have ha : PureFieldDimension (π₀ ≫ s) (d+1) := by
    simpa using pureFieldDimension_flat π₀ s hp (affineBundle_pureDimension PUnit.{u+1} X)
  have hB := pureFieldDimension_blowup B (π₀ ≫ s) ha
  have hz : PureFieldDimension sB d := pureFieldDimension_effective (divisorInBlowup B) _ hB
    (divisorInBlowup_ker B ▸ exceptional_ideal_effective B)
  have hx : PureFieldDimension (v ≫ sB) d := by
    simpa only [Nat.add_zero] using pureFieldDimension_flat v sB hz (pureDimension_openOverField v sB)
  intro z
  exact (congrArg (fun D : CycleDimensionFunction _ ↦ D.dim z.val) (ofField_congr hv.symm)).trans (hx z)

theorem segreClass_pure_component {d : ℕ} (hp : PureFieldDimension s d) (i : ℕ) :
    geometricSegreClass I s ((d:ℤ)-i) = geometricSegreMoment I s i ((d:ℤ)-i) := by
  classical
  let := noetherianOverField s
  let := completionProper I
  have h := completed_normal_pure I s hp
  rw [geometricSegreClass_eq_sum I s _ {i}]
  · simp
  · intro j hj
    apply Finset.mem_singleton.mpr
    obtain ⟨z,hz,eq⟩ := (ConeSegre.mem_componentDegrees _ _).mp ((ConeSegre.mem_relevantPowers _ _ _).mp hj)
    have v := h ⟨z,hz⟩
    change (CycleDimensionFunction.ofField _).dim z = _ at v
    omega
end AtInfinity
end TruthMines.Core.AlgebraicGeometry.Blowup
end
