/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalPartFunctoriality
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveHyperplaneChern

/-! # Base change of a whole expected-dimensional zero cycle

These formulas concern the actual scheme structure, not the reduced
closed set, and do not require the section to be transverse. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open Projectivization Relative ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem pure_degree_le {s : X ⟶ Spec (.of K)} [LocallyOfFiniteType s]
    {r : ℕ} (hr : PureFieldDimension s r) (x : X) :
    (CycleDimensionFunction.ofField s).dim x ≤ r := by
  by_contra! h
  have hc := coheight_eq_complement_degree s hr x
  rw [Int.toNat_of_nonpos (by omega),Nat.cast_zero] at hc
  have he := hr ⟨x,(mem_genericPoints_iff_coheight_zero x).mpr hc⟩
  exact (ne_of_gt h) he

theorem fieldDimension_le_base_add {j : X ⟶ Y} [LocallyOfFiniteType j]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] {r : ℕ} (hr : FibersOfPureDimension j r) (x : X) :
    (CycleDimensionFunction.ofField (j ≫ s)).dim x ≤
      (CycleDimensionFunction.ofField s).dim (j x)+r := by
  let := fiber_locallyOfFiniteType j (j x)
  let w := j.asFiber x
  have h := fieldDimension_fiber j s (j x) w
  have hb := pure_degree_le (hr (j x)) w
  rw [j.fiberι_asFiber] at h
  exact h.le.trans (add_le_add_right hb _)

theorem flatPull_closedSubschemeCycle (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j] [Flat j]
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y] (I : Y.IdealSheafData) :
    fiberPullCycle j (closedSubschemeCycle I) = closedSubschemeCycle (I.comap j) := by
  let := noetherian_of_immersion I.subschemeι
  let := noetherian_of_immersion (pullback.fst j I.subschemeι)
  change fiberPullCycle j (cycleExtend ⟨I.subschemeι,I.subschemeι.isClosedEmbedding.injective⟩
    (fundamentalCycle I.subscheme)) = closedSubschemeCycle (pullback.fst j I.subschemeι).ker
  rw [fiberPullCycle_closed j I.subschemeι, fiberPullCycle_fundamental,closedSubschemeCycle_kernel]

theorem flatPull_closedFundamentalFamily (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j] [Flat j]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] {r : ℕ}
    (hr : FibersOfPureDimension j r) (I : Y.IdealSheafData) :
    letI := noetherianOverField s
    letI := noetherianOverField (j ≫ s)
    Graded.pull j s (j ≫ s) rfl hr (fieldClosedFundamentalFamily s I) =
      fieldClosedFundamentalFamily (j ≫ s) (I.comap j) := by
  let := noetherianOverField s
  let := noetherianOverField (j ≫ s)
  funext p
  rw [Graded.pull_apply j s (j ≫ s) rfl hr p (p-r) (by omega)]
  have H (k : ℤ) (hp : p=k+r) : fieldFlatChowPull j s (j ≫ s) rfl hr k p hp
      (fieldClosedFundamentalFamily s I k) = fieldClosedFundamentalFamily (j ≫ s) (I.comap j) p := by
    subst p
    apply congrArg (QuotientAddGroup.mk' (rationalEquivalences _ _))
    exact (fiberPullGraded_dimensionPart j s hr k _).trans (by rw [flatPull_closedSubschemeCycle])
  exact H _ (by omega)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
