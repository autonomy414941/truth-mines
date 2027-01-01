/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveCylinderOperators
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeAffineChart

/-! # Homotopy invariance for integral Chow groups of the affine line

The actual flat pullback to the relative affine line is an isomorphism over
every field for separated finite-type schemes. The base
may be singular, nonreduced or reducible. No supplied inverse, numerical
equivalence, or choice of a representative on the source is assumed.
This is the trivial-line-bundle case of Stacks 42.32.2 (0B74); its
finite-rank extension is the constant-bundle case of 42.36.3 (02TY).
-/

open _root_.AlgebraicGeometry CategoryTheory Limits
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (n : Type u) [Unique n]
variable (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [_root_.AlgebraicGeometry.IsNoetherian X]
variable [_root_.AlgebraicGeometry.IsNoetherian 𝔸(n; X)]

namespace ChowPush.ProjectiveLine

private theorem zero_of_equal_cycle {T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian T]
    {δ ε : CycleDimensionFunction T} (e : δ = ε) (k : ℤ)
    {a : degreeCycles δ k} {b : degreeCycles ε k} (h : a.val = b.val)
    (hb : QuotientAddGroup.mk' _ b = (0 : ChowGroup ε k)) :
    QuotientAddGroup.mk' _ a = (0 : ChowGroup δ k) := by
  subst ε
  rwa [show a = b from Subtype.ext h]

theorem restrict_cylinder_zero (b : Bool) (k : ℤ) (a : ChowGroup (.ofField s) k)
    (ha : chowFlatPull (𝔸(n; X) ↘ X) s (affineLine_pureOne n X) k a = 0) :
    fieldOpenChowRestrict (overBase s) (affineChartOver K n s (!b)) (k+1) (cylinderPull s k a) = 0 := by
  let j := affineChartOver K n s (!b)
  let q := projection K s
  let t := overBase s
  let p := 𝔸(n; X) ↘ X
  have eq : j ≫ q = p := affineChartOver_projection K n s _
  have et : j ≫ t = p ≫ s := by change j ≫ q ≫ s = _; rw [← Category.assoc,eq]
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  rw [chowFlatPull_mk] at ha
  rw [← fieldFlatChowPull_open]
  apply zero_of_equal_cycle (ofField_congr et) (k+1) _ ha
  change fiberPullCycle j (fiberPullCycle q c.val) = fiberPullCycle p c.val
  have h := fiberPullCycle_comp j q c.val
  have he (u : 𝔸(n; X) ⟶ X) [LocallyOfFiniteType u] [QuasiCompact u] (hu : u = p) :
      fiberPullCycle u c.val = fiberPullCycle p c.val := by subst u; rfl
  exact h.symm.trans (he _ eq)

end ChowPush.ProjectiveLine
open ChowPush.ProjectiveLine

/-- Homotopy invariance, in the injective direction missing from the
localization generation theorem. The group is graded by the dimension
of the algebraic cycles; the affine coordinate shifts the degree by one. -/
theorem chowAffineLinePull_injective [IsSeparated s] (k : ℤ) :
    Function.Injective (chowFlatPull (𝔸(n; X) ↘ X) s (affineLine_pureOne n X) k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  let b := false
  let m := marked K s b
  let j := affineChartOver K n s (!b)
  let t := overBase s
  have hcut := (chow_localization_over_field t m j (marked_affineChartOver_complement K n s b) (k+1)).1
  obtain ⟨w,hw⟩ := (hcut (cylinderPull s k a)).mp (restrict_cylinder_zero n s b k a ha)
  have hz := cap_closedMarked s b k w
  rw [hw,cap_cylinderPull s b k a] at hz
  have hp : markedPush s b k a = 0 := neg_eq_zero.mp hz
  have hproj := project_markedPush s b k a
  rwa [hp,map_zero,eq_comm] at hproj

/-- All-degree integral additive equivalence induced by the genuine
flat pullback of the native relative affine line over a separated finite-type scheme. -/
def chowAffineLineHomotopyEquiv [IsSeparated s] (k : ℤ) :
    ChowGroup (.ofField s) k ≃+ ChowGroup (.ofField ((𝔸(n; X) ↘ X) ≫ s)) (k+1) :=
  AddEquiv.ofBijective _ ⟨chowAffineLinePull_injective n s k,chowAffineLinePull_surjective n s k⟩

@[simp] theorem chowAffineLineHomotopyEquiv_apply [IsSeparated s] (k : ℤ)
    (a : ChowGroup (.ofField s) k) :
    chowAffineLineHomotopyEquiv n s k a = chowFlatPull (𝔸(n; X) ↘ X) s (affineLine_pureOne n X) k a := rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
