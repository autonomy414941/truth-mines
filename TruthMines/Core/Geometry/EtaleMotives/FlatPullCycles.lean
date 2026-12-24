/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.FiberCycleDimension
public import TruthMines.Core.Geometry.EtaleMotives.IntegralExteriorFiber

/-! # Fibre pullback on integer cycles and its degree

The coefficient at a point of the source is its coefficient downstairs
times the length of the actual local ring of the scheme-theoretic fibre.
This cycle formula makes sense without flatness; flatness will be needed
for descent through rational equivalence.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order Module
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}

theorem fiber_noetherian (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j] (y : Y) :
    AlgebraicGeometry.IsNoetherian (j.fiber y) := by
  have : IsLocallyNoetherian (j.fiber y) := LocallyOfFiniteType.isLocallyNoetherian (j.fiberToSpecResidueField y)
  exact {}

/-- The cycle above one point uses all generic components of its actual fibre.
For a nonreduced fibre it need not be the reduced sum of its components. -/
def fiberPointCycle (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j] [CompactSpace X]
    (y : Y) : AlgebraicCycle X ℤ :=
  letI := fiber_noetherian j y
  cycleExtend (X := j.fiber y) (Y := X) ⟨j.fiberι y,(j.fiberι y).isEmbedding.injective⟩
    (fundamentalCycle _)

theorem fiberPointCycle_outside (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j] [CompactSpace X]
    (y : Y) (x : X) (h : j x ≠ y) : fiberPointCycle j y x = 0 := by
  apply cycleExtend_apply_outside (X := j.fiber y) (Y := X)
  change x ∉ Set.range (j.fiberι y)
  rw [j.range_fiberι]
  exact h

theorem fiberPointCycle_at (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j] [CompactSpace X]
    (y : Y) (w : j.fiber y) :
    fiberPointCycle j y (j.fiberι y w) =
      ((length ((j.fiber y).presheaf.stalk w) ((j.fiber y).presheaf.stalk w)).toNat : ℤ) := by
  let := fiber_noetherian j y
  refine (cycleExtend_apply_image (X := j.fiber y) (Y := X)
    ⟨j.fiberι y,(j.fiberι y).isEmbedding.injective⟩ (fundamentalCycle _) w).trans ?_
  rw [fundamentalCycle_apply]
  split_ifs with h
  · rfl
  · have htop : length ((j.fiber y).presheaf.stalk w) ((j.fiber y).presheaf.stalk w) = ⊤ :=
      Classical.byContradiction (fun hn ↦ h (generic_of_stalk_length_finite w hn))
    simp [htop]

/-- Linear pullback by the cycles of the actual point fibres. -/
def fiberPullCycle (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j] [CompactSpace X] [CompactSpace Y] :
    AlgebraicCycle Y ℤ →+ AlgebraicCycle X ℤ := extendPointCycles (fiberPointCycle j)

theorem fiberPullCycle_at (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j] [CompactSpace X] [CompactSpace Y]
    (a : AlgebraicCycle Y ℤ) (x : X) :
    fiberPullCycle j a x = a (j x) * fiberPointCycle j (j x) x := by
  let E : AlgebraicCycle X ℤ →+ ℤ := { toFun := fun c ↦ c x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact (evaluate_single_support E a (fiberPointCycle j) (j x)
    (fun y h ↦ fiberPointCycle_outside j y x (Ne.symm h))).trans (Int.zsmul_eq_mul ..)

/-- A coefficient formula in ambient local rings. Infinite length at a
non-generic point contributes zero, not a fictitious finite multiplicity. -/
theorem fiberPullCycle_stalk (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j] [CompactSpace X] [CompactSpace Y]
    (a : AlgebraicCycle Y ℤ) (x : X) :
    fiberPullCycle j a x = a (j x) * ((length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (j x))).map (j.stalkMap x).hom)).toNat : ℤ) := by
  rw [fiberPullCycle_at]
  congr 1
  have h := (fiberPointCycle_at j (j x) (j.asFiber x)).trans
    (congrArg (fun l : ℕ∞ ↦ (l.toNat : ℤ)) (fiber_stalk_length j (j x) (j.asFiber x)))
  let P (t : X) := fiberPointCycle j (j x) t = ((length (X.presheaf.stalk t) (X.presheaf.stalk t ⧸
    (IsLocalRing.maximalIdeal (Y.presheaf.stalk (j t))).map (j.stalkMap t).hom)).toNat : ℤ)
  exact (congrArg P (j.fiberι_asFiber x)).mp h

theorem fiberPullCycle_mem_degree (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j]
    [CompactSpace X] [CompactSpace Y] (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {r : ℕ} (hr : FibersOfPureDimension j r) (p : ℤ) (a : degreeCycles (.ofField f) p) :
    fiberPullCycle j a.val ∈ degreeCycles (.ofField (j ≫ f)) (p + r) := by
  intro x hx
  change fiberPullCycle j a.val x ≠ 0 at hx
  rw [fiberPullCycle_at] at hx
  have ha := (mem_degreeCycles _ _ _).mp a.property (j x) (left_ne_zero_of_mul hx)
  let w := j.asFiber x
  have hz := right_ne_zero_of_mul hx
  have hw : w ∈ genericPoints (j.fiber (j x)) := by
    by_contra hn
    apply hz
    have htop : length ((j.fiber (j x)).presheaf.stalk w) ((j.fiber (j x)).presheaf.stalk w) = ⊤ :=
      Classical.byContradiction (fun hn' ↦ hn (generic_of_stalk_length_finite w hn'))
    have h := fiberPointCycle_at j (j x) w
    rw [htop, ENat.toNat_top, Nat.cast_zero] at h
    exact (congrArg (fun t : X ↦ fiberPointCycle j (j x) t = 0) (j.fiberι_asFiber x)).mp h
  change (CycleDimensionFunction.ofField (j ≫ f)).dim x = p + r
  simpa only [w,Scheme.Hom.fiberι_asFiber,ha] using
    fieldDimension_at_fiber_component j f hr (j x) ⟨w,hw⟩

end TruthMines.Core.Geometry.EtaleMotives
