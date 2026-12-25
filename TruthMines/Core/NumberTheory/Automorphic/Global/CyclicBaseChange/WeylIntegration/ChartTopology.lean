/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.LocalHaarAssembly
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import Mathlib.Topology.Algebra.ProperAction.Basic

@[expose] public section
noncomputable section

open Set Metric
open scoped Classical

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

/-- Product max coordinates remain ultrametric. -/
theorem ultraProd {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [IsUltrametricDist X] [IsUltrametricDist Y] : IsUltrametricDist (X×Y) := by
  constructor
  intro a b c
  simp only [Prod.dist_eq]
  exact max_le ((IsUltrametricDist.dist_triangle_max _ _ _).trans
    (max_le_max (le_max_left _ _) (le_max_left _ _)))
    ((IsUltrametricDist.dist_triangle_max _ _ _).trans
      (max_le_max (le_max_right _ _) (le_max_right _ _)))

/-- A continuous bijective compact chart, using its precise image. -/
def compactChart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X→Y) {S : Set X} {T : Set Y} (hc : IsCompact S) (hf : ContinuousOn f S)
    (hb : Set.BijOn f S T) : S≃ₜ T := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let u : S→T := fun x => ⟨f x,hb.mapsTo x.prop⟩
  let e := Equiv.ofBijective u ⟨fun x y he => Subtype.ext
    (hb.injOn x.prop y.prop (congrArg Subtype.val he)),fun y => by
      obtain ⟨x,hx,he⟩ := hb.surjOn y.prop
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩⟩
  exact Continuous.homeoOfEquivCompactToT2 (f:=e)
    ((hf.comp_continuous continuous_subtype_val (fun x => x.prop)).subtype_mk _)

@[simp] theorem compactChart_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (f : X→Y) {S : Set X} {T : Set Y} (hc : IsCompact S)
    (hf : ContinuousOn f S) (hb : Set.BijOn f S T) (x : S) :
    (compactChart f hc hf hb x).val=f x.val := rfl

variable {k A V : Type*} [NontriviallyNormedField k] [NormedRing A] [NormedAlgebra k A]
variable [CompleteSpace A] [NormedAddCommGroup V] [NormedSpace k V]
variable [IsUltrametricDist V] [CompleteSpace V] [ProperSpace V]

/-- Continuity, injectivity and openness of the unit chart on its actual
small coordinate ball and every open subpatch. -/
theorem continuousOn_coordUnit_ball (e : V≃L[k] A) {r : ℝ} (h : SmallUnitBallData e r) :
    ContinuousOn (coordUnit e) (closedBall 0 r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (coordinateUnitHomeomorph e h).continuous

theorem injOn_coordUnit_ball (e : V≃L[k] A) {r : ℝ} (h : SmallUnitBallData e r) :
    Set.InjOn (coordUnit e) (closedBall 0 r) := by
  intro x hx y hy he
  have hh := congrArg (unitCoord e) he
  rwa [unitCoord_coordUnit e h hx,unitCoord_coordUnit e h hy] at hh

theorem isOpen_coordUnit_image (e : V≃L[k] A) {r : ℝ} (h : SmallUnitBallData e r)
    {S : Set V} (hS : IsOpen S) (hs : S⊆closedBall 0 r) : IsOpen (coordUnit e '' S) := by
  have he : coordUnit e '' S = (coordinateUnitBall e h : Set Aˣ) ∩ unitCoord e ⁻¹' S := by
    ext g
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨by change unitCoord e (coordUnit e x)∈closedBall 0 r
                rw [unitCoord_coordUnit e h (hs hx)]; exact hs hx,
        by change unitCoord e (coordUnit e x)∈S; rw [unitCoord_coordUnit e h (hs hx)]; exact hx⟩
    · rintro ⟨hg,hs'⟩
      exact ⟨unitCoord e g,hs',unitCoord_injective e (unitCoord_coordUnit e h hg)⟩
  rw [he]
  exact (isOpen_coordinateUnitBall e h).inter
    (hS.preimage (e.symm.continuous.comp (Units.continuous_val.sub continuous_const)))

theorem smallUnitBallData.mono (e : V≃L[k] A) {r R : ℝ} (h : SmallUnitBallData e R)
    (hr : 0<r) (hrR : r≤R) : SmallUnitBallData e r :=
  ⟨hr,(mul_le_mul_of_nonneg_left hrR (norm_nonneg _)).trans_lt h.unitSmall,
    (mul_le_mul_of_nonneg_left hrR (by unfold coordMulBound; positivity)).trans h.mulSmall⟩

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
