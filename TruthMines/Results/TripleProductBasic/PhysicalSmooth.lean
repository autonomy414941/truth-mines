/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FrameStability

/-!
# Descent of smoothness in the ambient topology

The compact space of rotations and angular variables gives one
neighborhood that works for all choices at once. No topology is
defined by reference to a chosen reduction.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

open Filter Topology IsUltrametricDist
variable {X : Type} [TopologicalSpace X]

private lemma tube {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (x : X) (P : X × Y → Prop)
    (h : ∀ a : Y, ∀ᶠ z in 𝓝 (x,a), P z) : ∀ᶠ y in 𝓝 x, ∀ a, P (y,a) := by
  let S := {z | P z}
  have he : ({x} : Set X) ×ˢ (Set.univ : Set Y) ⊆ interior S := by
    rintro ⟨y,a⟩ ⟨hy,_⟩
    change y = x at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h a)
  obtain ⟨A,B,hA,_,ha,hb,hu⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior he
  filter_upwards [hA.mem_nhds (ha (Set.mem_singleton x))] with y hy
  exact fun a => interior_subset (hu ⟨hy,hb (Set.mem_univ a)⟩)

public lemma Extends.smooth {F : Bundle v} {b : Physical v} (h : Extends F b)
    (hs : bundleSmooth v F) : physicalSmooth v b := by
  let : CompactSpace ↥(finitePlaceIntegralSubgroup 2 v) :=
    isCompact_iff_compactSpace.mp (finitePlaceIntegralSubgroup_isCompact 2 v)
  rw [physicalSmooth,IsLocallyConstant.iff_eventually_eq]
  intro x
  let P (z : (↥(openOrbit v) × Groups v) × (Angles v × Rotation v)) :=
    (∃ T κ d, z.1.1.val = turn v (coordinates v T κ z.2.1 d) z.2.2) →
      b z.1.1.val z.1.2 = b x.1.val x.2
  have hP (a : Angles v × Rotation v) : ∀ᶠ z in 𝓝 (x,a), P z :=
    h.stable hs (continuous_subtype_val.comp continuous_fst.fst) continuous_fst.snd
      continuous_snd.fst continuous_snd.snd (x,a) x.1.property
  filter_upwards [tube x P hP] with y hy
  obtain ⟨T,κ,w,d,r,hp⟩ := y.1.property
  exact hy (w,r) ⟨T,κ,d,hp⟩

end Geometry

end TruthMines.Results.TripleProductBasic
