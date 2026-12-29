module

public import TruthMines.Results.VacuumPastContinuation.Nearby
public import TruthMines.Results.VacuumPastContinuation.UnitTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Precompactness of the spatial labels and exhaustion by compact slabs -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

structure Origin {X : Type*} [TopologicalSpace X] (P : Presentation X) (S₀ : Set X)
    (c : Chart X) (D : Set X) : Prop extends Slice P S₀ c where
  prior : past P D
  trace : IsCompact (closure (D ∩ S₀))

structure Bounds {X : Type*} [TopologicalSpace X] (P : Presentation X) (S₀ : Set X)
    (c : Chart X) (D : Set X) (A : ℝ → ℝ) : Prop extends Origin P S₀ c D where
  cont : ContinuousOn A (Ioc 0 1)
  int : IntegrableOn A (Ioc 0 1)
  nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ A s
  bound : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ labels c D s,
    variationLe (form P c.symm) (event (-s) x) (A s)

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} (B : Origin P S₀ c D)

include B

theorem Origin.vertical {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    labels c D a ⊆ labels c D b := by
  rcases hab.eq_or_lt with rfl|h
  · exact Subset.rfl
  exact subset_closure.trans (B.nested B.prior ha h)

theorem Origin.first : IsCompact (closure (labels c D 1)) := by
  have hc := B.trace.image (spatialMap.continuous.comp B.continuous)
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  intro x hx
  have he := c.right_inv (B.point zero_lt_one x)
  refine ⟨c.symm (event (-1) x),subset_closure ⟨hx,(B.initial _).mpr ?_⟩,?_⟩
  · rw [he,event_time]
  rw [Function.comp_apply,he,spatialMap_apply,space_event]

theorem Origin.compact {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    IsCompact (closure (labels c D s)) :=
  B.first.of_isClosed_subset isClosed_closure (closure_mono (B.vertical hs.1 hs.2))

theorem Origin.slab [T2Space X] {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (he : ¬ (labels c D s).Nonempty) :
    IsCompact (closure {p ∈ D | -1 ≤ c p 0}) := by
  let f (x : ℝ × Space) := event (-x.1) x.2
  have hf : Continuous f := by simp only [f,event_sum]; fun_prop
  let Q := Icc s 1 ×ˢ closure (labels c D 1)
  have hu : MapsTo f Q c.target := fun _ hx => B.point (hs.1.trans_le hx.1.1) _
  have hc : IsCompact ((c.symm ∘ f) '' Q) :=
    (isCompact_Icc.prod B.first).image_of_continuousOn
      (c.continuousOn_symm.comp hf.continuousOn hu)
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro p ⟨hp,ht⟩
  have hm : space (c p) ∈ labels c D (-c p 0) := by
    change c.symm (event _ _) ∈ D
    rwa [neg_neg,reassemble,c.left_inv (B.source p)]
  have hn := neg_pos.mpr (B.negative p)
  have ht' := neg_le.mp ht
  have hl : s ≤ -c p 0 := le_of_not_gt fun h => he ⟨_,B.vertical hn h.le hm⟩
  refine ⟨(-c p 0,space (c p)),⟨⟨hl,ht'⟩,subset_closure (B.vertical hn ht' hm)⟩,?_⟩
  simp [f,c.left_inv (B.source p)]

end Geometry

end TruthMines.Results.VacuumPastContinuation
