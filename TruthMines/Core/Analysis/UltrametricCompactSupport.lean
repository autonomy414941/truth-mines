-- SPDX-License-Identifier: Apache-2.0
-- Generalized from Arith.Thesis.Fourier (openai/math commit 0a7d702b).
module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Algebra.BigOperators.Pi

/-! # Compactly supported locally constant functions on ultrametric spaces -/

@[expose] public section

open Function Metric Set
open scoped Classical Topology

namespace TruthMines.Core.Analysis

/-- Induct on a compactly supported locally constant function via constant multiples
of indicators of disjoint closed balls. The allowed radii can be restricted to any
family containing arbitrarily small positive radii. -/
theorem ultrametric_compactSupport_induction {X E R : Type*}
    [PseudoMetricSpace X] [IsUltrametricDist X] [AddCommMonoid E]
    (radius : R → ℝ) {f : X → E} (hf : IsLocallyConstant f) (hc : HasCompactSupport f)
    (hradius : ∀ δ : ℝ, 0 < δ → ∃ a : R, 0 < radius a ∧ radius a < δ)
    {p : (X → E) → Prop} (zero : p 0) (add : ∀ g h, p g → p h → p (g + h))
    (ballCase : ∀ (x : X) (a : R) (z : E),
      p ((closedBall x (radius a)).indicator (fun _ => z))) : p f := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric hc hf.isOpen_fiber
    (fun x _ => mem_iUnion.mpr ⟨f x, rfl⟩)
  obtain ⟨a, ha, ha'⟩ := hradius δ hδ
  let I := {s : Set X // ∃ x z, s = closedBall x (radius a) ∧ ∀ y ∈ s, f y = z}
  let U : I → Set X := Subtype.val
  have op (i : I) : IsOpen (U i) := by
    obtain ⟨_, x, z, rfl, -⟩ := i
    exact IsUltrametricDist.isOpen_closedBall x ha.ne'
  have cover : tsupport f ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨z, hz⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨_, x, z, rfl, fun y hy => hz (closedBall_subset_ball ha' hy)⟩,
      mem_closedBall_self ha.le⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U op cover
  have disj : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    rintro ⟨_, x, z, rfl, _⟩ ⟨_, y, z', rfl, _⟩ ne
    exact (IsUltrametricDist.closedBall_eq_or_disjoint x y (radius a)).resolve_left
      (fun he => ne (Subtype.ext he))
  have he : ∑ i ∈ t, (U i).indicator f = f := by
    funext y
    rw [Finset.sum_apply]
    by_cases hy : f y = 0
    · simp [indicator, hy]
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (ht (subset_tsupport f hy))
    rw [Finset.sum_eq_single_of_mem i hi, indicator_of_mem hiy]
    intro j _ hji
    exact indicator_of_notMem (fun hj => disjoint_left.mp (disj hji) hj hiy) _
  rw [← he]
  apply Finset.sum_induction _ p add zero
  rintro ⟨_, x, z, rfl, hz⟩ _
  change p ((closedBall x (radius a)).indicator f)
  rw [indicator_congr hz]
  exact ballCase x a z

end TruthMines.Core.Analysis

end
