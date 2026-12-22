module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactFourierBlocks
public import Mathlib.Topology.Algebra.NonUnitalStarAlgebra

/-!
# The c₀ direct sum of finite Fourier blocks

In the existing bounded `lp` product the c₀ algebra is the norm closure
of the finitely supported fields. The intrinsic criterion is finiteness
of the set of blocks of norm at least ε for every positive ε.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

variable {I : Type*} (H : I → Type*)
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]

def finitelySupportedBlocks : NonUnitalStarSubalgebra ℂ (BoundedBlocks H) where
  carrier := {A | {i | A i ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' {A B} hA hB := (hA.union hB).subset (fun i hi => by
    by_contra hn
    have hAn : A i = 0 := by
      by_contra h
      exact hn (Or.inl h)
    have hBn : B i = 0 := by
      by_contra h
      exact hn (Or.inr h)
    apply hi
    change A i + B i = 0
    simp [hAn, hBn])
  mul_mem' {A B} hA _ := hA.subset (fun i hi h => hi (show A i * B i = 0 by simp [h]))
  smul_mem' c {A} hA := hA.subset (fun i hi h => hi (show c • A i = 0 by simp [h]))
  star_mem' {A} hA := hA.subset (fun i hi h => hi (show star (A i) = 0 by simp [h]))

def c0Blocks : NonUnitalStarSubalgebra ℂ (BoundedBlocks H) := by
  -- Use the inherited Mathlib instance explicitly: typeclass search does
  -- not unfold the bundled lp carrier for the generic ContinuousStar target.
  letI : ContinuousStar (BoundedBlocks H) :=
    NormedStarGroup.to_continuousStar (E := BoundedBlocks H)
  exact NonUnitalStarSubalgebra.topologicalClosure (R := ℂ) (A := BoundedBlocks H)
    (finitelySupportedBlocks H)

variable {H}

def truncateBlock (s : Finset I) (A : BoundedBlocks H) : BoundedBlocks H := by
  classical
  exact ⟨fun i => if i ∈ s then A i else 0,
    (lp.memℓp A).mono' (fun i => by split_ifs <;> simp)⟩

omit [∀ (i : I), CompleteSpace (H i)] in
theorem truncateBlock_mem (s : Finset I) (A : BoundedBlocks H) {i : I} (hi : i ∈ s) :
    truncateBlock s A i = A i := by
  classical
  simp [truncateBlock, hi]

omit [∀ (i : I), CompleteSpace (H i)] in
theorem truncateBlock_notMem (s : Finset I) (A : BoundedBlocks H) {i : I} (hi : i ∉ s) :
    truncateBlock s A i = 0 := by
  classical
  simp [truncateBlock, hi]

theorem truncateBlock_finitelySupported (s : Finset I) (A : BoundedBlocks H) :
    truncateBlock s A ∈ finitelySupportedBlocks H :=
  s.finite_toSet.subset (fun i hi => by
    by_contra hn
    exact hi (truncateBlock_notMem s A hn))

theorem mem_c0Blocks_iff (A : BoundedBlocks H) :
    A ∈ c0Blocks H ↔ ∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖A i‖}.Finite := by
  classical
  change A ∈ closure (finitelySupportedBlocks H : Set (BoundedBlocks H)) ↔ _
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨B, hB, hdist⟩ := h ε hε
    change {i | B i ≠ 0}.Finite at hB
    rw [dist_eq_norm] at hdist
    apply hB.subset
    intro i hi
    by_contra hn
    have hz : B i = 0 := by change ¬ B i ≠ 0 at hn; exact not_not.mp hn
    have hbound : ‖A i‖ ≤ ‖A - B‖ := calc
      ‖A i‖ = ‖(A - B) i‖ := by change ‖A i‖ = ‖A i - B i‖; simp [hz]
      _ ≤ ‖A - B‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ _
    exact (not_le.mpr (hbound.trans_lt hdist)) hi
  · intro h ε hε
    have ht : 0 < ε / 2 := by positivity
    let s := (h (ε / 2) ht).toFinset
    refine ⟨truncateBlock s A, truncateBlock_finitelySupported s A, ?_⟩
    rw [dist_eq_norm]
    have hbound : ‖A - truncateBlock s A‖ ≤ ε / 2 := by
      apply lp.norm_le_of_forall_le ht.le
      intro i
      change ‖A i - truncateBlock s A i‖ ≤ ε / 2
      by_cases hi : i ∈ s
      · simpa [truncateBlock_mem s A hi] using ht.le
      · rw [truncateBlock_notMem s A hi, sub_zero]
        apply le_of_lt
        by_contra! hn
        exact hi ((h (ε / 2) ht).mem_toFinset.mpr hn)
    linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
