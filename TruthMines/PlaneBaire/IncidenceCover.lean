module

public import TruthMines.PlaneBaire.BaireExtension
public import Mathlib.MeasureTheory.Measure.Support

public section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace TruthMines.PlaneBaire

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [AddGroup E]
variable {ι : Type*} [Fintype ι]

/-- The essential support of one measured colour class. -/
def colourSupport (m : Measure E) (A : Set E) : Set E :=
  (m.restrict A).support

/-- Interface to the angular-incidence argument: in a neighbourhood of a
centre with unit hits into the interiors of all indicated supports, there
is a positive-measure set avoiding all their original labels. -/
def LocalJointAvoidance (m : Measure E) (K : Set E) (A : ι → Set E) : Prop :=
  ∀ (x : E) (W : Set E), W ∈ 𝓝 x → ∀ p : Finset ι,
    (∀ i ∈ p, x ∉ safeCenters K (colourSupport m (A i))) →
    ∃ Z : Set E, Z ⊆ W ∧ 0 < m Z ∧ ∀ i ∈ p, m (Z ∩ A i) = 0

/-- Finite palettes turn local joint avoidance into the closed support safety cover. -/
theorem support_cover_of_local_joint_avoidance (m : Measure E)
    (K : Set E) (A : ι → Set E) (hm : ∀ i, MeasurableSet (A i))
    (hA : ⋃ i, A i = univ) (hJ : LocalJointAvoidance m K A) :
    ⋃ i, colourSupport m (A i) ∩ safeCenters K (colourSupport m (A i)) = univ := by
  classical
  refine Set.eq_univ_of_forall fun x => ?_
  by_contra hnone
  let p : Finset ι := Finset.univ.filter (fun i => x ∈ colourSupport m (A i))
  have hp (i : ι) : i ∈ p ↔ x ∈ colourSupport m (A i) := by simp [p]
  have hw (i : ι) : ∃ W : Set E, W ∈ 𝓝 x ∧
      (i ∉ p → m (W ∩ A i) = 0) := by
    by_cases hi : i ∈ p
    · exact ⟨univ, Filter.univ_mem, fun hn => (hn hi).elim⟩
    · have hni : x ∉ (m.restrict (A i)).support := fun h => hi ((hp i).2 h)
      obtain ⟨W, hW, hzero⟩ := Measure.notMem_support_iff_exists.1 hni
      refine ⟨W, hW, fun _ => ?_⟩
      rwa [Measure.restrict_apply' (hm i)] at hzero
  choose W hW hzero using hw
  let B := ⋂ i, W i
  have hB : B ∈ 𝓝 x := by
    exact Filter.iInter_mem.2 hW
  have hhits : ∀ i ∈ p, x ∉ safeCenters K (colourSupport m (A i)) :=
    fun i hi hs => hnone (mem_iUnion.2 ⟨i, (hp i).1 hi, hs⟩)
  obtain ⟨Z, hZB, hpos, havoid⟩ := hJ x B hB p hhits
  have hnull (i : ι) : m (Z ∩ A i) = 0 := by
    by_cases hi : i ∈ p
    · exact havoid i hi
    · have hs : Z ∩ A i ⊆ W i ∩ A i := by
        intro z hz
        exact ⟨mem_iInter.1 (hZB hz.1) i, hz.2⟩
      exact measure_mono_null hs (hzero i hi)
  have hsplit : Z = ⋃ i, Z ∩ A i := by
    rw [← inter_iUnion, hA, inter_univ]
  exact (ne_of_gt hpos) ((congrArg m hsplit).trans (measure_iUnion_null hnull))

/-- The topological and finite-palette parts of the weak-to-Baire reduction.
The substantive measured incidence statement is the hypothesis `hJ`. -/
theorem baire_colouring_of_local_joint_avoidance [SeparatelyContinuousAdd E]
    [LinearOrder ι] [Nonempty ι]
    (m : Measure E) (K : Set E) (A : ι → Set E)
    (hm : ∀ i, MeasurableSet (A i)) (hA : ⋃ i, A i = univ)
    (hJ : LocalJointAvoidance m K A) :
    ∃ c : E → ι, (∀ x u, u ∈ K → c x ≠ c (x + u)) ∧
      (∀ i, BaireMeasurableSet (c ⁻¹' {i})) :=
  baire_colouring_of_support_cover K (colourSupport m ∘ A)
    (fun _ => Measure.isClosed_support) (support_cover_of_local_joint_avoidance m K A hm hA hJ)

end TruthMines.PlaneBaire
