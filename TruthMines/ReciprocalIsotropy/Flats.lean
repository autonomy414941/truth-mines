module

public import TruthMines.ReciprocalIsotropy.Span

/-!
# Rank-two flats

Group ordered pairs of distinct normals by their span. A flat is
represented by the full set of indices in that plane, so concurrent
subconfigurations contribute once regardless of multiplicity.
-/

@[expose] public section

open Finset Submodule
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : Arrangement ι E)

open Classical in
def flat (i j : ι) : Finset ι := univ.filter fun k => A.v k ∈ A.plane i j

open Classical in
def flats : Finset (Finset ι) :=
  (univ.filter fun p : ι × ι => p.1 ≠ p.2).image fun p => A.flat p.1 p.2

def weight (B : Finset ι) := ∑ i ∈ B, A.w i

lemma mem_flat {i j k : ι} : k ∈ A.flat i j ↔ A.v k ∈ A.plane i j := by
  classical
  simp [flat]

lemma mem_flats {B : Finset ι} : B ∈ A.flats ↔ ∃ i j, i ≠ j ∧ A.flat i j = B := by
  classical
  simp [flats, Prod.exists]

lemma flat_left (i j : ι) : i ∈ A.flat i j := A.mem_flat.mpr (A.mem_plane_left _ _)
lemma flat_right (i j : ι) : j ∈ A.flat i j := A.mem_flat.mpr (A.mem_plane_right _ _)
lemma flat_swap (i j : ι) : A.flat i j = A.flat j i := by
  ext k
  rw [A.mem_flat, A.mem_flat, A.plane_swap]

variable {B C : Finset ι} {i j k l : ι}

lemma flat_mem (h : i ≠ j) : A.flat i j ∈ A.flats := A.mem_flats.mpr ⟨i, j, h, rfl⟩

lemma weight_pos (hB : B ∈ A.flats) : 0 < A.weight B := by
  obtain ⟨i, j, _, rfl⟩ := A.mem_flats.mp hB
  exact sum_pos (fun a _ => A.pos a) ⟨i, A.flat_left i j⟩

variable [FiniteDimensional ℝ E]

private lemma replace_right (h : i ≠ k) (hk : k ∈ A.flat i j) :
    A.flat i k = A.flat i j := by
  have hj : A.v j ∈ A.plane i k := by
    by_contra ht
    exact (triple_of_outside h ht).flip.rotate.outside (A.mem_flat.mp hk)
  have he : A.plane i k = A.plane i j := by
    apply le_antisymm
    · exact span_le.mpr <| Set.pair_subset_iff.mpr ⟨A.mem_plane_left _ _, A.mem_flat.mp hk⟩
    · exact span_le.mpr <| Set.pair_subset_iff.mpr ⟨A.mem_plane_left _ _, hj⟩
  ext l
  rw [A.mem_flat, A.mem_flat, he]

lemma flat_eq (hB : B ∈ A.flats) (hi : i ∈ B) (hj : j ∈ B) (hij : i ≠ j) :
    A.flat i j = B := by
  obtain ⟨a, b, _, rfl⟩ := A.mem_flats.mp hB
  by_cases hai : a = i
  · subst a
    exact A.replace_right hij hj
  have he := (A.flat_swap i a).trans (A.replace_right hai hi)
  rw [← he] at hj ⊢
  exact A.replace_right hij hj

lemma inside (hB : B ∈ A.flats) (hi : i ∈ B) (hj : j ∈ B) (hij : i ≠ j)
    (hk : k ∈ B) : A.v k ∈ A.plane i j := by
  rw [← A.mem_flat, A.flat_eq hB hi hj hij]
  exact hk

lemma outside (hB : B ∈ A.flats) (hi : i ∈ B) (hj : j ∈ B) (hij : i ≠ j)
    (hk : k ∉ B) : A.Triple i j k := by
  refine triple_of_outside hij ?_
  rw [← A.mem_flat, A.flat_eq hB hi hj hij]
  exact hk

/-- Each ordered off-diagonal pair belongs to just one rank-two flat. -/
theorem sum_flats (f : ι → ι → ℝ) (hf : ∀ i, f i i = 0) :
    (∑ B ∈ A.flats, ∑ i ∈ B, ∑ j ∈ B, f i j) = ∑ i, ∑ j, f i j := by
  classical
  have expand (B : Finset ι) :
      (∑ i ∈ B, ∑ j ∈ B, f i j) =
        ∑ i, ∑ j, if i ∈ B ∧ j ∈ B then f i j else 0 := by
    simp_rw [ite_and, sum_ite_irrel, sum_const_zero, ← sum_filter]
    simp
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp [hf]
  rw [sum_eq_single_of_mem (A.flat i j) (A.flat_mem h)]
  · simp [A.flat_left, A.flat_right]
  · intro B hB hn
    exact ite_eq_right (fun hh => hn (A.flat_eq hB hh.1 hh.2 h).symm)

end TruthMines.ReciprocalIsotropy.Arrangement
