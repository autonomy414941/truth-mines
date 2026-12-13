module

public import TruthMines.ReciprocalIsotropy.Arrangement

/-!
# Separating projections and the planes of an arrangement
-/

@[expose] public section

open MeasureTheory Submodule
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma separate_projection [FiniteDimensional ℝ E] {S : Submodule ℝ E} {u : E}
    (hu : u ∉ S) : ∃ y : E, ⟪u,y⟫ = 1 ∧ ∀ x ∈ S, ⟪x,y⟫ = 0 := by
  have he : u ∉ Sᗮᗮ := by rwa [orthogonal_orthogonal]
  rw [mem_orthogonal'] at he
  push Not at he
  obtain ⟨z, hz, hn⟩ := he
  refine ⟨⟪u,z⟫⁻¹ • z, ?_, ?_⟩
  · rw [real_inner_smul_right, inv_mul_cancel₀ hn]
  · intro x hx
    rw [real_inner_smul_right, inner_right_of_mem_orthogonal hx hz, mul_zero]

namespace Arrangement

variable (A : Arrangement ι E)

/-- Indexing by the span makes a plane with several normals a single object. -/
def plane (i j : ι) := span ℝ ({A.v i, A.v j} : Set E)

def space (i j k : ι) := span ℝ ({A.v i, A.v j, A.v k} : Set E)

lemma mem_plane_left (i j : ι) : A.v i ∈ A.plane i j := subset_span (by simp)

lemma mem_plane_right (i j : ι) : A.v j ∈ A.plane i j := subset_span (by simp)

lemma plane_swap (i j : ι) : A.plane i j = A.plane j i := by
  rw [plane, plane, Set.pair_comm]

/-- Linear independence expressed as surjectivity of the three projections. -/
def Triple (i j k : ι) : Prop :=
  ∀ a b c : ℝ, ∃ y : E, ⟪A.v i,y⟫ = a ∧ ⟪A.v j,y⟫ = b ∧ ⟪A.v k,y⟫ = c

variable {A} {i j k l : ι}

lemma Triple.ne (h : A.Triple i j k) : i ≠ j := by
  obtain ⟨y, ha, hb, _⟩ := h 0 1 0
  rintro rfl
  exact zero_ne_one (ha.symm.trans hb)

lemma Triple.rotate (h : A.Triple i j k) : A.Triple j k i := by
  intro a b c
  obtain ⟨y, ha, hb, hc⟩ := h c a b
  exact ⟨y, hb, hc, ha⟩

lemma Triple.flip (h : A.Triple i j k) : A.Triple j i k := by
  intro a b c
  obtain ⟨y, ha, hb, hc⟩ := h b a c
  exact ⟨y, hb, ha, hc⟩

lemma Triple.outside (h : A.Triple i j k) : A.v k ∉ A.plane i j := by
  obtain ⟨y, ha, hb, hc⟩ := h 0 0 1
  intro hk
  obtain ⟨a, b, he⟩ := mem_span_pair.mp hk
  rw [← he, inner_add_left, real_inner_smul_left, real_inner_smul_left, ha, hb] at hc
  norm_num at hc

variable [FiniteDimensional ℝ E]

lemma pair_shift (h : i ≠ j) : ∃ y : E, ⟪A.v j,y⟫ = 1 ∧ ⟪A.v i,y⟫ = 0 := by
  have hj : A.v j ∉ span ℝ ({A.v i} : Set E) := by
    rw [mem_span_singleton]
    rintro ⟨r, hr⟩
    exact A.distinct j i h.symm r hr.symm
  obtain ⟨y, hy, hz⟩ := separate_projection hj
  exact ⟨y, hy, hz _ (mem_span_singleton_self _)⟩

lemma triple_of_outside (h : i ≠ j) (hk : A.v k ∉ A.plane i j) : A.Triple i j k := by
  obtain ⟨x, hx, hx'⟩ := pair_shift (A := A) h.symm
  obtain ⟨y, hy, hy'⟩ := pair_shift (A := A) h
  obtain ⟨z, hz, hz'⟩ := separate_projection hk
  intro a b c
  let t := a • x + b • y
  refine ⟨t + (c - ⟪A.v k,t⟫) • z, ?_, ?_, ?_⟩
  · simp [t, inner_add_right, real_inner_smul_right, hx, hy', hz' _ (A.mem_plane_left _ _)]
  · simp [t, inner_add_right, real_inner_smul_right, hx', hy, hz' _ (A.mem_plane_right _ _)]
  · rw [inner_add_right, real_inner_smul_right, hz, mul_one, add_sub_cancel]

lemma fourth_shift (h : A.v l ∉ A.space i j k) :
    ∃ y : E, ⟪A.v l,y⟫ = 1 ∧ ⟪A.v i,y⟫ = 0 ∧ ⟪A.v j,y⟫ = 0 ∧ ⟪A.v k,y⟫ = 0 := by
  obtain ⟨y, hy, hz⟩ := separate_projection h
  exact ⟨y, hy, hz _ (subset_span (by simp)), hz _ (subset_span (by simp)),
    hz _ (subset_span (by simp))⟩

end Arrangement
end TruthMines.ReciprocalIsotropy
