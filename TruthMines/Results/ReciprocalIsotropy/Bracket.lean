module

public import TruthMines.Results.ReciprocalIsotropy.Span

/-!
# Three-dimensional alternating forms

An alternating bracket detects independence. On any three-dimensional
span it expands a fourth vector in the other three by determinant ratios.
-/

@[expose] public section

open MeasureTheory Submodule Finset
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Determinant of the three projections on the specified test vectors. -/
def bracket (u v w x y z : E) : ℝ :=
  ⟪x, u⟫ * (⟪y, v⟫ * ⟪z, w⟫ - ⟪z, v⟫ * ⟪y, w⟫) +
  ⟪x, v⟫ * (⟪y, w⟫ * ⟪z, u⟫ - ⟪z, w⟫ * ⟪y, u⟫) +
  ⟪x, w⟫ * (⟪y, u⟫ * ⟪z, v⟫ - ⟪z, u⟫ * ⟪y, v⟫)

variable (u v w : E)

lemma bracket_rotate (x y z : E) : bracket u v w x y z = bracket u v w y z x := by
  unfold bracket
  ring

lemma bracket_sum (x : ι → E) (c : ι → ℝ) (y z : E) :
    bracket u v w (∑ i, c i • x i) y z = ∑ i, c i * bracket u v w (x i) y z := by
  simp only [bracket, sum_inner, real_inner_smul_left, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma bracket_expansion {x y z b : E} (hb : b ∈ span ℝ ({x, y, z} : Set E)) :
    bracket u v w x y z • b = bracket u v w b y z • x +
      bracket u v w b z x • y + bracket u v w b x y • z := by
  obtain ⟨r, s, t, rfl⟩ := mem_span_triple.mp hb
  have he (x y z : E) (r s t : ℝ) :
      bracket u v w (r • x + s • y + t • z) y z = r * bracket u v w x y z := by
    simp only [bracket, inner_add_left, real_inner_smul_left]
    ring
  have h₁ : bracket u v w (r • x + s • y + t • z) z x = s * bracket u v w x y z := by
    rw [add_assoc, add_comm, he, ← bracket_rotate u v w x y z]
  have h₂ : bracket u v w (r • x + s • y + t • z) x y = t * bracket u v w x y z := by
    rw [add_comm, ← add_assoc, he, bracket_rotate u v w z x y]
  rw [h₁, h₂, he]
  module

namespace Arrangement

variable (A : Arrangement ι E)

def minor (i j k : ι) := bracket u v w (A.v i) (A.v j) (A.v k)

lemma minor_rotate (i j k : ι) : A.minor u v w i j k = A.minor u v w j k i :=
  bracket_rotate _ _ _ _ _ _

lemma triple_of_minor [FiniteDimensional ℝ E] {i j k : ι}
    (h : A.minor u v w i j k ≠ 0) : A.Triple i j k := by
  apply triple_of_outside
  · rintro rfl
    apply h
    unfold minor bracket
    ring
  · intro hm
    obtain ⟨r, s, he⟩ := mem_span_pair.mp hm
    apply h
    simp only [minor, ← he, bracket, inner_add_left, real_inner_smul_left]
    ring

lemma Triple.exists_minor {A : Arrangement ι E} {i j k : ι} (h : A.Triple i j k) :
    ∃ u v w, A.minor u v w i j k ≠ 0 := by
  obtain ⟨u, hu, hu', hu''⟩ := h 1 0 0
  obtain ⟨v, hv, hv', hv''⟩ := h 0 1 0
  obtain ⟨w, hw, hw', hw''⟩ := h 0 0 1
  exact ⟨u, v, w, by simp [minor, bracket, hu, hu', hu'', hv, hv', hv'', hw, hw', hw'']⟩

end Arrangement
end TruthMines.ReciprocalIsotropy
