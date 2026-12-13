module

public import TruthMines.ReciprocalIsotropy.Flats

/-!
# Dual vectors and the partial field on a plane

The vector dual to the second of a pair of unit normals is orthogonal
to the first. Expanding each normal of a flat in the basis of such a
pair gives a partial fraction identity for the normalized reciprocals.
-/

@[expose] public section

open Finset Submodule
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : Arrangement ι E)

def dual (i j : ι) : E :=
  (1 - ⟪A.v i, A.v j⟫ ^ 2)⁻¹ • (A.v j - ⟪A.v i, A.v j⟫ • A.v i)

lemma dual_self (i : ι) : A.dual i i = 0 := by
  simp [dual, A.unit]

lemma dual_mem (i j : ι) : A.dual i j ∈ A.plane i j :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ (A.mem_plane_right _ _)
    (Submodule.smul_mem _ _ (A.mem_plane_left _ _)))

lemma dual_left (i j : ι) : ⟪A.v i, A.dual i j⟫ = 0 := by
  simp [dual, real_inner_smul_right, inner_sub_right, A.unit]

variable {B : Finset ι} {i j k : ι}

lemma dual_right (h : i ≠ j) : ⟪A.v j, A.dual i j⟫ = 1 := by
  let z := A.v j - ⟪A.v i, A.v j⟫ • A.v i
  have hn : z ≠ 0 := sub_ne_zero.mpr (A.distinct j i h.symm _)
  have he : ⟪A.v j, z⟫ = 1 - ⟪A.v i, A.v j⟫ ^ 2 := by
    rw [show z = _ from rfl, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, A.unit, real_inner_comm (A.v i)]
    ring
  have hz : ⟪z,z⟫ = 1 - ⟪A.v i, A.v j⟫ ^ 2 := by
    have hi : ⟪A.v i,z⟫ = 0 := by
      simp [z, inner_sub_right, real_inner_smul_right, A.unit]
    calc
      _ = ⟪A.v j,z⟫ - ⟪A.v i,A.v j⟫ * ⟪A.v i,z⟫ := by
        rw [← real_inner_smul_left, ← inner_sub_left]
      _ = _ := by rw [he, hi, mul_zero, sub_zero]
  change ⟪A.v j, (1 - ⟪A.v i, A.v j⟫ ^ 2)⁻¹ • z⟫ = 1
  rw [real_inner_smul_right, he, ← hz, inv_mul_cancel₀ (mt (inner_self_eq_zero.mp) hn)]

lemma expand_normal (h : i ≠ j) (hk : A.v k ∈ A.plane i j) :
    ⟪A.v k, A.dual i j⟫ • A.v j + ⟪A.v k, A.dual j i⟫ • A.v i = A.v k := by
  obtain ⟨a, b, he⟩ := mem_span_pair.mp hk
  rw [← he]
  simp [inner_add_left, real_inner_smul_left, A.dual_left, A.dual_right h,
    A.dual_right h.symm, add_comm]

lemma expand_dual (h : i ≠ j) {z : E} (hz : z ∈ A.plane i j) :
    z = ⟪A.v j, z⟫ • A.dual i j + ⟪A.v i, z⟫ • A.dual j i := by
  let t := ⟪A.v j,z⟫ • A.dual i j + ⟪A.v i,z⟫ • A.dual j i
  have hm : t ∈ A.plane i j := Submodule.add_mem _ (Submodule.smul_mem _ _ (A.dual_mem _ _))
    (Submodule.smul_mem _ _ (by rw [A.plane_swap]; exact A.dual_mem _ _))
  have hi : ⟪A.v i, z - t⟫ = 0 := by
    simp [t, inner_sub_right, inner_add_right, real_inner_smul_right,
      A.dual_left, A.dual_right h.symm]
  have hj : ⟪A.v j, z - t⟫ = 0 := by
    simp [t, inner_sub_right, inner_add_right, real_inner_smul_right, A.dual_left, A.dual_right h]
  obtain ⟨a, b, he⟩ := mem_span_pair.mp (Submodule.sub_mem _ hz hm)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc
    _ = ⟪a • A.v i + b • A.v j, z - t⟫ := by rw [he]
    _ = 0 := by simp [inner_add_left, real_inner_smul_left, hi, hj]

/-- Contribution of one flat to the logarithmic gradient divided by its full norm. -/
def part (B : Finset ι) (x : E) := ∑ r ∈ B, (A.w r * A.eta r x) • A.v r

variable [FiniteDimensional ℝ E]

lemma partial_fraction (hB : B ∈ A.flats) (hi : i ∈ B) (hj : j ∈ B) (h : i ≠ j)
    {x : E} (hx : A.Regular x) :
    A.weight B * (A.eta i x * A.eta j x) =
      A.eta i x * ⟪A.part B x, A.dual i j⟫ + A.eta j x * ⟪A.part B x, A.dual j i⟫ := by
  simp only [weight, part, sum_inner, real_inner_smul_left, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  have he := congrArg (fun y : E => ⟪y,x⟫) (A.expand_normal h (A.inside hB hi hj h hr))
  simp only [inner_add_left, real_inner_smul_left] at he
  have hn := norm_ne_zero_iff.mpr (A.field_ne hx)
  unfold eta
  field_simp [hx i, hx j, hx r]
  linear_combination -A.w r * he

end TruthMines.ReciprocalIsotropy.Arrangement
