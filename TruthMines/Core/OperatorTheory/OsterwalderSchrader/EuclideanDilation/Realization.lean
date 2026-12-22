module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Statement
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Unitary

/-!
# Orbit Gram data in any Euclidean realization

Two time-zero vectors translated by real times have inner product
determined by the original Hermitian semigroup at the time distance.
Both signs are handled using the actual Euclidean reflection.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation

open scoped NNReal Topology

namespace Realization

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℝ≥0 → H →L[ℂ] H} (D : Realization C E)

def vector (t : ℝ) (x : H) : E := D.flow.action t (D.slice x)

theorem vector_zero (x : H) : D.vector 0 x = D.slice x :=
  D.flow.zero_apply _

theorem vector_add (s t : ℝ) (x : H) :
    D.vector (s+t) x = D.flow.action s (D.vector t x) :=
  D.flow.add_apply _ _ _

theorem zero_mem (x : H) : D.slice x ∈ D.space.positive ∧ D.space.reflection (D.slice x) = D.slice x :=
  show D.slice x ∈ zeroTime D.space from by rw [← D.atZero]; exact Set.mem_range_self x

theorem reverse (t : ℝ) (x : H) :
    D.space.reflection (D.vector t x) = D.vector (-t) x := by
  rw [vector, D.flow.timeReverse, (D.zero_mem x).2]
  rfl

theorem vector_mem {t : ℝ} (ht : 0 ≤ t) (x : H) : D.vector t x ∈ D.space.positive :=
  D.flow.preserves t ht _ (D.zero_mem x).1

theorem total : Total fun p : ℝ × H => D.vector p.1 p.2 := by
  have he : Set.range (fun p : ℝ × H => D.vector p.1 p.2) =
      {v : E | ∃ t x, D.flow.action t (D.slice x) = v} := by
    ext v
    exact ⟨fun ⟨p,h⟩ => ⟨p.1,p.2,h⟩, fun ⟨t,x,h⟩ => ⟨(t,x),h⟩⟩
  rw [Total, he]
  exact D.cyclic

theorem quotient_vector (t : ℝ≥0) (x : H) :
    D.space.q ⟨D.vector t x, D.vector_mem t.property x⟩ = D.physical (C t x) := by
  rw [← D.intertwines, ← D.quotient x (D.zero_mem x).1]
  exact ((D.flow.forward t).transfer_q ⟨D.slice x, (D.zero_mem x).1⟩).symm

theorem inner_origin (x y : H) (t : ℝ≥0) :
    inner ℂ (D.slice x) (D.vector t y) = inner ℂ x (C t y) := by
  rw [← D.physical.inner_map_map x (C t y), ← D.quotient x (D.zero_mem x).1, ← D.quotient_vector]
  rw [ReflectionPositiveSpace.q, FormDomain.inner_quantize]
  change _ = inner ℂ (D.space.reflection (D.slice x)) (D.vector t y)
  rw [(D.zero_mem x).2]

theorem gram (s t : ℝ) (x y : H) :
    inner ℂ (D.vector s x) (D.vector t y) = inner ℂ x (C (nndist s t) y) := by
  have he : inner ℂ (D.vector s x) (D.vector t y) =
      inner ℂ (D.slice x) (D.vector (t-s) y) := by
    rw [← (D.flow.action (-s)).inner_map_map, ← D.vector_add, ← D.vector_add, neg_add_cancel,
      D.vector_zero, show -s+t=t-s by abel]
  rw [he]
  rcases le_total s t with h | h
  · have ht : (↑(nndist s t) : ℝ) = t-s := by
      rw [coe_nndist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)]
      abel
    rw [← ht]
    exact D.inner_origin x y _
  · have ht : (↑(nndist s t) : ℝ) = -(t-s) := by
      rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
      abel
    rw [← D.space.reflection.inner_map_map, (D.zero_mem x).2, D.reverse, ← ht]
    exact D.inner_origin x y _

end Realization

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation
