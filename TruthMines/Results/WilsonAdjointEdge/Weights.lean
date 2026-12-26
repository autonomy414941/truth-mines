module
public import TruthMines.Results.WilsonAdjointEdge.Tensor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Vertex and edge weights and the exact difference formula. -/

open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice

namespace Profile
variable {a : ℝ} (p : Profile a)

def weight := tensor (fun _ => p.tent)
def edgeKernel (i j : Fin 4) := if j = i then p.density else p.tent
def edge (i : Fin 4) := tensor (p.edgeKernel i)

theorem weight_nn (z : Grid) (x : X) : 0 ≤ p.weight z x :=
  tensor_nn (k := fun _ => p.tent) (fun _ => p.tent_nn) _ _

theorem weight_local {z : Grid} {x : X} (h : p.weight z x ≠ 0) : z ∈ corners (base x) :=
  tensor_local (k := fun _ => p.tent) (fun _ _ ht => p.tent_out ht) h

theorem weight_total (x : X) : ∑ z ∈ corners (base x), p.weight z x = 1 := by
  rw [weight, tensor_partition]
  exact Finset.prod_eq_one fun i _ =>
    p.tent_partition (base_bounds x i).1 (base_bounds x i).2.le

theorem weight_c1 (z : Grid) : ContDiff ℝ 1 (p.weight z) := by
  refine contDiff_prod (t := Finset.univ) (f := fun i (x : X) => p.tent (x i - z i)) ?_
  intro i _
  exact p.tent_c1.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const)

theorem weight_compact (z : Grid) : HasCompactSupport (p.weight z) :=
  tensor_compact (k := fun _ => p.tent) (fun _ _ ht => p.tent_out ht) z

theorem ek_nn (i j : Fin 4) (t : ℝ) : 0 ≤ p.edgeKernel i j t := by
  unfold edgeKernel
  split
  · exact p.nn t
  · exact p.tent_nn t

theorem ek_out (i j : Fin 4) (t : ℝ) (ht : t ≤ -1 ∨ 1 ≤ t) : p.edgeKernel i j t = 0 := by
  unfold edgeKernel
  split
  · exact p.out t (ht.imp_left fun h => by linarith)
  · exact p.tent_out ht

theorem edge_nn (i : Fin 4) (z : Grid) (x : X) : 0 ≤ p.edge i z x :=
  tensor_nn (p.ek_nn i) _ _

theorem edge_int (i : Fin 4) (z : Grid) : Integrable (p.edge i z) := by
  have hc : Continuous (p.edge i z) := by
    refine continuous_finsetProd (f := fun j (x : X) => p.edgeKernel i j (x j - z j)) Finset.univ ?_
    intro j _
    have hk : Continuous (p.edgeKernel i j) := by
      unfold edgeKernel
      split
      · exact p.cont
      · exact p.tent_c1.continuous
    exact hk.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const)
  exact hc.integrable_of_hasCompactSupport (tensor_compact (p.ek_out i) z)

theorem edge_norm (i : Fin 4) (z : Grid) : ∫ x, p.edge i z x = 1 := by
  apply tensor_norm
  intro j
  unfold edgeKernel
  split
  · exact p.norm
  · exact p.tent_norm

theorem edge_sum (i : Fin 4) (s : Finset Grid) (x : X) :
    ∑ z ∈ s, p.edge i z x ≤ 1/a := by
  apply (tensor_sum_le (p.ek_nn i) (p.ek_out i) s x).trans
  rw [Finset.prod_eq_single i]
  · simp only [edgeKernel, ite_true, p.out _ (Or.inl (sub_nonpos.mpr (base_bounds x i).2.le)),
      add_zero]
    exact p.upper _
  · intro j _ hj
    simp only [edgeKernel, ite_eq_right hj]
    exact p.tent_partition (base_bounds x j).1 (base_bounds x j).2.le
  · simp

def other (i : Fin 4) (z : Grid) (x : X) :=
  ∏ j ∈ Finset.univ.erase i, p.tent (x j - z j)

theorem edge_eq (i : Fin 4) (z : Grid) (x : X) :
    p.edge i z x = p.density (x i - z i) * p.other i z x := by
  unfold edge tensor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [edgeKernel, ite_true]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => by
    rw [ite_eq_right (Finset.mem_erase.mp hj).1])

theorem edge_prev (i : Fin 4) (z : Grid) (x : X) :
    p.edge i (z - step i) x = p.density (x i - z i + 1) * p.other i z x := by
  rw [edge_eq]
  have he : p.other i (z - step i) x = p.other i z x := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [step, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  rw [he]
  simp [step, sub_sub_eq_add_sub, add_sub_right_comm]

theorem weight_line (i : Fin 4) (z : Grid) (x : X) (t : ℝ) :
    p.weight z (x + t • basis i) = p.tent (x i - z i + t) * p.other i z x := by
  unfold weight tensor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [basis, EuclideanSpace.single, add_sub_right_comm]
  · apply Finset.prod_congr rfl
    intro j hj
    simp [basis, EuclideanSpace.single, (Finset.mem_erase.mp hj).1]

theorem weight_d (i : Fin 4) (z : Grid) (x : X) :
    HasDerivAt (fun t : ℝ => p.weight z (x + t • basis i))
      (p.edge i (z - step i) x - p.edge i z x) 0 := by
  simp_rw [weight_line, edge_prev, edge_eq, ← sub_mul]
  have h := (p.tent_d (x i - z i + 0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add (x i - z i))
  simpa [Function.comp_def] using h.mul_const (p.other i z x)

end Profile

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
