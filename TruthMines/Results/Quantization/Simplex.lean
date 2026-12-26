module

public import TruthMines.Results.Quantization.Statement
public import TruthMines.Results.Quantization.Coordinates

/-!
# The centered simplex template, its Gram matrix and its realization
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def bary (ι : Type*) [Fintype ι] : EuclideanSpace ℝ ι :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, EuclideanSpace.basisFun ι ℝ i

def vertex (i : ι) := EuclideanSpace.basisFun ι ℝ i - bary ι

variable [Nonempty ι]

omit [DecidableEq ι] in
theorem vertex_sum : ∑ i : ι, vertex i = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [vertex, bary, sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ hn, one_smul, sub_self]

omit [DecidableEq ι] [Nonempty ι] in
theorem basis_bary (i : ι) :
    ⟪EuclideanSpace.basisFun ι ℝ i, bary ι⟫ = (Fintype.card ι : ℝ)⁻¹ := by
  unfold bary
  rw [Finset.smul_sum]
  exact (EuclideanSpace.basisFun ι ℝ).orthonormal.inner_right_fintype (fun _ => _) i

omit [DecidableEq ι] in
theorem vertex_orthogonal (i : ι) : ⟪vertex i,bary ι⟫ = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [vertex, inner_sub_left, basis_bary]
  conv_rhs => rw [← sub_self (Fintype.card ι : ℝ)⁻¹]
  congr 1
  rw [show ⟪bary ι, bary ι⟫ = ⟪(Fintype.card ι : ℝ)⁻¹ • ∑ i, EuclideanSpace.basisFun ι ℝ i, bary ι⟫ from rfl]
  rw [real_inner_smul_left, sum_inner]
  simp only [basis_bary, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn, mul_one]

theorem vertex_gram (i j : ι) :
    ⟪vertex i,vertex j⟫ = (if i = j then 1 else 0) - (Fintype.card ι : ℝ)⁻¹ := by
  rw [show vertex j = EuclideanSpace.basisFun ι ℝ j - bary ι from rfl, inner_sub_right, vertex_orthogonal, sub_zero, vertex, inner_sub_left,
    real_inner_comm _ (bary ι), basis_bary]
  by_cases h : i = j
  · subst j
    rw [real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one]
    simp
  rw [(EuclideanSpace.basisFun ι ℝ).orthonormal.inner_eq_zero h, ite_eq_right h]

theorem vertex_sq (i : ι) : ‖vertex i‖^2 = shape ι := by
  rw [← real_inner_self_eq_norm_sq, vertex_gram, ite_eq_left rfl, shape]

theorem vertex_side {i j : ι} (h : i ≠ j) : ‖vertex i - vertex j‖^2 = 2 := by
  rw [norm_sub_sq_real, vertex_sq, vertex_sq, vertex_gram, ite_eq_right h, shape]
  ring

theorem vertex_regular : Regular (vertex (ι := ι)) := by
  refine ⟨vertex_sum, fun i j k l h h' => ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [vertex_side h, vertex_side h']

omit [DecidableEq ι] [Nonempty ι] in
theorem shape_pos [Nontrivial ι] : 0 < shape ι := by
  apply sub_pos.mpr
  have h : 1 < Fintype.card ι := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h)

theorem realization [FiniteDimensional ℝ E]
    (hd : Fintype.card ι ≤ Module.finrank ℝ E + 1) :
    ∃ c : ι → E, ∀ i j, ⟪c i,c j⟫ = ⟪vertex i,vertex j⟫ := by
  let S := Submodule.span ℝ (Set.range (vertex (ι := ι)))
  have ht : S ≠ ⊤ := by
    intro ht
    have hu : bary ι ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro x hx
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
      simp only [sum_inner, real_inner_smul_left, vertex_orthogonal, mul_zero, sum_const_zero]
    have hz : bary ι = 0 := inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal S _).mp hu _ (by rw [ht]; trivial))
    obtain ⟨i⟩ := ‹Nonempty ι›
    have he := basis_bary i
    rw [hz, inner_zero_right] at he
    exact (ne_of_gt (show 0 < (Fintype.card ι : ℝ)⁻¹ by positivity)) he.symm
  have hl := Submodule.finrank_lt ht
  rw [finrank_euclideanSpace] at hl
  obtain ⟨L⟩ := embedding (show Module.finrank ℝ S ≤ Module.finrank ℝ E by omega)
  let v (i : ι) : S := ⟨vertex i, Submodule.subset_span (Set.mem_range_self i)⟩
  exact ⟨fun i => L (v i), fun i j => L.inner_map_map _ _⟩

end TruthMines.Results.Quantization
