/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.OperatorTheory.Fredholm.Atkinson
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.Normed.Group.Constructions

/-! # Finite direct sums of Fredholm operators

The actual diagonal continuous linear map has the product kernels and
cokernels. Fredholm indices add, and a finite diagonal of compact operators
is compact.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Submodule ContinuousLinearMap
open scoped BigOperators NNReal

namespace TruthMines.Core.OperatorTheory.Fredholm

variable {𝕜 ι : Type*} [RCLike 𝕜]
  {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]

/-- The coordinatewise continuous linear operator on a finite product. -/
def diagonalCLM (A : ∀ i, E i →L[𝕜] F i) : (∀ i, E i) →L[𝕜] (∀ i, F i) :=
  ContinuousLinearMap.pi fun i => (A i).comp (ContinuousLinearMap.proj i)

@[simp] theorem diagonalCLM_apply (A : ∀ i, E i →L[𝕜] F i) (x : ∀ i, E i) (i : ι) :
    diagonalCLM A x i = A i (x i) := rfl

private theorem mem_diagonal_range (A : ∀ i, E i →L[𝕜] F i) (y : ∀ i, F i) :
    y ∈ (diagonalCLM A).range ↔ ∀ i, y i ∈ (A i).range := by
  constructor
  · rintro ⟨x,rfl⟩ i
    exact ⟨x i,rfl⟩
  · intro h
    choose x hx using h
    exact ⟨x,funext hx⟩

private theorem range_diagonal_closed (A : ∀ i, E i →L[𝕜] F i)
    (hA : ∀ i, IsClosed ((A i).range : Set (F i))) :
    IsClosed ((diagonalCLM A).range : Set (∀ i, F i)) := by
  have he : ((diagonalCLM A).range : Set (∀ i,F i)) =
      ⋂ i, (fun x : ∀ i,F i => x i) ⁻¹' ((A i).range : Set (F i)) := by
    ext x
    simp only [SetLike.mem_coe, mem_iInter, mem_preimage, mem_diagonal_range]
  rw [he]
  exact isClosed_iInter fun i => (hA i).preimage (continuous_apply i)

/-- The native kernel is linearly equivalent to the product of the kernels. -/
def diagonalKerEquiv (A : ∀ i, E i →L[𝕜] F i) :
    (diagonalCLM A).ker ≃ₗ[𝕜] (∀ i, (A i).ker) where
  toFun x i := ⟨x.val i, congrFun x.property i⟩
  invFun x := ⟨fun i => (x i).val, funext fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def diagonalQuotientMap (A : ∀ i, E i →L[𝕜] F i) :
    (∀ i, F i) →ₗ[𝕜] (∀ i, F i ⧸ (A i).range) :=
  LinearMap.pi fun i => (A i).range.mkQ.comp (LinearMap.proj i)

private theorem diagonalQuotientMap_surjective (A : ∀ i, E i →L[𝕜] F i) :
    Function.Surjective (diagonalQuotientMap A) := by
  intro y
  choose x hx using fun i => (A i).range.mkQ_surjective (y i)
  exact ⟨x,funext hx⟩

private theorem diagonalQuotientMap_ker (A : ∀ i, E i →L[𝕜] F i) :
    (diagonalQuotientMap A).ker = (diagonalCLM A).range := by
  ext y
  rw [mem_diagonal_range]
  constructor
  · intro h i
    have hh : y i ∈ (A i).range.mkQ.ker := congrFun h i
    rwa [Submodule.ker_mkQ] at hh
  · intro h
    change diagonalQuotientMap A y = 0
    funext i
    have hh := h i
    rw [← Submodule.ker_mkQ (A i).range] at hh
    exact hh

/-- The native quotient by the range is the product of the native cokernels. -/
@[no_expose] def diagonalCokerEquiv (A : ∀ i, E i →L[𝕜] F i) :
    ((∀ i,F i) ⧸ (diagonalCLM A).range) ≃ₗ[𝕜] (∀ i, F i ⧸ (A i).range) :=
  (Submodule.quotEquivOfEq _ _ (diagonalQuotientMap_ker A).symm).trans
    ((diagonalQuotientMap A).quotKerEquivOfSurjective (diagonalQuotientMap_surjective A))

variable [Fintype ι]

/-- The finite product of compact maps is compact. -/
theorem isCompactOperator_diagonalCLM (A : ∀ i, E i →L[𝕜] F i)
    (hA : ∀ i, IsCompactOperator (A i)) : IsCompactOperator (diagonalCLM A) := by
  classical
  choose K hK hAK using fun i => (hA i).image_closedBall_subset_compact 1
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (diagonalCLM A).toLinearMap (r := 1) one_pos).2
  refine ⟨Set.pi univ K,isCompact_univ_pi hK,?_⟩
  rintro y ⟨x,hx,rfl⟩ i _
  apply hAK i
  refine ⟨x i,?_,rfl⟩
  have hn : ‖x‖ ≤ (1:ℝ) := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  simpa only [Metric.mem_closedBall,dist_zero_right] using (norm_le_pi_norm x i).trans hn

/-- A finite diagonal of Fredholm operators is Fredholm and has the sum index. -/
theorem diagonalCLM_fredholm_index
    [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
    (A : ∀ i, E i →L[𝕜] F i) (hA : ∀ i, (A i).IsFredholm) :
    (diagonalCLM A).IsFredholm ∧ (diagonalCLM A).index = ∑ i, (A i).index := by
  let : ∀ i, FiniteDimensional 𝕜 (A i).ker := fun i => (hA i).finite_ker
  let : ∀ i, FiniteDimensional 𝕜 (F i ⧸ (A i).range) := fun i => (hA i).finite_coker
  have hk : FiniteDimensional 𝕜 (diagonalCLM A).ker := (diagonalKerEquiv A).symm.finiteDimensional
  have hc : FiniteDimensional 𝕜 ((∀ i,F i) ⧸ (diagonalCLM A).range) :=
    (diagonalCokerEquiv A).symm.finiteDimensional
  refine ⟨isFredholm_of_finite_ker_coker _ hk (range_diagonal_closed A
    fun i => (hA i).isClosed_range) hc,?_⟩
  rw [LinearMap.index_eq_finrank_sub,(diagonalKerEquiv A).finrank_eq,
    (diagonalCokerEquiv A).finrank_eq,Module.finrank_pi_fintype,Module.finrank_pi_fintype]
  simp only [LinearMap.index_eq_finrank_sub,Nat.cast_sum,Finset.sum_sub_distrib]

end TruthMines.Core.OperatorTheory.Fredholm
end
