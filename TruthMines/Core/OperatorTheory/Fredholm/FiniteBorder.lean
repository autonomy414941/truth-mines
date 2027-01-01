/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.OperatorTheory.Fredholm.Diagonal
import Mathlib.LinearAlgebra.Prod

/-! # Product and finite-border Fredholm index

Adding finitely many unknowns and finitely many constraints to a Fredholm
operator changes its index by the difference of their dimensions, regardless
of the bounded coupling maps. This is a consequence of the compact
perturbation theorem and the index formula for direct products.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open ContinuousLinearMap Function Set Submodule

namespace TruthMines.Core.OperatorTheory.Fredholm

variable {𝕜 X Y S T : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup S] [NormedSpace 𝕜 S]
  [NormedAddCommGroup T] [NormedSpace 𝕜 T]

private def prodKerEquiv (A : X →L[𝕜] Y) (B : S →L[𝕜] T) :
    (A.prodMap B).ker ≃ₗ[𝕜] (A.ker × B.ker) where
  toFun x := (⟨x.val.1,congrArg Prod.fst x.property⟩,
    ⟨x.val.2,congrArg Prod.snd x.property⟩)
  invFun x := ⟨(x.1.val,x.2.val),Prod.ext x.1.property x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def prodQuotientMap (A : X →L[𝕜] Y) (B : S →L[𝕜] T) :
    (Y × T) →ₗ[𝕜] ((Y ⧸ A.range) × (T ⧸ B.range)) :=
  A.range.mkQ.prodMap B.range.mkQ

private theorem prodQuotientMap_surjective (A : X →L[𝕜] Y) (B : S →L[𝕜] T) :
    Surjective (prodQuotientMap A B) := by
  intro y
  obtain ⟨a,ha⟩ := A.range.mkQ_surjective y.1
  obtain ⟨b,hb⟩ := B.range.mkQ_surjective y.2
  exact ⟨(a,b),Prod.ext ha hb⟩

private theorem prodQuotientMap_ker (A : X →L[𝕜] Y) (B : S →L[𝕜] T) :
    (prodQuotientMap A B).ker = (A.prodMap B).range := by
  rw [prodQuotientMap,LinearMap.ker_prodMap,Submodule.ker_mkQ,Submodule.ker_mkQ,
    ContinuousLinearMap.coe_prodMap,LinearMap.range_prodMap]

private def prodCokerEquiv (A : X →L[𝕜] Y) (B : S →L[𝕜] T) :
    ((Y × T) ⧸ (A.prodMap B).range) ≃ₗ[𝕜] ((Y ⧸ A.range) × (T ⧸ B.range)) :=
  (Submodule.quotEquivOfEq _ _ (prodQuotientMap_ker A B).symm).trans
    ((prodQuotientMap A B).quotKerEquivOfSurjective (prodQuotientMap_surjective A B))

/-- The product of two Fredholm maps is Fredholm with additive index. -/
theorem prodMap_fredholm_index
    [CompleteSpace X] [CompleteSpace Y] [CompleteSpace S] [CompleteSpace T]
    (A : X →L[𝕜] Y) (B : S →L[𝕜] T) (hA : A.IsFredholm) (hB : B.IsFredholm) :
    (A.prodMap B).IsFredholm ∧ (A.prodMap B).index = A.index + B.index := by
  let : FiniteDimensional 𝕜 A.ker := hA.finite_ker
  let : FiniteDimensional 𝕜 B.ker := hB.finite_ker
  let : FiniteDimensional 𝕜 (Y ⧸ A.range) := hA.finite_coker
  let : FiniteDimensional 𝕜 (T ⧸ B.range) := hB.finite_coker
  have hk := (prodKerEquiv A B).symm.finiteDimensional
  have hc := (prodCokerEquiv A B).symm.finiteDimensional
  have hr : IsClosed ((A.prodMap B).range : Set (Y × T)) := by
    rw [ContinuousLinearMap.coe_prodMap,LinearMap.range_prodMap]
    exact hA.isClosed_range.prod hB.isClosed_range
  refine ⟨isFredholm_of_finite_ker_coker _ hk hr hc,?_⟩
  rw [LinearMap.index_eq_finrank_sub,(prodKerEquiv A B).finrank_eq,
    (prodCokerEquiv A B).finrank_eq,Module.finrank_prod,Module.finrank_prod]
  simp only [LinearMap.index_eq_finrank_sub,Nat.cast_add]
  omega

/-- The actual bordered map with main block A and finite-dimensional
unknown and constraint blocks. -/
def finiteBorderCLM (A : X →L[𝕜] Y) (B : S →L[𝕜] Y)
    (C : X →L[𝕜] T) (D : S →L[𝕜] T) : X × S →L[𝕜] Y × T :=
  (A.comp (fst 𝕜 X S) + B.comp (snd 𝕜 X S)).prod
    (C.comp (fst 𝕜 X S) + D.comp (snd 𝕜 X S))

@[simp] theorem finiteBorderCLM_apply (A : X →L[𝕜] Y) (B : S →L[𝕜] Y)
    (C : X →L[𝕜] T) (D : S →L[𝕜] T) (x : X × S) :
    finiteBorderCLM A B C D x = (A x.1 + B x.2,C x.1 + D x.2) := rfl

private theorem isCompactOperator_from_finite [FiniteDimensional 𝕜 S]
    (B : S →L[𝕜] Y) : IsCompactOperator B := by
  let : LocallyCompactSpace 𝕜 := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ 𝕜
  let : LocallyCompactSpace S := LocallyCompactSpace.of_finiteDimensional_of_complete 𝕜 S
  exact isCompactOperator_of_locallyCompactSpace_rng B

private theorem isCompactOperator_to_finite [FiniteDimensional 𝕜 T]
    (C : X →L[𝕜] T) : IsCompactOperator C := by
  let : LocallyCompactSpace 𝕜 := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ 𝕜
  let : LocallyCompactSpace T := LocallyCompactSpace.of_finiteDimensional_of_complete 𝕜 T
  exact isCompactOperator_of_locallyCompactSpace_dom C

/-- The Fredholm index of an arbitrary finite-dimensional border is the
original index plus the number of added unknowns minus the number of added
constraints. -/
theorem finiteBorder_fredholm_index [CompleteSpace X] [CompleteSpace Y]
    [FiniteDimensional 𝕜 S] [FiniteDimensional 𝕜 T]
    (A : X →L[𝕜] Y) (B : S →L[𝕜] Y) (C : X →L[𝕜] T) (D : S →L[𝕜] T)
    (hA : A.IsFredholm) :
    (finiteBorderCLM A B C D).IsFredholm ∧
      (finiteBorderCLM A B C D).index = A.index + Module.finrank 𝕜 S - Module.finrank 𝕜 T := by
  let : CompleteSpace S := FiniteDimensional.complete 𝕜 S
  let : CompleteSpace T := FiniteDimensional.complete 𝕜 T
  have h0 : (0 : S →L[𝕜] T).IsFredholm := by
    apply isFredholm_of_finite_ker_coker
    · infer_instance
    · simp only [ContinuousLinearMap.toLinearMap_zero,LinearMap.range_zero,Submodule.bot_coe]
      exact isClosed_singleton
    · infer_instance
  have hP := prodMap_fredholm_index A (0 : S →L[𝕜] T) hA h0
  let P := A.prodMap (0 : S →L[𝕜] T)
  let K := finiteBorderCLM 0 B C D
  have hK : IsCompactOperator K := by
    have hB := ((isCompactOperator_from_finite B).comp_clm (snd 𝕜 X S)).clm_comp (inl 𝕜 Y T)
    have hC := ((isCompactOperator_to_finite C).comp_clm (fst 𝕜 X S)).clm_comp (inr 𝕜 Y T)
    have hD := ((isCompactOperator_from_finite D).comp_clm (snd 𝕜 X S)).clm_comp (inr 𝕜 Y T)
    have he : K = (inl 𝕜 Y T).comp (B.comp (snd 𝕜 X S)) +
        (inr 𝕜 Y T).comp (C.comp (fst 𝕜 X S)) +
        (inr 𝕜 Y T).comp (D.comp (snd 𝕜 X S)) := by
      ext x <;> simp [K,finiteBorderCLM_apply]
    rw [he]
    exact (hB.add hC).add hD
  have he : finiteBorderCLM A B C D = P+K := by
    ext x <;> simp [P,K,finiteBorderCLM_apply]
  rw [he]
  refine ⟨isFredholm_add_compact hP.1 hK,?_⟩
  rw [index_add_compact hP.1 hK,hP.2,ContinuousLinearMap.toLinearMap_zero,LinearMap.index_zero]
  omega

end TruthMines.Core.OperatorTheory.Fredholm
end
