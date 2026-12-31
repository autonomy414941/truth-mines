module

public import TruthMines.Core.LinearAlgebra.ArcMatrix
public import TruthMines.Results.ArcMatrixKernelRigidity.ChowdhuryMatrix

set_option autoImplicit false

@[expose] public section

/-!
# Exact Bridge Between `TruthMines.ArcMatrixKernelRigidity` and `TruthMines.Core.LinearAlgebra.ArcMatrix`

Connects the curried point-configuration predicates `IsArc`, `detRow`, and
`InChowdhuryLeftKernel` used throughout `ArcMatrixKernelRigidity` and
`FanSubfieldObstruction` to the shared matrix definitions `TruthMines.Core.LinearAlgebra.ArcMatrix.IsArc`,
`TruthMines.Core.LinearAlgebra.ArcMatrix.minor`, and `TruthMines.Core.LinearAlgebra.ArcMatrix.chowdhury` in
`TruthMines/Core/LinearAlgebra/ArcMatrix.lean`.
-/

namespace TruthMines.ArcMatrixKernelRigidity

open Finset Matrix

/-- Curried `IsArc` agrees with `TruthMines.Core.LinearAlgebra.ArcMatrix.IsArc` whenever `k ≤ m`. -/
theorem isArc_iff_core_isArc {K : Type*} [Field K] {m k : ℕ}
    (hkm : k ≤ m) (v : Fin m → Fin k → K) :
    IsArc v ↔ TruthMines.Core.LinearAlgebra.ArcMatrix.IsArc (Matrix.of v) := by
  constructor
  · intro hv
    exact ⟨hkm, fun i => hv i i.injective⟩
  · rintro ⟨_, hv⟩ idx hidx
    exact hv ⟨idx, hidx⟩

/-- `detRow` on any `(r + 1)`-element row agrees identically with `TruthMines.Core.LinearAlgebra.ArcMatrix.minor`. -/
theorem detRow_eq_core_minor {K : Type*} [Field K] {m r : ℕ}
    (v : Fin m → Fin (r + 2) → K) (C : TruthMines.Core.LinearAlgebra.ArcMatrix.Row m (r + 1)) (u : Fin m) :
    detRow v u C.val = TruthMines.Core.LinearAlgebra.ArcMatrix.minor (Matrix.of v) C u := by
  simp only [detRow, C.property, ↓reduceDIte, TruthMines.Core.LinearAlgebra.ArcMatrix.minor]
  congr 1
  ext i j
  cases i using Fin.cases <;> rfl

/-- `InChowdhuryLeftKernel v e y` holds if and only if `C ↦ y C.val` lies in the
transpose kernel (`mulVec = 0`) of `TruthMines.Core.LinearAlgebra.ArcMatrix.chowdhury (Matrix.of v) e`. -/
theorem inChowdhuryLeftKernel_iff_core_chowdhury {K : Type*} [Field K] {m r e : ℕ}
    (v : Fin m → Fin (r + 2) → K) (y : Finset (Fin m) → K) :
    InChowdhuryLeftKernel v e y ↔
      (TruthMines.Core.LinearAlgebra.ArcMatrix.chowdhury (Matrix.of v) e)ᵀ.mulVec
        (fun C : TruthMines.Core.LinearAlgebra.ArcMatrix.Row m (r + 1) => y C.val) = 0 := by
  classical
  have hcol_sum (S U : Finset (Fin m)) (hS : S.card = r) (hSU : Disjoint S U) :
      (∑ i ∈ univ \ S, y (insert i S) * ∏ u ∈ U, detRow v u (insert i S)) =
      ∑ C : TruthMines.Core.LinearAlgebra.ArcMatrix.Row m (r + 1),
        (if S ⊆ C.val ∧ Disjoint C.val U then
          ∏ u ∈ U, TruthMines.Core.LinearAlgebra.ArcMatrix.minor (Matrix.of v) C u else 0) * y C.val := by
    have hfilter :
        (∑ C : TruthMines.Core.LinearAlgebra.ArcMatrix.Row m (r + 1),
          (if S ⊆ C.val ∧ Disjoint C.val U then
            ∏ u ∈ U, TruthMines.Core.LinearAlgebra.ArcMatrix.minor (Matrix.of v) C u else 0) * y C.val) =
        ∑ C ∈ univ.filter (fun C : TruthMines.Core.LinearAlgebra.ArcMatrix.Row m (r + 1) => S ⊆ C.val),
          (if Disjoint C.val U then
            ∏ u ∈ U, TruthMines.Core.LinearAlgebra.ArcMatrix.minor (Matrix.of v) C u else 0) * y C.val := by
      rw [sum_filter]
      refine sum_congr rfl fun C _ => ?_
      by_cases hSC : S ⊆ C.val <;> simp [hSC]
    rw [hfilter]
    refine sum_bij
      (fun i hi => ⟨insert i S, by
        rw [card_insert_of_notMem (mem_sdiff.mp hi).2, hS]⟩)
      ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and, subset_insert]
    · intro i₁ hi₁ i₂ hi₂ heq
      have hval : insert i₁ S = insert i₂ S := Subtype.ext_iff.mp heq
      have hmem : i₁ ∈ insert i₂ S := hval ▸ mem_insert_self i₁ S
      exact (mem_insert.mp hmem).resolve_right (mem_sdiff.mp hi₁).2
    · intro C hC
      have hSC : S ⊆ C.val := (mem_filter.mp hC).2
      have hdiff_card : (C.val \ S).card = 1 := by
        rw [card_sdiff_of_subset hSC, C.property, hS]
        omega
      obtain ⟨i, hi_eq⟩ := card_eq_one.mp hdiff_card
      have hi_mem : i ∈ C.val \ S := hi_eq ▸ mem_singleton_self i
      refine ⟨i, mem_sdiff.mpr ⟨mem_univ i, (mem_sdiff.mp hi_mem).2⟩, Subtype.ext ?_⟩
      ext x
      simp only [mem_insert]
      constructor
      · rintro (rfl | hxS)
        · exact (mem_sdiff.mp hi_mem).1
        · exact hSC hxS
      · intro hxC
        by_cases hxS : x ∈ S
        · exact Or.inr hxS
        · have : x ∈ ({i} : Finset (Fin m)) := hi_eq ▸ mem_sdiff.mpr ⟨hxC, hxS⟩
          exact Or.inl (mem_singleton.mp this)
    · intro i hi
      let Ci : TruthMines.Core.LinearAlgebra.ArcMatrix.Row m (r + 1) :=
        ⟨insert i S, by rw [card_insert_of_notMem (mem_sdiff.mp hi).2, hS]⟩
      change y Ci.val * (∏ u ∈ U, detRow v u Ci.val) =
        (if Disjoint Ci.val U then
          ∏ u ∈ U, TruthMines.Core.LinearAlgebra.ArcMatrix.minor (Matrix.of v) Ci u else 0) * y Ci.val
      by_cases hdisj : Disjoint Ci.val U
      · simp only [hdisj, ↓reduceIte, ← detRow_eq_core_minor, mul_comm]
      · simp only [hdisj, ↓reduceIte, zero_mul]
        have hiU : i ∈ U := by
          by_contra hniU
          exact hdisj (disjoint_insert_left.mpr ⟨hniU, hSU⟩)
        have hzero_prod : (∏ u ∈ U, detRow v u Ci.val) = 0 :=
          prod_eq_zero hiU (detRow_of_mem v (mem_insert_self i S))
        rw [hzero_prod, mul_zero]
  constructor
  · intro hy
    funext d
    rcases d with ⟨⟨U, S⟩, hU, hS1, hUS⟩
    dsimp at hU hS1 hUS
    have hS : S.card = r := Nat.succ.inj hS1
    change (∑ C : TruthMines.Core.LinearAlgebra.ArcMatrix.Row m (r + 1),
      (TruthMines.Core.LinearAlgebra.ArcMatrix.chowdhury (Matrix.of v) e C ⟨(U, S), hU, hS1, hUS⟩) * y C.val) = 0
    simp only [TruthMines.Core.LinearAlgebra.ArcMatrix.chowdhury]
    rw [← hcol_sum S U hS hUS.symm]
    exact hy S U hS hU hUS.symm
  · intro hmul S U hS hU hSU
    let d : TruthMines.Core.LinearAlgebra.ArcMatrix.Col m (r + 1) e :=
      ⟨(U, S), hU, congrArg (· + 1) hS, hSU.symm⟩
    have hd := congrFun hmul d
    change (∑ C : TruthMines.Core.LinearAlgebra.ArcMatrix.Row m (r + 1),
      (TruthMines.Core.LinearAlgebra.ArcMatrix.chowdhury (Matrix.of v) e C d) * y C.val) = 0 at hd
    simp only [TruthMines.Core.LinearAlgebra.ArcMatrix.chowdhury, d] at hd
    rw [hcol_sum S U hS hSU]
    exact hd

end TruthMines.ArcMatrixKernelRigidity
