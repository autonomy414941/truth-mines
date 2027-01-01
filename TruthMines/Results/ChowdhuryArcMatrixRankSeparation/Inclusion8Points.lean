module

public import TruthMines.Core.LinearAlgebra.ArcMatrix
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The full-row-rank side of the eight-point classification

Fixing a label outside the chosen row leaves the inclusion matrix of triples
in four-subsets of seven labels, multiplied by the nonzero arc determinants.
Its integer right-inverse numerator has four coefficients and denominator 12.
-/

@[expose] public section

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

open Finset Matrix TruthMines.Core.LinearAlgebra.ArcMatrix
open scoped BigOperators

variable {F : Type*} [Field F]

private def inclusionCoeff (F : Type*) [Field F] : ℕ → F
  | 0 => -3
  | 1 => 1
  | 2 => -1
  | _ => 3

private theorem sum_triples_erase {A : Type*} [AddCommMonoid A] (C : Row 8 4)
    (f : Finset (Fin 8) → A) :
    ∑ S ∈ C.val.powersetCard 3, f S = ∑ i ∈ C.val, f (C.val.erase i) := by
  classical
  symm
  refine sum_bij (fun i _ ↦ C.val.erase i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    exact mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem hi, C.property]⟩
  · intro i hi j _ heq
    exact (erase_inj _ hi).mp heq
  · intro S hS
    obtain ⟨hSC, hS3⟩ := mem_powersetCard.mp hS
    obtain ⟨i, hi, heq⟩ := exists_eq_insert_iff.mpr
      ⟨hSC, by rw [hS3, C.property]⟩
    exact ⟨i, heq ▸ mem_insert_self _ _, by rw [← heq, erase_insert hi]⟩

private theorem inclusion_sum (C T : Row 8 4) (u : Fin 8)
    (huC : u ∉ C.val) (huT : u ∉ T.val) :
    ∑ S ∈ C.val.powersetCard 3, inclusionCoeff F (S ∩ T.val).card =
      if C = T then 12 else 0 := by
  classical
  let r := (C.val ∩ T.val).card
  have hrc : r ≤ 4 := (card_le_card inter_subset_left).trans_eq C.property
  have huc : (C.val ∪ T.val).card ≤ 7 := by
    have hsub : C.val ∪ T.val ⊆ univ.erase u := by
      intro i hi
      apply mem_erase.mpr
      exact ⟨fun h ↦ (mem_union.mp (h ▸ hi)).elim huC huT, mem_univ _⟩
    simpa using card_le_card hsub
  have hrc_pos : 0 < r := by
    have h := card_union_add_card_inter C.val T.val
    rw [C.property, T.property] at h
    dsimp [r]
    omega
  have hsd : (C.val \ T.val).card = 4 - r := by
    have h := card_sdiff_add_card_inter C.val T.val
    rw [C.property] at h
    dsimp [r]
    omega
  have hrt : r = 4 ↔ C = T := by
    constructor
    · intro hr
      have hC : C.val ∩ T.val = C.val :=
        eq_of_subset_of_card_le inter_subset_left (by rw [C.property]; exact hr.ge)
      have hT : C.val ∩ T.val = T.val :=
        eq_of_subset_of_card_le inter_subset_right (by rw [T.property]; exact hr.ge)
      exact Subtype.ext (hC.symm.trans hT)
    · rintro rfl
      simpa [r] using C.property
  rw [sum_triples_erase]
  calc
    _ = ∑ i ∈ C.val, if i ∈ T.val then inclusionCoeff F (r - 1) else inclusionCoeff F r := by
      apply sum_congr rfl
      intro i hi
      rw [erase_inter]
      by_cases hiT : i ∈ T.val
      · rw [ite_eq_left hiT, card_erase_of_mem (mem_inter.mpr ⟨hi, hiT⟩)]
      · rw [ite_eq_right hiT, erase_eq_of_notMem (fun h ↦ hiT (mem_inter.mp h).2)]
    _ = r • inclusionCoeff F (r - 1) + (4 - r) • inclusionCoeff F r := by
      rw [sum_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, sum_const, sum_const, hsd]
    _ = _ := by
      simp only [← hrt]
      interval_cases r <;> norm_num [inclusionCoeff]

private theorem block_sum (C T : Row 8 4) (u : Fin 8) (huC : u ∉ C.val) (huT : u ∉ T.val) :
    ∑ S ∈ (univ.erase u).powersetCard 3,
        (if S ⊆ C.val then inclusionCoeff F (S ∩ T.val).card else 0) =
      if C = T then 12 else 0 := by
  classical
  rw [← sum_filter]
  have heq : ((univ.erase u).powersetCard 3).filter (· ⊆ C.val) = C.val.powersetCard 3 := by
    ext S
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hcard⟩, hsub⟩
      exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨hsub.trans ?_, hcard⟩, hsub⟩
      exact fun i hi ↦ mem_erase.mpr ⟨ne_of_mem_of_not_mem hi huC, mem_univ _⟩
  rw [heq, inclusion_sum C T u huC huT]

private theorem outside_minor_ne_zero (v : Matrix (Fin 8) (Fin 5) F) (hv : IsArc v)
    (T : Row 8 4) (u : Fin 8) (hu : u ∉ T.val) : minor v T u ≠ 0 := by
  apply hv.2 (⟨_, Fin.cons_injective_of_injective ?_ (T.val.orderEmbOfFin T.property).injective⟩)
  rintro ⟨i, rfl⟩
  exact hu (T.val.orderEmbOfFin_mem T.property i)

private theorem rank_eq_card_of_basis_mem {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J F) (h : ∀ T : I, Pi.single T (1 : F) ∈ LinearMap.range M.mulVecLin) :
    M.rank = Fintype.card I := by
  apply (Matrix.mulVec_surjective_iff_rank_eq_card (M := M)).mp
  change Function.Surjective M.mulVecLin
  rw [← LinearMap.range_eq_top, Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun F I)]
  simpa [Pi.basisFun_apply] using h

/-- The raw determinants of any eight-point arc give full rank when 12 is invertible. -/
theorem arc8_full_row_rank (v : Matrix (Fin 8) (Fin 5) F) (hv : IsArc v)
    (h12 : (12 : F) ≠ 0) :
    (chowdhury (b := 4) v 1).rank = Fintype.card (Row 8 4) := by
  let M := chowdhury (b := 4) v 1
  apply rank_eq_card_of_basis_mem M
  classical
  intro T
  obtain ⟨u, hu⟩ : T.valᶜ.Nonempty := card_pos.mp (by simp [card_compl, T.property])
  have huT : u ∉ T.val := mem_compl.mp hu
  let D := (univ.erase u).powersetCard 3
  let col (S : D) : Col 8 4 1 :=
    ⟨({u}, S.val), by
      obtain ⟨hSu, hcard⟩ := mem_powersetCard.mp S.property
      exact ⟨card_singleton _, by simp [hcard], disjoint_singleton_left.mpr
        (fun h ↦ notMem_erase u univ (hSu h))⟩⟩
  let a (S : Finset (Fin 8)) : F := inclusionCoeff F (S ∩ T.val).card
  let x := ∑ S : D, a S.val • Pi.single (col S) (1 : F)
  have hx (C : Row 8 4) : M.mulVecLin x C =
      ∑ S : D, a S.val * M C (col S) := by
    simp only [x, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one, Matrix.col_apply, smul_eq_mul]
  have hm : M.mulVecLin x = ((12 : F) * minor v T u) • Pi.single T 1 := by
    funext C
    rw [hx, Pi.smul_apply, smul_eq_mul]
    by_cases huC : u ∈ C.val
    · have hne : C ≠ T := by rintro rfl; exact huT huC
      simp [M, col, chowdhury, huC, Pi.single_eq_of_ne hne]
    · have hsum : (∑ S : D, a S.val * M C (col S)) =
          (∑ S ∈ D, if S ⊆ C.val then a S else 0) * minor v C u := by
        rw [sum_mul, ← sum_coe_sort D]
        apply sum_congr rfl
        intro S _
        simp only [M, col, chowdhury, disjoint_singleton_right, huC, not_false_eq_true,
          and_true, prod_singleton]
        by_cases hSC : S.val ⊆ C.val <;> simp [hSC]
      rw [hsum, show (∑ S ∈ D, if S ⊆ C.val then a S else 0) =
          (if C = T then 12 else 0 : F) from block_sum C T u huC huT]
      by_cases hCT : C = T
      · subst C
        simp
      · simp [hCT]
  have hc := mul_ne_zero h12 (outside_minor_ne_zero v hv T u huT)
  have hmem := (LinearMap.range M.mulVecLin).smul_mem (((12 : F) * minor v T u)⁻¹)
      (show M.mulVecLin x ∈ LinearMap.range M.mulVecLin from ⟨x, rfl⟩)
  rw [hm, inv_smul_smul₀ hc] at hmem
  exact hmem

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
