module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Projective

/-! # The field-independent converse to Fan's rank interval -/

@[expose] public section

open Finset Matrix TruthMines.Core.LinearAlgebra.ArcMatrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

/-- Below the lower endpoint no disjoint row and lift set can occur. -/
theorem chowdhury_eq_zero_of_too_few_labels {F : Type*} [Field F] {m b e : ℕ}
    (v : Matrix (Fin m) (Fin (b+1)) F) (h : m < b+e) : chowdhury v e = 0 := by
  classical
  ext C d
  have hn : ¬ Disjoint C.val d.val.1 := by
    intro hd
    have hc := card_le_univ (C.val ∪ d.val.1)
    rw [card_union_of_disjoint hd, C.property, d.property.1, Fintype.card_fin] at hc
    omega
  simp [chowdhury, hn]

/-- Both sides of the interval admit a finite extension with an arc failing
the weight-one test at every row. The upper side also gives projective rank
deficiency for every parameter choice via `nrc_rank_deficient`. -/
theorem fan_interval_converse (p m b e : ℕ) [Fact p.Prime] (hb : 1 ≤ b) (hbm : b+1 ≤ m)
    (hout : m ∉ Set.Icc (b+e) (b+e+min (b-1) ((e+1)*(p-2)))) :
    ∃ L : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)), Finite L ∧
      ∃ t : Fin m → L, Function.Injective t ∧ IsArc (rectVandermonde t 1 (b+1)) ∧
        ∀ C : Row m b, Pi.single C 1 ∉ Set.range (chowdhury (rectVandermonde t 1 (b+1)) e).mulVec := by
  classical
  by_cases hlo : b+e ≤ m
  · exact exists_finite_arc_no_unit p m b e hb hbm (lt_of_not_ge fun hu ↦ hout ⟨hlo,hu⟩)
  let K := AlgebraicClosure (ZMod p)
  let x (i : Fin m) : K := Infinite.natEmbedding K i.val
  let L := IntermediateField.adjoin (ZMod p) (Set.range x)
  let t (i : Fin m) : L := ⟨x i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  have ht : Function.Injective t := fun _ _ h ↦ Fin.ext <|
    (Infinite.natEmbedding K).injective (congrArg Subtype.val h)
  refine ⟨L, Module.finite_of_finite (ZMod p), t, ht,
    normalRationalCurve_isArc hbm (fun ⦃i j⦄ hij ↦ by simpa using sub_ne_zero.mpr (ht.ne hij.symm)), ?_⟩
  intro C
  rw [chowdhury_eq_zero_of_too_few_labels _ (lt_of_not_ge hlo)]
  rintro ⟨v, hv⟩
  have h := congrFun hv C
  simp at h

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
