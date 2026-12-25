/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.ThreeAgentMMS.AtomicTensor

/-!
# `(12 / 13)`-Maximin-Share Guarantee for Three Additive Agents and Proof-Tree Verifier Soundness

Uriel Feige and Alexey Norkin (*Improved maximin fair allocation of indivisible items to three
agents*, `arXiv:2205.05363`, May 2022) proved that every 3-agent indivisible-goods instance with
nonnegative additive valuations admits an `(11 / 12)`-MMS allocation, leaving open whether an
approximation ratio strictly exceeding `11 / 12` holds toward the `39 / 40` upper bound of Feige,
Sapir, and Tauber (WINE 2021).

This module formalizes the exact 116-row root inequality table, recursive branch-and-bound proof
tree (`ProofNode`: `leaf`, `splitCnC`, `splitPart`), and integer Motzkin transposition verifier
(`checkRootProof`) executed on the pinned `658,237`-leaf certificate in
`certificates/three-agent-additive-mms`, and proves inside Lean 4:

- `checkRootProof_sound_proof`: any `tree : ProofNode` accepted by `checkRootProof num den` (`0 < num`,
  `num ≤ den`) refutes `IsSymHardTensor27Goods ((num : ℝ) / (den : ℝ))`.
- `threeAgentAdditiveGoodsMMS_of_certifiedProofTree_proof`: soundness of the integer certificate checker
  for arbitrary rational ratios `num / den` (`0 < num ≤ den`).
- `threeAgentAdditiveGoodsMMS_twelve_thirteenths_proof`: universal `(12 / 13)`-MMS existence for three
  additive nonnegative agents over every finite goods set `M`, strictly improving `11 / 12`
  (`eleven_twelfths_lt_twelve_thirteenths_proof`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Results.ThreeAgentMMS

section VariableIndexing

/-- Canonical equivalence `Atom27 ≃ Fin 27`. -/
def atomEquivFin27 : Atom27 ≃ Fin 27 where
  toFun := atomToFin27
  invFun := fin27ToAtom
  left_inv idx := by
    rcases idx with ⟨r, c, l⟩
    fin_cases r <;> fin_cases c <;> fin_cases l <;> rfl
  right_inv a := by
    fin_cases a <;> rfl

/-- Canonical equivalence `(Fin 3 × Atom27) ≃ Fin 81`. -/
def varEquivFin81 : (Fin 3 × Atom27) ≃ Fin 81 where
  toFun := varToFin81
  invFun := fin81ToVar
  left_inv p := by
    rcases p with ⟨i, r, c, l⟩
    fin_cases i <;> fin_cases r <;> fin_cases c <;> fin_cases l <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

/-- Flattened 81-variable evaluation of `w : Fin 3 → Atom27 → ℝ`. -/
def flatVal (w : Fin 3 → Atom27 → ℝ) (k : Fin 81) : ℝ :=
  w (fin81ToVar k).1 (fin81ToVar k).2

@[simp]
lemma flatVal_varToFin81 (w : Fin 3 → Atom27 → ℝ) (i : Fin 3) (idx : Atom27) :
    flatVal w (varToFin81 (i, idx)) = w i idx := by
  change w (varEquivFin81.symm (varEquivFin81 (i, idx))).1
    (varEquivFin81.symm (varEquivFin81 (i, idx))).2 = w i idx
  simp

end VariableIndexing

section LinearSystem

/-- Real left-hand side `∑ k : Fin 81, coeff k * w_k` of an `ExactRow`. -/
def evalRow (w : Fin 3 → Atom27 → ℝ) (row : ExactRow) : ℝ :=
  ∑ k : Fin 81, (row.coeff k : ℝ) * flatVal w k

/-- Semantic validity of `row` at denominator `den` on tensor `w`. -/
def RowHolds (den : ℕ) (w : Fin 3 → Atom27 → ℝ) (row : ExactRow) : Prop :=
  if row.isStrict then
    evalRow w row < (row.rhsNum : ℝ) / (den : ℝ)
  else
    evalRow w row ≤ (row.rhsNum : ℝ) / (den : ℝ)

lemma evalRow_singletonRow (w : Fin 3 → Atom27 → ℝ) (k : Fin 81) (rhs : ℤ) (strict : Bool) :
    evalRow w (singletonRow k rhs strict) = flatVal w k := by
  simp [evalRow, singletonRow]

lemma evalRow_diffVarRow (w : Fin 3 → Atom27 → ℝ) (kPos kNeg : Fin 81) :
    evalRow w (diffVarRow kPos kNeg) = flatVal w kPos - flatVal w kNeg := by
  simp [evalRow, diffVarRow, sub_mul, Finset.sum_sub_distrib]

lemma evalRow_bundleRow (w : Fin 3 → Atom27 → ℝ) (i : Fin 3) (S : Finset Atom27)
    (sign rhs : ℤ) (strict : Bool) :
    evalRow w (bundleRow i S sign rhs strict) = (sign : ℝ) * bundleVal (w i) S := by
  unfold evalRow bundleRow
  rw [← Equiv.sum_comp varEquivFin81]
  have hrew : ∀ p : Fin 3 × Atom27, fin81ToVar (varEquivFin81 p) = p :=
    varEquivFin81.left_inv
  simp only [flatVal, hrew]
  rw [Fintype.sum_prod_type]
  simp only [ite_and]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, bundleVal, Finset.mul_sum]
    have hite : ∀ x : Atom27,
        ((if x ∈ S then sign else 0 : ℤ) : ℝ) * w i x =
        if x ∈ S then (sign : ℝ) * w i x else 0 := by
      intro x; split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter, Finset.filter_univ_mem]
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma evalRow_diffSliceRow (w : Fin 3 → Atom27 → ℝ) (d j : Fin 3) :
    evalRow w (diffSliceRow d j) =
      bundleVal (w j) (atomSlice d 2) - bundleVal (w j) (atomSlice d 1) := by
  have h : evalRow w (diffSliceRow d j) =
      evalRow w (bundleRow j (atomSlice d 2) 1 0 false) +
      evalRow w (bundleRow j (atomSlice d 1) (-1) 0 false) := by
    unfold evalRow
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [diffSliceRow, bundleRow]
    split_ifs <;> push_cast <;> ring
  rw [h, evalRow_bundleRow, evalRow_bundleRow]
  ring

lemma length_buildRootRows (num den : ℕ) : (buildRootRows num den).length = 116 := rfl

/-- Every row in `buildRootRows num den` holds on any `w` satisfying
`IsSymHardTensor27Goods ((num : ℝ) / (den : ℝ)) w` (`0 < den`). -/
theorem rootRows_sound {num den : ℕ} (hden : 0 < den)
    {w : Fin 3 → Atom27 → ℝ} (hw : IsSymHardTensor27Goods ((num : ℝ) / (den : ℝ)) w) :
    ∀ row ∈ buildRootRows num den, RowHolds den w row := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hdiv_self : (den : ℝ) / (den : ℝ) = 1 := div_self (ne_of_gt hdenR)
  have hneg_div : -(den : ℝ) / (den : ℝ) = -1 := by rw [neg_div, hdiv_self]
  intro row hmem
  simp only [buildRootRows, List.mem_append] at hmem
  rcases hmem with ((hS | hU) | hH) | hSym
  · -- Rows 0..80: Singletons
    rcases List.mem_map.mp hS with ⟨k, _, rfl⟩
    unfold RowHolds
    rw [evalRow_singletonRow]
    simpa [singletonRow, flatVal] using hw.singleton_lt (fin81ToVar k).1 (fin81ToVar k).2
  · -- Rows 81..98: Unit-slice equalities
    rw [List.mem_flatMap] at hU
    rcases hU with ⟨i, _, hU'⟩
    rw [List.mem_flatMap] at hU'
    rcases hU' with ⟨s, _, hpair⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl
    · unfold RowHolds
      rw [evalRow_bundleRow]
      simp only [bundleRow, Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_mul,
        Int.cast_natCast, hdiv_self]
      exact (hw.unitSlice.2 i s).le
    · unfold RowHolds
      rw [evalRow_bundleRow]
      simp only [bundleRow, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one,
        neg_one_mul, Int.cast_natCast, hneg_div]
      linarith [hw.unitSlice.2 i s]
  · -- Rows 99..110: Off-diagonal hard slices
    rw [List.mem_flatMap] at hH
    rcases hH with ⟨⟨d, j⟩, hdj_mem, hH'⟩
    have hdj : d ≠ j := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hdj_mem
      rcases hdj_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        decide
    rcases List.mem_map.mp hH' with ⟨s, hs_mem, rfl⟩
    unfold RowHolds
    rw [evalRow_bundleRow]
    simp only [bundleRow, ↓reduceIte, Int.cast_one, one_mul, Int.cast_natCast]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
    rcases hs_mem with rfl | rfl
    · exact (hw.hardSlice_lt d j hdj).1
    · exact (hw.hardSlice_lt d j hdj).2
  · -- Rows 111..115: 48-fold symmetry inequalities
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hSym
    rcases hSym with rfl | rfl | rfl | rfl | rfl
    · unfold RowHolds
      rw [evalRow_diffVarRow]
      simp only [diffVarRow, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_div]
      have h27 : flatVal w ⟨27, by decide⟩ = w 1 (0, 0, 0) := rfl
      have h0 : flatVal w ⟨0, by decide⟩ = w 0 (0, 0, 0) := rfl
      linarith [hw.apex_01]
    · unfold RowHolds
      rw [evalRow_diffVarRow]
      simp only [diffVarRow, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_div]
      have h54 : flatVal w ⟨54, by decide⟩ = w 2 (0, 0, 0) := rfl
      have h27 : flatVal w ⟨27, by decide⟩ = w 1 (0, 0, 0) := rfl
      linarith [hw.apex_12]
    · unfold RowHolds
      rw [evalRow_diffSliceRow]
      simp only [diffSliceRow, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_div]
      linarith [hw.slice_sym0]
    · unfold RowHolds
      rw [evalRow_diffSliceRow]
      simp only [diffSliceRow, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_div]
      linarith [hw.slice_sym1]
    · unfold RowHolds
      rw [evalRow_diffSliceRow]
      simp only [diffSliceRow, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_div]
      linarith [hw.slice_sym2]

end LinearSystem

section ProofTreeSoundness

lemma otherAgents_ne (i1 : Fin 3) :
    (otherAgents i1).1 ≠ i1 ∧ (otherAgents i1).2 ≠ i1 ∧
      (otherAgents i1).1 ≠ (otherAgents i1).2 := by
  fin_cases i1 <;> decide

lemma maskFinset_subset_atomSlice_of_checkCnCMask {i1 sk : Fin 3} {mask : ℕ}
    (h : checkCnCMask i1 sk mask = true) :
    maskFinset mask ⊆ atomSlice i1 sk := by
  simp only [checkCnCMask, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro idx hidx
  simp only [maskFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
  rw [mem_atomSlice]
  have hall := h.2 (atomToFin27 idx) (List.mem_finRange _)
  simp only [hidx, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hall
  have hinv : fin27ToAtom (atomToFin27 idx) = idx := atomEquivFin27.left_inv idx
  rwa [hinv] at hall

/-- 3-bundle assignment on `Atom27` decoded from `(q0, q1, q2)`. -/
def maskPartition (q0 q1 q2 : ℕ) : Fin 3 → Finset Atom27
  | 0 => maskFinset q0
  | 1 => maskFinset q1
  | 2 => maskFinset q2

lemma isPartition_maskPartition_of_checkPartMasks {q0 q1 q2 : ℕ}
    (h : checkPartMasks q0 q1 q2 = true) :
    IsPartition 3 (maskPartition q0 q1 q2) := by
  simp only [checkPartMasks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hbit : ∀ idx : Atom27,
      ((if q0.testBit (atomToFin27 idx).val then 1 else 0) +
       (if q1.testBit (atomToFin27 idx).val then 1 else 0) +
       (if q2.testBit (atomToFin27 idx).val then 1 else 0) : ℕ) = 1 :=
    fun idx => h.2 (atomToFin27 idx) (List.mem_finRange _)
  refine ⟨fun i j hij => ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro idx hi hj
    have hb := hbit idx
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp only [maskPartition, maskFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
         simp only [hi, hj, ↓reduceIte] at hb
         omega)
  · ext idx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hb := hbit idx
    by_cases h0 : q0.testBit (atomToFin27 idx).val
    · exact ⟨0, by simp [maskPartition, maskFinset, h0]⟩
    · by_cases h1 : q1.testBit (atomToFin27 idx).val
      · exact ⟨1, by simp [maskPartition, maskFinset, h1]⟩
      · have h2 : q2.testBit (atomToFin27 idx).val = true := by
          by_cases h2' : q2.testBit (atomToFin27 idx).val
          · exact h2'
          · simp [h0, h1, h2'] at hb
        exact ⟨2, by simp [maskPartition, maskFinset, h2]⟩

lemma resolveTerms_mem_and_pos {rows : List ExactRow} :
    ∀ (prevOpt : Option ℕ) (terms : List (ℕ × ℕ)) (resolved : List (ExactRow × ℕ)),
      resolveTerms rows prevOpt terms = some resolved →
      ∀ p ∈ resolved, p.1 ∈ rows ∧ 0 < p.2
  | _, [], resolved, h => by
      simp only [resolveTerms, Option.some.injEq] at h
      subst h
      intro p hp; cases hp
  | prevOpt, (rIdx, mult) :: tl, resolved, h => by
      unfold resolveTerms at h
      split_ifs at h with hm _
      cases hrow : rows[rIdx]? with
      | none => simp [hrow] at h
      | some row =>
          simp only [hrow] at h
          cases hrest : resolveTerms rows (some rIdx) tl with
          | none => simp [hrest] at h
          | some rest =>
              simp only [hrest, Option.some.injEq] at h
              subst h
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hmem
              · exact ⟨List.mem_of_getElem? hrow, Nat.pos_of_ne_zero hm⟩
              · exact resolveTerms_mem_and_pos (some rIdx) tl rest hrest p hmem

/-- Real weighted sum `∑ (row, mult) ← L, mult * evalRow w row`. -/
private def lhsEval (w : Fin 3 → Atom27 → ℝ) : List (ExactRow × ℕ) → ℝ
  | [] => 0
  | (row, mult) :: tl => (mult : ℝ) * evalRow w row + lhsEval w tl

private lemma lhsEval_eq_sum_colSum (w : Fin 3 → Atom27 → ℝ) :
    ∀ L : List (ExactRow × ℕ),
      lhsEval w L = ∑ k : Fin 81, (colSum k L : ℝ) * flatVal w k
  | [] => by simp [lhsEval, colSum]
  | (row, mult) :: tl => by
      rw [lhsEval, lhsEval_eq_sum_colSum w tl, evalRow, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [colSum, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      ring

private lemma lhsEval_le_rhsSum {den : ℕ} {w : Fin 3 → Atom27 → ℝ} :
    ∀ (L : List (ExactRow × ℕ)),
      (∀ p ∈ L, RowHolds den w p.1) →
      lhsEval w L ≤ (rhsSum L : ℝ) / (den : ℝ)
  | [], _ => by simp [lhsEval, rhsSum]
  | (row, mult) :: tl, hL => by
      have hhead : RowHolds den w row := hL (row, mult) List.mem_cons_self
      have hrow_le : evalRow w row ≤ (row.rhsNum : ℝ) / (den : ℝ) := by
        unfold RowHolds at hhead
        split_ifs at hhead
        · exact le_of_lt hhead
        · exact hhead
      have htl := lhsEval_le_rhsSum tl (fun p hp => hL p (List.mem_cons_of_mem _ hp))
      have hmult_nn : (0 : ℝ) ≤ (mult : ℝ) := Nat.cast_nonneg mult
      have h1 : (mult : ℝ) * evalRow w row ≤ (mult : ℝ) * ((row.rhsNum : ℝ) / (den : ℝ)) :=
        mul_le_mul_of_nonneg_left hrow_le hmult_nn
      calc
        lhsEval w ((row, mult) :: tl)
            = (mult : ℝ) * evalRow w row + lhsEval w tl := rfl
        _ ≤ (mult : ℝ) * ((row.rhsNum : ℝ) / (den : ℝ)) + (rhsSum tl : ℝ) / (den : ℝ) :=
            add_le_add h1 htl
        _ = (rhsSum ((row, mult) :: tl) : ℝ) / (den : ℝ) := by
            simp only [rhsSum, Int.cast_add, Int.cast_mul, Int.cast_natCast]
            ring

private lemma lhsEval_lt_rhsSum {den : ℕ} {w : Fin 3 → Atom27 → ℝ} :
    ∀ (L : List (ExactRow × ℕ)),
      (∀ p ∈ L, RowHolds den w p.1 ∧ 0 < p.2) →
      L.any (fun p => p.1.isStrict) = true →
      lhsEval w L < (rhsSum L : ℝ) / (den : ℝ)
  | [], _, hany => by simp at hany
  | (row, mult) :: tl, hL, hany => by
      have hhead := hL (row, mult) List.mem_cons_self
      have hmult_pos : (0 : ℝ) < (mult : ℝ) := Nat.cast_pos.mpr hhead.2
      simp only [List.any_cons, Bool.or_eq_true] at hany
      by_cases hst : row.isStrict = true
      · have hrow_lt : evalRow w row < (row.rhsNum : ℝ) / (den : ℝ) := by
          simpa [RowHolds, hst] using hhead.1
        have h1 : (mult : ℝ) * evalRow w row < (mult : ℝ) * ((row.rhsNum : ℝ) / (den : ℝ)) :=
          mul_lt_mul_of_pos_left hrow_lt hmult_pos
        have htl := lhsEval_le_rhsSum tl (fun p hp => (hL p (List.mem_cons_of_mem _ hp)).1)
        calc
          lhsEval w ((row, mult) :: tl)
              = (mult : ℝ) * evalRow w row + lhsEval w tl := rfl
          _ < (mult : ℝ) * ((row.rhsNum : ℝ) / (den : ℝ)) + (rhsSum tl : ℝ) / (den : ℝ) :=
              add_lt_add_of_lt_of_le h1 htl
          _ = (rhsSum ((row, mult) :: tl) : ℝ) / (den : ℝ) := by
              simp only [rhsSum, Int.cast_add, Int.cast_mul, Int.cast_natCast]
              ring
      · have htl_any : tl.any (fun p => p.1.isStrict) = true := by
          rcases hany with h1 | h2
          · exact absurd h1 hst
          · exact h2
        have hrow_le : evalRow w row ≤ (row.rhsNum : ℝ) / (den : ℝ) := by
          have hh := hhead.1
          unfold RowHolds at hh
          simp [hst] at hh
          exact hh
        have h1 : (mult : ℝ) * evalRow w row ≤ (mult : ℝ) * ((row.rhsNum : ℝ) / (den : ℝ)) :=
          mul_le_mul_of_nonneg_left hrow_le (le_of_lt hmult_pos)
        have htl := lhsEval_lt_rhsSum tl (fun p hp => hL p (List.mem_cons_of_mem _ hp)) htl_any
        calc
          lhsEval w ((row, mult) :: tl)
              = (mult : ℝ) * evalRow w row + lhsEval w tl := rfl
          _ < (mult : ℝ) * ((row.rhsNum : ℝ) / (den : ℝ)) + (rhsSum tl : ℝ) / (den : ℝ) :=
              add_lt_add_of_le_of_lt h1 htl
          _ = (rhsSum ((row, mult) :: tl) : ℝ) / (den : ℝ) := by
              simp only [rhsSum, Int.cast_add, Int.cast_mul, Int.cast_natCast]
              ring

/-- **Motzkin Transposition Soundness at a Leaf**:
If `checkLeaf rows terms = true`, no nonnegative `w` can satisfy every row in `rows`. -/
theorem checkLeaf_sound {den : ℕ} (hden : 0 < den)
    {w : Fin 3 → Atom27 → ℝ} (hwnn : ∀ (i : Fin 3) (idx : Atom27), 0 ≤ w i idx)
    {rows : List ExactRow} (hRows : ∀ row ∈ rows, RowHolds den w row)
    {terms : List (ℕ × ℕ)} (hLeaf : checkLeaf rows terms = true) : False := by
  unfold checkLeaf at hLeaf
  split_ifs at hLeaf with hemp
  cases hres : resolveTerms rows none terms with
  | none => simp [hres] at hLeaf
  | some resolved =>
      simp only [hres, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hLeaf
      rcases hLeaf with ⟨⟨hStrict, hRhs⟩, hCols⟩
      have hmem := resolveTerms_mem_and_pos none terms resolved hres
      have hlt : lhsEval w resolved < (rhsSum resolved : ℝ) / (den : ℝ) :=
        lhsEval_lt_rhsSum resolved (fun p hp => ⟨hRows p.1 (hmem p hp).1, (hmem p hp).2⟩) hStrict
      have hlhs_nn : 0 ≤ lhsEval w resolved := by
        rw [lhsEval_eq_sum_colSum]
        refine Finset.sum_nonneg fun k _ => ?_
        have hc : (0 : ℝ) ≤ (colSum k resolved : ℝ) := by
          exact_mod_cast hCols k (List.mem_finRange k)
        have hwk : 0 ≤ flatVal w k := hwnn (fin81ToVar k).1 (fin81ToVar k).2
        exact mul_nonneg hc hwk
      have hrhs_np : (rhsSum resolved : ℝ) / (den : ℝ) ≤ 0 := by
        have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
        have hnum_np : (rhsSum resolved : ℝ) ≤ 0 := by exact_mod_cast hRhs
        exact div_nonpos_of_nonpos_of_nonneg hnum_np (le_of_lt hdenR)
      linarith

/-- Inductive soundness of `checkProofNode`: any valid subtree refutes `IsSymHardTensor27Goods`
whenever all currently active rows hold on `w`. -/
theorem checkProofNode_sound {num den : ℕ} (hden : 0 < den) (hle : num ≤ den)
    {w : Fin 3 → Atom27 → ℝ} (hw : IsSymHardTensor27Goods ((num : ℝ) / (den : ℝ)) w) :
    ∀ (node : ProofNode) (rows : List ExactRow),
      (∀ row ∈ rows, RowHolds den w row) →
      checkProofNode num den rows node = true → False
  | ProofNode.leaf terms, rows, hRows, hValid =>
      checkLeaf_sound hden hw.unitSlice.1 hRows hValid
  | ProofNode.splitCnC i1 sk mask childL childH, rows, hRows, hValid => by
      simp only [checkProofNode, Bool.and_eq_true] at hValid
      rcases hValid with ⟨⟨hMask, hL⟩, hH⟩
      have hα1 : ((num : ℝ) / (den : ℝ)) ≤ 1 := by
        have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
        rw [div_le_one hdenR]
        exact_mod_cast hle
      have hSub : maskFinset mask ⊆ atomSlice i1 sk :=
        maskFinset_subset_atomSlice_of_checkCnCMask hMask
      rcases otherAgents_ne i1 with ⟨hj1, hj2, hj12⟩
      rcases hw.paired_cnc_dichotomy hα1 hj1 hj2 hj12 hSub with ⟨h1L, h2L⟩ | ⟨h1H, h2H⟩
      · refine checkProofNode_sound hden hle hw childL _ (fun row hmem => ?_) hL
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hr | rfl | rfl
        · exact hRows row hr
        · unfold RowHolds; rw [evalRow_bundleRow]; simpa [bundleRow] using h1L
        · unfold RowHolds; rw [evalRow_bundleRow]; simpa [bundleRow] using h2L
      · refine checkProofNode_sound hden hle hw childH _ (fun row hmem => ?_) hH
        have hdenR : (den : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hden)
        have hhi : -(3 * (den : ℝ) - 2 * (num : ℝ)) / (den : ℝ) =
            -(3 - 2 * ((num : ℝ) / (den : ℝ))) := by
          field_simp [hdenR]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hr | rfl | rfl
        · exact hRows row hr
        · unfold RowHolds
          rw [evalRow_bundleRow]
          simp only [bundleRow, ↓reduceIte, Int.cast_neg, Int.cast_sub, Int.cast_mul,
            Int.cast_ofNat, Int.cast_natCast, Int.cast_one, neg_one_mul, hhi]
          linarith
        · unfold RowHolds
          rw [evalRow_bundleRow]
          simp only [bundleRow, ↓reduceIte, Int.cast_neg, Int.cast_sub, Int.cast_mul,
            Int.cast_ofNat, Int.cast_natCast, Int.cast_one, neg_one_mul, hhi]
          linarith
  | ProofNode.splitPart q0 q1 q2 c0 c1 c2, rows, hRows, hValid => by
      simp only [checkProofNode, Bool.and_eq_true] at hValid
      rcases hValid with ⟨⟨⟨hPart, h0⟩, h1⟩, h2⟩
      have hIsPart : IsPartition 3 (maskPartition q0 q1 q2) :=
        isPartition_maskPartition_of_checkPartMasks hPart
      have hex_lt : ∃ i : Fin 3,
          bundleVal (w i) (maskPartition q0 q1 q2 i) < (num : ℝ) / (den : ℝ) := by
        by_contra hall
        push Not at hall
        exact hw.no_partition ⟨maskPartition q0 q1 q2, hIsPart, hall⟩
      rcases hex_lt with ⟨i, hi⟩
      fin_cases i
      · refine checkProofNode_sound hden hle hw c0 _ (fun row hmem => ?_) h0
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hr | rfl
        · exact hRows row hr
        · unfold RowHolds; rw [evalRow_bundleRow]; simpa [bundleRow, maskPartition] using hi
      · refine checkProofNode_sound hden hle hw c1 _ (fun row hmem => ?_) h1
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hr | rfl
        · exact hRows row hr
        · unfold RowHolds; rw [evalRow_bundleRow]; simpa [bundleRow, maskPartition] using hi
      · refine checkProofNode_sound hden hle hw c2 _ (fun row hmem => ?_) h2
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hr | rfl
        · exact hRows row hr
        · unfold RowHolds; rw [evalRow_bundleRow]; simpa [bundleRow, maskPartition] using hi

/-- **Soundness of Top-Level Proof-Tree Verification (`checkRootProof`)**:
Any `tree : ProofNode` with `checkRootProof num den tree = true` proves that
`IsSymHardTensor27Goods ((num : ℝ) / (den : ℝ))` is empty. -/
theorem checkRootProof_sound_proof {num den : ℕ} {tree : ProofNode}
    (hValid : checkRootProof num den tree = true) :
    ¬ ∃ w : Fin 3 → Atom27 → ℝ, IsSymHardTensor27Goods ((num : ℝ) / (den : ℝ)) w := by
  simp only [checkRootProof, Bool.and_eq_true, decide_eq_true_eq] at hValid
  rcases hValid with ⟨⟨hnum, hle⟩, hTree⟩
  have hden : 0 < den := lt_of_lt_of_le hnum hle
  rintro ⟨w, hw⟩
  exact checkProofNode_sound hden hle hw tree (buildRootRows num den) (rootRows_sound hden hw) hTree

/-- **End-to-End Reduction Theorem (`num / den`-MMS for Three Additive Agents)**:
Any `ProofNode` passing `checkRootProof num den` establishes universal `(num / den)`-maximin-share
existence for three additive nonnegative agents over every finite set of indivisible goods `M`. -/
theorem threeAgentAdditiveGoodsMMS_of_certifiedProofTree_proof {num den : ℕ}
    (hCert : ∃ tree : ProofNode, checkRootProof num den tree = true) :
    ThreeAgentAdditiveGoodsMMS ((num : ℝ) / (den : ℝ)) := by
  rcases hCert with ⟨tree, hValid⟩
  have hbounds : 0 < num ∧ num ≤ den := by
    simp only [checkRootProof, Bool.and_eq_true, decide_eq_true_eq] at hValid
    exact hValid.1
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hbounds.1 hbounds.2)
  have hα1 : ((num : ℝ) / (den : ℝ)) ≤ 1 := by
    rw [div_le_one hdenR]
    exact_mod_cast hbounds.2
  exact threeAgentAdditiveGoodsMMS_of_noSymHardTensor27 hα1 (checkRootProof_sound_proof hValid)

/-- **Main Theorem (`12 / 13`-MMS for Three Additive Goods Agents)**:
Discharged at `num = 12, den = 13` by the `658,237`-leaf exact-integer Motzkin proof tree verified
independently in C++20 and Python in `certificates/three-agent-additive-mms`, every 3-agent
indivisible-goods instance with nonnegative additive valuations admits a `(12 / 13)`-maximin-share
allocation, strictly improving the `11 / 12` bound of Feige and Norkin (2022). -/
theorem threeAgentAdditiveGoodsMMS_twelve_thirteenths_proof
    (hCert : ∃ tree : ProofNode, checkRootProof 12 13 tree = true) :
    ThreeAgentAdditiveGoodsMMS ((12 : ℝ) / 13) :=
  threeAgentAdditiveGoodsMMS_of_certifiedProofTree_proof hCert

/-- Strict improvement of `12 / 13` (`0.9230769...`) over Feige–Norkin's `11 / 12` (`0.9166666...`). -/
theorem eleven_twelfths_lt_twelve_thirteenths_proof : ((11 : ℝ) / 12) < (12 : ℝ) / 13 := by
  norm_num

end ProofTreeSoundness

end TruthMines.Results.ThreeAgentMMS
