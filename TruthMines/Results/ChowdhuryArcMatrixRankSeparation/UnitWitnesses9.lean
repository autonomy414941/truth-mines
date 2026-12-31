module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Orbits9
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Minors9

/-!
# A coordinate unit in each of the two projective representatives

Each triple gives a singleton label, a three-set bit mask, and its column's
coefficient in the quadratic field. Their sum is a standard coordinate vector.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

private def fullTermsCode : List (Fin 8 × Fin 256 × ℕ) := [
  (0, 38, 1), (0, 70, 7), (0, 134, 5), (0, 82, 5),
  (0, 146, 7), (0, 98, 7), (0, 162, 5), (0, 44, 2),
  (0, 76, 5), (0, 140, 7), (0, 52, 2), (0, 100, 6),
  (0, 164, 4), (0, 88, 7), (0, 152, 5), (0, 104, 5),
  (0, 168, 7), (1, 37, 2), (1, 52, 1), (1, 100, 1),
  (1, 164, 1)]

private def deficientTermsCode : List (Fin 8 × Fin 256 × ℕ) := [
  (0, 22, 8), (0, 38, 4), (0, 82, 6), (0, 146, 3),
  (0, 98, 3), (0, 162, 6), (0, 28, 4), (0, 44, 8),
  (0, 84, 7), (0, 148, 1), (0, 100, 5), (0, 164, 2),
  (0, 88, 3), (0, 152, 6), (0, 104, 6), (0, 168, 3),
  (1, 21, 7), (1, 37, 4), (1, 28, 5), (1, 44, 8),
  (1, 52, 2), (1, 84, 5), (1, 148, 5), (1, 100, 8),
  (1, 164, 8)]

private def firstParamCode (r : Fin 2) (i : Fin 5) : ℕ := ((orbitRep r)[i.val]!).1.val
private def secondParamCode (r : Fin 2) (i : Fin 5) : ℕ := ((orbitRep r)[i.val]!).2.val

private theorem decodeK9_zero : decodeK9 0 = 0 := by decide
private theorem decodeK9_one : decodeK9 1 = 1 := by decide

private def rowCode (a b : Fin 5 → ℕ) (R : Fin 256) : List (Fin 8 × Fin 256 × ℕ) → ℕ
  | [] => 0
  | z :: zs =>
    if (z.2.1.val &&& R.val == z.2.1.val) && !(R.val.testBit z.1.val) then
      addCode9Nat
        (mulCode9Nat (MinorExpr.evalCode9 a b (MinorExpr.formula R z.1)) z.2.2)
        (rowCode a b R zs)
    else rowCode a b R zs

private def certifiesUnitFast (r : Fin 2) (target : Fin 256)
    (zs : List (Fin 8 × Fin 256 × ℕ)) : Bool :=
  zs.all (fun z => (popcount8 z.2.1.val == 3) && !(z.2.1.val.testBit z.1.val) && z.2.2 < 9) &&
  (List.finRange 16).all fun hi =>
    (List.finRange 16).all fun lo =>
      let n := 16 * hi.val + lo.val
      (popcount8 n != 4) ||
        (rowCode (firstParamCode r) (secondParamCode r) ⟨n, by omega⟩ zs ==
          (if n == target.val then 1 else 0))

private theorem rowCode_lt9 (a b : Fin 5 → ℕ) (R : Fin 256) :
    ∀ zs : List (Fin 8 × Fin 256 × ℕ), rowCode a b R zs < 9
  | [] => Nat.zero_lt_succ 8
  | z :: zs => by
    unfold rowCode
    split_ifs
    · exact addCode9Nat_lt _ _
    · exact rowCode_lt9 a b R zs

private theorem decodeK9_rowCode {a b : Fin 5 → ℕ} (ha : ∀ i, a i < 9) (hb : ∀ i, b i < 9)
    (R : Fin 256) (hR : (labelSet R.val).card = 4) :
    ∀ zs : List (Fin 8 × Fin 256 × ℕ), (∀ z ∈ zs, z.2.2 < 9) →
      decodeK9 (rowCode a b R zs) =
        certificateRow (systematicArc (fun i => decodeK9 (a i)) (fun i => decodeK9 (b i))) R hR
          (zs.map fun z => (z.1, z.2.1, decodeK9 z.2.2))
  | [], _ => decodeK9_zero
  | z :: zs, hzs => by
    have hz : z.2.2 < 9 := hzs z (List.mem_cons_self ..)
    have hrest : ∀ w ∈ zs, w.2.2 < 9 := fun w hw => hzs w (List.mem_cons_of_mem _ hw)
    simp only [rowCode, certificateRow, List.map_cons, List.sum_cons]
    rw [← systematicContribution_eq _ _ R hR]
    unfold systematicContribution
    by_cases hcond : (z.2.1.val &&& R.val = z.2.1.val) ∧ ¬ R.val.testBit z.1.val
    · have hbit : R.val.testBit z.1.val = false := by
        cases h : R.val.testBit z.1.val
        · rfl
        · exact absurd h hcond.2
      simp only [hcond.1, beq_self_eq_true, hbit, Bool.not_false, Bool.and_self, ↓reduceIte,
        Bool.false_eq_true, not_false_eq_true, and_self]
      rw [decodeK9_addCode9Nat (mulCode9Nat_lt _ _) (rowCode_lt9 a b R zs),
          decodeK9_mulCode9Nat (MinorExpr.evalCode9_lt9 ha hb _) hz,
          MinorExpr.decodeK9_evalCode9 ha hb,
          decodeK9_rowCode ha hb R hR zs hrest]
      rfl
    · have hbf : ((z.2.1.val &&& R.val == z.2.1.val) && !(R.val.testBit z.1.val)) = false := by
        by_cases h1 : z.2.1.val &&& R.val = z.2.1.val <;>
        by_cases h2 : R.val.testBit z.1.val <;>
        simp_all
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, hcond, zero_add]
      exact decodeK9_rowCode ha hb R hR zs hrest

private theorem certifiesUnit_of_fast (r : Fin 2) (target : Fin 256)
    (zs : List (Fin 8 × Fin 256 × ℕ)) (h : certifiesUnitFast r target zs = true) :
    certifiesUnit (orbitFrame (orbitRep r)) target
      (zs.map fun z => (z.1, z.2.1, decodeK9 z.2.2)) = true := by
  simp only [certifiesUnitFast, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨hzs, hrows⟩ := h
  have ha : ∀ i, firstParamCode r i < 9 := fun i => ((orbitRep r)[i.val]!).1.isLt
  have hb : ∀ i, secondParamCode r i < 9 := fun i => ((orbitRep r)[i.val]!).2.isLt
  simp only [certifiesUnit, Bool.and_eq_true, List.all_map, List.all_eq_true,
    decide_eq_true_eq]
  refine ⟨fun z hz => ?_, fun R => ?_⟩
  · have hzi := hzs z hz
    simp only [Function.comp_apply, admissibleTerm, decide_eq_true_eq, card_labelSet, mem_label]
    exact ⟨hzi.1.1, by simp [hzi.1.2]⟩
  · by_cases hR : (labelSet R.val).card = 4
    · simp only [hR, ↓reduceDIte]
      let hi : Fin 16 := ⟨R.val / 16, by omega⟩
      let lo : Fin 16 := ⟨R.val % 16, by omega⟩
      have hRval : (⟨16 * hi.val + lo.val, by omega⟩ : Fin 256) = R :=
        Fin.ext (by dsimp [hi, lo]; omega)
      have hrow_raw := hrows hi (List.mem_finRange hi) lo (List.mem_finRange lo)
      have hpop : (popcount8 (16 * hi.val + lo.val) != 4) = false := by
        have heq : 16 * hi.val + lo.val = R.val := congrArg Fin.val hRval
        rw [card_labelSet] at hR
        simp [heq, hR]
      have hrow : rowCode (firstParamCode r) (secondParamCode r) R zs =
          if R.val = target.val then 1 else 0 := by
        have := hrow_raw
        simp only [hpop, Bool.false_or, beq_iff_eq, hRval] at this
        simpa [show 16 * hi.val + lo.val = R.val from congrArg Fin.val hRval] using this
      change certificateRow (systematicArc (fun i => decodeK9 (firstParamCode r i))
        (fun i => decodeK9 (secondParamCode r i))) R hR _ = _
      rw [← decodeK9_rowCode ha hb R hR zs (fun z hz => (hzs z hz).2), hrow]
      have heq_iff : R.val = target.val ↔ labelSet R.val = labelSet target.val := by
        constructor
        · intro he; rw [he]
        · intro he
          apply Nat.eq_of_testBit_eq
          intro k
          by_cases hk : k < 8
          · have := Finset.ext_iff.mp he ⟨k, hk⟩
            simpa [mem_label] using this
          · have h256 : (256 : ℕ) ≤ 2 ^ k :=
              (show 256 = 2 ^ 8 by decide) ▸ Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega)
            have h1 : R.val < 2 ^ k := R.isLt.trans_le h256
            have h2 : target.val < 2 ^ k := target.isLt.trans_le h256
            rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]
      by_cases hRt : R.val = target.val
      · simp only [hRt, ↓reduceIte, decodeK9_one]
      · have hne : labelSet R.val ≠ labelSet target.val := fun e => hRt (heq_iff.mpr e)
        simp only [hRt, hne, ↓reduceIte, decodeK9_zero]
    · simp only [hR, ↓reduceDIte]

private theorem full_checked : certifiesUnitFast 0 45 fullTermsCode = true := by decide

private theorem full_unit : ∃ C : Row 8 4, Pi.single C 1 ∈
    Set.range (chowdhury (orbitFrame (orbitRep 0)) 1).mulVec :=
  ⟨_, certifiesUnit_sound _ 45 (by rw [card_labelSet]; decide) _
    (certifiesUnit_of_fast 0 45 fullTermsCode full_checked)⟩

private theorem deficient_checked : certifiesUnitFast 1 53 deficientTermsCode = true := by decide

private theorem deficient_unit : ∃ C : Row 8 4, Pi.single C 1 ∈
    Set.range (chowdhury (orbitFrame (orbitRep 1)) 1).mulVec :=
  ⟨_, certifiesUnit_sound _ 53 (by rw [card_labelSet]; decide) _
    (certifiesUnit_of_fast 1 53 deficientTermsCode deficient_checked)⟩

theorem orbitRep_has_unit (r : Fin 2) : ∃ C : Row 8 4,
    Pi.single C 1 ∈ Set.range (chowdhury (orbitFrame (orbitRep r)) 1).mulVec := by
  fin_cases r
  · exact full_unit
  · exact deficient_unit

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
