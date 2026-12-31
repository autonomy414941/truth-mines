module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Minors9
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Orbits9

/-! # A left kernel vector with ten zero coordinates -/

@[expose] public section

open Matrix Finset TruthMines.Core.LinearAlgebra.ArcMatrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

/-- Encode a label set in an eight-bit mask. -/
def maskOf (C : Finset (Fin 8)) : Fin 256 := Fin.ofNat 256 (∑ i ∈ C, 2 ^ i.val)

private theorem sum_pow_labelSet (R : Fin 256) : ∑ i ∈ labelSet R.val, 2 ^ i.val = R.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_sum_pow]
  by_cases hk : k < 8
  · simp [hk, mem_label]
  · have h256 : (256 : ℕ) ≤ 2 ^ k :=
      (show 256 = 2 ^ 8 by decide) ▸ Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega)
    have hlt : R.val < 2 ^ k := R.isLt.trans_le h256
    simp [hk, Nat.testBit_eq_false_of_lt hlt]

theorem maskOf_labelSet : ∀ R : Fin 256, maskOf (labelSet R.val) = R := by
  intro R
  apply Fin.ext
  simp [maskOf, sum_pow_labelSet]

private def dualBits : ℕ :=
  0x1000000000003068000000001000404000003064000101000000000030006074000080230086000000000031006802000015060003000000000000002000100500005032005104000000402300170600006001000200000000007071003001000006060005000000003200000100000007000000000000000

private def dualDigit (m : ℕ) : ℕ := orbitDigit dualBits m

private def dualWeight (C : Row 8 4) : K9 :=
  decodeK9 (dualDigit (maskOf C.val).val)

private def firstTailCode (i : Fin 5) : ℕ := ((orbitRep 1)[i.val]!).1.val
private def secondTailCode (i : Fin 5) : ℕ := ((orbitRep 1)[i.val]!).2.val

private def firstTail (i : Fin 5) : K9 := decodeK9 (firstTailCode i)
private def secondTail (i : Fin 5) : K9 := decodeK9 (secondTailCode i)

private def checkedEntry (C : Row 8 4) (u : Fin 8) (S : Fin 256) : K9 :=
  let R := maskOf C.val
  if (S.val &&& R.val = S.val) ∧ ¬ R.val.testBit u.val then
    MinorExpr.eval firstTail secondTail (MinorExpr.formula R u)
  else 0

private theorem checkedEntry_eq (C : Row 8 4) (d : Col 8 4 1) (u : Fin 8) (S : Fin 256)
    (hu : d.val.1 = {u}) (hS : d.val.2 = labelSet S.val) :
    (chowdhury (orbitFrame (orbitRep 1)) 1) C d = checkedEntry C u S := by
  obtain ⟨R, hR⟩ := mask_covers C.val
  have hc : (labelSet R.val).card = 4 := hR ▸ C.property
  have he : (⟨_,hc⟩ : Row 8 4) = C := Subtype.ext hR
  rw [← he]
  simp only [checkedEntry, chowdhury, hu, hS, Finset.disjoint_singleton_right,
    mask_subset, mem_label, maskOf_labelSet, prod_singleton]
  split_ifs with h
  · rw [MinorExpr.eval_formula _ _ _ _ hc h.2, labelAt_eq R hc]
    rfl
  · rfl

private def masks3 : List (Fin 256) :=
  (List.finRange 16).flatMap fun hi =>
    (List.finRange 16).filterMap fun lo =>
      let n := 16 * hi.val + lo.val
      if popcount8 n == 3 then some ⟨n, by omega⟩ else none

private theorem mem_masks3_of_card {S : Fin 256} (hS : (labelSet S.val).card = 3) :
    S ∈ masks3 := by
  rw [card_labelSet] at hS
  simp only [masks3, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  refine ⟨⟨S.val / 16, by omega⟩, ⟨S.val % 16, by omega⟩, ?_⟩
  have heq : 16 * (S.val / 16) + S.val % 16 = S.val := by omega
  simp only [heq, hS, beq_self_eq_true, ↓reduceIte]

private def dualTermCode (S : Fin 256) (u w : Fin 8) : ℕ :=
  if !S.val.testBit w.val && w != u then
    let R : Fin 256 := Fin.ofNat 256 (S.val + (1 <<< w.val))
    mulCode9Nat (dualDigit R.val)
      (MinorExpr.evalCode9 firstTailCode secondTailCode (MinorExpr.formula R u))
  else 0

private def dualSumCode (S : Fin 256) (u : Fin 8) : ℕ :=
  addCode9Nat (dualTermCode S u 0)
    (addCode9Nat (dualTermCode S u 1)
      (addCode9Nat (dualTermCode S u 2)
        (addCode9Nat (dualTermCode S u 3)
          (addCode9Nat (dualTermCode S u 4)
            (addCode9Nat (dualTermCode S u 5)
              (addCode9Nat (dualTermCode S u 6) (dualTermCode S u 7)))))))

private theorem dualDigits_lt9 : masks4.all (fun R => dualDigit R.val < 9) = true := by decide

private theorem dualSumCode_zero :
    masks3.all (fun S =>
      (List.finRange 8).all fun u =>
        S.val.testBit u.val || (dualSumCode S u == 0)) = true := by decide

private theorem dual_zero_count :
    (masks4.filter (fun R => dualDigit R.val == 0)).length = 10 := by decide

private theorem dualTermCode_lt9 (S : Fin 256) (u w : Fin 8) :
    dualTermCode S u w < 9 := by
  unfold dualTermCode
  split_ifs
  · exact mulCode9Nat_lt _ _
  · decide

private theorem dual_checked :
    ∀ (u : Fin 8) (S : Fin 256), (labelSet S.val).card = 3 → u ∉ labelSet S.val →
      ∑ C : Row 8 4, dualWeight C * checkedEntry C u S = 0 := by
  intro u S hS hu
  have huBit : S.val.testBit u.val = false := by
    cases h : S.val.testBit u.val
    · rfl
    · exact absurd ((mem_label _ _).mpr h) hu
  have hS3 : S ∈ masks3 := mem_masks3_of_card hS
  have hzero : dualSumCode S u = 0 := by
    have h1 := List.all_eq_true.mp dualSumCode_zero S hS3
    have h2 := List.all_eq_true.mp h1 u (List.mem_finRange u)
    simpa [huBit] using h2
  have ha : ∀ i, firstTailCode i < 9 := fun i => ((orbitRep 1)[i.val]!).1.isLt
  have hb : ∀ i, secondTailCode i < 9 := fun i => ((orbitRep 1)[i.val]!).2.isLt
  have hlt_dual (R : Fin 256) (hR : (labelSet R.val).card = 4) : dualDigit R.val < 9 := by
    have := List.all_eq_true.mp dualDigits_lt9 R ((mem_masks4_iff R).mpr hR)
    simpa using this
  -- Restrict left-hand sum to rows `C` containing `labelSet S.val` and omitting `u`.
  let A : Finset (Row 8 4) := univ.filter (fun C =>
    (S.val &&& (maskOf C.val).val = S.val) ∧ ¬ (maskOf C.val).val.testBit u.val)
  have hL : (∑ C : Row 8 4, dualWeight C * checkedEntry C u S) =
      ∑ C ∈ A, dualWeight C *
        MinorExpr.eval firstTail secondTail (MinorExpr.formula (maskOf C.val) u) := by
    rw [← sum_filter_add_sum_filter_not univ (fun C : Row 8 4 =>
      (S.val &&& (maskOf C.val).val = S.val) ∧ ¬ (maskOf C.val).val.testBit u.val)]
    have hrest : (∑ C ∈ univ.filter (fun C : Row 8 4 =>
        ¬ ((S.val &&& (maskOf C.val).val = S.val) ∧ ¬ (maskOf C.val).val.testBit u.val)),
        dualWeight C * checkedEntry C u S) = 0 := by
      refine sum_eq_zero fun C hC => ?_
      have hn := (mem_filter.mp hC).2
      simp only [checkedEntry, hn, ↓reduceIte, mul_zero]
    rw [hrest, add_zero]
    refine sum_congr rfl fun C hC => ?_
    have hp := (mem_filter.mp hC).2
    simp [checkedEntry, hp]
  -- Biject `A` with `B = {w : Fin 8 | ¬ S.val.testBit w.val ∧ w ≠ u}`.
  let B : Finset (Fin 8) := univ.filter (fun w => ¬ S.val.testBit w.val ∧ w ≠ u)
  have hmask_ins (w : Fin 8) (hw : ¬ S.val.testBit w.val) :
      maskOf (insert w (labelSet S.val)) = Fin.ofNat 256 (S.val + (1 <<< w.val)) := by
    have hw' : w ∉ labelSet S.val := by rwa [mem_label]
    simp only [maskOf, sum_insert hw', sum_pow_labelSet, Nat.shiftLeft_eq, one_mul, add_comm]
  have hcard_ins (w : Fin 8) (hw : ¬ S.val.testBit w.val) :
      (insert w (labelSet S.val)).card = 4 := by
    rw [card_insert_of_notMem (by rwa [mem_label]), hS]
  have hAB : (∑ C ∈ A, dualWeight C *
      MinorExpr.eval firstTail secondTail (MinorExpr.formula (maskOf C.val) u)) =
      ∑ w ∈ B, decodeK9 (dualTermCode S u w) := by
    symm
    refine sum_bij (fun w hw => ⟨insert w (labelSet S.val), hcard_ins w (mem_filter.mp hw).2.1⟩)
      ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨hwS, hwu⟩ := (mem_filter.mp hw).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      obtain ⟨R, hR⟩ := mask_covers (insert w (labelSet S.val))
      have hmask : maskOf (insert w (labelSet S.val)) = R := by rw [← hR, maskOf_labelSet]
      change (S.val &&& (maskOf (insert w (labelSet S.val))).val = S.val) ∧
        ¬ (maskOf (insert w (labelSet S.val))).val.testBit u.val
      rw [hmask, ← mask_subset, hR]
      refine ⟨subset_insert _ _, ?_⟩
      intro huR
      have hu' : u ∈ insert w (labelSet S.val) := hR ▸ (mem_label _ _).mpr huR
      rcases mem_insert.mp hu' with rfl | huS
      · exact hwu rfl
      · exact hu huS
    · intro w₁ hw₁ w₂ hw₂ heq
      have hset : insert w₁ (labelSet S.val) = insert w₂ (labelSet S.val) :=
        congrArg Subtype.val heq
      have h1 : w₁ ∈ insert w₂ (labelSet S.val) := hset ▸ mem_insert_self _ _
      rcases mem_insert.mp h1 with rfl | hm
      · rfl
      · exact absurd ((mem_label _ _).mp hm) (mem_filter.mp hw₁).2.1
    · intro C hC
      obtain ⟨hsub, hnu⟩ := (mem_filter.mp hC).2
      obtain ⟨R, hR⟩ := mask_covers C.val
      rw [← hR, maskOf_labelSet] at hsub hnu
      have hsub' : labelSet S.val ⊆ C.val := hR ▸ (mask_subset S R).mpr hsub
      obtain ⟨w, hwS, hwC⟩ := exists_eq_insert_iff.mpr ⟨hsub', by rw [hS, C.property]⟩
      have hwBit : ¬ S.val.testBit w.val := by rwa [← mem_label]
      have hwu : w ≠ u := by
        rintro rfl
        have : w ∈ labelSet R.val := hR.symm ▸ hwC ▸ mem_insert_self _ _
        exact hnu ((mem_label _ _).mp this)
      exact ⟨w, mem_filter.mpr ⟨mem_univ _, hwBit, hwu⟩, Subtype.ext hwC⟩
    · intro w hw
      obtain ⟨hwS, hwu⟩ := (mem_filter.mp hw).2
      have hwBit : S.val.testBit w.val = false := by
        cases h : S.val.testBit w.val
        · rfl
        · exact absurd h hwS
      let R : Fin 256 := Fin.ofNat 256 (S.val + (1 <<< w.val))
      have hmask : maskOf (insert w (labelSet S.val)) = R := hmask_ins w hwS
      have hRcard : (labelSet R.val).card = 4 := by
        obtain ⟨R', hR'⟩ := mask_covers (insert w (labelSet S.val))
        have hRR' : R' = R := by rw [← hmask, ← hR', maskOf_labelSet]
        rw [← hRR', hR']
        exact hcard_ins w hwS
      simp only [dualTermCode, hwBit, Bool.not_false, Bool.true_and, bne_iff_ne, ne_eq, hwu,
        not_false_eq_true, ↓reduceIte, dualWeight, hmask]
      rw [decodeK9_mulCode9Nat (hlt_dual R hRcard) (MinorExpr.evalCode9_lt9 ha hb _),
        MinorExpr.decodeK9_evalCode9 ha hb]
      rfl
  have hB : (∑ w ∈ B, decodeK9 (dualTermCode S u w)) =
      ∑ w : Fin 8, decodeK9 (dualTermCode S u w) := by
    rw [← sum_filter_add_sum_filter_not univ (fun w : Fin 8 => ¬ S.val.testBit w.val ∧ w ≠ u)]
    have hrest : (∑ w ∈ univ.filter (fun w : Fin 8 => ¬ (¬ S.val.testBit w.val ∧ w ≠ u)),
        decodeK9 (dualTermCode S u w)) = 0 := by
      refine sum_eq_zero fun w hw => ?_
      have hn := (mem_filter.mp hw).2
      have hcond : (!S.val.testBit w.val && w != u) = false := by
        by_cases h1 : S.val.testBit w.val <;> by_cases h2 : w = u <;> simp_all
      simp [dualTermCode, hcond]
      rfl
    rw [hrest, add_zero]
  have hsum8 : (∑ w : Fin 8, decodeK9 (dualTermCode S u w)) = decodeK9 (dualSumCode S u) := by
    rw [Fin.sum_univ_eight]
    unfold dualSumCode
    rw [decodeK9_addCode9Nat (dualTermCode_lt9 S u 0) (addCode9Nat_lt _ _),
        decodeK9_addCode9Nat (dualTermCode_lt9 S u 1) (addCode9Nat_lt _ _),
        decodeK9_addCode9Nat (dualTermCode_lt9 S u 2) (addCode9Nat_lt _ _),
        decodeK9_addCode9Nat (dualTermCode_lt9 S u 3) (addCode9Nat_lt _ _),
        decodeK9_addCode9Nat (dualTermCode_lt9 S u 4) (addCode9Nat_lt _ _),
        decodeK9_addCode9Nat (dualTermCode_lt9 S u 5) (addCode9Nat_lt _ _),
        decodeK9_addCode9Nat (dualTermCode_lt9 S u 6) (dualTermCode_lt9 S u 7)]
    simp [add_assoc]
  rw [hL, hAB, hB, hsum8, hzero]
  rfl

/-- The deficient representative has a nonzero left null vector vanishing at exactly ten rows. -/
theorem deficient_frame_kernel : ∃ w : Row 8 4 → K9, (∃ i, w i ≠ 0) ∧
    w ᵥ* chowdhury (orbitFrame (orbitRep 1)) 1 = 0 ∧
    (Finset.univ.filter (fun i => w i = 0)).card = 10 := by
  refine ⟨dualWeight, ⟨⟨labelSet 15, by decide⟩, ?_⟩, ?_, ?_⟩
  · have h15 : maskOf (labelSet (15 : Fin 256).val) = 15 := maskOf_labelSet 15
    change decodeK9 (dualDigit (maskOf (labelSet (15 : Fin 256).val)).val) ≠ 0
    rw [h15]
    decide
  · funext d
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp d.property.1
    obtain ⟨S, hS⟩ := mask_covers d.val.2
    have hs : (labelSet S.val).card = 3 := by rw [hS]; omega
    have hdis : u ∉ labelSet S.val := by
      have h := d.property.2.2
      rw [hu, ← hS, Finset.disjoint_singleton_left] at h
      exact h
    change ∑ C, dualWeight C * chowdhury _ 1 C d = 0
    simpa only [checkedEntry_eq _ d u S hu hS.symm] using dual_checked u S hs hdis
  · have hnd : (masks4.filter (fun R => dualDigit R.val == 0)).Nodup :=
      nodup_masks4.filter _
    have hcard_eq : (Finset.univ.filter (fun i : Row 8 4 => dualWeight i = 0)).card =
        (masks4.filter (fun R => dualDigit R.val == 0)).toFinset.card := by
      refine card_bij (fun C _ => maskOf C.val) ?_ ?_ ?_
      · intro C hC
        have hz : dualWeight C = 0 := (mem_filter.mp hC).2
        obtain ⟨R, hR⟩ := mask_covers C.val
        have hR4 : (labelSet R.val).card = 4 := hR ▸ C.property
        have hmask : maskOf C.val = R := by rw [← hR, maskOf_labelSet]
        rw [hmask]
        have hlt : dualDigit R.val < 9 := by
          have := List.all_eq_true.mp dualDigits_lt9 R ((mem_masks4_iff R).mpr hR4)
          simpa using this
        have hdz : dualDigit R.val = 0 := by
          have h0 := congrArg encodeK9 hz
          simp only [dualWeight, hmask] at h0
          rw [encodeK9_decodeK9 ⟨dualDigit R.val, hlt⟩] at h0
          exact congrArg Fin.val h0
        simp [List.mem_toFinset, (mem_masks4_iff R).mpr hR4, hdz]
      · intro C₁ _ C₂ _ heq
        obtain ⟨R₁, hR₁⟩ := mask_covers C₁.val
        obtain ⟨R₂, hR₂⟩ := mask_covers C₂.val
        have h1 : maskOf C₁.val = R₁ := by rw [← hR₁, maskOf_labelSet]
        have h2 : maskOf C₂.val = R₂ := by rw [← hR₂, maskOf_labelSet]
        have hR : R₁ = R₂ := by rw [← h1, ← h2, heq]
        exact Subtype.ext (by rw [← hR₁, ← hR₂, hR])
      · intro R hR
        simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at hR
        obtain ⟨hRm, hdz⟩ := hR
        have hR4 : (labelSet R.val).card = 4 := (mem_masks4_iff R).mp hRm
        refine ⟨⟨labelSet R.val, hR4⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, maskOf_labelSet R⟩
        simp [dualWeight, maskOf_labelSet, hdz]
        rfl
    rw [hcard_eq, List.toFinset_card_of_nodup hnd]
    exact dual_zero_count

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
