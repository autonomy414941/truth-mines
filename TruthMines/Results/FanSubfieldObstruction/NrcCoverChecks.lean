module

public import TruthMines.Results.FanSubfieldObstruction.NrcOrbitNodes
public import TruthMines.Results.FanSubfieldObstruction.NrcForbiddenMasks

/-!
# Exhaustion of the admissible three-pivot chart by the 21,585 orbit nodes
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcOrbitTable

open GlynnBoundary GlynnChartCover NrcSecant

namespace Cover

private def originNat (p a : Nat) : Nat :=
  1 + 9 * (a % 9 ^ p) + 9 ^ (p + 2) * (a / 9 ^ p)

private def directionNat (p b : Nat) : Nat :=
  9 ^ (p + 1) * (1 + 9 * b)

private def blockedNat (p a : Nat) : Nat :=
  orRange 0 210 fun s =>
    if (NrcCoverData.zeroPlane (210 * (p * 2) + s)).testBit a then
      NrcCoverData.zeroPlane (210 * (p * 2 + 1) + s)
    else 0

private def listedNat (p a w : Nat) : Nat :=
  let i := (w / 729) % 21585
  let b := w % 729
  if NrcOrbitData.origin i == originNat p a &&
      NrcOrbitData.direction i == directionNat p b then
    1 <<< b
  else 0

private def nodesNat (p a : Nat) : Nat :=
  let k := p * 729 + a
  let st := NrcCoverData.start k
  orRange st (NrcCoverData.start (k + 1) - st) fun j =>
    listedNat p a (NrcCoverData.witness j)

private def checkCoverRow (p a : Nat) : Bool :=
  let k := p * 729 + a
  let len := NrcCoverData.start (k + 1) - NrcCoverData.start k
  let m := (1 <<< (9 ^ (3 - p))) - 1
  (len <= 65536) && (((blockedNat p a ||| nodesNat p a) &&& m) == m)

private theorem check_p0_0 : allRange 0 81 (checkCoverRow 0) = true := rfl
private theorem check_p0_1 : allRange 81 81 (checkCoverRow 0) = true := rfl
private theorem check_p0_2 : allRange 162 81 (checkCoverRow 0) = true := rfl
private theorem check_p0_3 : allRange 243 81 (checkCoverRow 0) = true := rfl
private theorem check_p0_4 : allRange 324 81 (checkCoverRow 0) = true := rfl
private theorem check_p0_5 : allRange 405 81 (checkCoverRow 0) = true := rfl
private theorem check_p0_6 : allRange 486 81 (checkCoverRow 0) = true := rfl
private theorem check_p0_7 : allRange 567 81 (checkCoverRow 0) = true := rfl
private theorem check_p0_8 : allRange 648 81 (checkCoverRow 0) = true := rfl

private theorem check_p1_0 : allRange 0 81 (checkCoverRow 1) = true := rfl
private theorem check_p1_1 : allRange 81 81 (checkCoverRow 1) = true := rfl
private theorem check_p1_2 : allRange 162 81 (checkCoverRow 1) = true := rfl
private theorem check_p1_3 : allRange 243 81 (checkCoverRow 1) = true := rfl
private theorem check_p1_4 : allRange 324 81 (checkCoverRow 1) = true := rfl
private theorem check_p1_5 : allRange 405 81 (checkCoverRow 1) = true := rfl
private theorem check_p1_6 : allRange 486 81 (checkCoverRow 1) = true := rfl
private theorem check_p1_7 : allRange 567 81 (checkCoverRow 1) = true := rfl
private theorem check_p1_8 : allRange 648 81 (checkCoverRow 1) = true := rfl

private theorem check_p2_0 : allRange 0 81 (checkCoverRow 2) = true := rfl
private theorem check_p2_1 : allRange 81 81 (checkCoverRow 2) = true := rfl
private theorem check_p2_2 : allRange 162 81 (checkCoverRow 2) = true := rfl
private theorem check_p2_3 : allRange 243 81 (checkCoverRow 2) = true := rfl
private theorem check_p2_4 : allRange 324 81 (checkCoverRow 2) = true := rfl
private theorem check_p2_5 : allRange 405 81 (checkCoverRow 2) = true := rfl
private theorem check_p2_6 : allRange 486 81 (checkCoverRow 2) = true := rfl
private theorem check_p2_7 : allRange 567 81 (checkCoverRow 2) = true := rfl
private theorem check_p2_8 : allRange 648 81 (checkCoverRow 2) = true := rfl

private theorem check_cover_all_a (p : Nat)
    (h0 : allRange 0 81 (checkCoverRow p) = true)
    (h1 : allRange 81 81 (checkCoverRow p) = true)
    (h2 : allRange 162 81 (checkCoverRow p) = true)
    (h3 : allRange 243 81 (checkCoverRow p) = true)
    (h4 : allRange 324 81 (checkCoverRow p) = true)
    (h5 : allRange 405 81 (checkCoverRow p) = true)
    (h6 : allRange 486 81 (checkCoverRow p) = true)
    (h7 : allRange 567 81 (checkCoverRow p) = true)
    (h8 : allRange 648 81 (checkCoverRow p) = true)
    (a : Fin 729) : checkCoverRow p a.val = true := by
  by_cases c0 : a.val < 81
  · simpa only [Nat.zero_add] using allRange_sound h0 a.val c0
  · by_cases c1 : a.val < 162
    · have h := allRange_sound h1 (a.val - 81) (by omega)
      rwa [show 81 + (a.val - 81) = a.val by omega] at h
    · by_cases c2 : a.val < 243
      · have h := allRange_sound h2 (a.val - 162) (by omega)
        rwa [show 162 + (a.val - 162) = a.val by omega] at h
      · by_cases c3 : a.val < 324
        · have h := allRange_sound h3 (a.val - 243) (by omega)
          rwa [show 243 + (a.val - 243) = a.val by omega] at h
        · by_cases c4 : a.val < 405
          · have h := allRange_sound h4 (a.val - 324) (by omega)
            rwa [show 324 + (a.val - 324) = a.val by omega] at h
          · by_cases c5 : a.val < 486
            · have h := allRange_sound h5 (a.val - 405) (by omega)
              rwa [show 405 + (a.val - 405) = a.val by omega] at h
            · by_cases c6 : a.val < 567
              · have h := allRange_sound h6 (a.val - 486) (by omega)
                rwa [show 486 + (a.val - 486) = a.val by omega] at h
              · by_cases c7 : a.val < 648
                · have h := allRange_sound h7 (a.val - 567) (by omega)
                  rwa [show 567 + (a.val - 567) = a.val by omega] at h
                · have h := allRange_sound h8 (a.val - 648) (by have := a.isLt; omega)
                  rwa [show 648 + (a.val - 648) = a.val by omega] at h

private theorem check_cover_row (p : Fin 3) (a : Fin 729) : checkCoverRow p.val a.val = true := by
  fin_cases p
  · exact check_cover_all_a 0 check_p0_0 check_p0_1 check_p0_2 check_p0_3 check_p0_4
      check_p0_5 check_p0_6 check_p0_7 check_p0_8 a
  · exact check_cover_all_a 1 check_p1_0 check_p1_1 check_p1_2 check_p1_3 check_p1_4
      check_p1_5 check_p1_6 check_p1_7 check_p1_8 a
  · exact check_cover_all_a 2 check_p2_0 check_p2_1 check_p2_2 check_p2_3 check_p2_4
      check_p2_5 check_p2_6 check_p2_7 check_p2_8 a

theorem complete (p : Fin 3) (a b : Fin 729) (hb : b.val < numDirections p)
    (ha : ∀ s : Fin 210, (nrcZeros p false s).getLsbD a.val = true →
      (nrcZeros p true s).getLsbD b.val ≠ true) :
    ∃ i : Fin 21585, nrcOriginCode i = GlynnChartCover.origin p a ∧
      nrcDirectionCode i = GlynnChartCover.direction p b := by
  have hchk := check_cover_row p a
  simp only [checkCoverRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨hlen, hmask⟩
  have hmbit : ((1 <<< (9 ^ (3 - p.val))) - 1).testBit b.val = true := by
    rw [show (1 <<< (9 ^ (3 - p.val))) - 1 = 2 ^ (9 ^ (3 - p.val)) - 1 by simp [Nat.shiftLeft_eq],
        Nat.testBit_two_pow_sub_one]
    simpa [numDirections] using hb
  have htb := congrArg (fun x => x.testBit b.val) hmask
  simp only [Nat.testBit_and, Nat.testBit_or, hmbit, Bool.and_true, Bool.or_eq_true] at htb
  rcases htb with hbl | hnd
  · obtain ⟨s, hs, hsb⟩ := exists_of_testBit_orRange (by decide : 210 ≤ 2 ^ 16) hbl
    simp only [Nat.zero_add] at hsb
    split at hsb
    next hza =>
      let sf : Fin 210 := ⟨s, hs⟩
      have ha' : (nrcZeros p false sf).getLsbD a.val = true := by
        simp only [nrcZeros, planeGroup, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
          BitVec.getLsbD_ofNat, a.isLt, decide_true, Bool.true_and]
        exact hza
      have hb' : (nrcZeros p true sf).getLsbD b.val = true := by
        simp only [nrcZeros, planeGroup, ↓reduceIte, BitVec.getLsbD_ofNat, b.isLt, decide_true,
          Bool.true_and]
        exact hsb
      exact (ha sf ha' hb').elim
    next => simp at hsb
  · obtain ⟨j, _, hjb⟩ := exists_of_testBit_orRange hlen hnd
    unfold listedNat at hjb
    dsimp only at hjb
    split at hjb
    next he =>
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hjb
      let w := NrcCoverData.witness (NrcCoverData.start (p.val * 729 + a.val) + j)
      let i : Fin 21585 := Fin.ofNat 21585 (w / 729)
      have hb_eq : w % 729 = b.val := hjb
      refine ⟨i, ?_, ?_⟩
      · exact he.1
      · change NrcOrbitData.direction ((w / 729) % 21585) = directionNat p.val b.val
        rw [← hb_eq]
        exact he.2
    next => simp at hjb

end Cover
end TruthMines.FanSubfieldObstruction.NrcOrbitTable
