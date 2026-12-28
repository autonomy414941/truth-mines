module

public import TruthMines.Results.FanSubfieldObstruction.GlynnOrbitImageEvaluation

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.GlynnOrbitTable

open GlynnPacked

private def checkEdgeCore (i p oi di op g po pd : Nat) : Bool :=
  let s0 := op % 9
  let s1 := (op / 9) % 9
  let s2 := (op / 81) % 9
  let s3 := (op / 729) % 9
  let imgO := image5 g po
  let imgD := image5 g pd
  let comb0 := addRowW 31 (scaleW 31 s0 imgO) (scaleW 31 s1 imgD)
  let comb2 := addRowW 31 (scaleW 31 s2 imgO) (scaleW 31 s3 imgD)
  decide (p < i) &&
  (f9Sub (f9Mul s0 s3) (f9Mul s1 s2) != 0) &&
  eqRowW 31 (image5 4 oi) comb0 &&
  eqRowW 31 (image5 4 di) comb2

private def checkBlockEntry (b oriW dirW parW genW opsW orbW prevOriW prevDirW r : Nat) : Bool :=
  let i := 128 * b + r
  let p := ((parW >>> (15 * r)) % 32768) % 19272
  let oi := (oriW >>> (16 * r)) % 65536
  let di := (dirW >>> (16 * r)) % 65536
  if p == i then
    let o := (orbW >>> (7 * r)) % 128
    (oi == repOrigin (Fin.ofNat 71 o)) && (di == repDirection (Fin.ofNat 71 o))
  else
    let pb := p / 128
    let pr := p % 128
    let g := ((genW >>> (2 * r)) % 4) % 4
    let op := (opsW >>> (13 * r)) % 8192
    if pb == b then
      checkEdgeCore i p oi di op g ((oriW >>> (16 * pr)) % 65536) ((dirW >>> (16 * pr)) % 65536)
    else if pb + 1 == b then
      checkEdgeCore i p oi di op g ((prevOriW >>> (16 * pr)) % 65536) ((prevDirW >>> (16 * pr)) % 65536)
    else false

private def checkBlock (b : Nat) : Bool :=
  let oriW := GlynnOrbitData.originWord b
  let dirW := GlynnOrbitData.directionWord b
  let parW := GlynnOrbitData.parentWord b
  let genW := GlynnOrbitData.generatorWord b
  let opsW := GlynnOrbitData.operationsWord b
  let orbW := GlynnOrbitData.orbitWord b
  let prevOriW := GlynnOrbitData.originWord (b - 1)
  let prevDirW := GlynnOrbitData.directionWord (b - 1)
  let len := min 128 (19272 - 128 * b)
  allRange 0 len (checkBlockEntry b oriW dirW parW genW opsW orbW prevOriW prevDirW)

private theorem edgeCheck_of_checkEdgeCore (i : Fin 19272) (hp : predecessor i ≠ i)
    (h : checkEdgeCore i.val (GlynnOrbitData.parent i.val % 19272)
      (GlynnOrbitData.origin i.val) (GlynnOrbitData.direction i.val)
      (GlynnOrbitData.operations i.val) (GlynnOrbitData.generator i.val % 4)
      (GlynnOrbitData.origin (GlynnOrbitData.parent i.val % 19272))
      (GlynnOrbitData.direction (GlynnOrbitData.parent i.val % 19272)) = true) :
    EdgeCheck i := by
  unfold checkEdgeCore at h
  unfold EdgeCheck
  simp only [hp, ↓reduceIte]
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  refine ⟨h.1.1.1, ?_, ?_, ?_⟩
  · intro hdet
    apply h.1.1.2
    have h0 : scalar i 0 * scalar i 3 - scalar i 1 * scalar i 2 =
        f9OfNat (f9Sub (f9Mul (GlynnOrbitData.operations i.val % 9)
            (GlynnOrbitData.operations i.val / 729 % 9))
          (f9Mul (GlynnOrbitData.operations i.val / 9 % 9)
            (GlynnOrbitData.operations i.val / 81 % 9))) := by
      simp only [scalar, fieldDigit_eq_f9OfNat, digitNat, f9OfNat_mul, f9OfNat_sub,
        Nat.pow_zero, Nat.div_one, pow_one]
      rfl
    rw [h0, ← f9OfNat_zero, f9OfNat_eq_iff] at hdet
    have hlt : f9Sub (f9Mul (GlynnOrbitData.operations i.val % 9)
        (GlynnOrbitData.operations i.val / 729 % 9))
      (f9Mul (GlynnOrbitData.operations i.val / 9 % 9)
        (GlynnOrbitData.operations i.val / 81 % 9)) < 9 := by
      simp only [f9Sub, f9Add]
      omega
    omega
  · have heq := ofNatRow_eq_of_eqRowW (w := 5) _ _ h.1.2
    rw [show (31 : Nat) = 1 <<< 5 - 1 from rfl, ofNatRow_addRowW, ofNatRow_scaleW, ofNatRow_scaleW] at heq
    rw [image_eq_ofNatRow5, combination, image_eq_ofNatRow5, image_eq_ofNatRow5]
    simpa only [originCode, directionCode, predecessor, generator, scalar,
      fieldDigit_eq_f9OfNat, digitNat, Fin.val_castSucc, Fin.val_ofNat,
      show (4 : Fin 5).val = 4 from rfl, Nat.pow_zero, Nat.div_one,
      show 9 ^ (0 + 1) = 9 from rfl] using heq
  · have heq := ofNatRow_eq_of_eqRowW (w := 5) _ _ h.2
    rw [show (31 : Nat) = 1 <<< 5 - 1 from rfl, ofNatRow_addRowW, ofNatRow_scaleW, ofNatRow_scaleW] at heq
    rw [image_eq_ofNatRow5, combination, image_eq_ofNatRow5, image_eq_ofNatRow5]
    simpa only [originCode, directionCode, predecessor, generator, scalar,
      fieldDigit_eq_f9OfNat, digitNat, Fin.val_castSucc, Fin.val_ofNat,
      show (4 : Fin 5).val = 4 from rfl, show 9 ^ 2 = 81 from rfl,
      show 9 ^ (2 + 1) = 729 from rfl] using heq

private theorem checkBlock_sound (i : Fin 19272) (hb : checkBlock (i.val / 128) = true) :
    EdgeCheck i := by
  set b := i.val / 128
  set r := i.val % 128
  have hr : r < min 128 (19272 - 128 * b) := by have := i.isLt; omega
  have hbr : 128 * b + r = i.val := Nat.div_add_mod i.val 128
  unfold checkBlock at hb
  have he := allRange_sound hb r hr
  simp only [Nat.zero_add] at he
  unfold checkBlockEntry at he
  dsimp only at he
  rw [hbr] at he
  have hpar : (GlynnOrbitData.parentWord b >>> (15 * r)) % 32768 = GlynnOrbitData.parent i.val := rfl
  have hori : (GlynnOrbitData.originWord b >>> (16 * r)) % 65536 = GlynnOrbitData.origin i.val := rfl
  have hdir : (GlynnOrbitData.directionWord b >>> (16 * r)) % 65536 = GlynnOrbitData.direction i.val := rfl
  have hgen : (GlynnOrbitData.generatorWord b >>> (2 * r)) % 4 = GlynnOrbitData.generator i.val := rfl
  have hops : (GlynnOrbitData.operationsWord b >>> (13 * r)) % 8192 = GlynnOrbitData.operations i.val := rfl
  have horb : (GlynnOrbitData.orbitWord b >>> (7 * r)) % 128 = GlynnOrbitData.orbit i.val := rfl
  rw [hpar, hori, hdir, hgen, hops, horb] at he
  by_cases hp : predecessor i = i
  · have hpeq : (GlynnOrbitData.parent i.val % 19272 == i.val) = true :=
      beq_iff_eq.mpr (congrArg Fin.val hp)
    simp only [hpeq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at he
    unfold EdgeCheck
    simp only [hp, ↓reduceIte]
    exact ⟨he.1, he.2⟩
  · have hpne : (GlynnOrbitData.parent i.val % 19272 == i.val) = false :=
      beq_false_of_ne fun h => hp (Fin.ext h)
    simp only [hpne, Bool.false_eq_true, ↓reduceIte] at he
    set p := GlynnOrbitData.parent i.val % 19272
    by_cases hpb : p / 128 = b
    · have hpb1 : (p / 128 == b) = true := beq_iff_eq.mpr hpb
      simp only [hpb1, ↓reduceIte] at he
      rw [← hpb] at he
      exact edgeCheck_of_checkEdgeCore i hp he
    · have hpb1 : (p / 128 == b) = false := beq_false_of_ne hpb
      simp only [hpb1, Bool.false_eq_true, ↓reduceIte] at he
      by_cases hpb2 : p / 128 + 1 = b
      · have hpb2t : (p / 128 + 1 == b) = true := beq_iff_eq.mpr hpb2
        simp only [hpb2t, ↓reduceIte] at he
        have hbsub : b - 1 = p / 128 := by omega
        rw [hbsub] at he
        exact edgeCheck_of_checkEdgeCore i hp he
      · have hpb2f : (p / 128 + 1 == b) = false := beq_false_of_ne hpb2
        simp only [hpb2f, Bool.false_eq_true, ↓reduceIte] at he

private theorem blk_at {lo len b : Nat} (h : allRange lo len checkBlock = true)
    (hlo : lo ≤ b) (hhi : b < lo + len) : checkBlock b = true := by
  have hs := allRange_sound h (b - lo) (by omega)
  rwa [show lo + (b - lo) = b by omega] at hs

private theorem blk_0 : allRange 0 2 checkBlock = true := rfl
private theorem blk_1 : allRange 2 2 checkBlock = true := rfl
private theorem blk_2 : allRange 4 2 checkBlock = true := rfl
private theorem blk_3 : allRange 6 2 checkBlock = true := rfl
private theorem blk_4 : allRange 8 2 checkBlock = true := rfl
private theorem blk_5 : allRange 10 2 checkBlock = true := rfl
private theorem blk_6 : allRange 12 2 checkBlock = true := rfl
private theorem blk_7 : allRange 14 2 checkBlock = true := rfl
private theorem blk_8 : allRange 16 2 checkBlock = true := rfl
private theorem blk_9 : allRange 18 2 checkBlock = true := rfl
private theorem blk_10 : allRange 20 2 checkBlock = true := rfl
private theorem blk_11 : allRange 22 2 checkBlock = true := rfl
private theorem blk_12 : allRange 24 2 checkBlock = true := rfl
private theorem blk_13 : allRange 26 2 checkBlock = true := rfl
private theorem blk_14 : allRange 28 2 checkBlock = true := rfl
private theorem blk_15 : allRange 30 2 checkBlock = true := rfl
private theorem blk_16 : allRange 32 2 checkBlock = true := rfl
private theorem blk_17 : allRange 34 2 checkBlock = true := rfl
private theorem blk_18 : allRange 36 2 checkBlock = true := rfl
private theorem blk_19 : allRange 38 2 checkBlock = true := rfl
private theorem blk_20 : allRange 40 2 checkBlock = true := rfl
private theorem blk_21 : allRange 42 2 checkBlock = true := rfl
private theorem blk_22 : allRange 44 2 checkBlock = true := rfl
private theorem blk_23 : allRange 46 2 checkBlock = true := rfl
private theorem blk_24 : allRange 48 2 checkBlock = true := rfl
private theorem blk_25 : allRange 50 2 checkBlock = true := rfl
private theorem blk_26 : allRange 52 2 checkBlock = true := rfl
private theorem blk_27 : allRange 54 2 checkBlock = true := rfl
private theorem blk_28 : allRange 56 2 checkBlock = true := rfl
private theorem blk_29 : allRange 58 2 checkBlock = true := rfl
private theorem blk_30 : allRange 60 2 checkBlock = true := rfl
private theorem blk_31 : allRange 62 2 checkBlock = true := rfl
private theorem blk_32 : allRange 64 2 checkBlock = true := rfl
private theorem blk_33 : allRange 66 2 checkBlock = true := rfl
private theorem blk_34 : allRange 68 2 checkBlock = true := rfl
private theorem blk_35 : allRange 70 2 checkBlock = true := rfl
private theorem blk_36 : allRange 72 2 checkBlock = true := rfl
private theorem blk_37 : allRange 74 2 checkBlock = true := rfl
private theorem blk_38 : allRange 76 2 checkBlock = true := rfl
private theorem blk_39 : allRange 78 2 checkBlock = true := rfl
private theorem blk_40 : allRange 80 2 checkBlock = true := rfl
private theorem blk_41 : allRange 82 2 checkBlock = true := rfl
private theorem blk_42 : allRange 84 2 checkBlock = true := rfl
private theorem blk_43 : allRange 86 2 checkBlock = true := rfl
private theorem blk_44 : allRange 88 2 checkBlock = true := rfl
private theorem blk_45 : allRange 90 2 checkBlock = true := rfl
private theorem blk_46 : allRange 92 2 checkBlock = true := rfl
private theorem blk_47 : allRange 94 2 checkBlock = true := rfl
private theorem blk_48 : allRange 96 2 checkBlock = true := rfl
private theorem blk_49 : allRange 98 2 checkBlock = true := rfl
private theorem blk_50 : allRange 100 2 checkBlock = true := rfl
private theorem blk_51 : allRange 102 2 checkBlock = true := rfl
private theorem blk_52 : allRange 104 2 checkBlock = true := rfl
private theorem blk_53 : allRange 106 2 checkBlock = true := rfl
private theorem blk_54 : allRange 108 2 checkBlock = true := rfl
private theorem blk_55 : allRange 110 2 checkBlock = true := rfl
private theorem blk_56 : allRange 112 2 checkBlock = true := rfl
private theorem blk_57 : allRange 114 2 checkBlock = true := rfl
private theorem blk_58 : allRange 116 2 checkBlock = true := rfl
private theorem blk_59 : allRange 118 2 checkBlock = true := rfl
private theorem blk_60 : allRange 120 2 checkBlock = true := rfl
private theorem blk_61 : allRange 122 2 checkBlock = true := rfl
private theorem blk_62 : allRange 124 2 checkBlock = true := rfl
private theorem blk_63 : allRange 126 2 checkBlock = true := rfl
private theorem blk_64 : allRange 128 2 checkBlock = true := rfl
private theorem blk_65 : allRange 130 2 checkBlock = true := rfl
private theorem blk_66 : allRange 132 2 checkBlock = true := rfl
private theorem blk_67 : allRange 134 2 checkBlock = true := rfl
private theorem blk_68 : allRange 136 2 checkBlock = true := rfl
private theorem blk_69 : allRange 138 2 checkBlock = true := rfl
private theorem blk_70 : allRange 140 2 checkBlock = true := rfl
private theorem blk_71 : allRange 142 2 checkBlock = true := rfl
private theorem blk_72 : allRange 144 2 checkBlock = true := rfl
private theorem blk_73 : allRange 146 2 checkBlock = true := rfl
private theorem blk_74 : allRange 148 2 checkBlock = true := rfl
private theorem blk_75 : allRange 150 1 checkBlock = true := rfl

private theorem checkBlock_all (b : Nat) (hb : b < 151) : checkBlock b = true := by
  match h : b / 2 with
  | 0 => exact blk_at blk_0 (by omega) (by omega)
  | 1 => exact blk_at blk_1 (by omega) (by omega)
  | 2 => exact blk_at blk_2 (by omega) (by omega)
  | 3 => exact blk_at blk_3 (by omega) (by omega)
  | 4 => exact blk_at blk_4 (by omega) (by omega)
  | 5 => exact blk_at blk_5 (by omega) (by omega)
  | 6 => exact blk_at blk_6 (by omega) (by omega)
  | 7 => exact blk_at blk_7 (by omega) (by omega)
  | 8 => exact blk_at blk_8 (by omega) (by omega)
  | 9 => exact blk_at blk_9 (by omega) (by omega)
  | 10 => exact blk_at blk_10 (by omega) (by omega)
  | 11 => exact blk_at blk_11 (by omega) (by omega)
  | 12 => exact blk_at blk_12 (by omega) (by omega)
  | 13 => exact blk_at blk_13 (by omega) (by omega)
  | 14 => exact blk_at blk_14 (by omega) (by omega)
  | 15 => exact blk_at blk_15 (by omega) (by omega)
  | 16 => exact blk_at blk_16 (by omega) (by omega)
  | 17 => exact blk_at blk_17 (by omega) (by omega)
  | 18 => exact blk_at blk_18 (by omega) (by omega)
  | 19 => exact blk_at blk_19 (by omega) (by omega)
  | 20 => exact blk_at blk_20 (by omega) (by omega)
  | 21 => exact blk_at blk_21 (by omega) (by omega)
  | 22 => exact blk_at blk_22 (by omega) (by omega)
  | 23 => exact blk_at blk_23 (by omega) (by omega)
  | 24 => exact blk_at blk_24 (by omega) (by omega)
  | 25 => exact blk_at blk_25 (by omega) (by omega)
  | 26 => exact blk_at blk_26 (by omega) (by omega)
  | 27 => exact blk_at blk_27 (by omega) (by omega)
  | 28 => exact blk_at blk_28 (by omega) (by omega)
  | 29 => exact blk_at blk_29 (by omega) (by omega)
  | 30 => exact blk_at blk_30 (by omega) (by omega)
  | 31 => exact blk_at blk_31 (by omega) (by omega)
  | 32 => exact blk_at blk_32 (by omega) (by omega)
  | 33 => exact blk_at blk_33 (by omega) (by omega)
  | 34 => exact blk_at blk_34 (by omega) (by omega)
  | 35 => exact blk_at blk_35 (by omega) (by omega)
  | 36 => exact blk_at blk_36 (by omega) (by omega)
  | 37 => exact blk_at blk_37 (by omega) (by omega)
  | 38 => exact blk_at blk_38 (by omega) (by omega)
  | 39 => exact blk_at blk_39 (by omega) (by omega)
  | 40 => exact blk_at blk_40 (by omega) (by omega)
  | 41 => exact blk_at blk_41 (by omega) (by omega)
  | 42 => exact blk_at blk_42 (by omega) (by omega)
  | 43 => exact blk_at blk_43 (by omega) (by omega)
  | 44 => exact blk_at blk_44 (by omega) (by omega)
  | 45 => exact blk_at blk_45 (by omega) (by omega)
  | 46 => exact blk_at blk_46 (by omega) (by omega)
  | 47 => exact blk_at blk_47 (by omega) (by omega)
  | 48 => exact blk_at blk_48 (by omega) (by omega)
  | 49 => exact blk_at blk_49 (by omega) (by omega)
  | 50 => exact blk_at blk_50 (by omega) (by omega)
  | 51 => exact blk_at blk_51 (by omega) (by omega)
  | 52 => exact blk_at blk_52 (by omega) (by omega)
  | 53 => exact blk_at blk_53 (by omega) (by omega)
  | 54 => exact blk_at blk_54 (by omega) (by omega)
  | 55 => exact blk_at blk_55 (by omega) (by omega)
  | 56 => exact blk_at blk_56 (by omega) (by omega)
  | 57 => exact blk_at blk_57 (by omega) (by omega)
  | 58 => exact blk_at blk_58 (by omega) (by omega)
  | 59 => exact blk_at blk_59 (by omega) (by omega)
  | 60 => exact blk_at blk_60 (by omega) (by omega)
  | 61 => exact blk_at blk_61 (by omega) (by omega)
  | 62 => exact blk_at blk_62 (by omega) (by omega)
  | 63 => exact blk_at blk_63 (by omega) (by omega)
  | 64 => exact blk_at blk_64 (by omega) (by omega)
  | 65 => exact blk_at blk_65 (by omega) (by omega)
  | 66 => exact blk_at blk_66 (by omega) (by omega)
  | 67 => exact blk_at blk_67 (by omega) (by omega)
  | 68 => exact blk_at blk_68 (by omega) (by omega)
  | 69 => exact blk_at blk_69 (by omega) (by omega)
  | 70 => exact blk_at blk_70 (by omega) (by omega)
  | 71 => exact blk_at blk_71 (by omega) (by omega)
  | 72 => exact blk_at blk_72 (by omega) (by omega)
  | 73 => exact blk_at blk_73 (by omega) (by omega)
  | 74 => exact blk_at blk_74 (by omega) (by omega)
  | 75 => exact blk_at blk_75 (by omega) (by omega)
  | _ + 76 => omega

theorem edge_checks : ∀ i, EdgeCheck i := fun i =>
  checkBlock_sound i (checkBlock_all (i.val / 128) (by have := i.isLt; omega))

end TruthMines.FanSubfieldObstruction.GlynnOrbitTable
