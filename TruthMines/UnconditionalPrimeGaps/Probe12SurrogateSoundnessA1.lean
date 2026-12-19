import Lean.Elab.Command
import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Witness49BgCert
import TruthMines.UnconditionalPrimeGaps.KroneckerPolyMul

/-!
# Soundness Part A1: `BSInt` Homomorphism, Chebyshev Vectors & Packed Radix/Salt Algebra
-/

set_option autoImplicit false

namespace TruthMines.UnconditionalPrimeGaps

open MeasureTheory Set

noncomputable section

/-! ## Section 1: `BSInt` ↔ `ℤ` Homomorphism & Primitive Combinators -/

@[simp] lemma toIntBS_pos (n : Nat) : toIntBS (.pos n) = (n : ℤ) := rfl

lemma toIntBS_neg (n : Nat) : toIntBS (.neg n) = -(n : ℤ) := by
  cases n with
  | zero => rfl
  | succ k => rfl

@[simp] lemma toIntBS_bsMkPos (n : Nat) : toIntBS (bsMkPos n) = (n : ℤ) := rfl

@[simp] lemma toIntBS_bsNormNeg (n : Nat) : toIntBS (bsNormNeg n) = -(n : ℤ) := by
  cases n with
  | zero => rfl
  | succ k => exact toIntBS_neg (k + 1)

@[simp] lemma toIntBS_bsMkNeg (n : Nat) : toIntBS (bsMkNeg n) = -(n : ℤ) := by
  cases n with
  | zero => rfl
  | succ k => exact toIntBS_neg (k + 1)

@[simp] lemma toIntBS_bsNorm (x : BSInt) : toIntBS (bsNorm x) = toIntBS x := by
  cases x with
  | pos n => rfl
  | neg n => simp [bsNorm, toIntBS_neg]

@[simp] lemma toIntBS_ofIntBS (z : Int) : toIntBS (ofIntBS z) = z := by
  cases z <;> rfl

@[simp] lemma natAbs_toIntBS (x : BSInt) : (toIntBS x).natAbs = bsMag x := by
  cases x with
  | pos n => simp [bsMag]
  | neg n => rw [toIntBS_neg, Int.natAbs_neg, Int.natAbs_natCast]; rfl

lemma bsIsZero_eq_true_iff (x : BSInt) : bsIsZero x = true ↔ toIntBS x = 0 := by
  cases x with
  | pos n => simp [bsIsZero]
  | neg n =>
      dsimp [bsIsZero]
      rw [toIntBS_neg, Nat.beq_eq]
      omega

lemma bsIsZero_eq_false_iff (x : BSInt) : bsIsZero x = false ↔ toIntBS x ≠ 0 := by
  rw [← Bool.not_eq_true, bsIsZero_eq_true_iff]

@[simp] lemma toIntBS_bsNeg (x : BSInt) : toIntBS (bsNeg x) = -toIntBS x := by
  cases x with
  | pos n => simp [bsNeg]
  | neg n => simp [bsNeg, toIntBS_neg]

@[simp] lemma toIntBS_bsAdd (x y : BSInt) : toIntBS (bsAdd x y) = toIntBS x + toIntBS y := by
  cases x with
  | pos a =>
      cases y with
      | pos b => rfl
      | neg b =>
          rw [toIntBS_neg]
          by_cases h : b ≤ a
          · have hb : Nat.ble b a = true := Nat.ble_eq.mpr h
            change toIntBS (if Nat.ble b a then .pos (a - b) else .neg (b - a)) = (a : ℤ) + -(b : ℤ)
            rw [hb]; simp only [↓reduceIte, toIntBS_pos]; omega
          · have hb : Nat.ble b a = false := Bool.eq_false_iff.mpr (fun hc => h (Nat.ble_eq.mp hc))
            change toIntBS (if Nat.ble b a then .pos (a - b) else .neg (b - a)) = (a : ℤ) + -(b : ℤ)
            rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, toIntBS_neg]; omega
  | neg a =>
      cases y with
      | pos b =>
          rw [toIntBS_neg]
          by_cases h : a ≤ b
          · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
            change toIntBS (if Nat.ble a b then .pos (b - a) else .neg (a - b)) = -(a : ℤ) + (b : ℤ)
            rw [hb]; simp only [↓reduceIte, toIntBS_pos]; omega
          · have hb : Nat.ble a b = false := Bool.eq_false_iff.mpr (fun hc => h (Nat.ble_eq.mp hc))
            change toIntBS (if Nat.ble a b then .pos (b - a) else .neg (a - b)) = -(a : ℤ) + (b : ℤ)
            rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, toIntBS_neg]; omega
      | neg b =>
          dsimp [bsAdd]; rw [toIntBS_bsNormNeg, toIntBS_neg, toIntBS_neg]; omega

@[simp] lemma toIntBS_bsAddStrict (x y : BSInt) :
    toIntBS (bsAddStrict x y) = toIntBS x + toIntBS y := by
  cases x with
  | pos a =>
      cases a <;> (cases y with | pos b => cases b <;> simp [bsAddStrict] | neg b => cases b <;> simp [bsAddStrict, toIntBS_neg])
  | neg a =>
      cases a <;> (cases y with | pos b => cases b <;> simp [bsAddStrict, toIntBS_neg] | neg b => cases b <;> simp [bsAddStrict, toIntBS_neg])

@[simp] lemma toIntBS_bsSub (x y : BSInt) : toIntBS (bsSub x y) = toIntBS x - toIntBS y := by
  simp [bsSub, sub_eq_add_neg]

@[simp] lemma toIntBS_bsMul (x y : BSInt) : toIntBS (bsMul x y) = toIntBS x * toIntBS y := by
  cases x <;> cases y <;> simp [bsMul, toIntBS_neg]

@[simp] lemma toIntBS_bsEdivNat (x : BSInt) (d : Nat) :
    toIntBS (bsEdivNat x d) = toIntBS x / (d : ℤ) := by
  cases d with
  | zero => simp [bsEdivNat]
  | succ d' =>
      cases x with
      | pos a =>
          change ((a / (d' + 1) : Nat) : ℤ) = (a : ℤ) / ((d' + 1 : Nat) : ℤ)
          exact (Int.ofNat_ediv_ofNat).symm
      | neg a =>
          cases a with
          | zero =>
              change (0 : ℤ) = (0 : ℤ) / ((d' + 1 : Nat) : ℤ)
              simp
          | succ k =>
              change toIntBS (.neg (((k + 1 + (d' + 1) - 1) / (d' + 1)))) =
                Int.negSucc k / Int.ofNat (d' + 1)
              have hnum : k + 1 + (d' + 1) - 1 = k + (d' + 1) := by omega
              rw [hnum, Nat.add_div_right k (Nat.succ_pos d')]
              rfl

lemma bsFastPow2_eq (s : Nat) : bsFastPow2 s = 2 ^ s := by
  unfold bsFastPow2
  by_cases h1 : s ≤ 256
  · rw [Nat.ble_eq.mpr h1]; rfl
  · have hb1 : Nat.ble s 256 = false := Bool.eq_false_iff.mpr (fun hc => h1 (Nat.ble_eq.mp hc))
    rw [hb1]
    by_cases h2 : s < 65536
    · have hb2 : Nat.blt s 65536 = true := by simp [Nat.blt, Nat.ble_eq]; omega
      rw [hb2]
      change (2 ^ 256) ^ (s / 256) * 2 ^ (s % 256) = 2 ^ s
      rw [← pow_mul, ← pow_add]
      congr 1; exact Nat.div_add_mod s 256
    · have hb2 : Nat.blt s 65536 = false := by
        apply Bool.eq_false_iff.mpr; simp [Nat.blt, Nat.ble_eq]; omega
      rw [hb2]
      change ((2 ^ 256) ^ 256) ^ (s / 65536) * (2 ^ 256) ^ ((s / 256) % 256) * 2 ^ (s % 256) = 2 ^ s
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1; omega

@[simp] lemma bsCeilDiv_eq (a b : Nat) : bsCeilDiv a b = ceilDivNat a b := by
  unfold bsCeilDiv ceilDivNat; rfl

lemma bsP2_44_eq  : bsP2_44  = 2 ^ 44  := by unfold bsP2_44; norm_num
lemma bsP2_64_eq  : bsP2_64  = 2 ^ 64  := by unfold bsP2_64; norm_num
lemma bsP2_88_eq  : bsP2_88  = 2 ^ 88  := by unfold bsP2_88; norm_num
lemma bsP2_89_eq  : bsP2_89  = 2 ^ 89  := by unfold bsP2_89; norm_num
lemma bsP2_112_eq : bsP2_112 = 2 ^ 112 := by unfold bsP2_112; norm_num
lemma bsP2_208_eq : bsP2_208 = 2 ^ 208 := by unfold bsP2_208; norm_num

/-! ### List & Matrix Combinator Equivalences (via `rfl` Step Lemmas) -/

@[simp] lemma bsListDrop_eq {α : Type} (n : Nat) (xs : List α) :
    bsListDrop n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => rfl
  | succ k ih =>
      cases xs with
      | nil => rfl
      | cons x tl => exact ih tl

@[simp] lemma bsListTake_eq {α : Type} (n : Nat) (xs : List α) :
    bsListTake n xs = xs.take n := by
  induction n generalizing xs with
  | zero => rfl
  | succ k ih =>
      cases xs with
      | nil => rfl
      | cons x tl =>
          change x :: bsListTake k tl = x :: tl.take k
          rw [ih tl]

@[simp] lemma bsSlice_eq {α : Type} (off len : Nat) (xs : List α) :
    bsSlice off len xs = (xs.drop off).take len := by
  simp [bsSlice]

@[simp] lemma bsRevPlain_eq {α : Type} (xs acc : List α) :
    bsRevPlain xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x tl ih =>
      change bsRevPlain tl (x :: acc) = (x :: tl).reverse ++ acc
      rw [ih (x :: acc), List.reverse_cons, List.append_assoc]; rfl

@[simp] lemma bsRevStrict_eq (xs acc : List BSInt) :
    bsRevStrict xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x tl ih =>
      change bsRevStrict tl (bsConsStrict x acc) = (x :: tl).reverse ++ acc
      rw [bsConsStrict_eq, ih (x :: acc), List.reverse_cons, List.append_assoc]; rfl

@[simp] lemma bsAppendPlain_eq {α : Type} (xs ys : List α) :
    bsAppendPlain xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      change x :: bsAppendPlain tl ys = x :: (tl ++ ys)
      rw [ih]

@[simp] lemma bsZipPlain_eq {α β : Type} (as : List α) (bs : List β) (acc : List (α × β)) :
    bsZipPlain as bs acc = acc.reverse ++ as.zip bs := by
  induction as generalizing bs acc with
  | nil =>
      change bsRevPlain acc [] = acc.reverse ++ [].zip bs
      simp
  | cons a tl ih =>
      cases bs with
      | nil =>
          change bsRevPlain acc [] = acc.reverse ++ (a :: tl).zip []
          simp
      | cons b bs' =>
          change bsZipPlain tl bs' ((a, b) :: acc) = acc.reverse ++ ((a, b) :: tl.zip bs')
          rw [ih bs' ((a, b) :: acc), List.reverse_cons, List.append_assoc]; rfl

@[simp] lemma bsMapPlain_eq {α β : Type} (f : α → β) (xs : List α) (acc : List β) :
    bsMapPlain f xs acc = acc.reverse ++ xs.map f := by
  induction xs generalizing acc with
  | nil =>
      change bsRevPlain acc [] = acc.reverse ++ [].map f
      simp
  | cons x tl ih =>
      change bsMapPlain f tl (f x :: acc) = acc.reverse ++ (x :: tl).map f
      rw [ih (f x :: acc), List.reverse_cons, List.append_assoc]; rfl

@[simp] lemma bsAllPlain_eq {α : Type} (p : α → Bool) (xs : List α) :
    bsAllPlain p xs = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      change (if p x then bsAllPlain p tl else false) = (x :: tl).all p
      by_cases h : p x = true
      · simp [h, ih]
      · have hf : p x = false := Bool.eq_false_iff.mpr h
        simp [hf]

lemma bsListToInt_cons (x : BSInt) (tl : List BSInt) :
    bsListToInt (x :: tl) = toIntBS x :: bsListToInt tl := by
  cases x with
  | pos n =>
      change bsConsStrict (Int.ofNat n) (bsListToInt tl) = Int.ofNat n :: bsListToInt tl
      exact bsConsStrict_eq _ _
  | neg n =>
      cases n with
      | zero =>
          change bsConsStrict (Int.ofNat 0) (bsListToInt tl) = Int.ofNat 0 :: bsListToInt tl
          exact bsConsStrict_eq _ _
      | succ k =>
          change bsConsStrict (Int.negSucc k) (bsListToInt tl) = Int.negSucc k :: bsListToInt tl
          exact bsConsStrict_eq _ _

@[simp] lemma bsListToInt_eq_map (xs : List BSInt) :
    bsListToInt xs = xs.map toIntBS := by
  induction xs with
  | nil => rfl
  | cons x tl ih => rw [bsListToInt_cons, ih]; rfl

lemma bsNormList_cons (x : BSInt) (tl : List BSInt) :
    bsNormList (x :: tl) = bsNorm x :: bsNormList tl := by
  cases x with
  | pos n => exact bsConsStrict_eq _ _
  | neg n =>
      cases n with
      | zero => exact bsConsStrict_eq _ _
      | succ k => exact bsConsStrict_eq _ _

@[simp] lemma bsNormList_map_toIntBS (xs : List BSInt) :
    (bsNormList xs).map toIntBS = xs.map toIntBS := by
  induction xs with
  | nil => rfl
  | cons x tl ih => rw [bsNormList_cons, List.map_cons, toIntBS_bsNorm, ih]; rfl

@[simp] lemma length_bsNormList (xs : List BSInt) :
    (bsNormList xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x tl ih => rw [bsNormList_cons, List.length_cons, ih]; rfl

lemma bsListOfInt_cons (z : Int) (tl : List Int) :
    bsListOfInt (z :: tl) = ofIntBS z :: bsListOfInt tl := by
  cases z with
  | ofNat n => exact bsConsStrict_eq _ _
  | negSucc k => exact bsConsStrict_eq _ _

@[simp] lemma bsListOfInt_map_toIntBS (zs : List Int) :
    (bsListOfInt zs).map toIntBS = zs := by
  induction zs with
  | nil => rfl
  | cons z tl ih => rw [bsListOfInt_cons, List.map_cons, toIntBS_ofIntBS, ih]

lemma bsMatToInt_cons (r : List BSInt) (tl : List (List BSInt)) :
    bsMatToInt (r :: tl) = bsListToInt r :: bsMatToInt tl := by
  change (match bsListToInt r with
    | [] => bsConsStrict [] (bsMatToInt tl)
    | h :: t => bsConsStrict (h :: t) (bsMatToInt tl)) = bsListToInt r :: bsMatToInt tl
  cases bsListToInt r <;> exact bsConsStrict_eq _ _

@[simp] lemma bsMatToInt_eq_map (M : List (List BSInt)) :
    bsMatToInt M = M.map (List.map toIntBS) := by
  induction M with
  | nil => rfl
  | cons r tl ih => rw [bsMatToInt_cons, bsListToInt_eq_map, ih]; rfl

lemma bsNormMat_cons (r : List BSInt) (tl : List (List BSInt)) :
    bsNormMat (r :: tl) = bsNormList r :: bsNormMat tl := by
  change (match bsNormList r with
    | [] => bsConsStrict [] (bsNormMat tl)
    | h :: t => bsConsStrict (h :: t) (bsNormMat tl)) = bsNormList r :: bsNormMat tl
  cases bsNormList r <;> exact bsConsStrict_eq _ _

@[simp] lemma bsNormMat_map (M : List (List BSInt)) :
    (bsNormMat M).map (List.map toIntBS) = M.map (List.map toIntBS) := by
  induction M with
  | nil => rfl
  | cons r tl ih => rw [bsNormMat_cons, List.map_cons, bsNormList_map_toIntBS, ih]; rfl

lemma bsMatOfInt_cons (r : List Int) (tl : List (List Int)) :
    bsMatOfInt (r :: tl) = bsListOfInt r :: bsMatOfInt tl := by
  change (match bsListOfInt r with
    | [] => bsConsStrict [] (bsMatOfInt tl)
    | h :: t => bsConsStrict (h :: t) (bsMatOfInt tl)) = bsListOfInt r :: bsMatOfInt tl
  cases bsListOfInt r <;> exact bsConsStrict_eq _ _

@[simp] lemma bsMatOfInt_map (M : List (List Int)) :
    (bsMatOfInt M).map (List.map toIntBS) = M := by
  induction M with
  | nil => rfl
  | cons r tl ih => rw [bsMatOfInt_cons, List.map_cons, bsListOfInt_map_toIntBS, ih]

@[simp] lemma bsForceTube1DOpt_spec (t : List BSInt × Nat) :
    ∃ t' : List BSInt × Nat, bsForceTube1DOpt t = some t' ∧
      t'.1.map toIntBS = t.1.map toIntBS ∧ t'.2 = t.2 := by
  rcases t with ⟨cs, e⟩
  dsimp [bsForceTube1DOpt]
  cases h : bsNormList cs with
  | nil =>
      refine ⟨([], e), rfl, ?_, rfl⟩
      have hm := bsNormList_map_toIntBS cs
      rw [h] at hm; exact hm
  | cons x xs =>
      refine ⟨(x :: xs, e), rfl, ?_, rfl⟩
      have hm := bsNormList_map_toIntBS cs
      rw [h] at hm; exact hm

@[simp] lemma bsForceTube2DOpt_spec (T : List (List BSInt) × Nat) :
    ∃ T' : List (List BSInt) × Nat, bsForceTube2DOpt T = some T' ∧
      T'.1.map (List.map toIntBS) = T.1.map (List.map toIntBS) ∧ T'.2 = T.2 := by
  rcases T with ⟨M, e⟩
  dsimp [bsForceTube2DOpt]
  cases h : bsNormMat M with
  | nil =>
      refine ⟨([], e), rfl, ?_, rfl⟩
      have hm := bsNormMat_map M
      rw [h] at hm; exact hm
  | cons r rs =>
      refine ⟨(r :: rs, e), rfl, ?_, rfl⟩
      have hm := bsNormMat_map M
      rw [h] at hm; exact hm

@[simp] lemma bsTube1DToInt_eq (t : List BSInt × Nat) :
    bsTube1DToInt t = (t.1.map toIntBS, t.2) := by
  rcases t with ⟨cs, e⟩
  dsimp [bsTube1DToInt]
  rw [bsListToInt_eq_map]
  cases cs.map toIntBS <;> rfl

@[simp] lemma bsTube1DOfInt_map (t : List Int × Nat) :
    ((bsTube1DOfInt t).1.map toIntBS, (bsTube1DOfInt t).2) = t := by
  rcases t with ⟨cs, e⟩
  dsimp [bsTube1DOfInt]
  rcases bsForceTube1DOpt_spec (bsListOfInt cs, e) with ⟨t', ht', h1, h2⟩
  rw [ht']; dsimp
  rw [h1, h2, bsListOfInt_map_toIntBS]

@[simp] lemma bsTube2DToInt_eq (T : List (List BSInt) × Nat) :
    bsTube2DToInt T = (T.1.map (List.map toIntBS), T.2) := by
  rcases T with ⟨M, e⟩
  dsimp [bsTube2DToInt]
  rw [bsMatToInt_eq_map]
  cases M.map (List.map toIntBS) <;> rfl

@[simp] lemma bsTube2DOfInt_map (T : List (List Int) × Nat) :
    ((bsTube2DOfInt T).1.map (List.map toIntBS), (bsTube2DOfInt T).2) = T := by
  rcases T with ⟨M, e⟩
  dsimp [bsTube2DOfInt]
  rcases bsForceTube2DOpt_spec (bsMatOfInt M, e) with ⟨T', hT', h1, h2⟩
  rw [hT']; dsimp
  rw [h1, h2, bsMatOfInt_map]

@[simp] lemma bsFoldlNat_eq {β : Type} (f : Nat → β → Nat) (acc : Nat) (xs : List β) :
    bsFoldlNat f acc xs = xs.foldl f acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x tl ih => exact ih (f acc x)

/-! ## Section 2: 1D Chebyshev Vector Algebra Bridges -/

@[simp] lemma bsPadTake_map (m : Nat) (xs : List BSInt) :
    (bsPadTake m xs).map toIntBS = padTakeZ m (xs.map toIntBS) := by
  induction m generalizing xs with
  | zero => rfl
  | succ k ih =>
      cases xs with
      | nil =>
          change (.pos 0 :: bsPadTake k []).map toIntBS = 0 :: padTakeZ k []
          rw [List.map_cons, ih []]; rfl
      | cons x tl =>
          change (x :: bsPadTake k tl).map toIntBS = toIntBS x :: padTakeZ k (tl.map toIntBS)
          rw [List.map_cons, ih tl]

lemma evalChebAux_padTakeZ :
    ∀ (m : Nat) (cs : List ℤ) (k : Nat) (z : ℝ),
      evalChebAux k (padTakeZ m cs) z = evalChebAux k (cs.take m) z
  | 0, _, _, _ => rfl
  | m + 1, [], k, z => by
      dsimp [padTakeZ]
      change ((0 : ℤ) : ℝ) * chebT k z + evalChebAux (k + 1) (padTakeZ m []) z =
        evalChebAux k [] z
      rw [evalChebAux_padTakeZ m [] (k + 1) z]
      simp [evalChebAux]
  | m + 1, c :: cs, k, z => by
      dsimp [padTakeZ, evalChebAux]
      rw [evalChebAux_padTakeZ m cs (k + 1) z]

lemma evalChebZ_padTakeZ (m : Nat) (cs : List ℤ) (z : ℝ) :
    evalChebZ (padTakeZ m cs) z = evalChebZ (cs.take m) z :=
  evalChebAux_padTakeZ m cs 0 z

lemma chebL1Nat_padTakeZ :
    ∀ (m : Nat) (cs : List ℤ), chebL1Nat (padTakeZ m cs) = chebL1Nat (cs.take m)
  | 0, _ => rfl
  | m + 1, [] => by
      dsimp [padTakeZ, chebL1Nat]
      rw [Nat.zero_add, chebL1Nat_padTakeZ m []]
      simp
  | m + 1, c :: cs => by dsimp [padTakeZ, chebL1Nat]; rw [chebL1Nat_padTakeZ m cs]

@[simp] lemma bsVecAdd_map (as bs : List BSInt) :
    (bsVecAdd as bs).map toIntBS = chebAddZ (as.map toIntBS) (bs.map toIntBS) := by
  induction as generalizing bs with
  | nil => rfl
  | cons a tl ih =>
      cases bs with
      | nil => rfl
      | cons b bs' =>
          change (bsAdd a b :: bsVecAdd tl bs').map toIntBS =
            (toIntBS a + toIntBS b) :: chebAddZ (tl.map toIntBS) (bs'.map toIntBS)
          rw [List.map_cons, toIntBS_bsAdd, ih bs']

lemma bsVecAddStrict_cons (a b : BSInt) (tl bs' : List BSInt) :
    bsVecAddStrict (a :: tl) (b :: bs') = bsAddStrict a b :: bsVecAddStrict tl bs' := by
  change (match bsAddStrict a b with
    | .pos n => bsConsStrict (.pos n) (bsVecAddStrict tl bs')
    | .neg n => bsConsStrict (.neg n) (bsVecAddStrict tl bs')) =
    bsAddStrict a b :: bsVecAddStrict tl bs'
  cases bsAddStrict a b <;> exact bsConsStrict_eq _ _

@[simp] lemma bsVecAddStrict_map (as bs : List BSInt) :
    (bsVecAddStrict as bs).map toIntBS = chebAddZ (as.map toIntBS) (bs.map toIntBS) := by
  induction as generalizing bs with
  | nil => rfl
  | cons a tl ih =>
      cases bs with
      | nil => rfl
      | cons b bs' =>
          rw [bsVecAddStrict_cons, List.map_cons, toIntBS_bsAddStrict, ih bs']; rfl

@[simp] lemma bsVecScale_map (c : BSInt) (xs : List BSInt) :
    (bsVecScale c xs).map toIntBS = chebScaleZ (toIntBS c) (xs.map toIntBS) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      change (bsMul c x :: bsVecScale c tl).map toIntBS =
        (toIntBS c * toIntBS x) :: chebScaleZ (toIntBS c) (tl.map toIntBS)
      rw [List.map_cons, toIntBS_bsMul, ih]

@[simp] lemma bsVecNeg_map (xs : List BSInt) :
    (bsVecNeg xs).map toIntBS = chebScaleZ (-1) (xs.map toIntBS) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      change (bsNeg x :: bsVecNeg tl).map toIntBS =
        (-1 * toIntBS x) :: chebScaleZ (-1) (tl.map toIntBS)
      rw [List.map_cons, toIntBS_bsNeg, ih]; ring_nf

@[simp] lemma bsVecSub_map (as bs : List BSInt) :
    (bsVecSub as bs).map toIntBS = chebSubZ (as.map toIntBS) (bs.map toIntBS) := by
  simp [bsVecSub, chebSubZ]

lemma bsL1_rec_eq :
    ∀ (cs : List BSInt) (acc : Nat),
      @List.rec BSInt (fun _ => Nat → Nat) (fun acc => acc)
        (fun c _ ih acc => ih (Nat.add acc (bsMag c))) cs acc =
      acc + chebL1Nat (cs.map toIntBS)
  | [], acc => by simp [chebL1Nat]
  | c :: cs, acc => by
      change @List.rec BSInt (fun _ => Nat → Nat) (fun acc => acc)
        (fun c _ ih acc => ih (Nat.add acc (bsMag c))) cs (acc + bsMag c) =
        acc + ((toIntBS c).natAbs + chebL1Nat (cs.map toIntBS))
      rw [bsL1_rec_eq cs (acc + bsMag c), natAbs_toIntBS]
      omega

@[simp] lemma bsL1_eq (cs : List BSInt) : bsL1 cs = chebL1Nat (cs.map toIntBS) := by
  unfold bsL1
  rw [bsL1_rec_eq, Nat.zero_add]

@[simp] lemma toIntBS_bsSum (cs : List BSInt) :
    toIntBS (bsSum cs) = (cs.map toIntBS).sum := by
  induction cs with
  | nil => rfl
  | cons c tl ih =>
      change toIntBS (bsAdd c (bsSum tl)) = toIntBS c + (tl.map toIntBS).sum
      rw [toIntBS_bsAdd, ih]

@[simp] lemma bsShiftDownErr_eq (eHi sh : Nat) (cHi cLo : List BSInt) :
    bsShiftDownErr eHi sh cHi cLo =
      shiftDownErr eHi sh (cHi.map toIntBS) (cLo.map toIntBS) := by
  unfold bsShiftDownErr shiftDownErr
  simp [bsFastPow2_eq, fastPow2_eq, twoPowZ_eq]

@[simp] lemma bsDivList_map (num : BSInt) (den : Nat) (cs : List BSInt) :
    (bsDivList num den cs).map toIntBS =
      (cs.map toIntBS).map (fun c => (toIntBS num * c) / (den : ℤ)) := by
  induction cs with
  | nil => rfl
  | cons c tl ih =>
      change (bsEdivNat (bsMul num c) den :: bsDivList num den tl).map toIntBS =
        ((toIntBS num * toIntBS c) / (den : ℤ)) ::
          (tl.map toIntBS).map (fun x => (toIntBS num * x) / (den : ℤ))
      rw [List.map_cons, toIntBS_bsEdivNat, toIntBS_bsMul, ih]

@[simp] lemma bsChebAddAt_map (idx : Nat) (v : BSInt) (xs : List BSInt) :
    (bsChebAddAt idx v xs).map toIntBS = chebAddAtZ idx (toIntBS v) (xs.map toIntBS) := by
  induction idx generalizing xs with
  | zero =>
      cases xs with
      | nil => rfl
      | cons a tl =>
          change (bsAdd a v :: tl).map toIntBS = (toIntBS a + toIntBS v) :: tl.map toIntBS
          rw [List.map_cons, toIntBS_bsAdd]
  | succ k ih =>
      cases xs with
      | nil =>
          change (.pos 0 :: bsChebAddAt k v []).map toIntBS = 0 :: chebAddAtZ k (toIntBS v) []
          rw [List.map_cons, ih []]; rfl
      | cons a tl =>
          change (a :: bsChebAddAt k v tl).map toIntBS =
            toIntBS a :: chebAddAtZ k (toIntBS v) (tl.map toIntBS)
          rw [List.map_cons, ih tl]

lemma bNatDist_eq_natDist (m n : Nat) : bNatDist m n = natDist m n := rfl

lemma evalChebZ_bsChebMulRow (m : Nat) (a : BSInt) :
    ∀ (bs : List BSInt) (n : Nat) (acc : List BSInt) (z : ℝ),
      evalChebZ ((bsChebMulRow m a n bs acc).map toIntBS) z =
        evalChebZ (acc.map toIntBS) z +
          2 * ((toIntBS a : ℝ) * chebT m z * evalChebAux n (bs.map toIntBS) z)
  | [], _, acc, z => by
      change evalChebZ (acc.map toIntBS) z = evalChebZ (acc.map toIntBS) z + 2 * (_ * 0)
      ring
  | b :: bs, n, acc, z => by
      change evalChebZ ((match bsIsZero b with
        | true => bsChebMulRow m a (n + 1) bs acc
        | false =>
            let p := bsNorm (bsMul a b)
            bsChebMulRow m a (n + 1) bs
              (bsChebAddAt (m + n) p (bsChebAddAt (bNatDist m n) p acc))).map toIntBS) z =
        evalChebZ (acc.map toIntBS) z +
          2 * ((toIntBS a : ℝ) * chebT m z * evalChebAux n (toIntBS b :: bs.map toIntBS) z)
      by_cases hb : bsIsZero b = true
      · rw [hb]
        have hbz : toIntBS b = 0 := (bsIsZero_eq_true_iff b).mp hb
        rw [evalChebZ_bsChebMulRow m a bs (n + 1) acc z]
        simp [evalChebAux, hbz]
      · have hbf : bsIsZero b = false := Bool.eq_false_iff.mpr hb
        rw [hbf]
        dsimp only
        rw [evalChebZ_bsChebMulRow m a bs (n + 1) _ z]
        simp only [bsChebAddAt_map, evalChebZ_chebAddAtZ, toIntBS_bsNorm, toIntBS_bsMul,
          bNatDist_eq_natDist, evalChebAux, Int.cast_mul]
        have hmul := two_mul_chebT_mul m n z
        linear_combination (toIntBS a : ℝ) * (toIntBS b : ℝ) * hmul.symm

lemma evalChebZ_bsChebMulAux (bs : List BSInt) :
    ∀ (as : List BSInt) (m : Nat) (acc : List BSInt) (z : ℝ),
      evalChebZ ((bsChebMulAux bs m as acc).map toIntBS) z =
        evalChebZ (acc.map toIntBS) z +
          2 * (evalChebAux m (as.map toIntBS) z * evalChebZ (bs.map toIntBS) z)
  | [], _, acc, z => by
      change evalChebZ (acc.map toIntBS) z = evalChebZ (acc.map toIntBS) z + 2 * (0 * _)
      ring
  | a :: as, m, acc, z => by
      change evalChebZ ((match bsIsZero a with
        | true => bsChebMulAux bs (m + 1) as acc
        | false => bsChebMulAux bs (m + 1) as (bsNormList (bsChebMulRow m a 0 bs acc))).map toIntBS) z =
        evalChebZ (acc.map toIntBS) z +
          2 * (evalChebAux m (toIntBS a :: as.map toIntBS) z * evalChebZ (bs.map toIntBS) z)
      by_cases ha : bsIsZero a = true
      · rw [ha]
        have haz : toIntBS a = 0 := (bsIsZero_eq_true_iff a).mp ha
        rw [evalChebZ_bsChebMulAux bs as (m + 1) acc z]
        simp [evalChebAux, haz]
      · have haf : bsIsZero a = false := Bool.eq_false_iff.mpr ha
        rw [haf]
        rw [evalChebZ_bsChebMulAux bs as (m + 1) _ z, bsNormList_map_toIntBS,
          evalChebZ_bsChebMulRow]
        simp only [evalChebAux]
        unfold evalChebZ
        ring

lemma evalChebZ_bsTrimZerosAux :
    ∀ (revXs : List BSInt) (z : ℝ),
      evalChebZ ((bsTrimZerosAux revXs).map toIntBS) z =
        evalChebZ ((revXs.reverse).map toIntBS) z
  | [], _ => rfl
  | x :: xs, z => by
      change evalChebZ ((match bsIsZero x with
        | true => bsTrimZerosAux xs
        | false => bsRevPlain (x :: xs) []).map toIntBS) z =
        evalChebZ ((x :: xs).reverse.map toIntBS) z
      by_cases hx : bsIsZero x = true
      · rw [hx, evalChebZ_bsTrimZerosAux xs z]
        have hxz : toIntBS x = 0 := (bsIsZero_eq_true_iff x).mp hx
        rw [List.reverse_cons, List.map_append]
        unfold evalChebZ
        have happ : ∀ (as bs : List ℤ) (j : Nat),
            evalChebAux j (as ++ bs) z = evalChebAux j as z + evalChebAux (j + as.length) bs z := by
          intro as bs
          induction as with
          | nil => intro j; simp [evalChebAux]
          | cons a tl ih =>
              intro j; simp only [List.cons_append, List.length_cons, evalChebAux, ih (j + 1)]
              have hk : j + 1 + tl.length = j + (tl.length + 1) := by omega
              rw [hk]; ring
        rw [happ]
        simp [evalChebAux, hxz]
      · have hxf : bsIsZero x = false := Bool.eq_false_iff.mpr hx
        rw [hxf, bsRevPlain_eq, List.append_nil]

lemma evalChebZ_bsTrimZeros (xs : List BSInt) (z : ℝ) :
    evalChebZ ((bsTrimZeros xs).map toIntBS) z = evalChebZ (xs.map toIntBS) z := by
  unfold bsTrimZeros
  rw [bsRevPlain_eq, List.append_nil, evalChebZ_bsTrimZerosAux, List.reverse_reverse]

lemma chebL1Nat_bsTrimZeros (xs : List BSInt) :
    chebL1Nat ((bsTrimZeros xs).map toIntBS) = chebL1Nat (xs.map toIntBS) := by
  unfold bsTrimZeros
  rw [bsRevPlain_eq, List.append_nil]
  have haux : ∀ (rs : List BSInt),
      chebL1Nat ((bsTrimZerosAux rs).map toIntBS) = chebL1Nat (rs.reverse.map toIntBS) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r tl ih =>
        change chebL1Nat ((match bsIsZero r with
          | true => bsTrimZerosAux tl
          | false => bsRevPlain (r :: tl) []).map toIntBS) =
          chebL1Nat ((r :: tl).reverse.map toIntBS)
        by_cases hr : bsIsZero r = true
        · rw [hr, ih, List.reverse_cons, List.map_append]
          have hrz : toIntBS r = 0 := (bsIsZero_eq_true_iff r).mp hr
          have hl1_app : ∀ (as bs : List ℤ), chebL1Nat (as ++ bs) = chebL1Nat as + chebL1Nat bs := by
            intro as bs; induction as with
            | nil => simp [chebL1Nat]
            | cons a as' iha => simp [chebL1Nat, iha]; omega
          rw [hl1_app]; simp [chebL1Nat, hrz]
        · have hrf : bsIsZero r = false := Bool.eq_false_iff.mpr hr
          rw [hrf, bsRevPlain_eq, List.append_nil]
  rw [haux, List.reverse_reverse]

/-! ## Section 3: Unified Packed Radix & Salt Cancelation Algebra -/

lemma bsMulAddSalted_eq (acc m p salt : Nat) :
    bsMulAddSalted acc m p salt = acc + salt + m * p := by
  unfold bsMulAddSalted
  cases h : Nat.beq (Nat.mod m 2) 0
  · dsimp
  · dsimp
    have hm : (m + 1) * p = m * p + p := Nat.succ_mul m p
    omega

lemma bsMixSeed_le (a b : Nat) : bsMixSeed a b ≤ 1073741789 :=
  Nat.lt_iff_add_one_le.mp (Nat.mod_lt _ (by norm_num))

lemma bsNextSalt_le (s : Nat) : bsNextSalt s ≤ 1073741789 :=
  Nat.lt_iff_add_one_le.mp (Nat.mod_lt _ (by norm_num))

/-! ### `bsPack1DPure` = `packNat` -/

def pairListNat (bCur : Nat) : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | lo :: hi :: rest => (lo + hi * bCur) :: pairListNat bCur rest

lemma packNat_pairListNat (bCur : Nat) :
    ∀ (le : List Nat), packNat (bCur * bCur) (pairListNat bCur le) = packNat bCur le
  | [] => rfl
  | [x] => by simp [pairListNat, packNat]
  | lo :: hi :: rest => by
      dsimp [pairListNat, packNat]
      rw [packNat_pairListNat bCur rest]
      ring

lemma length_pairListNat (bCur : Nat) :
    ∀ (le : List Nat), (pairListNat bCur le).length = (le.length + 1) / 2
  | [] => rfl
  | [x] => by simp [pairListNat]
  | lo :: hi :: rest => by
      dsimp [pairListNat]
      rw [length_pairListNat bCur rest]
      omega

def pack1DPairsRec (bCur : Nat) (le0 : List Nat) (pend0 : Option Nat) (acc0 : List Nat) :
    List Nat :=
  @List.rec Nat (fun _ => Option Nat → List Nat → List Nat)
    (fun pend acc =>
      match pend with
      | none => bsRevPlain acc []
      | some lo => bsRevPlain (bsConsStrict lo acc) [])
    (fun x _ ih pend acc =>
      match pend with
      | none => ih (some x) acc
      | some lo =>
          match Nat.beq x 0 with
          | true => ih none (bsConsStrict lo acc)
          | false =>
              match bsForceNatOpt (Nat.add lo (Nat.mul x bCur)) with
              | some v => ih none (bsConsStrict v acc)
              | none => [])
    le0 pend0 acc0

lemma pack1DPairsRec_spec (bCur : Nat) :
    ∀ (le : List Nat),
      (∀ acc : List Nat, pack1DPairsRec bCur le none acc = acc.reverse ++ pairListNat bCur le) ∧
      (∀ (lo : Nat) (acc : List Nat),
        pack1DPairsRec bCur le (some lo) acc = acc.reverse ++ pairListNat bCur (lo :: le))
  | [] => by
      refine ⟨fun acc => ?_, fun lo acc => ?_⟩
      · change bsRevPlain acc [] = acc.reverse ++ []
        simp
      · change bsRevPlain (bsConsStrict lo acc) [] = acc.reverse ++ [lo]
        rw [bsConsStrict_eq, bsRevPlain_eq, List.append_nil, List.reverse_cons]
  | x :: xs => by
      rcases pack1DPairsRec_spec bCur xs with ⟨ihNone, ihSome⟩
      refine ⟨fun acc => ?_, fun lo acc => ?_⟩
      · change pack1DPairsRec bCur xs (some x) acc = acc.reverse ++ pairListNat bCur (x :: xs)
        exact ihSome x acc
      · change (match Nat.beq x 0 with
          | true => pack1DPairsRec bCur xs none (bsConsStrict lo acc)
          | false => pack1DPairsRec bCur xs none (bsConsStrict (lo + x * bCur) acc)) =
          acc.reverse ++ (lo + x * bCur) :: pairListNat bCur xs
        by_cases hx : x = 0
        · subst hx
          have hb : Nat.beq 0 0 = true := rfl
          rw [hb]; dsimp only
          rw [bsConsStrict_eq, ihNone (lo :: acc)]
          simp
        · have hb : Nat.beq x 0 = false := Bool.eq_false_iff.mpr (fun hc => hx (Nat.beq_eq.mp hc))
          rw [hb]; dsimp only
          rw [bsConsStrict_eq, ihNone ((lo + x * bCur) :: acc)]
          simp

lemma bsPack1DPairs_eq (bCur : Nat) (le acc : List Nat) :
    bsPack1DPairs bCur le acc = acc.reverse ++ pairListNat bCur le :=
  (pack1DPairsRec_spec bCur le).1 acc

lemma bsPack1DTreeLoop_spec :
    ∀ (fuel bCur : Nat) (le : List Nat),
      le.length ≤ 2 ^ fuel → bsPack1DTreeLoop fuel bCur le = packNat bCur le
  | 0, bCur, [], _ => rfl
  | 0, bCur, [v], _ => by simp [bsPack1DTreeLoop, packNat]
  | 0, _, _ :: _ :: _, h => by simp at h
  | fuel + 1, bCur, [], _ => rfl
  | fuel + 1, bCur, [v], _ => by
      change v = v + bCur * 0
      omega
  | fuel + 1, bCur, a :: b :: rest, hlen => by
      change (match bsPack1DPairs bCur (a :: b :: rest) [] with
        | [] => 0
        | [v] => v
        | h1 :: h2 :: tl => bsPack1DTreeLoop fuel (bCur * bCur) (h1 :: h2 :: tl)) =
        packNat bCur (a :: b :: rest)
      rw [bsPack1DPairs_eq, List.reverse_nil, List.nil_append]
      have hplen : (pairListNat bCur (a :: b :: rest)).length ≤ 2 ^ fuel := by
        rw [length_pairListNat]
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hpack := packNat_pairListNat bCur (a :: b :: rest)
      cases hp : pairListNat bCur (a :: b :: rest) with
      | nil =>
          rw [hp] at hpack
          dsimp only; rw [← hpack]; rfl
      | cons v tl =>
          cases tl with
          | nil =>
              rw [hp] at hpack
              dsimp only; rw [← hpack]; simp [packNat]
          | cons v2 tl2 =>
              rw [hp] at hplen hpack
              dsimp only
              rw [bsPack1DTreeLoop_spec fuel (bCur * bCur) (v :: v2 :: tl2) hplen, hpack]

lemma bsPack1DPure_zero_eq (base : Nat) (xs : List Nat) :
    bsPack1DPure base xs 0 = packNat base xs.reverse := by
  unfold bsPack1DPure
  rw [bsRevPlain_eq, List.append_nil]
  have hpow : ∀ n : Nat, n ≤ 2 ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ k ih =>
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        calc k + 1 ≤ 2 ^ k + 2 ^ k := by omega
          _ = 2 ^ (k + 1) := by ring
  have hlen : xs.reverse.length ≤ 2 ^ xs.length := by
    rw [List.length_reverse]; exact hpow xs.length
  exact bsPack1DTreeLoop_spec xs.length base xs.reverse hlen

/-! ### `PackedVec`, `PackedVecSum`, Unpacking & Salt Cancelation -/

def PackedVec (B : ℕ) (zs : List ℤ) (P N sP sN : ℕ) : Prop :=
  ∃ (dsP dsN : List ℕ),
    P = packNat B dsP ∧
    N = packNat B dsN ∧
    (∀ x ∈ dsP, x ≤ sP) ∧
    (∀ x ∈ dsN, x ≤ sN) ∧
    ∀ i : ℕ, ((dsP.getD i 0 : ℤ) - (dsN.getD i 0 : ℤ)) = zs.getD i 0

def PackedVecSum (B : ℕ) (zs : List ℤ) (P N sP sN : ℕ) : Prop :=
  ∃ (dsP dsN : List ℕ),
    P = packNat B dsP ∧
    N = packNat B dsN ∧
    sListSumNat dsP ≤ sP ∧
    sListSumNat dsN ≤ sN ∧
    ∀ i : ℕ, ((dsP.getD i 0 : ℤ) - (dsN.getD i 0 : ℤ)) = zs.getD i 0

lemma PackedVecSum.toPackedVec {B : ℕ} {zs : List ℤ} {P N sP sN : ℕ}
    (h : PackedVecSum B zs P N sP sN) : PackedVec B zs P N sP sN := by
  rcases h with ⟨dsP, dsN, hP, hN, hsP, hsN, hdiff⟩
  exact ⟨dsP, dsN, hP, hN,
    fun x hx => (le_sListSumNat_of_mem hx).trans hsP,
    fun x hx => (le_sListSumNat_of_mem hx).trans hsN,
    hdiff⟩

lemma PackedVec.zero (B : ℕ) : PackedVec B [] 0 0 0 0 :=
  ⟨[], [], rfl, rfl, by simp, by simp, fun i => by cases i <;> rfl⟩

lemma PackedVecSum.zero (B : ℕ) : PackedVecSum B [] 0 0 0 0 :=
  ⟨[], [], rfl, rfl, le_rfl, le_rfl, fun i => by cases i <;> rfl⟩

def addHeadNat (d : ℕ) : List ℕ → List ℕ
  | [] => [d]
  | x :: xs => (x + d) :: xs

lemma packNat_addHeadNat (B d : ℕ) (ds : List ℕ) :
    packNat B (addHeadNat d ds) = packNat B ds + d := by
  cases ds with
  | nil => simp [addHeadNat, packNat]
  | cons x xs => simp [addHeadNat, packNat]; ring

lemma sListSumNat_addHeadNat (d : ℕ) (ds : List ℕ) :
    sListSumNat (addHeadNat d ds) = sListSumNat ds + d := by
  cases ds with
  | nil => simp [addHeadNat, sListSumNat]
  | cons x xs => simp [addHeadNat, sListSumNat]; omega

lemma mem_addHeadNat_le {d s : ℕ} {ds : List ℕ} (h : ∀ x ∈ ds, x ≤ s) :
    ∀ y ∈ addHeadNat d ds, y ≤ s + d := by
  cases ds with
  | nil =>
      intro y hy; simp [addHeadNat] at hy; omega
  | cons x xs =>
      intro y hy
      simp [addHeadNat] at hy
      rcases hy with rfl | hmem
      · have := h x List.mem_cons_self; omega
      · have := h y (List.mem_cons_of_mem x hmem); omega

lemma getD_addHeadNat (d : ℕ) (ds : List ℕ) (i : ℕ) :
    (addHeadNat d ds).getD i 0 = if i = 0 then ds.getD 0 0 + d else ds.getD i 0 := by
  cases ds with
  | nil =>
      cases i <;> simp [addHeadNat, List.getD]
  | cons x xs =>
      cases i <;> simp [addHeadNat, List.getD]

lemma PackedVec.addSalt0 {B : ℕ} {zs : List ℤ} {P N sP sN : ℕ}
    (h : PackedVec B zs P N sP sN) (d : ℕ) :
    PackedVec B zs (P + d) (N + d) (sP + d) (sN + d) := by
  rcases h with ⟨dsP, dsN, rfl, rfl, hP, hN, hdiff⟩
  refine ⟨addHeadNat d dsP, addHeadNat d dsN, (packNat_addHeadNat B d dsP).symm,
    (packNat_addHeadNat B d dsN).symm, mem_addHeadNat_le hP, mem_addHeadNat_le hN, fun i => ?_⟩
  rw [getD_addHeadNat, getD_addHeadNat]
  split_ifs with hi
  · subst hi; have h0 := hdiff 0; omega
  · exact hdiff i

lemma PackedVecSum.addSalt0 {B : ℕ} {zs : List ℤ} {P N sP sN : ℕ}
    (h : PackedVecSum B zs P N sP sN) (d : ℕ) :
    PackedVecSum B zs (P + d) (N + d) (sP + d) (sN + d) := by
  rcases h with ⟨dsP, dsN, rfl, rfl, hP, hN, hdiff⟩
  refine ⟨addHeadNat d dsP, addHeadNat d dsN, (packNat_addHeadNat B d dsP).symm,
    (packNat_addHeadNat B d dsN).symm, by rw [sListSumNat_addHeadNat]; omega,
    by rw [sListSumNat_addHeadNat]; omega, fun i => ?_⟩
  rw [getD_addHeadNat, getD_addHeadNat]
  split_ifs with hi
  · subst hi; have h0 := hdiff 0; omega
  · exact hdiff i

lemma getD_vecAddNat :
    ∀ (u v : List ℕ) (i : ℕ), (vecAddNat u v).getD i 0 = u.getD i 0 + v.getD i 0
  | [], v, i => by
      have : ([] : List ℕ).getD i 0 = 0 := by cases i <;> rfl
      rw [this, Nat.zero_add]; rfl
  | x :: u, [], 0 => by simp [vecAddNat, List.getD]
  | x :: u, [], i + 1 => by
      have : ([] : List ℕ).getD (i + 1) 0 = 0 := rfl
      rw [this, Nat.add_zero]; rfl
  | x :: u, y :: v, 0 => rfl
  | x :: u, y :: v, i + 1 => getD_vecAddNat u v i

lemma getD_map_mul_nat (m : ℕ) :
    ∀ (u : List ℕ) (i : ℕ), (u.map (m * ·)).getD i 0 = m * u.getD i 0
  | [], i => by
      have : ([] : List ℕ).getD i 0 = 0 := by cases i <;> rfl
      rw [List.map_nil, this, Nat.mul_zero]
  | x :: u, 0 => rfl
  | x :: u, i + 1 => getD_map_mul_nat m u i

lemma mem_vecAddNat_le {s1 s2 : ℕ} :
    ∀ {u v : List ℕ}, (∀ x ∈ u, x ≤ s1) → (∀ y ∈ v, y ≤ s2) →
      ∀ w ∈ vecAddNat u v, w ≤ s1 + s2
  | [], v, _, hv, w, hw => (hv w hw).trans (Nat.le_add_left s2 s1)
  | x :: u, [], hu, _, w, hw => (hu w hw).trans (Nat.le_add_right s1 s2)
  | x :: u, y :: v, hu, hv, w, hw => by
      simp [vecAddNat] at hw
      rcases hw with rfl | hmem
      · have hx := hu x List.mem_cons_self
        have hy := hv y List.mem_cons_self
        omega
      · exact mem_vecAddNat_le (fun a ha => hu a (List.mem_cons_of_mem x ha))
          (fun b hb => hv b (List.mem_cons_of_mem y hb)) w hmem

lemma getD_chebAddZ_pub :
    ∀ (u v : List ℤ) (i : ℕ), (chebAddZ u v).getD i 0 = u.getD i 0 + v.getD i 0
  | [], v, i => by
      have : ([] : List ℤ).getD i 0 = 0 := by cases i <;> rfl
      rw [this, zero_add]; rfl
  | a :: u, [], 0 => by simp [chebAddZ, List.getD]
  | a :: u, [], i + 1 => by
      have : ([] : List ℤ).getD (i + 1) 0 = 0 := rfl
      rw [this, add_zero]; rfl
  | a :: u, b :: v, 0 => rfl
  | a :: u, b :: v, i + 1 => getD_chebAddZ_pub u v i

lemma getD_chebScaleZ_pub (c : ℤ) :
    ∀ (u : List ℤ) (i : ℕ), (chebScaleZ c u).getD i 0 = c * u.getD i 0
  | [], i => by
      have : ([] : List ℤ).getD i 0 = 0 := by cases i <;> rfl
      rw [chebScaleZ, this, mul_zero]
  | a :: u, 0 => rfl
  | a :: u, i + 1 => getD_chebScaleZ_pub c u i

lemma PackedVec.addMulPos {B : ℕ} {zs1 zs2 : List ℤ} {P1 N1 sP1 sN1 P2 N2 sP2 sN2 : ℕ}
    (h1 : PackedVec B zs1 P1 N1 sP1 sN1) (h2 : PackedVec B zs2 P2 N2 sP2 sN2) (m : ℕ) :
    PackedVec B (chebAddZ zs1 (chebScaleZ (m : ℤ) zs2))
      (P1 + m * P2) (N1 + m * N2) (sP1 + m * sP2) (sN1 + m * sN2) := by
  rcases h1 with ⟨dP1, dN1, rfl, rfl, hbP1, hbN1, hd1⟩
  rcases h2 with ⟨dP2, dN2, rfl, rfl, hbP2, hbN2, hd2⟩
  refine ⟨vecAddNat dP1 (dP2.map (m * ·)), vecAddNat dN1 (dN2.map (m * ·)),
    by rw [packNat_vecAddNat, packNat_map_mul],
    by rw [packNat_vecAddNat, packNat_map_mul],
    mem_vecAddNat_le hbP1 (fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact Nat.mul_le_mul_left m (hbP2 x hx)),
    mem_vecAddNat_le hbN1 (fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact Nat.mul_le_mul_left m (hbN2 x hx)),
    fun i => ?_⟩
  rw [getD_vecAddNat, getD_vecAddNat, getD_map_mul_nat, getD_map_mul_nat,
    getD_chebAddZ_pub, getD_chebScaleZ_pub, ← hd1 i, ← hd2 i]
  push_cast; ring

lemma PackedVec.neg {B : ℕ} {zs : List ℤ} {P N sP sN : ℕ}
    (h : PackedVec B zs P N sP sN) :
    PackedVec B (chebScaleZ (-1) zs) N P sN sP := by
  rcases h with ⟨dsP, dsN, hP, hN, hbP, hbN, hdiff⟩
  refine ⟨dsN, dsP, hN, hP, hbN, hbP, fun i => ?_⟩
  rw [getD_chebScaleZ_pub, ← hdiff i]; ring

lemma PackedVecSum.addMulPos {B : ℕ} {zs1 zs2 : List ℤ} {P1 N1 sP1 sN1 P2 N2 sP2 sN2 : ℕ}
    (h1 : PackedVecSum B zs1 P1 N1 sP1 sN1) (h2 : PackedVecSum B zs2 P2 N2 sP2 sN2) (m : ℕ) :
    PackedVecSum B (chebAddZ zs1 (chebScaleZ (m : ℤ) zs2))
      (P1 + m * P2) (N1 + m * N2) (sP1 + m * sP2) (sN1 + m * sN2) := by
  rcases h1 with ⟨dP1, dN1, rfl, rfl, hbP1, hbN1, hd1⟩
  rcases h2 with ⟨dP2, dN2, rfl, rfl, hbP2, hbN2, hd2⟩
  refine ⟨vecAddNat dP1 (dP2.map (m * ·)), vecAddNat dN1 (dN2.map (m * ·)),
    by rw [packNat_vecAddNat, packNat_map_mul],
    by rw [packNat_vecAddNat, packNat_map_mul],
    by rw [sListSumNat_vecAddNat, sListSumNat_map_mul]
       exact Nat.add_le_add hbP1 (Nat.mul_le_mul_left m hbP2),
    by rw [sListSumNat_vecAddNat, sListSumNat_map_mul]
       exact Nat.add_le_add hbN1 (Nat.mul_le_mul_left m hbN2),
    fun i => ?_⟩
  rw [getD_vecAddNat, getD_vecAddNat, getD_map_mul_nat, getD_map_mul_nat,
    getD_chebAddZ_pub, getD_chebScaleZ_pub, ← hd1 i, ← hd2 i]
  push_cast; ring

lemma PackedVecSum.neg {B : ℕ} {zs : List ℤ} {P N sP sN : ℕ}
    (h : PackedVecSum B zs P N sP sN) :
    PackedVecSum B (chebScaleZ (-1) zs) N P sN sP := by
  rcases h with ⟨dsP, dsN, hP, hN, hbP, hbN, hdiff⟩
  refine ⟨dsN, dsP, hN, hP, hbN, hbP, fun i => ?_⟩
  rw [getD_chebScaleZ_pub, ← hdiff i]; ring

lemma getD_polyMulZ_range :
    ∀ (as bs : List ℤ) (k : ℕ),
      (polyMulZ as bs).getD k 0 =
        ∑ m ∈ Finset.range (k + 1), as.getD m 0 * bs.getD (k - m) 0
  | [], bs, k => by
      have hnil : ∀ j, ([] : List ℤ).getD j 0 = 0 := fun j => by cases j <;> rfl
      dsimp [polyMulZ]; simp
  | a :: as, bs, 0 => by
      dsimp [polyMulZ]
      rw [getD_chebAddZ_pub, getD_chebScaleZ_pub]
      simp [List.getD]
  | a :: as, bs, k + 1 => by
      dsimp [polyMulZ]
      rw [getD_chebAddZ_pub, getD_chebScaleZ_pub]
      change a * bs.getD (k + 1) 0 + (polyMulZ as bs).getD k 0 =
        ∑ m ∈ Finset.range (k + 1 + 1), (a :: as).getD m 0 * bs.getD (k + 1 - m) 0
      rw [Finset.sum_range_succ', getD_polyMulZ_range as bs k, add_comm]
      refine congrArg (· + a * bs.getD (k + 1) 0) (Finset.sum_congr rfl fun m _ => ?_)
      have hsub : k + 1 - (m + 1) = k - m := by omega
      rw [hsub]; rfl

lemma getD_map_ofNat :
    ∀ (ds : List ℕ) (i : ℕ), (ds.map Int.ofNat).getD i 0 = (ds.getD i 0 : ℤ)
  | [], i => by cases i <;> rfl
  | _ :: _, 0 => rfl
  | _ :: ds, i + 1 => getD_map_ofNat ds i

lemma getD_polyMulNat :
    ∀ (u v : List ℕ) (k : ℕ),
      ((polyMulNat u v).getD k 0 : ℤ) =
        ∑ m ∈ Finset.range (k + 1), (u.getD m 0 : ℤ) * (v.getD (k - m) 0 : ℤ) := by
  intro u v k
  have hmap : (polyMulNat u v).map Int.ofNat = polyMulZ (u.map Int.ofNat) (v.map Int.ofNat) := by
    induction u with
    | nil => rfl
    | cons x xs ih =>
        have h1 : ∀ a b : List ℕ, (vecAddNat a b).map Int.ofNat =
            chebAddZ (a.map Int.ofNat) (b.map Int.ofNat) := by
          intro a; induction a with
          | nil => intro b; rfl
          | cons _ _ iha => intro b; cases b with | nil => rfl | cons _ _ => simp [vecAddNat, chebAddZ, iha]
        have h2 : ∀ w : List ℕ, (w.map (x * ·)).map Int.ofNat = chebScaleZ (x : ℤ) (w.map Int.ofNat) := by
          intro w; induction w with
          | nil => rfl
          | cons y yt ihw => simp [chebScaleZ, ihw]
        simp [polyMulNat, polyMulZ, h1, h2 v, ih]
  rw [← getD_map_ofNat, hmap, getD_polyMulZ_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [getD_map_ofNat, getD_map_ofNat]

lemma PackedVecSum.cauchyMul {B : ℕ} {zs1 zs2 : List ℤ} {P1 N1 sP1 sN1 P2 N2 sP2 sN2 : ℕ}
    (h1 : PackedVecSum B zs1 P1 N1 sP1 sN1) (h2 : PackedVecSum B zs2 P2 N2 sP2 sN2) :
    PackedVecSum B (polyMulZ zs1 zs2)
      (P1 * P2 + N1 * N2) (P1 * N2 + N1 * P2)
      (sP1 * sP2 + sN1 * sN2) (sP1 * sN2 + sN1 * sP2) := by
  rcases h1 with ⟨dP1, dN1, rfl, rfl, hbP1, hbN1, hd1⟩
  rcases h2 with ⟨dP2, dN2, rfl, rfl, hbP2, hbN2, hd2⟩
  refine ⟨vecAddNat (polyMulNat dP1 dP2) (polyMulNat dN1 dN2),
    vecAddNat (polyMulNat dP1 dN2) (polyMulNat dN1 dP2),
    by rw [packNat_vecAddNat, packNat_polyMulNat, packNat_polyMulNat],
    by rw [packNat_vecAddNat, packNat_polyMulNat, packNat_polyMulNat],
    by rw [sListSumNat_vecAddNat, sListSumNat_polyMulNat, sListSumNat_polyMulNat]
       exact Nat.add_le_add (Nat.mul_le_mul hbP1 hbP2) (Nat.mul_le_mul hbN1 hbN2),
    by rw [sListSumNat_vecAddNat, sListSumNat_polyMulNat, sListSumNat_polyMulNat]
       exact Nat.add_le_add (Nat.mul_le_mul hbP1 hbN2) (Nat.mul_le_mul hbN1 hbP2),
    fun k => ?_⟩
  rw [getD_vecAddNat, getD_vecAddNat]
  push_cast
  rw [getD_polyMulNat, getD_polyMulNat, getD_polyMulNat, getD_polyMulNat, getD_polyMulZ_range]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← hd1 m, ← hd2 (k - m)]
  ring

/-! ### Base-`B` Digit Extraction, `bsUnpack1DFast`, `bsUnpack1DBlock16` & `bsUnpackPowSalted` -/

lemma packNat_div_pow_mod {B : ℕ} :
    ∀ (i : ℕ) (ds : List ℕ), (∀ x ∈ ds, x < B) → 0 < B →
      (packNat B ds / B ^ i) % B = ds.getD i 0
  | 0, [], _, hB => by simp [packNat, Nat.zero_mod]
  | 0, d :: ds, hlt, _ => by
      have hd : d < B := hlt d List.mem_cons_self
      simp only [pow_zero, Nat.div_one, packNat]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]; rfl
  | i + 1, [], _, _ => by simp [packNat]
  | i + 1, d :: ds, hlt, hB => by
      have hd : d < B := hlt d List.mem_cons_self
      have hds : ∀ x ∈ ds, x < B := fun x hx => hlt x (List.mem_cons_of_mem d hx)
      have hdiv1 : (d + B * packNat B ds) / B = packNat B ds := by
        rw [Nat.mul_comm B, Nat.add_mul_div_right _ _ hB, Nat.div_eq_zero_iff.mpr (Or.inr hd),
          Nat.zero_add]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, packNat, hdiv1]
      exact packNat_div_pow_mod i ds hds hB

def unp1DStep (base : Nat) (ih : BSUnp1DSt) : BSUnp1DSt :=
  match ih with
  | BSUnp1DSt.mk nP nN acc =>
      match bsForceNatOpt (Nat.div nP base), bsForceNatOpt (Nat.mod nP base),
            bsForceNatOpt (Nat.div nN base), bsForceNatOpt (Nat.mod nN base) with
      | some hiP, some loP, some hiN, some loN =>
          match Nat.ble loN loP with
          | true =>
              match bsMkPos (Nat.sub loP loN) with
              | .pos v => BSUnp1DSt.mk hiP hiN (bsConsStrict (.pos v) acc)
              | .neg v => BSUnp1DSt.mk hiP hiN (bsConsStrict (.neg v) acc)
          | false =>
              match bsMkNeg (Nat.sub loN loP) with
              | .pos v => BSUnp1DSt.mk hiP hiN (bsConsStrict (.pos v) acc)
              | .neg v => BSUnp1DSt.mk hiP hiN (bsConsStrict (.neg v) acc)
      | _, _, _, _ => BSUnp1DSt.mk 0 0 []

lemma unp1DStep_spec (B : Nat) (s : BSUnp1DSt) :
    ∃ v : BSInt,
      unp1DStep B s = BSUnp1DSt.mk (s.pP / B) (s.pN / B) (v :: s.acc) ∧
      toIntBS v = ((s.pP % B : ℕ) : ℤ) - ((s.pN % B : ℕ) : ℤ) := by
  rcases s with ⟨nP, nN, acc⟩
  dsimp [unp1DStep]
  by_cases hle : nN % B ≤ nP % B
  · have hbt : Nat.ble (Nat.mod nN B) (Nat.mod nP B) = true := Nat.ble_eq.mpr hle
    rw [hbt, bsConsStrict_eq]
    refine ⟨.pos (nP % B - nN % B), rfl, ?_⟩
    simp; omega
  · have hbf : Nat.ble (Nat.mod nN B) (Nat.mod nP B) = false :=
      Bool.eq_false_iff.mpr (fun hc => hle (Nat.ble_eq.mp hc))
    rw [hbf]
    cases hneg : bsMkNeg (Nat.sub (Nat.mod nN B) (Nat.mod nP B)) with
    | pos w =>
        dsimp only
        rw [bsConsStrict_eq]
        refine ⟨.pos w, rfl, ?_⟩
        have hv := toIntBS_bsMkNeg (nN % B - nP % B)
        change toIntBS (bsMkNeg (Nat.sub (Nat.mod nN B) (Nat.mod nP B))) = _ at hv
        rw [hneg] at hv; rw [hv]; omega
    | neg w =>
        dsimp only
        rw [bsConsStrict_eq]
        refine ⟨.neg w, rfl, ?_⟩
        have hv := toIntBS_bsMkNeg (nN % B - nP % B)
        change toIntBS (bsMkNeg (Nat.sub (Nat.mod nN B) (Nat.mod nP B))) = _ at hv
        rw [hneg] at hv; rw [hv]; omega

def unp1DRec (base k0 nP0 nN0 : Nat) : BSUnp1DSt :=
  @Nat.rec (fun _ => BSUnp1DSt) (BSUnp1DSt.mk nP0 nN0 []) (fun _ ih => unp1DStep base ih) k0

lemma unp1DRec_spec (B nP0 nN0 : Nat) :
    ∀ (k : Nat),
      (unp1DRec B k nP0 nN0).pP = nP0 / B ^ k ∧
      (unp1DRec B k nP0 nN0).pN = nN0 / B ^ k ∧
      ((unp1DRec B k nP0 nN0).acc.reverse).map toIntBS =
        (List.range k).map (fun i =>
          (((nP0 / B ^ i) % B : ℕ) : ℤ) - (((nN0 / B ^ i) % B : ℕ) : ℤ))
  | 0 => ⟨by simp [unp1DRec], by simp [unp1DRec], rfl⟩
  | k + 1 => by
      rcases unp1DRec_spec B nP0 nN0 k with ⟨hpP, hpN, hacc⟩
      rcases unp1DStep_spec B (unp1DRec B k nP0 nN0) with ⟨v, hst1, hv⟩
      change (unp1DStep B (unp1DRec B k nP0 nN0)).pP = _ ∧
             (unp1DStep B (unp1DRec B k nP0 nN0)).pN = _ ∧
             ((unp1DStep B (unp1DRec B k nP0 nN0)).acc.reverse).map toIntBS = _
      rw [hst1]
      dsimp only
      refine ⟨by rw [hpP, Nat.div_div_eq_div_mul, ← pow_succ],
              by rw [hpN, Nat.div_div_eq_div_mul, ← pow_succ], ?_⟩
      rw [List.reverse_cons, List.map_append, hacc, List.range_succ, List.map_append,
        List.map_singleton, List.map_singleton, hv, hpP, hpN]

lemma bsUnpack1DFast_map (B k nP0 nN0 : Nat) :
    (bsUnpack1DFast B k nP0 nN0).map toIntBS =
      (List.range k).map (fun i =>
        (((nP0 / B ^ i) % B : ℕ) : ℤ) - (((nN0 / B ^ i) % B : ℕ) : ℤ)) := by
  unfold bsUnpack1DFast
  change (bsRevPlain (unp1DRec B k nP0 nN0).acc []).map toIntBS = _
  rw [bsRevPlain_eq, List.append_nil]
  exact (unp1DRec_spec B nP0 nN0 k).2.2

lemma mod_pow16_div_mod {B j : ℕ} (hj : j < 16) (n : ℕ) :
    ((n % B ^ 16) / B ^ j) % B = (n / B ^ j) % B := by
  by_cases hB : B = 0
  · subst hB
    have h16 : (0 : ℕ) ^ 16 = 0 := by norm_num
    rw [h16]; cases j <;> simp [Nat.mod_zero]
  · have h16 : 16 = j + 1 + (15 - j) := by omega
    have hpow : B ^ 16 = B ^ j * (B * B ^ (15 - j)) := by
      rw [h16, pow_add, pow_add, pow_one, mul_assoc]
    have hdecomp := (Nat.div_add_mod n (B ^ 16)).symm
    conv_rhs => rw [hdecomp, hpow]
    have hmul : B ^ j * (B * B ^ (15 - j)) * (n / (B ^ j * (B * B ^ (15 - j)))) +
        n % (B ^ j * (B * B ^ (15 - j))) =
        n % (B ^ j * (B * B ^ (15 - j))) +
          ((B * B ^ (15 - j)) * (n / (B ^ j * (B * B ^ (15 - j))))) * B ^ j := by ring
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (pow_ne_zero j hB))]
    have hmod_mul : (B * B ^ (15 - j)) * (n / (B ^ j * (B * B ^ (15 - j)))) =
        B * (B ^ (15 - j) * (n / (B ^ j * (B * B ^ (15 - j))))) := by ring
    rw [hmod_mul, Nat.add_mul_mod_self_left, ← hpow]

def unpBlk16Step (b1 b16 : Nat) (ih : BSUnpBlk16St) : BSUnpBlk16St :=
  match ih with
  | BSUnpBlk16St.mk rem nP nN acc =>
      match Nat.beq rem 0 with
      | true => BSUnpBlk16St.mk 0 0 0 acc
      | false =>
          let take := if Nat.ble rem 16 then rem else 16
          match bsForceNatOpt (Nat.sub rem take),
                bsForceNatOpt (Nat.div nP b16), bsForceNatOpt (Nat.mod nP b16),
                bsForceNatOpt (Nat.div nN b16), bsForceNatOpt (Nat.mod nN b16) with
          | some rem', some hiP, some loP, some hiN, some loN =>
              let chunk := bsUnpack1DFast b1 take loP loN
              BSUnpBlk16St.mk rem' hiP hiN (bsRevStrict chunk acc)
          | _, _, _, _, _ => BSUnpBlk16St.mk 0 0 0 []

lemma unpBlk16Step_zero (b1 b16 : Nat) (s : BSUnpBlk16St) (hr0 : s.rem = 0) :
    unpBlk16Step b1 b16 s = BSUnpBlk16St.mk 0 0 0 s.acc := by
  rcases s with ⟨rem, nP, nN, acc⟩
  try dsimp only at hr0; subst hr0; rfl

lemma unpBlk16Step_pos (b1 b16 : Nat) (s : BSUnpBlk16St) (hr0 : s.rem ≠ 0) :
    let take := if Nat.ble s.rem 16 then s.rem else 16
    unpBlk16Step b1 b16 s =
      BSUnpBlk16St.mk (s.rem - take) (s.pP / b16) (s.pN / b16)
        (bsRevStrict (bsUnpack1DFast b1 take (s.pP % b16) (s.pN % b16)) s.acc) := by
  rcases s with ⟨rem, nP, nN, acc⟩
  try dsimp only at hr0 ⊢
  have hbf : Nat.beq rem 0 = false := Bool.eq_false_iff.mpr (fun hc => hr0 (Nat.beq_eq.mp hc))
  dsimp [unpBlk16Step]
  rw [hbf]; rfl

def unpBlk16Rec (b1 b16 k0 nP0 nN0 nBlk : Nat) : BSUnpBlk16St :=
  @Nat.rec (fun _ => BSUnpBlk16St) (BSUnpBlk16St.mk k0 nP0 nN0 [])
    (fun _ ih => unpBlk16Step b1 b16 ih) nBlk

lemma range_add_map {a b : ℕ} {α : Type} (f : ℕ → α) :
    (List.range (a + b)).map f = (List.range a).map f ++ (List.range b).map (fun j => f (a + j)) := by
  rw [List.range_add, List.map_append, List.map_map]; rfl

lemma unpBlk16Rec_spec (B k0 nP0 nN0 : Nat) :
    ∀ (b : Nat),
      let st := unpBlk16Rec B (B ^ 16) k0 nP0 nN0 b
      let done := min k0 (16 * b)
      st.rem = k0 - done ∧
      (st.rem > 0 → st.pP = nP0 / B ^ done ∧ st.pN = nN0 / B ^ done) ∧
      (st.acc.reverse).map toIntBS =
        (List.range done).map (fun i =>
          (((nP0 / B ^ i) % B : ℕ) : ℤ) - (((nN0 / B ^ i) % B : ℕ) : ℤ))
  | 0 => by
      dsimp [unpBlk16Rec]
      have hm0 : min k0 0 = 0 := Nat.min_eq_right (Nat.zero_le k0)
      rw [hm0]
      exact ⟨by omega, fun _ => ⟨by simp, by simp⟩, rfl⟩
  | b + 1 => by
      rcases unpBlk16Rec_spec B k0 nP0 nN0 b with ⟨hrem, hpPN, hacc⟩
      dsimp only
      set st := unpBlk16Rec B (B ^ 16) k0 nP0 nN0 b
      set done := min k0 (16 * b)
      change (unpBlk16Step B (B ^ 16) st).rem = k0 - min k0 (16 * (b + 1)) ∧
        ((unpBlk16Step B (B ^ 16) st).rem > 0 →
          (unpBlk16Step B (B ^ 16) st).pP = nP0 / B ^ min k0 (16 * (b + 1)) ∧
          (unpBlk16Step B (B ^ 16) st).pN = nN0 / B ^ min k0 (16 * (b + 1))) ∧
        ((unpBlk16Step B (B ^ 16) st).acc.reverse).map toIntBS =
          (List.range (min k0 (16 * (b + 1)))).map (fun i =>
            (((nP0 / B ^ i) % B : ℕ) : ℤ) - (((nN0 / B ^ i) % B : ℕ) : ℤ))
      by_cases hr0 : st.rem = 0
      · have hnext_done : min k0 (16 * (b + 1)) = done := by omega
        rw [unpBlk16Step_zero B (B ^ 16) st hr0, hnext_done]
        exact ⟨by dsimp; omega, fun h => by dsimp at h; omega, hacc⟩
      · have hr_pos : st.rem > 0 := Nat.pos_of_ne_zero hr0
        rcases hpPN hr_pos with ⟨hpP, hpN⟩
        set take := if Nat.ble st.rem 16 then st.rem else 16
        have htake_val : take = min st.rem 16 := by
          dsimp [take]
          by_cases hle : st.rem ≤ 16
          · rw [Nat.ble_eq.mpr hle]; simp [Nat.min_eq_left hle]
          · have hbf : Nat.ble st.rem 16 = false :=
              Bool.eq_false_iff.mpr (fun hc => hle (Nat.ble_eq.mp hc))
            rw [hbf]; simp; omega
        have hnext_done : min k0 (16 * (b + 1)) = done + take := by omega
        rw [unpBlk16Step_pos B (B ^ 16) st hr0, hnext_done]
        dsimp only
        refine ⟨by omega, fun hrem_nxt => ?_, ?_⟩
        · have htake16 : take = 16 := by omega
          rw [htake16, hpP, hpN, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add]
          exact ⟨rfl, rfl⟩
        · rw [bsRevStrict_eq, List.reverse_append, List.reverse_reverse, List.map_append,
            hacc, range_add_map, bsUnpack1DFast_map]
          refine congrArg (List.map _ (List.range done) ++ ·) ?_
          refine List.map_congr_left fun j hj => ?_
          have hj_lt : j < 16 := by have := List.mem_range.mp hj; omega
          rw [mod_pow16_div_mod hj_lt, mod_pow16_div_mod hj_lt, hpP, hpN,
            Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add]

lemma bsUnpack1DBlock16_map (B k nP0 nN0 : Nat) :
    (bsUnpack1DBlock16 B (B ^ 16) k nP0 nN0).map toIntBS =
      (bsUnpack1DFast B k nP0 nN0).map toIntBS := by
  unfold bsUnpack1DBlock16
  by_cases hle : k ≤ 16
  · rw [Nat.ble_eq.mpr hle]; simp
  · have hbf : Nat.ble k 16 = false := Bool.eq_false_iff.mpr (fun hc => hle (Nat.ble_eq.mp hc))
    rw [hbf]
    change (bsRevPlain (unpBlk16Rec B (B ^ 16) k nP0 nN0 (bsCeilDiv k 16)).acc []).map toIntBS = _
    rw [bsRevPlain_eq, List.append_nil]
    have hspec := (unpBlk16Rec_spec B k nP0 nN0 (bsCeilDiv k 16)).2.2
    have hmin : min k (16 * bsCeilDiv k 16) = k := by
      rw [bsCeilDiv_eq]; unfold ceilDivNat; omega
    rw [hmin] at hspec
    rw [hspec, bsUnpack1DFast_map]

lemma range_map_getD_eq_padTakeZ :
    ∀ (k : ℕ) (zs : List ℤ), (List.range k).map (fun i => zs.getD i 0) = padTakeZ k zs
  | 0, _ => rfl
  | k + 1, [] => by
      dsimp [padTakeZ]
      rw [← range_map_getD_eq_padTakeZ k []]
      simp [List.replicate_succ]
  | k + 1, z :: zs => by
      dsimp [padTakeZ]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg (z :: ·) ?_
      rw [← range_map_getD_eq_padTakeZ k zs]
      rfl

lemma PackedVec.unpackFast {B : ℕ} {zs : List ℤ} {P N sP sN : ℕ}
    (h : PackedVec B zs P N sP sN) (hsP : sP < B) (hsN : sN < B) (k : ℕ) :
    (bsUnpack1DFast B k P N).map toIntBS = padTakeZ k zs := by
  have hB : 0 < B := Nat.zero_lt_of_lt hsP
  rcases h with ⟨dsP, dsN, rfl, rfl, hbP, hbN, hdiff⟩
  rw [bsUnpack1DFast_map, ← range_map_getD_eq_padTakeZ k zs]
  refine List.map_congr_left fun i _ => ?_
  rw [packNat_div_pow_mod i dsP (fun x hx => Nat.lt_of_le_of_lt (hbP x hx) hsP) hB,
      packNat_div_pow_mod i dsN (fun x hx => Nat.lt_of_le_of_lt (hbN x hx) hsN) hB,
      hdiff i]

/-! ### `ValidSplit`, `bsMkSaltUnit` & `bsUnpackPowSalted` (Zero Concrete Reduction!) -/

def ValidSplit (B : ℕ) (s : BSSplit208) : Prop :=
  s.b1 = B ∧ s.b16 = B ^ 16 ∧
  ∃ dsSalt : List ℕ, s.salt = packNat B dsSalt ∧ ∀ x ∈ dsSalt, x ≤ 1073741789

local elab "kernel_rfl_lhs" e:term : term => do
  let lhs ← Lean.Elab.Term.elabTerm e none
  Lean.Meta.mkAppM ``Eq.refl #[lhs]

def bsSaltDigits (n : Nat) : List Nat :=
  (List.range n).map fun idx => (((1103515245 * (idx + 1) + 12345) % 1073741789) + 1)

def bsPackRev (B : Nat) (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => Nat.add (Nat.mul acc B) d) 0

lemma bsPackRev_foldl_eq (B : ℕ) :
    ∀ (ds : List ℕ) (dsAcc : List ℕ),
      ds.foldl (fun acc d => Nat.add (Nat.mul acc B) d) (packNat B dsAcc) =
        packNat B (ds.reverse ++ dsAcc)
  | [], dsAcc => by simp
  | d :: ds, dsAcc => by
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have hstep : Nat.add (Nat.mul (packNat B dsAcc) B) d = packNat B (d :: dsAcc) := by
        change packNat B dsAcc * B + d = d + B * packNat B dsAcc; ring
      rw [hstep]
      exact bsPackRev_foldl_eq B ds (d :: dsAcc)

lemma bsPackRev_eq_packNat (B : ℕ) (ds : List ℕ) :
    bsPackRev B ds = packNat B ds.reverse := by
  simpa [bsPackRev, packNat] using bsPackRev_foldl_eq B ds []

lemma bsSaltDigits_le (n : ℕ) :
    ∀ x ∈ bsSaltDigits n, x ≤ 1073741789 := by
  intro x hx
  simp only [bsSaltDigits, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨idx, _, rfl⟩
  exact Nat.lt_iff_add_one_le.mp (Nat.mod_lt _ (by norm_num))

class HasValidSalt (B maxSalt : ℕ) : Prop where
  eq_packRev : bsMkSaltUnit B maxSalt = bsPackRev B (bsSaltDigits maxSalt)

instance : HasValidSalt bsP2_112 256 := ⟨by decide +kernel⟩
instance : HasValidSalt bsP2_208 256 := ⟨by decide +kernel⟩
instance : HasValidSalt bsP2_208 56  := ⟨by decide +kernel⟩
instance : HasValidSalt bsP2_208 80  := ⟨by decide +kernel⟩
instance : HasValidSalt (bsFastPow2 384)  192 := ⟨by decide +kernel⟩
instance : HasValidSalt (bsFastPow2 480)  192 := ⟨by decide +kernel⟩
instance : HasValidSalt (bsFastPow2 576)  192 := ⟨by decide +kernel⟩
instance : HasValidSalt (bsFastPow2 577)  192 := ⟨by decide +kernel⟩
instance : HasValidSalt (bsFastPow2 832)  192 := ⟨by decide +kernel⟩
instance : HasValidSalt (bsFastPow2 928)  192 := ⟨by decide +kernel⟩
instance : HasValidSalt (bsFastPow2 1120) 192 := ⟨by decide +kernel⟩
instance : HasValidSalt (bsFastPow2 1408) 192 := ⟨by decide +kernel⟩
instance : HasValidSalt (bsFastPow2 1728) 192 := ⟨by decide +kernel⟩

lemma bsMkSaltUnit_packed (B maxSalt : ℕ) [h : HasValidSalt B maxSalt] :
    ∃ dsSalt : List ℕ, bsMkSaltUnit B maxSalt = packNat B dsSalt ∧
      ∀ x ∈ dsSalt, x ≤ 1073741789 := by
  refine ⟨(bsSaltDigits maxSalt).reverse, ?_, ?_⟩
  · exact h.eq_packRev.trans (bsPackRev_eq_packNat B (bsSaltDigits maxSalt))
  · intro x hx
    exact bsSaltDigits_le maxSalt x (List.mem_reverse.mp hx)

lemma bsMkSplitPowCapOpt_eq (B maxSalt : ℕ) :
    bsMkSplitPowCapOpt B maxSalt =
      some (BSSplit208.mk B (B ^ 16) maxSalt (bsMkSaltUnit B maxSalt)) := rfl

lemma exists_bsMkSplitPowCapOpt (B maxSalt : ℕ) [HasValidSalt B maxSalt] :
    ∃ s : BSSplit208, bsMkSplitPowCapOpt B maxSalt = some s ∧ ValidSplit B s :=
  ⟨_, bsMkSplitPowCapOpt_eq B maxSalt, ⟨rfl, rfl, bsMkSaltUnit_packed B maxSalt⟩⟩

lemma exists_bsMkSplitPowOpt (B : ℕ) [HasValidSalt B 192] :
    ∃ s : BSSplit208, bsMkSplitPowOpt B = some s ∧ ValidSplit B s :=
  exists_bsMkSplitPowCapOpt B 192

lemma validSplit_of_mkSplitPowCapOpt {B maxSalt : ℕ} [HasValidSalt B maxSalt] {s : BSSplit208}
    (hs : bsMkSplitPowCapOpt B maxSalt = some s) : ValidSplit B s := by
  rcases exists_bsMkSplitPowCapOpt B maxSalt with ⟨s', hs', hval⟩
  have heq : some s' = some s := hs'.symm.trans hs
  cases heq
  exact hval

lemma validSplit_of_mkSplitPowOpt {B : ℕ} [HasValidSalt B 192] {s : BSSplit208}
    (hs : bsMkSplitPowOpt B = some s) : ValidSplit B s :=
  validSplit_of_mkSplitPowCapOpt hs

theorem PackedVec.unpackPowSalted {B : ℕ} {s : BSSplit208} (hs : ValidSplit B s)
    {zs : List ℤ} {P N sP sN : ℕ}
    (h : PackedVec B zs P N sP sN) (hsP : sP < B) (hsN : sN < B)
    (canSalt : Bool) (seed k : ℕ)
    (hSalt : canSalt = true → sP + bsP2_64 < B ∧ sN + bsP2_64 < B ∧ seed ≤ 1073741790) :
    (bsUnpackPowSalted s canSalt seed k P N).map toIntBS = padTakeZ k zs := by
  rcases s with ⟨b1, b16, maxSalt, salt⟩
  rcases hs with ⟨hb1, hb16, dsSalt, hSaltPack, hSaltDig⟩
  try dsimp only at hb1 hb16 hSaltPack
  subst hb1; subst hb16
  unfold bsUnpackPowSalted
  dsimp only [bsForceNatOpt_eq, fOptBind_some]
  by_cases hc : (canSalt && Nat.ble k maxSalt) = true
  · rw [hc]; simp only [↓reduceIte]
    rw [bsUnpack1DBlock16_map]
    have hcs : canSalt = true := (Bool.and_eq_true _ _).mp hc |>.1
    rcases hSalt hcs with ⟨hsP64, hsN64, hseed⟩
    have hZeroSalt : PackedVec b1 [] salt salt 1073741789 1073741789 := by
      refine ⟨dsSalt, dsSalt, hSaltPack, hSaltPack, hSaltDig, hSaltDig, fun i => ?_⟩
      have : ([] : List ℤ).getD i 0 = 0 := by cases i <;> rfl
      rw [this, sub_self]
    have hMasked := h.addMulPos hZeroSalt seed
    have hnil_scale : chebScaleZ (seed : ℤ) [] = [] := rfl
    have hnil_add : chebAddZ zs [] = zs := by cases zs <;> rfl
    rw [hnil_scale, hnil_add] at hMasked
    have hbound : seed * 1073741789 ≤ bsP2_64 := by
      rw [bsP2_64_eq]
      calc seed * 1073741789 ≤ 1073741790 * 1073741789 := Nat.mul_le_mul_right _ hseed
        _ ≤ 2 ^ 64 := by norm_num
    exact hMasked.unpackFast (by omega) (by omega) k
  · have hcf : (canSalt && Nat.ble k maxSalt) = false := Bool.eq_false_iff.mpr hc
    rw [hcf]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bsUnpack1DBlock16_map]
    exact h.unpackFast hsP hsN k

/-! ### `bsSplitPosNegRev` and `bsChebMul` -/

lemma bsSplitPosNegAux_spec :
    ∀ (zs : List BSInt) (accP accN : List Nat) (sP sN : Nat),
      sListSumNat accP = sP →
      sListSumNat accN = sN →
      let res := bsSplitPosNegAux zs accP accN sP sN
      res.1 = (zs.map (fun z => match z with | .pos n => n | .neg _ => 0)).reverse ++ accP ∧
      res.2.1 = (zs.map (fun z => match z with | .pos _ => 0 | .neg n => n)).reverse ++ accN ∧
      res.2.2.1 = sListSumNat res.1 ∧
      res.2.2.2 = sListSumNat res.2.1 ∧
      res.2.2.1 + res.2.2.2 = sP + sN + bsL1 zs
  | [], accP, accN, sP, sN, hsP, hsN =>
      ⟨rfl, rfl, hsP.symm, hsN.symm, by simp [bsSplitPosNegAux, bsL1_eq, chebL1Nat]⟩
  | .pos n :: zs, accP, accN, sP, sN, hsP, hsN => by
      have hstep : bsSplitPosNegAux (.pos n :: zs) accP accN sP sN =
          bsSplitPosNegAux zs (n :: accP) (0 :: accN) (sP + n) sN := rfl
      dsimp only; rw [hstep]
      rcases bsSplitPosNegAux_spec zs (n :: accP) (0 :: accN) (sP + n) sN
        (by simp [sListSumNat, hsP]; omega) (by simp [sListSumNat, hsN]) with
        ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ?_, h3, h4, ?_⟩
      · rw [h1, List.map_cons, List.reverse_cons, List.append_assoc]; rfl
      · rw [h2, List.map_cons, List.reverse_cons, List.append_assoc]; rfl
      · rw [h5]; simp [bsL1_eq, chebL1Nat]; omega
  | .neg n :: zs, accP, accN, sP, sN, hsP, hsN => by
      have hstep : bsSplitPosNegAux (.neg n :: zs) accP accN sP sN =
          bsSplitPosNegAux zs (0 :: accP) (n :: accN) sP (sN + n) := rfl
      dsimp only; rw [hstep]
      rcases bsSplitPosNegAux_spec zs (0 :: accP) (n :: accN) sP (sN + n)
        (by simp [sListSumNat, hsP]) (by simp [sListSumNat, hsN]; omega) with
        ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ?_, h3, h4, ?_⟩
      · rw [h1, List.map_cons, List.reverse_cons, List.append_assoc]; rfl
      · rw [h2, List.map_cons, List.reverse_cons, List.append_assoc]; rfl
      · rw [h5]; simp [bsL1_eq, chebL1Nat, toIntBS_neg]; omega

lemma sListSumNat_reverse :
    ∀ (xs : List Nat), sListSumNat xs.reverse = sListSumNat xs
  | [] => rfl
  | x :: xs => by
      have happ : ∀ a b : List Nat, sListSumNat (a ++ b) = sListSumNat a + sListSumNat b := by
        intro a; induction a with
        | nil => intro b; simp [sListSumNat]
        | cons h t ih => intro b; simp [sListSumNat, ih]; omega
      rw [List.reverse_cons, happ, sListSumNat_reverse xs]; simp [sListSumNat]; omega

lemma bsSplitPosNegRev_packed (B : ℕ) (cs : List BSInt) :
    let (revP, revN, sP, sN) := bsSplitPosNegRev cs
    sP + sN = bsL1 cs ∧
    PackedVecSum B (cs.map toIntBS)
      (bsPack1DPure B revP 0) (bsPack1DPure B revN 0) sP sN ∧
    PackedVecSum B (cs.map toIntBS).reverse
      (bsPack1DPure B (bsRevPlain revP []) 0) (bsPack1DPure B (bsRevPlain revN []) 0) sP sN := by
  unfold bsSplitPosNegRev
  have hspec := bsSplitPosNegAux_spec cs [] [] 0 0 rfl rfl
  try dsimp only at hspec
  rcases hsp : bsSplitPosNegAux cs [] [] 0 0 with ⟨revP, revN, sP, sN⟩
  rw [hsp] at hspec
  rcases hspec with ⟨h1, h2, h3, h4, h5⟩
  try dsimp only at h1 h2 h3 h4 h5 ⊢
  have h1' : revP.reverse = cs.map (fun z => match z with | .pos n => n | .neg _ => 0) := by
    rw [h1, List.append_nil, List.reverse_reverse]
  have h2' : revN.reverse = cs.map (fun z => match z with | .pos _ => 0 | .neg n => n) := by
    rw [h2, List.append_nil, List.reverse_reverse]
  have hdiff_fwd : ∀ (xs : List BSInt) (i : ℕ),
      ((((xs.map (fun z => match z with | .pos n => n | .neg _ => 0)).getD i 0 : ℕ) : ℤ) -
       (((xs.map (fun z => match z with | .pos _ => 0 | .neg n => n)).getD i 0 : ℕ) : ℤ)) =
      (xs.map toIntBS).getD i 0 := by
    intro xs; induction xs with
    | nil => intro i; cases i <;> rfl
    | cons x tl ih =>
        intro i; cases i with
        | zero => cases x with | pos n => simp | neg n => simp [toIntBS_neg]
        | succ j => exact ih j
  refine ⟨by omega, ?_, ?_⟩
  · refine ⟨revP.reverse, revN.reverse, bsPack1DPure_zero_eq B revP,
      bsPack1DPure_zero_eq B revN,
      by rw [sListSumNat_reverse, h3], by rw [sListSumNat_reverse, h4], fun i => ?_⟩
    rw [h1', h2']; exact hdiff_fwd cs i
  · rw [bsRevPlain_eq, List.append_nil, bsRevPlain_eq, List.append_nil]
    refine ⟨revP, revN, ?_, ?_, by rw [h3], by rw [h4], fun i => ?_⟩
    · rw [bsPack1DPure_zero_eq, List.reverse_reverse]
    · rw [bsPack1DPure_zero_eq, List.reverse_reverse]
    · have h1r : revP = (cs.reverse).map (fun z => match z with | .pos n => n | .neg _ => 0) := by
        rw [h1, List.append_nil, List.map_reverse]
      have h2r : revN = (cs.reverse).map (fun z => match z with | .pos _ => 0 | .neg n => n) := by
        rw [h2, List.append_nil, List.map_reverse]
      rw [h1r, h2r, ← List.map_reverse]; exact hdiff_fwd cs.reverse i

run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← Lean.getEnv
  let val := (env.find? ``bsChebMulWithSplit).get!.value!
  let (fn, ty) ←
    Lean.Meta.withLocalDeclD `B (Lean.mkConst ``Nat) fun fB =>
    Lean.Meta.withLocalDeclD `P64 (Lean.mkConst ``Nat) fun fP64 => do
      let valGen := val.replace fun sub =>
        if sub.isConstOf ``bsP2_208 then some fB
        else if sub.isConstOf ``bsP2_64 then some fP64
        else none
      let fn ← Lean.Meta.mkLambdaFVars #[fB, fP64] valGen
      let ty ← Lean.Meta.inferType fn
      pure (fn, ty)
  Lean.addDecl (.defnDecl {
    name := `TruthMines.UnconditionalPrimeGaps.chebMulWithSplitGen
    levelParams := []
    type := ty
    value := fn
    hints := .regular 1000000
    safety := .safe
  })

lemma bsChebMulWithSplit_eq_gen :
    @bsChebMulWithSplit = chebMulWithSplitGen bsP2_208 bsP2_64 :=
  kernel_rfl_lhs (@bsChebMulWithSplit)

theorem evalChebZ_chebMulWithSplitGen {B P64 : ℕ} (hP64 : bsP2_64 ≤ P64)
    {s : BSSplit208} (hs : ValidSplit B s)
    (as bs : List BSInt) (z : ℝ) :
    evalChebZ ((chebMulWithSplitGen B P64 s as bs).map toIntBS) z =
      2 * (evalChebZ (as.map toIntBS) z * evalChebZ (bs.map toIntBS) z) := by
  rcases as with _ | ⟨a0, asTail⟩
  · dsimp only [chebMulWithSplitGen]; simp [evalChebZ]
  rcases bs with _ | ⟨b0, bsTail⟩
  · cases asTail <;> (dsimp only [chebMulWithSplitGen]; simp [evalChebZ])
  cases asTail with
  | nil =>
      dsimp only [chebMulWithSplitGen]
      by_cases ha : bsIsZero a0 = true
      · rw [ha]
        have haz : toIntBS a0 = 0 := (bsIsZero_eq_true_iff a0).mp ha
        simp [evalChebZ, evalChebAux, haz]
      · have haf : bsIsZero a0 = false := Bool.eq_false_iff.mpr ha
        rw [haf, evalChebZ_bsTrimZeros, bsVecScale_map, evalChebZ_chebScaleZ]
        simp [evalChebZ, evalChebAux, chebT]; ring
  | cons a1 asRest =>
      cases bsTail with
      | nil =>
          dsimp only [chebMulWithSplitGen]
          by_cases hb : bsIsZero b0 = true
          · rw [hb]
            have hbz : toIntBS b0 = 0 := (bsIsZero_eq_true_iff b0).mp hb
            simp [evalChebZ, evalChebAux, hbz]
          · have hbf : bsIsZero b0 = false := Bool.eq_false_iff.mpr hb
            rw [hbf, evalChebZ_bsTrimZeros, bsVecScale_map, evalChebZ_chebScaleZ]
            simp [evalChebZ, evalChebAux, chebT]; ring
      | cons b1 bsRest =>
          let aList := a0 :: a1 :: asRest
          let bList := b0 :: b1 :: bsRest
          change evalChebZ ((chebMulWithSplitGen B P64 s aList bList).map toIntBS) z = _
          dsimp only [chebMulWithSplitGen]
          by_cases hmn : (Nat.ble aList.length 4 || Nat.ble bList.length 4) = true
          · rw [hmn, evalChebZ_bsChebMulAux]
            change 0 + 2 * (evalChebZ (aList.map toIntBS) z * evalChebZ (bList.map toIntBS) z) = _
            exact zero_add _
          · have hmnf : (Nat.ble aList.length 4 || Nat.ble bList.length 4) = false :=
              Bool.eq_false_iff.mpr hmn
            rw [hmnf]
            rcases hspA : bsSplitPosNegRev aList with ⟨revAP, revAN, sAP, sAN⟩
            rcases hspB : bsSplitPosNegRev bList with ⟨revBP, revBN, sBP, sBN⟩
            have hA := bsSplitPosNegRev_packed B aList
            have hB := bsSplitPosNegRev_packed B bList
            rw [hspA] at hA; rw [hspB] at hB
            dsimp only [aList, bList]
            dsimp only at hA hB
            by_cases hs0 : (Nat.beq (Nat.add sAP sAN) 0 || Nat.beq (Nat.add sBP sBN) 0) = true
            · rw [hs0]
              have hl0 : chebL1Nat (aList.map toIntBS) = 0 ∨ chebL1Nat (bList.map toIntBS) = 0 := by
                rcases Bool.or_eq_true_iff.mp hs0 with h1 | h2
                · left; have := Nat.beq_eq.mp h1; rw [← bsL1_eq, ← hA.1]; exact this
                · right; have := Nat.beq_eq.mp h2; rw [← bsL1_eq, ← hB.1]; exact this
              have hev0 : ∀ xs : List ℤ, chebL1Nat xs = 0 → evalChebZ xs z = 0 := by
                intro xs; unfold evalChebZ
                have : ∀ ys k, chebL1Nat ys = 0 → evalChebAux k ys z = 0 := by
                  intro ys; induction ys with
                  | nil => intros; rfl
                  | cons y yt ih =>
                      intro k hy; dsimp [chebL1Nat] at hy
                      have hy0 : y = 0 := Int.natAbs_eq_zero.mp (by omega)
                      simp [evalChebAux, hy0, ih (k + 1) (by omega)]
                exact this xs 0
              rcases hl0 with h1 | h2
              · rw [show (a0 :: a1 :: asRest) = aList from rfl, hev0 _ h1]; simp [evalChebZ]
              · rw [show (b0 :: b1 :: bsRest) = bList from rfl, hev0 _ h2]; simp [evalChebZ]
            · have hs0f : (Nat.beq (Nat.add sAP sAN) 0 || Nat.beq (Nat.add sBP sBN) 0) = false :=
                Bool.eq_false_iff.mpr hs0
              rw [hs0f]
              set sAB := Nat.mul (Nat.add sAP sAN) (Nat.add sBP sBN)
              by_cases hlt : Nat.blt sAB B = true
              · rw [hlt]
                rw [show (a0 :: a1 :: asRest) = aList from rfl,
                    show (b0 :: b1 :: bsRest) = bList from rfl]
                simp only [bsForceNatOpt_eq, fOptBind_some]
                have hsAB_lt : sAB < B := Nat.ble_eq.mp hlt
                have hCauchy := hA.2.1.cauchyMul hB.2.1 |>.toPackedVec
                have hCross  := hA.2.1.cauchyMul hB.2.2 |>.toPackedVec
                have hle1 : sAP * sBP + sAN * sBN ≤ sAB := by
                  change sAP * sBP + sAN * sBN ≤ (sAP + sAN) * (sBP + sBN); nlinarith
                have hle2 : sAP * sBN + sAN * sBP ≤ sAB := by
                  change sAP * sBN + sAN * sBP ≤ (sAP + sAN) * (sBP + sBN); nlinarith
                set seed1 := bsMixSeed (sAP + sAN) (sBP + sBN)
                have hseed1 : seed1 ≤ 1073741789 := bsMixSeed_le _ _
                generalize hcs_eq : Nat.blt (Nat.add sAB P64) B = canSalt
                have hcan : canSalt = true → sAB + bsP2_64 < B := by
                  intro hc
                  have hc' : Nat.ble (Nat.succ (Nat.add sAB P64)) B = true :=
                    hcs_eq.trans hc
                  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hP64 sAB) (Nat.ble_eq.mp hc')
                set L := aList.length + bList.length - 1
                have hu1 := hCauchy.unpackPowSalted hs
                  (Nat.lt_of_le_of_lt hle1 hsAB_lt) (Nat.lt_of_le_of_lt hle2 hsAB_lt)
                  canSalt seed1 L (fun hc =>
                    ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right hle1 bsP2_64) (hcan hc),
                     Nat.lt_of_le_of_lt (Nat.add_le_add_right hle2 bsP2_64) (hcan hc),
                     Nat.le_trans hseed1 (Nat.le_succ 1073741789)⟩)
                have hu2 := hCross.unpackPowSalted hs
                  (Nat.lt_of_le_of_lt hle1 hsAB_lt) (Nat.lt_of_le_of_lt hle2 hsAB_lt)
                  canSalt (seed1 + 1) L (fun hc =>
                    ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right hle1 bsP2_64) (hcan hc),
                     Nat.lt_of_le_of_lt (Nat.add_le_add_right hle2 bsP2_64) (hcan hc),
                     Nat.succ_le_succ hseed1⟩)
                rw [evalChebZ_bsTrimZeros]
                simp only [bsVecAdd_map, bsListDrop_eq, bsListTake_eq,
                  List.map_cons, List.map_drop, toIntBS_pos]
                have hbsRevMap : ∀ xs : List BSInt, (bsRevPlain xs []).map toIntBS = (xs.map toIntBS).reverse := by
                  intro xs; rw [bsRevPlain_eq, List.append_nil, List.map_reverse]
                rw [hbsRevMap, List.map_take]
                simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
                dsimp only [L, seed1] at hu1 hu2
                rw [hu1, hu2]
                set aZ := aList.map toIntBS
                set bZ := bList.map toIntBS
                have hsc_l : ∀ c (l : List ℤ), (chebScaleZ c l).length = l.length := by
                  intro c l; induction l with | nil => rfl | cons _ _ ihl => simp [chebScaleZ, ihl]
                have had_l : ∀ (p q : List ℤ), (chebAddZ p q).length = max p.length q.length := by
                  intro p; induction p with
                  | nil => intro q; simp [chebAddZ]
                  | cons _ _ ihp => intro q; cases q <;> simp [chebAddZ, ihp]
                have hlen_pm : ∀ (u v : List ℤ), u ≠ [] → v ≠ [] →
                    (polyMulZ u v).length = u.length + v.length - 1 := by
                  intro u; induction u with
                  | nil => intro _ hu; exact absurd rfl hu
                  | cons x ut ih =>
                      intro v _ hv
                      have hv1 : 1 ≤ v.length := List.length_pos_iff_ne_nil.mpr hv
                      cases ut with
                      | nil =>
                          simp [polyMulZ, had_l, hsc_l]; omega
                      | cons x2 ut2 =>
                          have hrec := ih v (List.cons_ne_nil x2 ut2) hv
                          simp only [polyMulZ, had_l, hsc_l, List.length_cons] at hrec ⊢
                          omega
                have hpad_id : ∀ (k : ℕ) (xs : List ℤ), xs.length = k → padTakeZ k xs = xs := by
                  intro k; induction k with
                  | zero => intro xs h; cases xs <;> simp at h; rfl
                  | succ k' ih =>
                      intro xs h; cases xs with
                      | nil => simp at h
                      | cons x xt => dsimp [padTakeZ]; rw [ih xt (by simp at h; omega)]
                have ha_ne : aZ ≠ [] := by simp [aZ, aList]
                have hb_ne : bZ ≠ [] := by simp [bZ, bList]
                have hbr_ne : bZ.reverse ≠ [] := by simp [bZ, bList]
                have hL1 : (polyMulZ aZ bZ).length = L := by
                  rw [hlen_pm aZ bZ ha_ne hb_ne]; simp [aZ, bZ, L]
                have hL2 : (polyMulZ aZ bZ.reverse).length = L := by
                  rw [hlen_pm aZ bZ.reverse ha_ne hbr_ne]; simp [aZ, bZ, L]
                rw [hpad_id L _ hL1, hpad_id L _ hL2]
                have hfast := evalChebZ_fastChebMulK 0 0 aZ bZ z
                have haZ_cons : aZ = toIntBS a0 :: (a1 :: asRest).map toIntBS := rfl
                have hbZ_cons : bZ = toIntBS b0 :: (b1 :: bsRest).map toIntBS := rfl
                rw [haZ_cons, hbZ_cons] at hfast
                dsimp only [fastChebMulK] at hfast
                simp only [forceSList_eq, optBind_some, map_toIntS_normS, map_toIntS_sVecAdd,
                  List.map_drop, List.map_cons, List.map_reverse, List.map_take,
                  map_toIntS_fastPolyMulGuarded] at hfast
                have hb_len : (b0 :: b1 :: bsRest).length - 1 =
                    (toIntBS b0 :: toIntBS b1 :: bsRest.map toIntBS).length - 1 := by
                  simp
                dsimp only [bList]
                rw [hb_len]
                exact hfast
              · have hltf : Nat.blt sAB B = false := Bool.eq_false_iff.mpr hlt
                rw [hltf, evalChebZ_bsChebMulAux]
                change 0 + 2 * (evalChebZ ((a0 :: a1 :: asRest).map toIntBS) z *
                  evalChebZ ((b0 :: b1 :: bsRest).map toIntBS) z) = _
                exact zero_add _

attribute [irreducible] chebMulWithSplitGen

theorem evalChebZ_bsChebMulWithSplit {s : BSSplit208} (hs : ValidSplit bsP2_208 s)
    (as bs : List BSInt) (z : ℝ) :
    evalChebZ ((bsChebMulWithSplit s as bs).map toIntBS) z =
      2 * (evalChebZ (as.map toIntBS) z * evalChebZ (bs.map toIntBS) z) :=
  (congrArg (fun v : List BSInt => evalChebZ (v.map toIntBS) z)
    (congrFun (congrFun (congrFun bsChebMulWithSplit_eq_gen s) as) bs)).trans
    (evalChebZ_chebMulWithSplitGen le_rfl hs as bs z)

lemma fOptBind_bsMkSplitPowCapOpt {α : Type} (B maxSalt : ℕ) [HasValidSalt B maxSalt]
    (d : α) (k : BSSplit208 → α) :
    ∃ s : BSSplit208, ValidSplit B s ∧
      fOptBind (bsMkSplitPowCapOpt B maxSalt) d k = k s :=
  ⟨_, ⟨rfl, rfl, bsMkSaltUnit_packed B maxSalt⟩, rfl⟩

theorem evalChebZ_bsChebMul (as bs : List BSInt) (z : ℝ) :
    evalChebZ ((bsChebMul as bs).map toIntBS) z =
      2 * (evalChebZ (as.map toIntBS) z * evalChebZ (bs.map toIntBS) z) := by
  unfold bsChebMul bsWithSplit208
  rcases fOptBind_bsMkSplitPowCapOpt bsP2_208 256 _ _ with ⟨s, hs, hbind⟩
  exact (congrArg (fun v : List BSInt => evalChebZ (v.map toIntBS) z) hbind).trans
    (evalChebZ_bsChebMulWithSplit hs as bs z)

end

end TruthMines.UnconditionalPrimeGaps
