module

public import TruthMines.Results.CyclicAbelianPowers.StructuralReduction

/-!
# Pure-Kernel Certificate Engine for Universal Asymptotic Factor Verification

Provides the machine-checked infrastructure connecting packed bit-slicing, linear sliding-window
factor enumeration, one-way sound binary search tree (`CodeBST`) factor certificates, shift-mask
intersection witnesses, and 16-bit SWAR linear and range-bounded cyclic abelian `6`-power checks:

1. `packBits1` / `unpackBits1` round-trip and `(code / 2^s) % 2^L` contiguous factor slicing.
2. `slidePack`: linear-time enumeration of packed length-`L` factors of a cover word.
3. `CodeBST`: first-order lookup tree with 13-line one-way universal soundness (`allB_contains`).
4. `shiftMask` and `exists_of_shiftMask_and_ne_zero`: finite shift-cover witness extraction from
   non-disjoint bitmasks `(em &&& mm) != 0`.
5. `checkSwarLinear28_sound` (`AvoidsLinearAbelianSixUpTo 28`) and `checkSwarCyclicRange_sound`
   (`AvoidsCyclicAbelianSixInRange mLo mHi`, using 7-step binary window-sum doubling).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CyclicAbelianPowers

/-! ## 1-Bit `Nat` Packing and Subword Bit-Slicing -/

/-- Packs a `List Bool` into a `Nat` with index `0` in the least significant bit (`true ↦ 1`,
`false ↦ 0`). -/
def packBits1 : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * packBits1 bs

/-- Unpacks the lowest `L` bits of `c : Nat` back into a `List Bool` of length `L`. -/
def unpackBits1 : Nat → Nat → List Bool
  | 0, _ => []
  | L + 1, c => (c % 2 == 1) :: unpackBits1 L (c / 2)

@[simp]
theorem length_unpackBits1 : ∀ (L c : Nat), (unpackBits1 L c).length = L
  | 0, _ => rfl
  | L + 1, c => by simp [unpackBits1, length_unpackBits1 L]

theorem unpackBits1_packBits1 :
    ∀ (u : List Bool), unpackBits1 u.length (packBits1 u) = u
  | [] => rfl
  | b :: bs => by
      simp only [List.length_cons, packBits1, unpackBits1]
      have hmod : (((if b then 1 else 0) + 2 * packBits1 bs) % 2 == 1) = b := by
        rw [Nat.mul_comm 2 (packBits1 bs), Nat.add_mul_mod_self_right]
        cases b <;> rfl
      have hdiv : ((if b then 1 else 0) + 2 * packBits1 bs) / 2 = packBits1 bs := by
        rw [Nat.mul_comm 2 (packBits1 bs), Nat.add_mul_div_right _ _ (by decide)]
        cases b <;> simp
      rw [hmod, hdiv, unpackBits1_packBits1 bs]

theorem packBits1_lt_two_pow :
    ∀ (u : List Bool), packBits1 u < 2 ^ u.length
  | [] => by decide
  | b :: bs => by
      simp only [packBits1, List.length_cons, Nat.pow_succ]
      have ih := packBits1_lt_two_pow bs
      cases b <;> (simp; omega)

theorem packBits1_append :
    ∀ (u v : List Bool), packBits1 (u ++ v) = packBits1 u + 2 ^ u.length * packBits1 v
  | [], v => by simp [packBits1]
  | b :: bs, v => by
      simp only [List.cons_append, packBits1, List.length_cons, packBits1_append bs v,
        Nat.pow_succ]
      have hm : 2 ^ bs.length * 2 * packBits1 v = 2 * (2 ^ bs.length * packBits1 v) := by
        rw [Nat.mul_comm (2 ^ bs.length) 2, Nat.mul_assoc]
      omega

theorem packBits1_take_of_le (u : List Bool) (L : Nat) (hL : L ≤ u.length) :
    packBits1 (u.take L) = (packBits1 u) % (2 ^ L) := by
  have hsp : u = u.take L ++ u.drop L := (List.take_append_drop L u).symm
  have htl : (u.take L).length = L := List.length_take_of_le hL
  have hlt : packBits1 (u.take L) < 2 ^ L := by
    have h := packBits1_lt_two_pow (u.take L)
    rwa [htl] at h
  conv_rhs => rw [hsp, packBits1_append, htl]
  rw [Nat.mul_comm (2 ^ L), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem packBits1_drop_of_le (u : List Bool) (s : Nat) (hs : s ≤ u.length) :
    packBits1 (u.drop s) = (packBits1 u) / (2 ^ s) := by
  have hsp : u = u.take s ++ u.drop s := (List.take_append_drop s u).symm
  have htl : (u.take s).length = s := List.length_take_of_le hs
  have hlt : packBits1 (u.take s) < 2 ^ s := by
    have h := packBits1_lt_two_pow (u.take s)
    rwa [htl] at h
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
  conv_rhs => rw [hsp, packBits1_append, htl]
  rw [Nat.mul_comm (2 ^ s), Nat.add_mul_div_right _ _ hpos,
    Nat.div_eq_zero_iff.mpr (Or.inr hlt), Nat.zero_add]

theorem unpackBits1_slice_packBits1 (u : List Bool) (s L : Nat) (h : s + L ≤ u.length) :
    unpackBits1 L (((packBits1 u) / (2 ^ s)) % (2 ^ L)) = (u.drop s).take L := by
  rw [← packBits1_drop_of_le u s (by omega),
    ← packBits1_take_of_le (u.drop s) L (by simp; omega)]
  have hlen : ((u.drop s).take L).length = L := by simp; omega
  have hup := unpackBits1_packBits1 ((u.drop s).take L)
  rwa [hlen] at hup

/-! ## Linear Sliding-Window Factor Packer `slidePack` -/

def slidePackAux (powTop cur : Nat) : List Bool → List Nat
  | [] => [cur]
  | t :: ts => cur :: slidePackAux powTop (cur / 2 + (if t then powTop else 0)) ts

def slidePack (L : Nat) (w : List Bool) : List Nat :=
  if L == 0 then [0]
  else if w.length < L then []
  else slidePackAux (2 ^ (L - 1)) (packBits1 (w.take L)) (w.drop L)

theorem take_add_eq {α : Type} :
    ∀ (ys : List α) (a b : Nat), ys.take (a + b) = ys.take a ++ (ys.drop a).take b
  | ys, 0, b => by simp
  | [], _ + 1, _ => by simp
  | x :: xs, a + 1, b => by simp [Nat.succ_add, take_add_eq xs a b]

theorem mem_slidePackAux {L : Nat} (hL : 1 ≤ L) :
    ∀ (w : List Bool), L ≤ w.length →
      ∀ (i : Nat), i + L ≤ w.length →
        packBits1 ((w.drop i).take L) ∈
          slidePackAux (2 ^ (L - 1)) (packBits1 (w.take L)) (w.drop L)
  | [], hw, _, _ => by simp at hw; omega
  | b :: ws, hw, i, hi => by
      cases hdrop : (b :: ws).drop L with
      | nil =>
          have hlen_le : (b :: ws).length ≤ L := List.drop_eq_nil_iff.mp hdrop
          have hi0 : i = 0 := by simp at hlen_le hi; omega
          subst hi0
          simp [slidePackAux]
      | cons t ts =>
          have hLm1 : (L - 1) + 1 = L := by omega
          have hdrop' : ws.drop (L - 1) = t :: ts := by
            rw [← hLm1] at hdrop
            simpa [List.drop_succ_cons] using hdrop
          have hws_ge : L ≤ ws.length := by
            have hpos : 0 < (ws.drop (L - 1)).length := by simp [hdrop']
            rw [List.length_drop] at hpos
            omega
          have hts : ts = ws.drop L := by
            have h1 : (ws.drop (L - 1)).drop 1 = ts := by simp [hdrop']
            rw [List.drop_drop, hLm1] at h1
            exact h1.symm
          have htake_b : (b :: ws).take L = b :: ws.take (L - 1) := by
            conv_lhs => rw [← hLm1]
            rfl
          have hdiv : packBits1 ((b :: ws).take L) / 2 = packBits1 (ws.take (L - 1)) := by
            rw [htake_b, packBits1, Nat.mul_comm 2, Nat.add_mul_div_right _ _ (by decide)]
            cases b <;> simp
          have htake_ws : ws.take L = ws.take (L - 1) ++ [t] := by
            conv_lhs => rw [← hLm1]
            rw [take_add_eq ws (L - 1) 1, hdrop']
            rfl
          have hlen_lm1 : (ws.take (L - 1)).length = L - 1 :=
            List.length_take_of_le (by omega)
          have hnext : packBits1 ((b :: ws).take L) / 2 + (if t then 2 ^ (L - 1) else 0) =
              packBits1 (ws.take L) := by
            rw [hdiv, htake_ws, packBits1_append, hlen_lm1]
            cases t <;> simp [packBits1]
          simp only [slidePackAux, hnext, hts]
          cases i with
          | zero => exact List.Mem.head _
          | succ i' =>
              simp only [List.drop_succ_cons]
              have hi' : i' + L ≤ ws.length := by simp at hi; omega
              exact List.Mem.tail _ (mem_slidePackAux hL ws hws_ge i' hi')

theorem mem_slidePack_of_isSubword {L : Nat} (hL : 1 ≤ L) {u w : List Bool}
    (hlen : u.length = L) (hsub : IsSubword u w) :
    packBits1 u ∈ slidePack L w := by
  rcases hsub with ⟨i, hi, htake⟩
  rw [hlen] at hi htake
  unfold slidePack
  have hL0 : (L == 0) = false := by cases L with | zero => omega | succ _ => rfl
  have hnot_lt : ¬ w.length < L := by omega
  simp only [hL0, Bool.false_eq_true, ↓reduceIte, hnot_lt]
  rw [← htake]
  exact mem_slidePackAux hL w (by omega) i hi

/-! ## One-Way Sound Binary Search Tree `CodeBST` -/

inductive CodeBST : Type where
  | leaf : CodeBST
  | node : CodeBST → Nat → CodeBST → CodeBST

def CodeBST.contains (x : Nat) : CodeBST → Bool
  | .leaf => false
  | .node l v r =>
      if x == v then true
      else if x < v then l.contains x
      else r.contains x

def CodeBST.allB (p : Nat → Bool) : CodeBST → Bool
  | .leaf => true
  | .node l v r => p v && l.allB p && r.allB p

theorem CodeBST.allB_contains {p : Nat → Bool} {x : Nat} :
    ∀ (t : CodeBST), t.allB p = true → t.contains x = true → p x = true
  | .leaf, _, h => by simp [CodeBST.contains] at h
  | .node l v r, hall, hcont => by
      simp only [CodeBST.allB, Bool.and_eq_true] at hall
      simp only [CodeBST.contains] at hcont
      by_cases hxv : (x == v) = true
      · rw [beq_iff_eq.mp hxv]; exact hall.1.1
      · simp only [hxv, Bool.false_eq_true, ↓reduceIte] at hcont
        by_cases hlt : x < v
        · simp only [hlt, ↓reduceIte] at hcont
          exact CodeBST.allB_contains l hall.1.2 hcont
        · simp only [hlt, ↓reduceIte] at hcont
          exact CodeBST.allB_contains r hall.2 hcont

/-! ## Shift Bitmasks and Non-Disjoint Intersection Extraction -/

def shiftMask (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | s :: ss => (if p s then 1 else 0) + 2 * shiftMask p ss

private theorem bit0_add_two_mul_testBit (a : Bool) (A k : Nat) :
    ((if a then 1 else 0) + 2 * A).testBit k =
      match k with
      | 0 => a
      | k' + 1 => A.testBit k' := by
  cases k with
  | zero =>
      rw [Nat.testBit_zero, Nat.mul_comm 2 A, Nat.add_mul_mod_self_right]
      cases a <;> rfl
  | succ k' =>
      rw [Nat.testBit_succ, Nat.mul_comm 2 A, Nat.add_mul_div_right _ _ (by decide)]
      cases a <;> simp

private theorem bit0_add_two_mul_and (a b : Bool) (A B : Nat) :
    (((if a then 1 else 0) + 2 * A) &&& ((if b then 1 else 0) + 2 * B)) =
      (if (a && b) then 1 else 0) + 2 * (A &&& B) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, bit0_add_two_mul_testBit, bit0_add_two_mul_testBit,
    bit0_add_two_mul_testBit]
  cases k with
  | zero => rfl
  | succ k' => simp [Nat.testBit_and]

theorem exists_of_shiftMask_and_ne_zero (p q : Nat → Bool) :
    ∀ (shifts : List Nat),
      ((shiftMask p shifts &&& shiftMask q shifts) != 0) = true →
      ∃ s ∈ shifts, p s = true ∧ q s = true
  | [], h => by simp [shiftMask] at h
  | s :: ss, h => by
      simp only [shiftMask, bit0_add_two_mul_and] at h
      by_cases hpq : (p s && q s) = true
      · simp only [Bool.and_eq_true] at hpq
        exact ⟨s, List.Mem.head ss, hpq⟩
      · have hfalse : (p s && q s) = false := Bool.eq_false_iff.mpr hpq
        rw [hfalse] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, bne_iff_ne] at h
        have hne : (shiftMask p ss &&& shiftMask q ss) ≠ 0 := fun hz => h (by rw [hz, Nat.mul_zero])
        rcases exists_of_shiftMask_and_ne_zero p q ss (bne_iff_ne.mpr hne) with ⟨s', hs', hp', hq'⟩
        exact ⟨s', List.Mem.tail s hs', hp', hq'⟩

/-! ## Strict Call-by-Value `Nat` Combinator & SWAR Checkers -/

/-- Forces `x : Nat` to WHNF (a flat GMP literal) before passing it into `k`, preventing symbolic
thunk duplication across loop steps during pure-kernel `decide`. -/
def withNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

@[simp]
theorem withNat_eq {α : Type} (x : Nat) (k : Nat → α) : withNat x k = k x := by
  cases x <;> rfl

def swarLinearLoop (rem : Nat) (m7 m8 wc bCur mPow : Nat) : Bool :=
  match rem with
  | 0 => true
  | r + 1 =>
      withNat (wc / mPow) fun wc1 =>
      withNat (wc ^^^ wc1) fun d0 =>
      withNat (d0 / mPow) fun d1 =>
      withNat (d1 / mPow) fun d2 =>
      withNat (d2 / mPow) fun d3 =>
      withNat (d3 / mPow) fun d4 =>
      let e := d0 ||| (d1 ||| (d2 ||| (d3 ||| d4)))
      if !(((e + m7) &&& m8) == m8) then false
      else
        let shift6 := 79228162514264337593543950336
        withNat (bCur / 65536) fun bNext =>
        withNat (m7 / shift6) fun m7Next =>
        withNat (m8 / shift6) fun m8Next =>
        withNat (wc + bNext) fun wcNext =>
        withNat (mPow * 65536) fun mPowNext =>
        swarLinearLoop r m7Next m8Next wcNext bNext mPowNext

theorem mask7FFF_div_65536 (k : Nat) : mask7FFF k / 65536 = mask7FFF (k - 1) := by
  cases k with
  | zero => rfl
  | succ k' =>
      simp only [mask7FFF, Nat.add_sub_cancel]
      rw [Nat.mul_comm 65536, Nat.add_mul_div_right _ _ (by decide)]
      simp

theorem mask8000_div_65536 (k : Nat) : mask8000 k / 65536 = mask8000 (k - 1) := by
  cases k with
  | zero => rfl
  | succ k' =>
      simp only [mask8000, Nat.add_sub_cancel]
      rw [Nat.mul_comm 65536, Nat.add_mul_div_right _ _ (by decide)]
      simp

theorem mask7FFF_div_shift6 (k : Nat) :
    mask7FFF k / 79228162514264337593543950336 = mask7FFF (k - 6) := by
  have h6 : (79228162514264337593543950336 : Nat) =
      65536 * 65536 * 65536 * 65536 * 65536 * 65536 := by decide
  rw [h6]
  repeat rw [← Nat.div_div_eq_div_mul]
  repeat rw [mask7FFF_div_65536]
  exact congrArg mask7FFF (by omega)

theorem mask8000_div_shift6 (k : Nat) :
    mask8000 k / 79228162514264337593543950336 = mask8000 (k - 6) := by
  have h6 : (79228162514264337593543950336 : Nat) =
      65536 * 65536 * 65536 * 65536 * 65536 * 65536 := by decide
  rw [h6]
  repeat rw [← Nat.div_div_eq_div_mul]
  repeat rw [mask8000_div_65536]
  exact congrArg mask8000 (by omega)

theorem swarLinearLoop_sound (xs : List Bool) :
    ∀ (rem m wc bCur : Nat),
      1 ≤ m →
      m + rem ≤ 32767 →
      (∀ i, slot16 wc i = ((xs.drop i).take m).count false) →
      (∀ i, slot16 bCur i = ((xs.drop (i + (m - 1))).take 1).count false) →
      swarLinearLoop rem (mask7FFF (xs.length + 1 - 6 * m)) (mask8000 (xs.length + 1 - 6 * m))
        wc bCur (65536 ^ m) = true →
      ∀ p : Nat, m ≤ p → p < m + rem →
        ∀ st : Nat, st + 6 * p ≤ xs.length →
          ¬ (∀ j : Nat, j < 6 →
              ((xs.drop (st + j * p)).take p).count false =
                ((xs.drop st).take p).count false)
  | 0, _, _, _, _, _, _, _, _, _, hmp, hplt, _, _, _ => by omega
  | r + 1, m, wc, bCur, hm1, hmrem, hwc, hbCur, hloop, p, hmp, hplt, st, hst_len, hall => by
      unfold swarLinearLoop at hloop
      simp only [withNat_eq] at hloop
      set nm := xs.length + 1 - 6 * m
      set mPow := 65536 ^ m
      set wc1 := wc / mPow
      set d0 := wc ^^^ wc1
      set d1 := d0 / mPow
      set d2 := d1 / mPow
      set d3 := d2 / mPow
      set d4 := d3 / mPow
      set e := d0 ||| (d1 ||| (d2 ||| (d3 ||| d4)))
      by_cases hcond : (((e + mask7FFF nm) &&& mask8000 nm) == mask8000 nm) = true
      · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hloop
        have hok : ((e + mask7FFF nm) &&& mask8000 nm) = mask8000 nm := beq_iff_eq.mp hcond
        by_cases hpm : p = m
        · subst hpm
          have hwc_lt : ∀ i, slot16 wc i < 32768 := by
            intro i; rw [hwc i]
            have hle : ((xs.drop i).take p).count false ≤ p :=
              Nat.le_trans List.count_le_length (List.length_take_le _ _)
            omega
          have hd0_lt : ∀ i, slot16 d0 i < 32768 := by
            intro i; dsimp [d0, wc1, mPow]
            rw [slot16_xor, slot16_div_pow]
            exact lt_32768_xor (hwc_lt i) (hwc_lt (i + p))
          have he_lt : ∀ i, slot16 e i < 32768 := by
            intro i; dsimp [e, d1, d2, d3, d4, mPow]
            repeat rw [slot16_or]
            repeat rw [slot16_div_pow]
            exact lt_32768_or (hd0_lt i)
              (lt_32768_or (hd0_lt (i + p))
                (lt_32768_or (hd0_lt (i + p + p))
                  (lt_32768_or (hd0_lt (i + p + p + p)) (hd0_lt (i + p + p + p + p)))))
          have hst_nm : st < nm := by dsimp [nm]; omega
          have hne := swar_nonzero_slots he_lt hok st hst_nm
          apply hne
          have hd0_zero : ∀ t : Nat, t < 5 → slot16 d0 (st + t * p) = 0 := by
            intro t ht; dsimp [d0, wc1, mPow]
            rw [slot16_xor, slot16_div_pow, nat_xor_eq_zero_iff, hwc (st + t * p),
              hwc (st + t * p + p)]
            have hc : st + t * p + p = st + (t + 1) * p := by rw [Nat.succ_mul, Nat.add_assoc]
            rw [hc, hall t (by omega), hall (t + 1) (by omega)]
          dsimp [e, d1, d2, d3, d4, mPow]
          repeat rw [slot16_or]
          repeat rw [slot16_div_pow]
          have z0 : slot16 d0 st = 0 := by simpa using hd0_zero 0 (by decide)
          have z1 := hd0_zero 1 (by decide)
          have z2 := hd0_zero 2 (by decide)
          have z3 := hd0_zero 3 (by decide)
          have z4 := hd0_zero 4 (by decide)
          have hc1 : st + p = st + 1 * p := by omega
          have hc2 : st + p + p = st + 2 * p := by omega
          have hc3 : st + p + p + p = st + 3 * p := by omega
          have hc4 : st + p + p + p + p = st + 4 * p := by omega
          rw [hc4, z4, hc3, z3, hc2, z2, hc1, z1, z0]; rfl
        · let bNext := bCur / 65536
          have hbNext : ∀ i, slot16 bNext i = ((xs.drop (i + m)).take 1).count false := by
            intro i; dsimp [bNext]
            rw [← slot16_succ bCur i, hbCur (i + 1)]
            have heq_idx : i + 1 + (m - 1) = i + m := by omega
            rw [heq_idx]
          have hwcNext : ∀ i, slot16 (wc + bNext) i = ((xs.drop i).take (m + 1)).count false := by
            intro i
            rw [slot16_add_no_carry]
            · rw [hwc i, hbNext i, take_add_eq (xs.drop i) m 1, List.drop_drop, List.count_append]
            · intro j _
              rw [hwc j, hbNext j]
              have hle1 : ((xs.drop j).take m).count false ≤ m :=
                Nat.le_trans List.count_le_length (List.length_take_le _ _)
              have hle2 : ((xs.drop (j + m)).take 1).count false ≤ 1 :=
                Nat.le_trans List.count_le_length (List.length_take_le _ _)
              omega
          have hmPowNext : mPow * 65536 = 65536 ^ (m + 1) := by dsimp [mPow]; rw [Nat.pow_succ]
          have hnmNext : nm - 6 = xs.length + 1 - 6 * (m + 1) := by dsimp [nm]; omega
          rw [mask7FFF_div_shift6, mask8000_div_shift6, hnmNext, hmPowNext] at hloop
          exact swarLinearLoop_sound xs r (m + 1) (wc + bNext) bNext (by omega) (by omega)
            hwcNext (by simpa using hbNext) hloop p (by omega) (by omega) st hst_len hall
      · have hcf : (((e + mask7FFF nm) &&& mask8000 nm) == mask8000 nm) = false :=
          Bool.eq_false_iff.mpr hcond
        simp [hcf] at hloop

def checkSwarLinear28 (xs : List Bool) : Bool :=
  let n1 := xs.length + 1 - 6
  withNat (mask7FFF n1) fun m7 =>
  withNat (mask8000 n1) fun m8 =>
  withNat (packBits16 xs) fun b0 =>
  swarLinearLoop 28 m7 m8 b0 b0 65536

theorem checkSwarLinear28_sound (xs : List Bool) (h : checkSwarLinear28 xs = true) :
    AvoidsLinearAbelianSixUpTo 28 xs := by
  unfold checkSwarLinear28 at h
  simp only [withNat_eq] at h
  intro m hm1 hm28 st hst
  exact swarLinearLoop_sound xs 28 1 (packBits16 xs) (packBits16 xs) (Nat.le_refl 1) (by decide)
    (fun i => packBits16_slot xs i)
    (fun i => by simpa using packBits16_slot xs i)
    (by simpa using h)
    m hm1 (by omega) st hst

/-! ## Binary Window-Sum Doubling & SWAR Cyclic Range Checker (`AvoidsCyclicAbelianSixInRange`) -/

/-- Strict window-doubling helper: pattern-matching on `Nat` forces WHNF to a flat GMP literal
before duplicating `w + 1`, avoiding call-by-name thunk blowup during pure-kernel `decide`. -/
def doubleWin (p : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => (w + 1) + (w + 1) / p

theorem doubleWin_eq (p w : Nat) : doubleWin p w = w + w / p := by
  cases w <;> simp [doubleWin]

def swarBuildWinAux (b0 : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => b0
  | fuel + 1, m =>
      let half := m / 2
      let pHalf := 65536 ^ half
      let w2 := doubleWin pHalf (swarBuildWinAux b0 fuel half)
      if m % 2 == 0 then w2
      else w2 + b0 / (pHalf * pHalf)

theorem swarBuildWinAux_spec (xs : List Bool) :
    ∀ (fuel m : Nat),
      m < 2 ^ fuel →
      m < 32768 →
      ∀ i, slot16 (swarBuildWinAux (packBits16 xs) fuel m) i =
        ((xs.drop i).take m).count false
  | 0, m, hpow, _, _ => by
      have hm0 : m = 0 := by simp at hpow; omega
      subst hm0
      simp [swarBuildWinAux, slot16]
  | _ + 1, 0, _, _, _ => by simp [swarBuildWinAux, slot16]
  | _ + 1, 1, _, _, i => packBits16_slot xs i
  | fuel + 1, m + 2, hpow, hlt, i => by
      have hhalf_pow : (m + 2) / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hpow; omega
      have hhalf_lt : (m + 2) / 2 < 32768 := by omega
      have hw := swarBuildWinAux_spec xs fuel ((m + 2) / 2) hhalf_pow hhalf_lt
      simp only [swarBuildWinAux, doubleWin_eq]
      let half := (m + 2) / 2
      let r1 := swarBuildWinAux (packBits16 xs) fuel half
      change ∀ k, slot16 r1 k = ((xs.drop k).take half).count false at hw
      have hw2 : ∀ k, slot16 (r1 + r1 / (65536 ^ half)) k =
          ((xs.drop k).take (half + half)).count false := by
        intro k
        rw [slot16_add_no_carry]
        · rw [slot16_div_pow, hw k, hw (k + half), take_add_eq (xs.drop k) half half,
            List.drop_drop, List.count_append]
        · intro j _
          rw [slot16_div_pow, hw j, hw (j + half)]
          have h1 : ((xs.drop j).take half).count false ≤ half :=
            Nat.le_trans List.count_le_length (List.length_take_le _ _)
          have h2 : ((xs.drop (j + half)).take half).count false ≤ half :=
            Nat.le_trans List.count_le_length (List.length_take_le _ _)
          dsimp [half] at h1 h2 ⊢; omega
      by_cases hev : ((m + 2) % 2 == 0) = true
      · simp only [hev, ↓reduceIte]
        have hm_eq : half + half = m + 2 := by
          have : (m + 2) % 2 = 0 := beq_iff_eq.mp hev
          dsimp [half]; omega
        conv_rhs => rw [← hm_eq]
        exact hw2 i
      · simp only [hev, Bool.false_eq_true, ↓reduceIte]
        have hm_odd : (m + 2) % 2 = 1 := by
          have : (m + 2) % 2 ≠ 0 := fun hz => hev (beq_iff_eq.mpr hz)
          omega
        have hm_eq : (half + half) + 1 = m + 2 := by dsimp [half]; omega
        have hp2 : (65536 ^ half) * (65536 ^ half) = 65536 ^ (half + half) :=
          (Nat.pow_add 65536 half half).symm
        rw [hp2, slot16_add_no_carry]
        · rw [slot16_div_pow, hw2 i, packBits16_slot]
          conv_rhs => rw [← hm_eq, take_add_eq (xs.drop i) (half + half) 1, List.drop_drop,
            List.count_append]
        · intro j _
          rw [slot16_div_pow, hw2 j, packBits16_slot]
          have h1 : ((xs.drop j).take (half + half)).count false ≤ half + half :=
            Nat.le_trans List.count_le_length (List.length_take_le _ _)
          have h2 : ((xs.drop (j + (half + half))).take 1).count false ≤ 1 :=
            Nat.le_trans List.count_le_length (List.length_take_le _ _)
          dsimp [half] at h1 h2 ⊢; omega

def swarLoopSixStrict (rem : Nat) (m7 m8 wc bCur mPow : Nat) : Bool :=
  match rem with
  | 0 => true
  | r + 1 =>
      withNat (wc / mPow) fun wc1 =>
      withNat (wc ^^^ wc1) fun d0 =>
      withNat (d0 / mPow) fun d1 =>
      withNat (d1 / mPow) fun d2 =>
      withNat (d2 / mPow) fun d3 =>
      withNat (d3 / mPow) fun d4 =>
      let e := d0 ||| (d1 ||| (d2 ||| (d3 ||| d4)))
      if !(((e + m7) &&& m8) == m8) then false
      else
        withNat (bCur / 65536) fun bNext =>
        withNat (wc + bNext) fun wcNext =>
        withNat (mPow * 65536) fun mPowNext =>
        swarLoopSixStrict r m7 m8 wcNext bNext mPowNext

theorem swarLoopSixStrict_eq :
    ∀ (rem m7 m8 wc bCur mPow : Nat),
      swarLoopSixStrict rem m7 m8 wc bCur mPow = swarLoopSix rem m7 m8 wc bCur mPow
  | 0, _, _, _, _, _ => rfl
  | r + 1, m7, m8, wc, bCur, mPow => by
      unfold swarLoopSixStrict swarLoopSix
      simp only [withNat_eq]
      split
      · rfl
      · exact swarLoopSixStrict_eq r m7 m8 (wc + bCur / 65536) (bCur / 65536) (mPow * 65536)

def checkSwarCyclicRange (mLo mHi : Nat) (g : List Bool) : Bool :=
  if mLo == 0 || decide (mHi < mLo) || decide (256 ≤ mLo) || decide (16000 ≤ mHi + 1) then false
  else
    let g2 := g ++ g
    let g4 := g2 ++ g2
    withNat (mask7FFF g.length) fun m7 =>
    withNat (mask8000 g.length) fun m8 =>
    withNat (65536 ^ mLo) fun pLo =>
    withNat (65536 ^ (mLo - 1)) fun pLoPrev =>
    withNat (packBits16 g4) fun b0 =>
    withNat (swarBuildWinAux b0 8 mLo) fun wc =>
    withNat (b0 / pLoPrev) fun bCur =>
    swarLoopSixStrict (mHi + 1 - mLo) m7 m8 wc bCur pLo

theorem checkSwarCyclicRange_sound (mLo mHi : Nat) (g : List Bool)
    (h : checkSwarCyclicRange mLo mHi g = true) :
    AvoidsCyclicAbelianSixInRange mLo mHi g := by
  unfold checkSwarCyclicRange at h
  simp only [withNat_eq, swarLoopSixStrict_eq] at h
  by_cases hbad :
      (mLo == 0 || decide (mHi < mLo) || decide (256 ≤ mLo) || decide (16000 ≤ mHi + 1)) = true
  · rw [hbad] at h; simp at h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
    rcases hbad with ⟨⟨⟨hm0, hle⟩, hm256⟩, hm16k⟩
    set g4 := (g ++ g) ++ (g ++ g)
    have hw := swarBuildWinAux_spec g4 8 mLo (by omega) (by omega)
    have hm1 : 1 ≤ mLo := by omega
    have hbCur : ∀ i,
        slot16 (packBits16 g4 / (65536 ^ (mLo - 1))) i =
          ((g4.drop (i + (mLo - 1))).take 1).count false := by
      intro i
      rw [slot16_div_pow, packBits16_slot]
    intro m hmlo hmhi st hst
    exact swarLoopSix_sound g4 g.length (mHi + 1 - mLo) mLo
      (swarBuildWinAux (packBits16 g4) 8 mLo)
      (packBits16 g4 / (65536 ^ (mLo - 1)))
      hm1 (by omega) hw hbCur h m hmlo (by omega) st hst

/-! ## Unified Parity-Mode Shift-Cover Verifier & Soundness Theorem -/

def midSynOfCode (nOdd kOdd w0 : Bool) (uLen cu : Nat) : List Bool :=
  let u := unpackBits1 uLen cu
  if nOdd then revComp u ++ [false] ++ u
  else if kOdd then revComp u ++ u
  else revComp u ++ [w0, w0] ++ u

def checkMidCode (nOdd kOdd w0 : Bool) (uLen cu : Nat) : Bool :=
  let gSyn := midSynOfCode nOdd kOdd w0 uLen cu
  checkSwarCyclicRange ((gSyn.length - 27) / 2) ((gSyn.length - 1) / 2) gSyn

def checkSeam2Code (cq : Nat) : Bool :=
  let Q := unpackBits1 112 cq
  checkSwarLinear28 (Q ++ revComp Q)

theorem packBits16_append :
    ∀ (u v : List Bool), packBits16 (u ++ v) = packBits16 u + 65536 ^ u.length * packBits16 v
  | [], v => by simp [packBits16]
  | b :: bs, v => by
      simp only [List.cons_append, packBits16, List.length_cons, packBits16_append bs v,
        Nat.pow_succ]
      have hm : 65536 ^ bs.length * 65536 * packBits16 v =
          65536 * (65536 ^ bs.length * packBits16 v) := by
        rw [Nat.mul_comm (65536 ^ bs.length) 65536, Nat.mul_assoc]
      omega

theorem packBits16_rep4 (g : List Bool) :
    packBits16 ((g ++ g) ++ (g ++ g)) =
      packBits16 g * ((1 + 65536 ^ g.length) * (1 + (65536 ^ g.length) * (65536 ^ g.length))) := by
  rw [packBits16_append (g ++ g) (g ++ g), packBits16_append g g, List.length_append,
    Nat.pow_add]
  set bg := packBits16 g
  set pg := 65536 ^ g.length
  have h1 : bg + pg * bg = bg * (1 + pg) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm bg pg]
  rw [h1]
  set x := bg * (1 + pg)
  have h2 : x + (pg * pg) * x = x * (1 + pg * pg) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm x (pg * pg)]
  rw [h2, Nat.mul_assoc]

theorem length_midSynOfCode (nOdd kOdd w0 : Bool) (uLen cu : Nat) :
    (midSynOfCode nOdd kOdd w0 uLen cu).length =
      2 * uLen + (if nOdd then 1 else if kOdd then 0 else 2) := by
  unfold midSynOfCode
  dsimp only
  cases nOdd <;> cases kOdd <;> (simp [length_revComp]; omega)

def allBSeam2Aux (m7 m8 : Nat) : CodeBST → Bool
  | .leaf => true
  | .node l cq r =>
      let Q := unpackBits1 112 cq
      let xs := Q ++ revComp Q
      (withNat (packBits16 xs) fun b0 => swarLinearLoop 28 m7 m8 b0 b0 65536) &&
      allBSeam2Aux m7 m8 l && allBSeam2Aux m7 m8 r

def checkSeam2Tree (t : CodeBST) : Bool :=
  withNat (mask7FFF 219) fun m7 =>
  withNat (mask8000 219) fun m8 =>
  allBSeam2Aux m7 m8 t

theorem allBSeam2Aux_eq :
    ∀ (t : CodeBST), allBSeam2Aux (mask7FFF 219) (mask8000 219) t = t.allB checkSeam2Code
  | .leaf => rfl
  | .node l cq r => by
      simp only [allBSeam2Aux, CodeBST.allB, withNat_eq, allBSeam2Aux_eq l, allBSeam2Aux_eq r]
      unfold checkSeam2Code checkSwarLinear28
      simp only [withNat_eq, List.length_append, length_revComp, length_unpackBits1]

theorem checkSeam2Tree_sound {t : CodeBST} (h : checkSeam2Tree t = true) :
    t.allB checkSeam2Code = true := by
  unfold checkSeam2Tree at h
  simp only [withNat_eq, allBSeam2Aux_eq] at h
  exact h

def allBMidAux (nOdd kOdd w0 : Bool) (uLen rem mLo m7 m8 pLo pLoPrev rep4Mul : Nat) :
    CodeBST → Bool
  | .leaf => true
  | .node l cu r =>
      let g := midSynOfCode nOdd kOdd w0 uLen cu
      (withNat (packBits16 g * rep4Mul) fun b0 =>
       withNat (swarBuildWinAux b0 8 mLo) fun wc =>
       withNat (b0 / pLoPrev) fun bCur =>
       swarLoopSixStrict rem m7 m8 wc bCur pLo) &&
      allBMidAux nOdd kOdd w0 uLen rem mLo m7 m8 pLo pLoPrev rep4Mul l &&
      allBMidAux nOdd kOdd w0 uLen rem mLo m7 m8 pLo pLoPrev rep4Mul r

def checkMidTree (nOdd kOdd w0 : Bool) (uLen : Nat) (t : CodeBST) : Bool :=
  let gLen := 2 * uLen + (if nOdd then 1 else if kOdd then 0 else 2)
  let mLo := (gLen - 27) / 2
  let mHi := (gLen - 1) / 2
  if mLo == 0 || decide (mHi < mLo) || decide (256 ≤ mLo) || decide (16000 ≤ mHi + 1) then false
  else
    withNat (mask7FFF gLen) fun m7 =>
    withNat (mask8000 gLen) fun m8 =>
    withNat (65536 ^ mLo) fun pLo =>
    withNat (65536 ^ (mLo - 1)) fun pLoPrev =>
    withNat (65536 ^ gLen) fun pg =>
    withNat ((1 + pg) * (1 + pg * pg)) fun rep4Mul =>
    allBMidAux nOdd kOdd w0 uLen (mHi + 1 - mLo) mLo m7 m8 pLo pLoPrev rep4Mul t

theorem allBMidAux_eq (nOdd kOdd w0 : Bool) (uLen : Nat) :
    let gLen := 2 * uLen + (if nOdd then 1 else if kOdd then 0 else 2)
    let mLo := (gLen - 27) / 2
    let mHi := (gLen - 1) / 2
    (mLo == 0 || decide (mHi < mLo) || decide (256 ≤ mLo) || decide (16000 ≤ mHi + 1)) = false →
    ∀ (t : CodeBST),
      allBMidAux nOdd kOdd w0 uLen (mHi + 1 - mLo) mLo
        (mask7FFF gLen) (mask8000 gLen) (65536 ^ mLo) (65536 ^ (mLo - 1))
        ((1 + 65536 ^ gLen) * (1 + (65536 ^ gLen) * (65536 ^ gLen))) t =
      t.allB (checkMidCode nOdd kOdd w0 uLen) := by
  dsimp only
  intro hok t
  induction t with
  | leaf => rfl
  | node l cu r ihl ihr =>
      simp only [allBMidAux, CodeBST.allB, withNat_eq, ihl, ihr]
      congr 2
      unfold checkMidCode checkSwarCyclicRange
      simp only [withNat_eq, length_midSynOfCode, hok, Bool.false_eq_true, ↓reduceIte]
      rw [packBits16_rep4 (midSynOfCode nOdd kOdd w0 uLen cu), length_midSynOfCode]

theorem checkMidTree_sound {nOdd kOdd w0 : Bool} {uLen : Nat} {t : CodeBST}
    (h : checkMidTree nOdd kOdd w0 uLen t = true) :
    t.allB (checkMidCode nOdd kOdd w0 uLen) = true := by
  unfold checkMidTree at h
  dsimp only at h
  by_cases hbad :
      (((2 * uLen + if nOdd = true then 1 else if kOdd = true then 0 else 2) - 27) / 2 == 0 ||
        decide (((2 * uLen + if nOdd = true then 1 else if kOdd = true then 0 else 2) - 1) / 2 <
          ((2 * uLen + if nOdd = true then 1 else if kOdd = true then 0 else 2) - 27) / 2) ||
        decide (256 ≤ ((2 * uLen + if nOdd = true then 1 else if kOdd = true then 0 else 2) - 27) / 2) ||
        decide (16000 ≤ ((2 * uLen + if nOdd = true then 1 else if kOdd = true then 0 else 2) - 1) / 2 + 1)) = true
  · rw [hbad] at h; simp at h
  · have hok :
        (((2 * uLen + if nOdd = true then 1 else if kOdd = true then 0 else 2) - 27) / 2 == 0 ||
          decide (((2 * uLen + if nOdd = true then 1 else if kOdd = true then 0 else 2) - 1) / 2 <
            ((2 * uLen + if nOdd = true then 1 else if kOdd = true then 0 else 2) - 27) / 2) ||
          decide (256 ≤ ((2 * uLen + if nOdd = true then 1 else if kOdd = true then 0 else 2) - 27) / 2) ||
          decide (16000 ≤ ((2 * uLen + if nOdd = true then 1 else if kOdd = true then 0 else 2) - 1) / 2 + 1)) = false :=
      Bool.eq_false_iff.mpr hbad
    rw [hok] at h
    simp only [Bool.false_eq_true, ↓reduceIte, withNat_eq] at h
    rw [allBMidAux_eq nOdd kOdd w0 uLen hok t] at h
    exact h

def verifyModeMasks (W136 : List Bool) (nOdd kOdd : Bool) (shifts : List Nat)
    (uniqEnd uniqMid good112 goodMidF goodMidT : CodeBST)
    (endMasks midMasks : List Nat) : Bool :=
  let uLen := if nOdd && !kOdd then 110 else 111
  let pow112 := 2 ^ 112
  let powU := 2 ^ uLen
  shifts.all (fun s => decide (s < 24) && checkSwarLinear28 (seam1Window W136 nOdd kOdd s)) &&
  uniqEnd.allB (fun ce =>
    let em := shiftMask (fun s => good112.contains ((ce / (2 ^ s)) % pow112)) shifts
    endMasks.any (fun x => x == em)) &&
  uniqMid.allB (fun cm =>
    let mm := shiftMask (fun s =>
      let cu := (cm / (2 ^ s)) % powU
      if !nOdd && !kOdd && (W136.drop s).headD false then goodMidT.contains cu
      else goodMidF.contains cu) shifts
    midMasks.any (fun x => x == mm)) &&
  endMasks.all (fun em => midMasks.all (fun mm => (em &&& mm) != 0))

theorem verifyModeMasks_sound
    {W136 : List Bool} {nOdd kOdd : Bool} {shifts : List Nat}
    {uniqEnd uniqMid good112 goodMidF goodMidT : CodeBST}
    {endMasks midMasks : List Nat}
    (h112 : good112.allB checkSeam2Code = true)
    (hMidF : goodMidF.allB (checkMidCode nOdd kOdd false (if nOdd && !kOdd then 110 else 111)) = true)
    (hMidT : ((!nOdd && !kOdd) == false ||
      goodMidT.allB (checkMidCode nOdd kOdd true (if nOdd && !kOdd then 110 else 111))) = true)
    (hMasks : verifyModeMasks W136 nOdd kOdd shifts uniqEnd uniqMid good112 goodMidF goodMidT
      endMasks midMasks = true)
    {U_end U_mid : List Bool}
    (hEndLen : U_end.length = 136)
    (hMidLen : U_mid.length = if nOdd && !kOdd then 134 else 135)
    (hEndIn : uniqEnd.contains (packBits1 U_end) = true)
    (hMidIn : uniqMid.contains (packBits1 U_mid) = true) :
    ∃ s : Nat, s < 24 ∧
      AvoidsLinearAbelianSixUpTo 28 (seam1Window W136 nOdd kOdd s) ∧
      AvoidsLinearAbelianSixUpTo 28
        (let Q := (U_end.drop s).take 112; Q ++ revComp Q) ∧
      (let gSyn := midSynWord W136 U_mid nOdd kOdd s
       AvoidsCyclicAbelianSixInRange ((gSyn.length - 27) / 2) ((gSyn.length - 1) / 2) gSyn) := by
  unfold verifyModeMasks at hMasks
  dsimp only at hMasks
  rcases Bool.and_eq_true_iff.mp hMasks with ⟨hMasks123, hInter⟩
  rcases Bool.and_eq_true_iff.mp hMasks123 with ⟨hMasks12, hMidAll⟩
  rcases Bool.and_eq_true_iff.mp hMasks12 with ⟨hShiftsOk, hEndAll⟩
  let uLen := if nOdd && !kOdd then 110 else 111
  let pEnd : Nat → Bool := fun s => good112.contains (((packBits1 U_end) / (2 ^ s)) % (2 ^ 112))
  let pMid : Nat → Bool := fun s =>
    let cu := ((packBits1 U_mid) / (2 ^ s)) % (2 ^ uLen)
    if !nOdd && !kOdd && (W136.drop s).headD false then goodMidT.contains cu
    else goodMidF.contains cu
  have hEmAny : endMasks.any (fun x => x == shiftMask pEnd shifts) = true :=
    CodeBST.allB_contains uniqEnd hEndAll hEndIn
  have hMmAny : midMasks.any (fun x => x == shiftMask pMid shifts) = true :=
    CodeBST.allB_contains uniqMid hMidAll hMidIn
  rcases List.any_eq_true.mp hEmAny with ⟨em, hem_mem, hem_eq⟩
  rcases List.any_eq_true.mp hMmAny with ⟨mm, hmm_mem, hmm_eq⟩
  rw [beq_iff_eq.mp hem_eq] at hem_mem
  rw [beq_iff_eq.mp hmm_eq] at hmm_mem
  have hInter1 := (List.all_eq_true.mp hInter) _ hem_mem
  have hNeZero := (List.all_eq_true.mp hInter1) _ hmm_mem
  rcases exists_of_shiftMask_and_ne_zero pEnd pMid shifts hNeZero with ⟨s, hs_mem, hpEnd, hpMid⟩
  have hsOk := (List.all_eq_true.mp hShiftsOk) s hs_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsOk
  rcases hsOk with ⟨hs_lt, hSeam1B⟩
  refine ⟨s, hs_lt, checkSwarLinear28_sound _ hSeam1B, ?_, ?_⟩
  · have hc2 := CodeBST.allB_contains good112 h112 hpEnd
    unfold checkSeam2Code at hc2
    dsimp only at hc2
    rw [unpackBits1_slice_packBits1 U_end s 112 (by omega)] at hc2
    exact checkSwarLinear28_sound _ hc2
  · dsimp [pMid] at hpMid
    have hsu : s + uLen ≤ U_mid.length := by
      rw [hMidLen]; dsimp [uLen]; cases nOdd <;> cases kOdd <;> (simp at *; omega)
    have hslice_u : unpackBits1 uLen (((packBits1 U_mid) / (2 ^ s)) % (2 ^ uLen)) =
        (U_mid.drop s).take uLen :=
      unpackBits1_slice_packBits1 U_mid s uLen hsu
    have hmid_eq : midSynOfCode nOdd kOdd ((W136.drop s).headD false) uLen
        (((packBits1 U_mid) / (2 ^ s)) % (2 ^ uLen)) =
        midSynWord W136 U_mid nOdd kOdd s := by
      unfold midSynOfCode midSynWord
      dsimp only
      rw [hslice_u]
      cases nOdd <;> cases kOdd <;> rfl
    by_cases hbranch : (!nOdd && !kOdd && (W136.drop s).headD false) = true
    · rw [hbranch] at hpMid
      simp only [↓reduceIte] at hpMid
      have hboth : (!nOdd && !kOdd) = true ∧ (W136.drop s).headD false = true :=
        Bool.and_eq_true_iff.mp hbranch
      have hMidT' : goodMidT.allB (checkMidCode nOdd kOdd true uLen) = true := by
        rw [hboth.1] at hMidT
        exact hMidT
      have hcm := CodeBST.allB_contains goodMidT hMidT' hpMid
      unfold checkMidCode at hcm
      dsimp only [uLen] at hcm ⊢
      have htrue_eq : midSynOfCode nOdd kOdd true (if nOdd && !kOdd then 110 else 111)
          (((packBits1 U_mid) / (2 ^ s)) % (2 ^ (if nOdd && !kOdd then 110 else 111))) =
          midSynOfCode nOdd kOdd ((W136.drop s).headD false) (if nOdd && !kOdd then 110 else 111)
            (((packBits1 U_mid) / (2 ^ s)) % (2 ^ (if nOdd && !kOdd then 110 else 111))) := by
        rw [hboth.2]
      dsimp only [uLen] at hmid_eq
      rw [htrue_eq, hmid_eq] at hcm
      exact checkSwarCyclicRange_sound _ _ _ hcm
    · simp only [hbranch, Bool.false_eq_true, ↓reduceIte] at hpMid
      have hcm := CodeBST.allB_contains goodMidF hMidF hpMid
      unfold checkMidCode at hcm
      dsimp only [uLen] at hcm hmid_eq ⊢
      have hfalse_eq : midSynOfCode nOdd kOdd false (if nOdd && !kOdd then 110 else 111)
          (((packBits1 U_mid) / (2 ^ s)) % (2 ^ (if nOdd && !kOdd then 110 else 111))) =
          midSynOfCode nOdd kOdd ((W136.drop s).headD false) (if nOdd && !kOdd then 110 else 111)
            (((packBits1 U_mid) / (2 ^ s)) % (2 ^ (if nOdd && !kOdd then 110 else 111))) := by
        cases nOdd <;> cases kOdd
        · have hhd_f : (W136.drop s).headD false = false := Bool.eq_false_iff.mpr hbranch
          rw [hhd_f]
        · rfl
        · rfl
        · rfl
      rw [hfalse_eq, hmid_eq] at hcm
      exact checkSwarCyclicRange_sound _ _ _ hcm

end TruthMines.Results.CyclicAbelianPowers
