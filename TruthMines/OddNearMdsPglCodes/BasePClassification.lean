import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import TruthMines.OddNearMdsPglCodes.Defs

/-!
# Base-`p` Classification of `6`-Element Weight Sets for Odd Prime Powers

This module proves the pure arithmetic classification theorem (`baseP_weightSet_classification`):
for an odd prime `prime`, height `height ≥ 1` with `7 ≤ prime ^ height`, even degree
`1 ≤ deg < prime ^ height - 1`, and a `6`-element subset `weightSet ⊆ {0, ..., prime ^ height - 2}`
containing `0` and `deg`, downward-closed under `DigitLe prime`, with `deg` maximal under
`DigitLe prime` in `weightSet`, and closed under the involution
`a ↦ (deg + (prime ^ height - 1) - a) % (prime ^ height - 1)`, the ONLY solution is
`prime = 3`, `height = 2`, `deg = 4`, and `weightSet = {0, 1, 2, 3, 4, 6}`.
-/

set_option autoImplicit false

namespace OddNearMdsPglCodes

open scoped BigOperators

/-- The `idx`-th base-`base` digit of `val`. -/
def baseDigit (base idx val : ℕ) : ℕ :=
  (val / base ^ idx) % base

lemma baseDigit_lt {base : ℕ} (hbase : 0 < base) (idx val : ℕ) :
    baseDigit base idx val < base :=
  Nat.mod_lt _ hbase

lemma baseDigit_zero_val (base idx : ℕ) : baseDigit base idx 0 = 0 := by
  simp [baseDigit]

lemma baseDigit_eq_zero_of_lt_pow {base idx exp val : ℕ} (hlt : val < base ^ exp)
    (hle : exp ≤ idx) : baseDigit base idx val = 0 := by
  unfold baseDigit
  rcases Nat.eq_zero_or_pos base with rfl | hpos
  · cases idx with
    | zero =>
        have hexp : exp = 0 := by omega
        subst hexp
        simp only [pow_zero] at hlt
        have hvalZero : val = 0 := by omega
        simp [hvalZero]
    | succ _ => simp
  · have hpow : base ^ exp ≤ base ^ idx := Nat.pow_le_pow_right hpos hle
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hpow), Nat.zero_mod]

lemma sum_baseDigit_mul_pow {base : ℕ} (hbase : 1 < base) :
    ∀ (height val : ℕ), val < base ^ height →
      ∑ idx ∈ Finset.range height, baseDigit base idx val * base ^ idx = val
  | 0, val, hlt => by
      simp only [pow_zero] at hlt
      have hzero : val = 0 := by omega
      simp [hzero]
  | height + 1, val, hlt => by
      have hpos : 0 < base := by omega
      have hdivLt : val / base < base ^ height := by
        rw [Nat.div_lt_iff_lt_mul hpos]
        simpa [pow_succ, mul_comm] using hlt
      rw [Finset.sum_range_succ']
      have htail :
          ∑ idx ∈ Finset.range height, baseDigit base (idx + 1) val * base ^ (idx + 1) =
            base * ∑ idx ∈ Finset.range height, baseDigit base idx (val / base) * base ^ idx := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        have hdig : baseDigit base (idx + 1) val = baseDigit base idx (val / base) := by
          simp [baseDigit, pow_succ', Nat.div_div_eq_div_mul]
        rw [hdig, pow_succ']
        ring
      rw [htail, sum_baseDigit_mul_pow hbase height (val / base) hdivLt]
      simp only [baseDigit, pow_zero, Nat.div_one, mul_one]
      have hmod := Nat.div_add_mod val base
      omega

lemma baseDigit_ext {base height valLeft valRight : ℕ} (hbase : 1 < base)
    (hLeft : valLeft < base ^ height) (hRight : valRight < base ^ height)
    (hdig : ∀ idx < height, baseDigit base idx valLeft = baseDigit base idx valRight) :
    valLeft = valRight := by
  rw [← sum_baseDigit_mul_pow hbase height valLeft hLeft,
    ← sum_baseDigit_mul_pow hbase height valRight hRight]
  refine Finset.sum_congr rfl fun idx hidx => ?_
  rw [hdig idx (Finset.mem_range.mp hidx)]

lemma digitLe_le {base low high : ℕ} (hbase : 1 < base) (hle : DigitLe base low high) :
    low ≤ high := by
  set bound := low + high + 1
  have hltLow : low < base ^ bound := by
    have hpow : bound < base ^ bound := Nat.lt_pow_self hbase
    omega
  have hltHigh : high < base ^ bound := by
    have hpow : bound < base ^ bound := Nat.lt_pow_self hbase
    omega
  rw [← sum_baseDigit_mul_pow hbase bound low hltLow,
    ← sum_baseDigit_mul_pow hbase bound high hltHigh]
  exact Finset.sum_le_sum fun idx _ => Nat.mul_le_mul_right _ (hle idx)

lemma sum_lt_pow_of_digits_lt {base : ℕ} (hbase : 0 < base) :
    ∀ (height : ℕ) (digits : ℕ → ℕ), (∀ idx < height, digits idx < base) →
      ∑ idx ∈ Finset.range height, digits idx * base ^ idx < base ^ height
  | 0, _, _ => by simp
  | height + 1, digits, hlt => by
      rw [Finset.sum_range_succ]
      have hprev := sum_lt_pow_of_digits_lt hbase height digits (fun idx hidx => hlt idx (by omega))
      have hlast : digits height ≤ base - 1 := by
        have := hlt height (by omega)
        omega
      have hmul : digits height * base ^ height ≤ (base - 1) * base ^ height :=
        Nat.mul_le_mul_right _ hlast
      have hpow : (base - 1) * base ^ height + base ^ height = base ^ (height + 1) := by
        rw [pow_succ']
        cases base with
        | zero => omega
        | succ prev => simp [Nat.succ_mul]
      omega

lemma baseDigit_sum_lt {base : ℕ} (hbase : 1 < base) :
    ∀ (height : ℕ) (digits : ℕ → ℕ), (∀ idx < height, digits idx < base) →
      ∀ idx : ℕ,
        baseDigit base idx (∑ pos ∈ Finset.range height, digits pos * base ^ pos) =
          if idx < height then digits idx else 0
  | 0, _, _, idx => by simp [baseDigit]
  | height + 1, digits, hlt, idx => by
      have hpos : 0 < base := by omega
      have hsplit :
          ∑ pos ∈ Finset.range (height + 1), digits pos * base ^ pos =
            digits 0 + base * ∑ pos ∈ Finset.range height, digits (pos + 1) * base ^ pos := by
        rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun pos _ => ?_
        rw [pow_succ']
        ring
      have hzero : digits 0 < base := hlt 0 (by omega)
      cases idx with
      | zero =>
          simp only [baseDigit, pow_zero, Nat.div_one, Nat.zero_lt_succ, ↓reduceIte]
          rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzero]
      | succ prev =>
          have hdiv :
              (∑ pos ∈ Finset.range (height + 1), digits pos * base ^ pos) / base =
                ∑ pos ∈ Finset.range height, digits (pos + 1) * base ^ pos := by
            rw [hsplit, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hzero, zero_add]
          have hdig :
              baseDigit base (prev + 1) (∑ pos ∈ Finset.range (height + 1), digits pos * base ^ pos) =
                baseDigit base prev ((∑ pos ∈ Finset.range (height + 1), digits pos * base ^ pos) / base) := by
            simp [baseDigit, pow_succ', Nat.div_div_eq_div_mul]
          rw [hdig, hdiv, baseDigit_sum_lt hbase height (fun pos => digits (pos + 1))
            (fun pos hpos' => hlt (pos + 1) (by omega)) prev]
          by_cases hlt' : prev < height
          · simp [hlt']
          · have hnot : ¬ prev + 1 < height + 1 := by omega
            simp [hlt', hnot]

lemma baseDigit_pow_self {base : ℕ} (hbase : 1 < base) (pos idx : ℕ) :
    baseDigit base idx (base ^ pos) = if idx = pos then 1 else 0 := by
  have hsum : base ^ pos = ∑ j ∈ Finset.range (pos + 1), (if j = pos then 1 else 0) * base ^ j := by
    simp
  rw [hsum, baseDigit_sum_lt hbase (pos + 1) (fun j => if j = pos then 1 else 0)
    (fun j _ => by split_ifs <;> omega) idx]
  by_cases heq : idx = pos
  · subst heq; simp
  · split_ifs <;> simp

lemma baseDigit_mul_pow_self {base coeff : ℕ} (hbase : 1 < base) (hcoeff : coeff < base)
    (pos idx : ℕ) :
    baseDigit base idx (coeff * base ^ pos) = if idx = pos then coeff else 0 := by
  have hsum : coeff * base ^ pos =
      ∑ j ∈ Finset.range (pos + 1), (if j = pos then coeff else 0) * base ^ j := by
    simp
  rw [hsum, baseDigit_sum_lt hbase (pos + 1) (fun j => if j = pos then coeff else 0)
    (fun j _ => by split_ifs <;> omega) idx]
  by_cases heq : idx = pos
  · subst heq; simp
  · split_ifs <;> simp

lemma digitLe_of_small_le {base small high : ℕ} (hsmall : small < base)
    (hle : small ≤ baseDigit base 0 high) : DigitLe base small high := by
  intro idx
  cases idx with
  | zero =>
      simp only [pow_zero, Nat.div_one, Nat.mod_eq_of_lt hsmall]
      simpa [baseDigit] using hle
  | succ prev =>
      have hlt : small < base ^ (prev + 1) := by
        have hpow : base ≤ base ^ (prev + 1) := by
          calc
            base = base ^ 1 := (pow_one base).symm
            _ ≤ base ^ (prev + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
      exact Nat.zero_le _

lemma digitLe_mul_pow {base coeff pos high : ℕ} (hbase : 1 < base) (hcoeff : coeff < base)
    (hle : coeff ≤ baseDigit base pos high) : DigitLe base (coeff * base ^ pos) high := by
  intro idx
  change baseDigit base idx (coeff * base ^ pos) ≤ baseDigit base idx high
  rw [baseDigit_mul_pow_self hbase hcoeff pos idx]
  split_ifs with heq
  · subst heq; exact hle
  · exact Nat.zero_le _

lemma digitLe_pow_add_pow {base posLow posHigh high : ℕ} (hbase : 1 < base) (hne : posLow ≠ posHigh)
    (hLow : 1 ≤ baseDigit base posLow high) (hHigh : 1 ≤ baseDigit base posHigh high) :
    DigitLe base (base ^ posLow + base ^ posHigh) high := by
  let top := max posLow posHigh + 1
  let digs : ℕ → ℕ := fun j => if j = posLow then 1 else if j = posHigh then 1 else 0
  have hsum : base ^ posLow + base ^ posHigh = ∑ j ∈ Finset.range top, digs j * base ^ j := by
    have hmemLow : posLow ∈ Finset.range top := Finset.mem_range.mpr (by omega)
    have hmemHigh : posHigh ∈ Finset.range top := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmemLow]
    have hmemHigh' : posHigh ∈ (Finset.range top).erase posLow :=
      Finset.mem_erase.mpr ⟨hne.symm, hmemHigh⟩
    rw [← Finset.add_sum_erase _ _ hmemHigh']
    have hrest : ∑ j ∈ ((Finset.range top).erase posLow).erase posHigh, digs j * base ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjHigh : j ≠ posHigh := (Finset.mem_erase.mp hj).1
      have hjLow : j ≠ posLow := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [digs, hjLow, hjHigh]
    rw [hrest, add_zero]
    simp [digs, hne.symm]
  intro idx
  change baseDigit base idx (base ^ posLow + base ^ posHigh) ≤ baseDigit base idx high
  rw [hsum, baseDigit_sum_lt hbase top digs (fun j _ => by dsimp [digs]; split_ifs <;> omega) idx]
  split_ifs with hlt
  · dsimp [digs]
    split_ifs with heqLow heqHigh
    · subst heqLow; exact hLow
    · subst heqHigh; exact hHigh
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- Base-`base` downward-closed set `{sub < base ^ height | DigitLe base sub val}`. -/
noncomputable def downsetFinset (base height val : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (base ^ height)).filter (fun sub => DigitLe base sub val)

lemma mem_downsetFinset {base height val sub : ℕ} :
    sub ∈ downsetFinset base height val ↔ sub < base ^ height ∧ DigitLe base sub val := by
  classical
  simp [downsetFinset]

lemma card_downsetFinset {base height val : ℕ} (hbase : 1 < base) :
    (downsetFinset base height val).card =
      ∏ idx ∈ Finset.range height, (baseDigit base idx val + 1) := by
  classical
  have hpos : 0 < base := by omega
  let box : Finset (Fin height → ℕ) :=
    Fintype.piFinset fun idx : Fin height => Finset.range (baseDigit base idx.val val + 1)
  have hbij : box.card = (downsetFinset base height val).card := by
    refine Finset.card_bij (fun vec _ => ∑ idx : Fin height, vec idx * base ^ idx.val) ?_ ?_ ?_
    · intro vec hvec
      have hvecLt : ∀ idx : Fin height, vec idx ≤ baseDigit base idx.val val := by
        intro idx
        have hmem := (Fintype.mem_piFinset.mp hvec) idx
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
      let extDig : ℕ → ℕ := fun idx => if hlt : idx < height then vec ⟨idx, hlt⟩ else 0
      have hsumEq :
          ∑ idx : Fin height, vec idx * base ^ idx.val =
            ∑ idx ∈ Finset.range height, extDig idx * base ^ idx := by
        rw [← Fin.sum_univ_eq_sum_range (fun idx => extDig idx * base ^ idx)]
        refine Finset.sum_congr rfl fun idx _ => ?_
        simp [extDig]
      have hextLt : ∀ idx < height, extDig idx < base := by
        intro idx hlt
        have hle : vec ⟨idx, hlt⟩ ≤ baseDigit base idx val := hvecLt ⟨idx, hlt⟩
        have hbd : baseDigit base idx val < base := baseDigit_lt hpos idx val
        simp only [extDig, hlt, ↓reduceDIte]
        omega
      rw [hsumEq, mem_downsetFinset]
      refine ⟨sum_lt_pow_of_digits_lt hpos height extDig hextLt, ?_⟩
      intro idx
      change baseDigit base idx (∑ pos ∈ Finset.range height, extDig pos * base ^ pos) ≤
        baseDigit base idx val
      rw [baseDigit_sum_lt hbase height extDig hextLt idx]
      split_ifs with hlt
      · simpa [extDig, hlt] using hvecLt ⟨idx, hlt⟩
      · exact Nat.zero_le _
    · intro vecLeft hLeft vecRight hRight heq
      let extLeft : ℕ → ℕ := fun idx => if hlt : idx < height then vecLeft ⟨idx, hlt⟩ else 0
      let extRight : ℕ → ℕ := fun idx => if hlt : idx < height then vecRight ⟨idx, hlt⟩ else 0
      have hsumLeft :
          ∑ idx : Fin height, vecLeft idx * base ^ idx.val =
            ∑ idx ∈ Finset.range height, extLeft idx * base ^ idx := by
        rw [← Fin.sum_univ_eq_sum_range (fun idx => extLeft idx * base ^ idx)]
        refine Finset.sum_congr rfl fun idx _ => by simp [extLeft]
      have hsumRight :
          ∑ idx : Fin height, vecRight idx * base ^ idx.val =
            ∑ idx ∈ Finset.range height, extRight idx * base ^ idx := by
        rw [← Fin.sum_univ_eq_sum_range (fun idx => extRight idx * base ^ idx)]
        refine Finset.sum_congr rfl fun idx _ => by simp [extRight]
      have hltLeft : ∀ idx < height, extLeft idx < base := by
        intro idx hlt
        have hmem := (Fintype.mem_piFinset.mp hLeft) ⟨idx, hlt⟩
        have hle : vecLeft ⟨idx, hlt⟩ ≤ baseDigit base idx val :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
        have hbd : baseDigit base idx val < base := baseDigit_lt hpos idx val
        simp only [extLeft, hlt, ↓reduceDIte]
        omega
      have hltRight : ∀ idx < height, extRight idx < base := by
        intro idx hlt
        have hmem := (Fintype.mem_piFinset.mp hRight) ⟨idx, hlt⟩
        have hle : vecRight ⟨idx, hlt⟩ ≤ baseDigit base idx val :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
        have hbd : baseDigit base idx val < base := baseDigit_lt hpos idx val
        simp only [extRight, hlt, ↓reduceDIte]
        omega
      rw [hsumLeft, hsumRight] at heq
      ext ⟨idx, hlt⟩
      have hdig := congr_arg (baseDigit base idx) heq
      rw [baseDigit_sum_lt hbase height extLeft hltLeft idx,
        baseDigit_sum_lt hbase height extRight hltRight idx] at hdig
      simpa [extLeft, extRight, hlt] using hdig
    · intro sub hsub
      rw [mem_downsetFinset] at hsub
      refine ⟨fun idx : Fin height => baseDigit base idx.val sub, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro idx
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact hsub.2 idx.val
      · rw [Fin.sum_univ_eq_sum_range (fun idx => baseDigit base idx sub * base ^ idx)]
        exact sum_baseDigit_mul_pow hbase height sub hsub.1
  rw [← hbij, Fintype.card_piFinset]
  simp only [Finset.card_range]
  rw [Fin.prod_univ_eq_prod_range (fun idx => baseDigit base idx val + 1)]

lemma even_iff_even_sum_baseDigit {base height val : ℕ} (hbase : 1 < base) (hodd : Odd base)
    (hval : val < base ^ height) :
    Even val ↔ Even (∑ idx ∈ Finset.range height, baseDigit base idx val) := by
  have hmod :
      (∑ idx ∈ Finset.range height, baseDigit base idx val * base ^ idx) % 2 =
        (∑ idx ∈ Finset.range height, baseDigit base idx val) % 2 := by
    have hpowOdd : ∀ idx : ℕ, base ^ idx % 2 = 1 := fun idx =>
      Nat.odd_iff.mp (hodd.pow : Odd (base ^ idx))
    clear hval
    induction height with
    | zero => simp
    | succ prev ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_mod, ih,
          Nat.mul_mod, hpowOdd prev, mul_one, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.even_iff, Nat.even_iff]
  conv_lhs => rw [← sum_baseDigit_mul_pow hbase height val hval]
  rw [hmod]

section FrobeniusShift

/-- One Frobenius multiplication step `val ↦ (base * val) % (base ^ height - 1)`. -/
def frobStep (base height val : ℕ) : ℕ :=
  (base * val) % (base ^ height - 1)

lemma frobStep_eq_shift {base height val : ℕ} (hbase : 1 < base) (hheight : 1 ≤ height)
    (hval : val < base ^ height - 1) :
    frobStep base height val =
      base * (val % base ^ (height - 1)) + val / base ^ (height - 1) := by
  have hpowSplit : base ^ height = base * base ^ (height - 1) := by
    conv_lhs => rw [show height = (height - 1) + 1 by omega, pow_succ']
  have hposPrev : 0 < base ^ (height - 1) := pow_pos (by omega) _
  have hdivMod := Nat.div_add_mod val (base ^ (height - 1))
  set quo := val / base ^ (height - 1)
  set rem := val % base ^ (height - 1)
  have hremLt : rem < base ^ (height - 1) := Nat.mod_lt val hposPrev
  have hvalEq : val = base ^ (height - 1) * quo + rem := hdivMod.symm
  have hquoLt : quo < base := by
    rw [Nat.div_lt_iff_lt_mul hposPrev]
    have hpow : base ^ height = base * base ^ (height - 1) := hpowSplit
    omega
  have hsubBase : base * (base ^ (height - 1) - 1) = base ^ height - base := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← hpowSplit]
  have hpowGe : base ≤ base ^ height := by
    calc
      base = base ^ 1 := (pow_one base).symm
      _ ≤ base ^ height := Nat.pow_le_pow_right (by omega) hheight
  have hshiftLt : base * rem + quo < base ^ height - 1 := by
    by_contra hge
    push Not at hge
    have hleRem : rem ≤ base ^ (height - 1) - 1 := by omega
    have hleQuo : quo ≤ base - 1 := by omega
    have hmax : base * rem + quo ≤ base ^ height - 1 := by
      have hmul : base * rem ≤ base * (base ^ (height - 1) - 1) := Nat.mul_le_mul_left base hleRem
      omega
    have heqMax : base * rem + quo = base ^ height - 1 := by omega
    have hremEq : rem = base ^ (height - 1) - 1 := by
      by_contra hne
      have hremStrict : rem + 1 ≤ base ^ (height - 1) - 1 := by omega
      have hmul : base * (rem + 1) ≤ base * (base ^ (height - 1) - 1) :=
        Nat.mul_le_mul_left base hremStrict
      have hexp : base * (rem + 1) = base * rem + base := by ring
      omega
    have hquoEq : quo = base - 1 := by
      rw [hremEq] at heqMax
      omega
    have hvalMax : val = base ^ height - 1 := by
      rw [hvalEq, hremEq, hquoEq]
      have hmul : base ^ (height - 1) * (base - 1) = base ^ height - base ^ (height - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, mul_comm, ← hpowSplit]
      have hpowLe : base ^ (height - 1) ≤ base ^ height :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  have hmulEq : base * val = (base * rem + quo) + quo * (base ^ height - 1) := by
    have hmulSub : quo * (base ^ height - 1) = quo * base ^ height - quo := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    have hpowPos : 1 ≤ base ^ height := Nat.one_le_pow _ _ (by omega)
    have hleQ : quo ≤ quo * base ^ height := Nat.le_mul_of_pos_right quo hpowPos
    have hstep : base * val = base * (base ^ (height - 1) * quo) + base * rem := by
      rw [hvalEq, mul_add]
    have hassoc : base * (base ^ (height - 1) * quo) = quo * base ^ height := by
      rw [hpowSplit]; ring
    rw [hmulSub, hstep, hassoc]
    omega
  unfold frobStep
  rw [hmulEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hshiftLt]

lemma frobStep_lt {base height val : ℕ} (hbase : 1 < base) (hheight : 1 ≤ height) :
    frobStep base height val < base ^ height - 1 := by
  have hpow : 1 < base ^ height := by
    calc
      1 < base := hbase
      _ = base ^ 1 := (pow_one base).symm
      _ ≤ base ^ height := Nat.pow_le_pow_right (by omega) hheight
  exact Nat.mod_lt _ (by omega)

lemma baseDigit_frobStep {base height val idx : ℕ} (hbase : 1 < base) (hheight : 1 ≤ height)
    (hval : val < base ^ height - 1) :
    baseDigit base idx (frobStep base height val) =
      if idx = 0 then baseDigit base (height - 1) val
      else if idx < height then baseDigit base (idx - 1) val
      else 0 := by
  have hpos : 0 < base := by omega
  have hpowPos : 1 ≤ base ^ height := Nat.one_le_pow _ _ hpos
  have hvalLt : val < base ^ height := by omega
  rw [frobStep_eq_shift hbase hheight hval]
  have hquoLt : val / base ^ (height - 1) < base := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hpos _)]
    have hpowSplit : base ^ height = base * base ^ (height - 1) := by
      conv_lhs => rw [show height = (height - 1) + 1 by omega, pow_succ']
    omega
  have htopDig : baseDigit base (height - 1) val = val / base ^ (height - 1) := by
    unfold baseDigit
    exact Nat.mod_eq_of_lt hquoLt
  cases idx with
  | zero =>
      simp only [↓reduceIte, baseDigit, pow_zero, Nat.div_one]
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hquoLt]
  | succ prev =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hdiv :
          (base * (val % base ^ (height - 1)) + val / base ^ (height - 1)) / base =
            val % base ^ (height - 1) := by
        rw [add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hquoLt, zero_add]
      have hdig :
          baseDigit base (prev + 1)
              (base * (val % base ^ (height - 1)) + val / base ^ (height - 1)) =
            baseDigit base prev (val % base ^ (height - 1)) := by
        have hstep :
            baseDigit base (prev + 1)
                (base * (val % base ^ (height - 1)) + val / base ^ (height - 1)) =
              baseDigit base prev
                ((base * (val % base ^ (height - 1)) + val / base ^ (height - 1)) / base) := by
          simp [baseDigit, pow_succ', Nat.div_div_eq_div_mul]
        rw [hstep, hdiv]
      rw [hdig]
      split_ifs with hlt
      · have hprevLt : prev < height - 1 := by omega
        have hpowSplit : base ^ (height - 1) = base ^ (prev + 1) * base ^ (height - 1 - (prev + 1)) := by
          rw [← pow_add]
          congr 1
          omega
        have hmodVal :
            (val % base ^ (height - 1)) / base ^ prev % base = (val / base ^ prev) % base := by
          have hdvd : base ^ (prev + 1) ∣ base ^ (height - 1) := ⟨base ^ (height - 1 - (prev + 1)), hpowSplit⟩
          have hremMod : (val % base ^ (height - 1)) % base ^ (prev + 1) = val % base ^ (prev + 1) :=
            Nat.mod_mod_of_dvd val hdvd
          have hdivMod : ∀ n : ℕ, (n / base ^ prev) % base = (n % base ^ (prev + 1)) / base ^ prev := by
            intro n
            rw [pow_succ, Nat.mod_mul_right_div_self]
          rw [hdivMod, hdivMod, hremMod]
        exact hmodVal
      · exact baseDigit_eq_zero_of_lt_pow (Nat.mod_lt val (pow_pos hpos _)) (by omega)

lemma frobStep_injOn {base height : ℕ} (hbase : 1 < base) (hheight : 1 ≤ height) :
    Set.InjOn (frobStep base height) {val | val < base ^ height - 1} := by
  intro valLeft hLeft valRight hRight heq
  have hpowPos : 1 ≤ base ^ height := Nat.one_le_pow _ _ (by omega)
  have hltLeft : valLeft < base ^ height := by
    change valLeft < base ^ height - 1 at hLeft; omega
  have hltRight : valRight < base ^ height := by
    change valRight < base ^ height - 1 at hRight; omega
  apply baseDigit_ext hbase hltLeft hltRight
  intro idx hidx
  by_cases hlast : idx = height - 1
  · subst hlast
    have hdig := congr_arg (baseDigit base 0) heq
    rw [baseDigit_frobStep hbase hheight hLeft, baseDigit_frobStep hbase hheight hRight] at hdig
    simpa using hdig
  · have hdig := congr_arg (baseDigit base (idx + 1)) heq
    rw [baseDigit_frobStep hbase hheight hLeft, baseDigit_frobStep hbase hheight hRight] at hdig
    have hltNext : idx + 1 < height := by omega
    simpa [hltNext] using hdig

lemma frobStep_digitLe_iff {base height low high : ℕ} (hbase : 1 < base) (hheight : 1 ≤ height)
    (hLow : low < base ^ height - 1) (hHigh : high < base ^ height - 1) :
    DigitLe base (frobStep base height low) (frobStep base height high) ↔ DigitLe base low high := by
  have hpowPos : 1 ≤ base ^ height := Nat.one_le_pow _ _ (by omega)
  constructor
  · intro hle idx
    change baseDigit base idx low ≤ baseDigit base idx high
    by_cases hlt : idx < height
    · by_cases hlast : idx = height - 1
      · subst hlast
        have hzero := hle 0
        change baseDigit base 0 (frobStep base height low) ≤
          baseDigit base 0 (frobStep base height high) at hzero
        rw [baseDigit_frobStep hbase hheight hLow, baseDigit_frobStep hbase hheight hHigh] at hzero
        simpa using hzero
      · have hnext := hle (idx + 1)
        change baseDigit base (idx + 1) (frobStep base height low) ≤
          baseDigit base (idx + 1) (frobStep base height high) at hnext
        rw [baseDigit_frobStep hbase hheight hLow, baseDigit_frobStep hbase hheight hHigh] at hnext
        have hltNext : idx + 1 < height := by omega
        simpa [hltNext] using hnext
    · rw [baseDigit_eq_zero_of_lt_pow (by omega : low < base ^ height) (by omega)]
      exact Nat.zero_le _
  · intro hle idx
    change baseDigit base idx (frobStep base height low) ≤
      baseDigit base idx (frobStep base height high)
    rw [baseDigit_frobStep hbase hheight hLow, baseDigit_frobStep hbase hheight hHigh]
    split_ifs
    · exact hle (height - 1)
    · exact hle (idx - 1)
    · exact le_rfl

lemma frobStep_even_iff {base height val : ℕ} (hodd : Odd base) :
    Even (frobStep base height val) ↔ Even val := by
  have hmodEven : Even (base ^ height - 1) := by
    have hpowOdd : Odd (base ^ height) := hodd.pow
    obtain ⟨half, hhalf⟩ := hpowOdd
    exact ⟨half, by omega⟩
  have hmodTwo : (frobStep base height val) % 2 = (base * val) % 2 := by
    unfold frobStep
    have hdvd : 2 ∣ base ^ height - 1 := even_iff_two_dvd.mp hmodEven
    exact Nat.mod_mod_of_dvd (base * val) hdvd
  rw [Nat.even_iff, Nat.even_iff, hmodTwo, Nat.mul_mod, Nat.odd_iff.mp hodd, one_mul, Nat.mod_mod]

lemma frobStep_inv {base height deg val : ℕ} (hbase : 1 < base) (hheight : 1 ≤ height)
    (hdeg : deg < base ^ height - 1) (hval : val < base ^ height - 1) :
    frobStep base height ((deg + (base ^ height - 1) - val) % (base ^ height - 1)) =
      (frobStep base height deg + (base ^ height - 1) - frobStep base height val) %
        (base ^ height - 1) := by
  set modVal := base ^ height - 1
  have hmodPos : 0 < modVal := by
    have hpow : 1 < base ^ height := by
      calc
        1 < base := hbase
        _ = base ^ 1 := (pow_one base).symm
        _ ≤ base ^ height := Nat.pow_le_pow_right (by omega) hheight
    omega
  have hfrobVal : frobStep base height val < modVal := frobStep_lt hbase hheight
  have hleftMod :
      frobStep base height ((deg + modVal - val) % modVal) ≡
        base * (deg + modVal - val) [MOD modVal] := by
    dsimp only [frobStep, Nat.ModEq]
    rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have haddLeft :
      frobStep base height ((deg + modVal - val) % modVal) + frobStep base height val ≡
        frobStep base height deg [MOD modVal] := by
    have hstepA :
        frobStep base height ((deg + modVal - val) % modVal) + frobStep base height val ≡
          base * (deg + modVal - val) + base * val [MOD modVal] := by
      refine Nat.ModEq.add hleftMod ?_
      exact Nat.mod_modEq (base * val) modVal
    have hstepB : base * (deg + modVal - val) + base * val = base * deg + base * modVal := by
      have hle : val ≤ deg + modVal := by omega
      rw [← mul_add, Nat.sub_add_cancel hle, mul_add]
    have hstepC : base * deg + base * modVal ≡ frobStep base height deg [MOD modVal] := by
      dsimp only [frobStep, Nat.ModEq]
      rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
    rw [hstepB] at hstepA
    exact hstepA.trans hstepC
  have haddRight :
      (frobStep base height deg + modVal - frobStep base height val) % modVal +
          frobStep base height val ≡
        frobStep base height deg [MOD modVal] := by
    have hle : frobStep base height val ≤ frobStep base height deg + modVal := by omega
    have hstepA :
        (frobStep base height deg + modVal - frobStep base height val) % modVal +
            frobStep base height val ≡
          (frobStep base height deg + modVal - frobStep base height val) +
            frobStep base height val [MOD modVal] :=
      Nat.ModEq.add_right _ (Nat.mod_modEq _ modVal)
    rw [Nat.sub_add_cancel hle] at hstepA
    have hstepB : frobStep base height deg + modVal ≡ frobStep base height deg [MOD modVal] := by
      dsimp only [Nat.ModEq]
      rw [Nat.add_mod_right]
    exact hstepA.trans hstepB
  have hmodEq :
      frobStep base height ((deg + modVal - val) % modVal) ≡
        (frobStep base height deg + modVal - frobStep base height val) % modVal [MOD modVal] :=
    Nat.ModEq.add_right_cancel' (frobStep base height val) (haddLeft.trans haddRight.symm)
  have hltL : frobStep base height ((deg + modVal - val) % modVal) < modVal :=
    frobStep_lt hbase hheight
  have hltR : (frobStep base height deg + modVal - frobStep base height val) % modVal < modVal :=
    Nat.mod_lt _ hmodPos
  change _ % modVal = _ % modVal at hmodEq
  rwa [Nat.mod_eq_of_lt hltL, Nat.mod_eq_of_lt hltR] at hmodEq

end FrobeniusShift

section Classification

/-- Bundled configuration of a `6`-element weight set over `𝔽_{prime ^ height}`. -/
structure WeightSetConfig (prime height deg : ℕ) (weightSet : Finset ℕ) : Prop where
  hprime : prime.Prime
  hodd : Odd prime
  hheight : 1 ≤ height
  hq : 7 ≤ prime ^ height
  hdegEven : Even deg
  hdegPos : 1 ≤ deg
  hdegLt : deg < prime ^ height - 1
  hSub : ∀ exp ∈ weightSet, exp < prime ^ height - 1
  hCard : weightSet.card = 6
  hZero : 0 ∈ weightSet
  hDeg : deg ∈ weightSet
  hDown : ∀ exp ∈ weightSet, ∀ sub, DigitLe prime sub exp → sub ∈ weightSet
  hMax : ∀ exp ∈ weightSet, exp ≠ deg → ¬ DigitLe prime deg exp
  hInv : ∀ exp ∈ weightSet,
    (deg + (prime ^ height - 1) - exp) % (prime ^ height - 1) ∈ weightSet

lemma weightSetConfig_frobStep {prime height deg : ℕ} {weightSet : Finset ℕ}
    (cfg : WeightSetConfig prime height deg weightSet) :
    WeightSetConfig prime height (frobStep prime height deg)
      (weightSet.image (frobStep prime height)) := by
  have hbase : 1 < prime := cfg.hprime.one_lt
  have hinj := frobStep_injOn hbase cfg.hheight
  have hpowSeven : 7 ≤ prime ^ height := cfg.hq
  refine
    { hprime := cfg.hprime
      hodd := cfg.hodd
      hheight := cfg.hheight
      hq := cfg.hq
      hdegEven := (frobStep_even_iff cfg.hodd).mpr cfg.hdegEven
      hdegPos := by
        by_contra hzero
        have hfZero : frobStep prime height deg = 0 := by omega
        have hfz : frobStep prime height deg = frobStep prime height 0 := by
          rw [hfZero]; simp [frobStep]
        have hdegZero : deg = 0 := hinj cfg.hdegLt (by show 0 < prime ^ height - 1; omega) hfz
        have := cfg.hdegPos
        omega
      hdegLt := frobStep_lt hbase cfg.hheight
      hSub := by
        intro exp hexp
        obtain ⟨orig, _, rfl⟩ := Finset.mem_image.mp hexp
        exact frobStep_lt hbase cfg.hheight
      hCard := by
        rw [Finset.card_image_of_injOn (hinj.mono fun x hx => cfg.hSub x hx), cfg.hCard]
      hZero := by
        refine Finset.mem_image.mpr ⟨0, cfg.hZero, by simp [frobStep]⟩
      hDeg := Finset.mem_image_of_mem _ cfg.hDeg
      hDown := by
        intro exp hexp sub hle
        obtain ⟨orig, horig, rfl⟩ := Finset.mem_image.mp hexp
        have horigLt := cfg.hSub orig horig
        have hsubLt : sub < prime ^ height - 1 := by
          have hsubLe := digitLe_le hbase hle
          have hfLt := frobStep_lt hbase cfg.hheight (val := orig)
          omega
        let invDig : ℕ → ℕ := fun idx =>
          if idx + 1 < height then baseDigit prime (idx + 1) sub
          else if idx = height - 1 then baseDigit prime 0 sub
          else 0
        have hinvLt : ∀ idx < height, invDig idx < prime := by
          intro idx _
          dsimp [invDig]
          split_ifs
          · exact baseDigit_lt cfg.hprime.pos _ _
          · exact baseDigit_lt cfg.hprime.pos _ _
          · exact cfg.hprime.pos
        let pre := ∑ idx ∈ Finset.range height, invDig idx * prime ^ idx
        have hpreLe : DigitLe prime pre orig := by
          intro idx
          change baseDigit prime idx pre ≤ baseDigit prime idx orig
          rw [baseDigit_sum_lt hbase height invDig hinvLt idx]
          split_ifs with hlt
          · dsimp [invDig]
            split_ifs with hnext hlast
            · have hleNext := hle (idx + 1)
              change baseDigit prime (idx + 1) sub ≤
                baseDigit prime (idx + 1) (frobStep prime height orig) at hleNext
              rw [baseDigit_frobStep hbase cfg.hheight horigLt] at hleNext
              simpa [hnext] using hleNext
            · subst hlast
              have hleZero := hle 0
              change baseDigit prime 0 sub ≤
                baseDigit prime 0 (frobStep prime height orig) at hleZero
              rw [baseDigit_frobStep hbase cfg.hheight horigLt] at hleZero
              simpa using hleZero
            · omega
          · exact Nat.zero_le _
        have hpreLt : pre < prime ^ height - 1 := by
          have hleOrig := digitLe_le hbase hpreLe
          omega
        have hfrobPre : frobStep prime height pre = sub := by
          have hfPreLt : frobStep prime height pre < prime ^ height := by
            have := frobStep_lt hbase cfg.hheight (val := pre); omega
          have hsubLtPow : sub < prime ^ height := by omega
          apply baseDigit_ext hbase hfPreLt hsubLtPow
          intro idx hidx
          rw [baseDigit_frobStep hbase cfg.hheight hpreLt]
          split_ifs with hzero
          · subst hzero
            rw [baseDigit_sum_lt hbase height invDig hinvLt (height - 1)]
            have hltLast : height - 1 < height := by have := cfg.hheight; omega
            have hnotNext : ¬ (height - 1) + 1 < height := by omega
            simp [invDig, hltLast, hnotNext]
          · rw [baseDigit_sum_lt hbase height invDig hinvLt (idx - 1)]
            have hltPrev : idx - 1 < height := by omega
            have heqIdx : idx - 1 + 1 = idx := by omega
            simp [invDig, hltPrev, heqIdx, hidx]
        exact Finset.mem_image.mpr ⟨pre, cfg.hDown orig horig pre hpreLe, hfrobPre⟩
      hMax := by
        intro exp hexp hne hle
        obtain ⟨orig, horig, rfl⟩ := Finset.mem_image.mp hexp
        have horigNe : orig ≠ deg := fun heq => hne (by rw [heq])
        exact cfg.hMax orig horig horigNe
          ((frobStep_digitLe_iff hbase cfg.hheight cfg.hdegLt (cfg.hSub orig horig)).mp hle)
      hInv := by
        intro exp hexp
        obtain ⟨orig, horig, rfl⟩ := Finset.mem_image.mp hexp
        rw [← frobStep_inv hbase cfg.hheight cfg.hdegLt (cfg.hSub orig horig)]
        exact Finset.mem_image_of_mem _ (cfg.hInv orig horig) }

lemma involution_exists_fixed_of_odd_card {rem : Finset ℕ} {invFn : ℕ → ℕ}
    (hclosed : ∀ val ∈ rem, invFn val ∈ rem)
    (hinvol : ∀ val ∈ rem, invFn (invFn val) = val)
    (hodd : Odd rem.card) :
    ∃ val ∈ rem, invFn val = val := by
  induction hcard : rem.card using Nat.strong_induction_on generalizing rem with
  | h count ih =>
      have hne : rem.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [hemp, Finset.card_empty] at hodd
        exact Nat.not_even_iff_odd.mpr hodd (Nat.even_iff.mpr rfl)
      obtain ⟨elem, helem⟩ := hne
      by_cases hfix : invFn elem = elem
      · exact ⟨elem, helem, hfix⟩
      · let subRem := (rem.erase elem).erase (invFn elem)
        have hmemInv : invFn elem ∈ rem.erase elem :=
          Finset.mem_erase.mpr ⟨hfix, hclosed elem helem⟩
        have hsubCard : subRem.card + 2 = count := by
          have hstepA : (rem.erase elem).card + 1 = rem.card := Finset.card_erase_add_one helem
          have hstepB : subRem.card + 1 = (rem.erase elem).card :=
            Finset.card_erase_add_one hmemInv
          omega
        have hsubClosed : ∀ val ∈ subRem, invFn val ∈ subRem := by
          intro val hval
          have hneInv : val ≠ invFn elem := (Finset.mem_erase.mp hval).1
          have hmemErase := (Finset.mem_erase.mp hval).2
          have hneElem : val ≠ elem := (Finset.mem_erase.mp hmemErase).1
          have hmemRem : val ∈ rem := (Finset.mem_erase.mp hmemErase).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hclosed val hmemRem⟩⟩
          · intro heq
            apply hneElem
            calc
              val = invFn (invFn val) := (hinvol val hmemRem).symm
              _ = invFn (invFn elem) := by rw [heq]
              _ = elem := hinvol elem helem
          · intro heq
            apply hneInv
            calc
              val = invFn (invFn val) := (hinvol val hmemRem).symm
              _ = invFn elem := by rw [heq]
        have hsubInvol : ∀ val ∈ subRem, invFn (invFn val) = val := by
          intro val hval
          exact hinvol val (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hval))
        have hsubOdd : Odd subRem.card := by
          obtain ⟨half, hhalf⟩ := hodd
          refine ⟨half - 1, ?_⟩
          omega
        obtain ⟨fixVal, hfixMem, hfixEq⟩ := ih subRem.card (by omega) hsubClosed hsubInvol hsubOdd rfl
        exact ⟨fixVal, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hfixMem), hfixEq⟩

lemma inv_invol {modVal deg val : ℕ} (hdeg : deg < modVal) (hval : val < modVal) :
    (deg + modVal - (deg + modVal - val) % modVal) % modVal = val := by
  by_cases hle : val ≤ deg
  · have hsub : deg + modVal - val = (deg - val) + modVal := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : deg - val < modVal)]
    have hsubBack : deg + modVal - (deg - val) = val + modVal := by omega
    rw [hsubBack, Nat.add_mod_right, Nat.mod_eq_of_lt hval]
  · have hmodEq : (deg + modVal - val) % modVal = deg + modVal - val :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmodEq]
    have hsubBack : deg + modVal - (deg + modVal - val) = val := by omega
    rw [hsubBack, Nat.mod_eq_of_lt hval]

lemma inv_fixed_cases {modVal deg val : ℕ} (hdeg : deg < modVal) (hval : val < modVal)
    (hfix : (deg + modVal - val) % modVal = val) :
    2 * val = deg ∨ 2 * val = deg + modVal := by
  by_cases hle : val ≤ deg
  · have hsub : deg + modVal - val = (deg - val) + modVal := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : deg - val < modVal)] at hfix
    left; omega
  · have hlt : deg + modVal - val < modVal := by omega
    rw [Nat.mod_eq_of_lt hlt] at hfix
    right; omega

lemma sum_half_digits {prime : ℕ} (hprime : prime.Prime) (hodd : Odd prime) :
    ∀ height : ℕ,
      ∑ idx ∈ Finset.range height, ((prime - 1) / 2) * prime ^ idx = (prime ^ height - 1) / 2
  | 0 => by simp
  | height + 1 => by
      rw [Finset.sum_range_succ, sum_half_digits hprime hodd height]
      have hevenP : 2 ∣ prime - 1 := by
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k, by omega⟩
      have hevenPow : 2 ∣ prime ^ height - 1 := by
        obtain ⟨k, hk⟩ := (hodd.pow : Odd (prime ^ height))
        exact ⟨k, by omega⟩
      have hevenNext : 2 ∣ prime ^ (height + 1) - 1 := by
        obtain ⟨k, hk⟩ := (hodd.pow : Odd (prime ^ (height + 1)))
        exact ⟨k, by omega⟩
      have htwo :
          2 * ((prime ^ height - 1) / 2 + (prime - 1) / 2 * prime ^ height) =
            prime ^ (height + 1) - 1 := by
        have hstepA : 2 * ((prime ^ height - 1) / 2) = prime ^ height - 1 :=
          Nat.mul_div_cancel' hevenPow
        have hstepB : 2 * ((prime - 1) / 2) = prime - 1 :=
          Nat.mul_div_cancel' hevenP
        have hmul : (prime - 1) * prime ^ height = prime ^ (height + 1) - prime ^ height := by
          rw [Nat.sub_mul, one_mul, pow_succ']
        have hpowLe : prime ^ height ≤ prime ^ (height + 1) :=
          Nat.pow_le_pow_right hprime.pos (by omega)
        have hge : 1 ≤ prime ^ height := Nat.one_le_pow _ _ hprime.pos
        calc
          2 * ((prime ^ height - 1) / 2 + (prime - 1) / 2 * prime ^ height)
              = 2 * ((prime ^ height - 1) / 2) + (2 * ((prime - 1) / 2)) * prime ^ height := by ring
          _ = (prime ^ height - 1) + (prime - 1) * prime ^ height := by rw [hstepA, hstepB]
          _ = (prime ^ height - 1) + (prime ^ (height + 1) - prime ^ height) := by rw [hmul]
          _ = prime ^ (height + 1) - 1 := by omega
      omega

lemma baseDigit_zero_add_half_pow {prime height addend : ℕ}
    (hprime : prime.Prime) (hodd : Odd prime) (hheight : 1 ≤ height)
    (hsmall : addend + (prime - 1) / 2 < prime) :
    baseDigit prime 0 (addend + (prime ^ height - 1) / 2) = addend + (prime - 1) / 2 := by
  let digs : ℕ → ℕ := fun idx => if idx = 0 then addend + (prime - 1) / 2 else (prime - 1) / 2
  have hsum : addend + (prime ^ height - 1) / 2 = ∑ idx ∈ Finset.range height, digs idx * prime ^ idx := by
    rw [← sum_half_digits hprime hodd height]
    cases height with
    | zero => omega
    | succ prev =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [digs, ↓reduceIte, pow_zero, mul_one, Nat.succ_ne_zero]
        ring
  rw [hsum, baseDigit_sum_lt hprime.one_lt height digs (fun idx _ => by
    dsimp [digs]; split_ifs
    · exact hsmall
    · omega) 0]
  have hposH : 0 < height := by omega
  simp [digs, hposH]

lemma sum_max_digits {prime : ℕ} (hprime : prime.Prime) (low high : ℕ) (hle : low ≤ high) :
    ∑ idx ∈ Finset.Ico low high, (prime - 1) * prime ^ idx = prime ^ high - prime ^ low := by
  induction high, hle using Nat.le_induction with
  | base => simp
  | succ prev hle ih =>
      rw [Finset.sum_Ico_succ_top hle, ih]
      have hmul : (prime - 1) * prime ^ prev = prime ^ (prev + 1) - prime ^ prev := by
        rw [Nat.sub_mul, one_mul, pow_succ']
      have hpowLow : prime ^ low ≤ prime ^ prev := Nat.pow_le_pow_right hprime.pos hle
      have hpowHigh : prime ^ prev ≤ prime ^ (prev + 1) := Nat.pow_le_pow_right hprime.pos (by omega)
      rw [hmul]
      omega

lemma rule_out_deg_four {prime height : ℕ} {weightSet : Finset ℕ}
    (cfg : WeightSetConfig prime height 4 weightSet) (hpFive : 5 ≤ prime) : False := by
  have hdownSub : ({0, 1, 2, 3, 4} : Finset ℕ) ⊆ weightSet := by
    intro val hval
    have hle : val ≤ 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hval
      omega
    exact cfg.hDown 4 cfg.hDeg val (digitLe_of_small_le (by omega) (by
      rw [baseDigit, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega : 4 < prime)]; exact hle))
  let rem := weightSet \ {0, 1, 2, 3, 4}
  have hremCard : rem.card = 1 := by
    rw [Finset.card_sdiff_of_subset hdownSub, cfg.hCard]
    decide
  obtain ⟨extra, hextraEq⟩ := Finset.card_eq_one.mp hremCard
  have hextraMem : extra ∈ rem := by rw [hextraEq]; exact Finset.mem_singleton_self extra
  have hextraW : extra ∈ weightSet := (Finset.mem_sdiff.mp hextraMem).1
  have hextraNotD : extra ∉ ({0, 1, 2, 3, 4} : Finset ℕ) := (Finset.mem_sdiff.mp hextraMem).2
  have hextraLt : extra < prime ^ height - 1 := cfg.hSub extra hextraW
  let invExtra := (4 + (prime ^ height - 1) - extra) % (prime ^ height - 1)
  have hinvMemW : invExtra ∈ weightSet := cfg.hInv extra hextraW
  have hinvNotD : invExtra ∉ ({0, 1, 2, 3, 4} : Finset ℕ) := by
    intro hmemD
    have hback : (4 + (prime ^ height - 1) - invExtra) % (prime ^ height - 1) = extra :=
      inv_invol cfg.hdegLt hextraLt
    have hbackInD : (4 + (prime ^ height - 1) - invExtra) % (prime ^ height - 1) ∈
        ({0, 1, 2, 3, 4} : Finset ℕ) := by
      have hmodGe : 6 ≤ prime ^ height - 1 := by have := cfg.hq; omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmemD ⊢
      rcases hmemD with heq | heq | heq | heq | heq
      · right; right; right; right
        rw [heq]
        have hsub : 4 + (prime ^ height - 1) - 0 = 4 + (prime ^ height - 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · right; right; right; left
        rw [heq]
        have hsub : 4 + (prime ^ height - 1) - 1 = 3 + (prime ^ height - 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · right; right; left
        rw [heq]
        have hsub : 4 + (prime ^ height - 1) - 2 = 2 + (prime ^ height - 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · right; left
        rw [heq]
        have hsub : 4 + (prime ^ height - 1) - 3 = 1 + (prime ^ height - 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · left
        rw [heq]
        have hsub : 4 + (prime ^ height - 1) - 4 = 0 + (prime ^ height - 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hback] at hbackInD
    exact hextraNotD hbackInD
  have hinvMemRem : invExtra ∈ rem := Finset.mem_sdiff.mpr ⟨hinvMemW, hinvNotD⟩
  have hfix : invExtra = extra := by
    rw [hextraEq] at hinvMemRem
    exact Finset.mem_singleton.mp hinvMemRem
  have hcases := inv_fixed_cases cfg.hdegLt hextraLt hfix
  have hextraEqVal : extra = 2 + (prime ^ height - 1) / 2 := by
    rcases hcases with hlow | hhigh
    · exfalso
      have : extra = 2 := by omega
      subst this
      exact hextraNotD (by simp)
    · have heven : 2 ∣ prime ^ height - 1 := by
        obtain ⟨k, hk⟩ := (cfg.hodd.pow : Odd (prime ^ height))
        exact ⟨k, by omega⟩
      omega
  have hdigZero : baseDigit prime 0 extra = 2 + (prime - 1) / 2 := by
    rw [hextraEqVal]
    exact baseDigit_zero_add_half_pow cfg.hprime cfg.hodd cfg.hheight (by omega)
  have hleFour : DigitLe prime 4 extra :=
    digitLe_of_small_le (by omega) (by rw [hdigZero]; omega)
  have hneFour : extra ≠ 4 := fun heq => hextraNotD (by simp [heq])
  exact cfg.hMax extra hextraW hneFour hleFour

lemma rule_out_deg_two {prime height : ℕ} {weightSet : Finset ℕ}
    (cfg : WeightSetConfig prime height 2 weightSet) : False := by
  have hpThree : 3 ≤ prime := by
    have := cfg.hprime.two_le
    obtain ⟨k, hk⟩ := cfg.hodd
    omega
  have hdownSub : ({0, 1, 2} : Finset ℕ) ⊆ weightSet := by
    intro val hval
    have hle : val ≤ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hval
      omega
    exact cfg.hDown 2 cfg.hDeg val (digitLe_of_small_le (by omega) (by
      rw [baseDigit, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega : 2 < prime)]; exact hle))
  let rem := weightSet \ {0, 1, 2}
  let invFn : ℕ → ℕ := fun val => (2 + (prime ^ height - 1) - val) % (prime ^ height - 1)
  have hremCard : rem.card = 3 := by
    rw [Finset.card_sdiff_of_subset hdownSub, cfg.hCard]
    decide
  have hremClosed : ∀ val ∈ rem, invFn val ∈ rem := by
    intro val hval
    have hvalW := (Finset.mem_sdiff.mp hval).1
    have hvalNotD := (Finset.mem_sdiff.mp hval).2
    have hvalLt := cfg.hSub val hvalW
    refine Finset.mem_sdiff.mpr ⟨cfg.hInv val hvalW, ?_⟩
    intro hmemD
    have hback := inv_invol cfg.hdegLt hvalLt
    have hbackInD : invFn (invFn val) ∈ ({0, 1, 2} : Finset ℕ) := by
      have hmodGe : 6 ≤ prime ^ height - 1 := by have := cfg.hq; omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmemD ⊢
      rcases hmemD with heq | heq | heq
      · right; right
        rw [heq]
        dsimp [invFn]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · right; left
        rw [heq]
        dsimp [invFn]
        have hsub : 2 + (prime ^ height - 1) - 1 = 1 + (prime ^ height - 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · left
        rw [heq]
        dsimp [invFn]
        have hsub : 2 + (prime ^ height - 1) - 2 = 0 + (prime ^ height - 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    change invFn (invFn val) = val at hback
    rw [hback] at hbackInD
    exact hvalNotD hbackInD
  have hremInvol : ∀ val ∈ rem, invFn (invFn val) = val := fun val hval =>
    inv_invol cfg.hdegLt (cfg.hSub val (Finset.mem_sdiff.mp hval).1)
  obtain ⟨extra, hextraRem, hfix⟩ :=
    involution_exists_fixed_of_odd_card hremClosed hremInvol ⟨1, by omega⟩
  have hextraW := (Finset.mem_sdiff.mp hextraRem).1
  have hextraNotD := (Finset.mem_sdiff.mp hextraRem).2
  have hextraLt := cfg.hSub extra hextraW
  have hextraEqVal : extra = 1 + (prime ^ height - 1) / 2 := by
    rcases inv_fixed_cases cfg.hdegLt hextraLt hfix with hlow | hhigh
    · exfalso
      have : extra = 1 := by omega
      subst this
      exact hextraNotD (by simp)
    · have heven : 2 ∣ prime ^ height - 1 := by
        obtain ⟨k, hk⟩ := (cfg.hodd.pow : Odd (prime ^ height))
        exact ⟨k, by omega⟩
      omega
  have hdigZero : baseDigit prime 0 extra = 1 + (prime - 1) / 2 := by
    rw [hextraEqVal]
    exact baseDigit_zero_add_half_pow cfg.hprime cfg.hodd cfg.hheight (by omega)
  have hleTwo : DigitLe prime 2 extra :=
    digitLe_of_small_le (by omega) (by rw [hdigZero]; omega)
  have hneTwo : extra ≠ 2 := fun heq => hextraNotD (by simp [heq])
  exact cfg.hMax extra hextraW hneTwo hleTwo

lemma classify_deg_one_add_pow {prime height mid : ℕ} {weightSet : Finset ℕ}
    (cfg : WeightSetConfig prime height (1 + prime ^ mid) weightSet)
    (hmidPos : 1 ≤ mid) (hmidLt : mid < height) :
    prime = 3 ∧ height = 2 ∧ 1 + prime ^ mid = 4 ∧ weightSet = {0, 1, 2, 3, 4, 6} := by
  have hbase : 1 < prime := cfg.hprime.one_lt
  have hpThree : 3 ≤ prime := by
    have := cfg.hprime.two_le
    obtain ⟨k, hk⟩ := cfg.hodd
    omega
  have hpowMidGe : 3 ≤ prime ^ mid := by
    calc
      3 ≤ prime := hpThree
      _ = prime ^ 1 := (pow_one prime).symm
      _ ≤ prime ^ mid := Nat.pow_le_pow_right cfg.hprime.pos hmidPos
  have hdegDig : ∀ idx : ℕ,
      baseDigit prime idx (1 + prime ^ mid) =
        if idx = 0 then 1 else if idx = mid then 1 else 0 := by
    let digs : ℕ → ℕ := fun idx => if idx = 0 then 1 else if idx = mid then 1 else 0
    have hsum : 1 + prime ^ mid = ∑ idx ∈ Finset.range height, digs idx * prime ^ idx := by
      have hmemZero : 0 ∈ Finset.range height := Finset.mem_range.mpr (by omega)
      have hmemMid : mid ∈ (Finset.range height).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hmidLt⟩
      rw [← Finset.add_sum_erase _ _ hmemZero, ← Finset.add_sum_erase _ _ hmemMid]
      have hrest : ∑ idx ∈ ((Finset.range height).erase 0).erase mid, digs idx * prime ^ idx = 0 := by
        refine Finset.sum_eq_zero fun idx hidx => ?_
        have hneMid := (Finset.mem_erase.mp hidx).1
        have hneZero := (Finset.mem_erase.mp (Finset.mem_erase.mp hidx).2).1
        simp [digs, hneZero, hneMid]
      rw [hrest, add_zero]
      simp [digs, show mid ≠ 0 by omega]
    intro idx
    rw [hsum, baseDigit_sum_lt hbase height digs (fun j _ => by dsimp [digs]; split_ifs <;> omega) idx]
    by_cases hlt : idx < height
    · simp [digs, hlt]
    · have hneZero : idx ≠ 0 := by omega
      have hneM : idx ≠ mid := by omega
      simp [hlt, hneZero, hneM]
  let downD : Finset ℕ := {0, 1, prime ^ mid, 1 + prime ^ mid}
  have hdownCard : downD.card = 4 := by
    have hneA : (0 : ℕ) ∉ ({1, prime ^ mid, 1 + prime ^ mid} : Finset ℕ) := by simp; omega
    have hneB : (1 : ℕ) ∉ ({prime ^ mid, 1 + prime ^ mid} : Finset ℕ) := by simp; omega
    have hneC : prime ^ mid ∉ ({1 + prime ^ mid} : Finset ℕ) := by simp
    simp [downD, hneA, hneB, hneC]
  have hdownSub : downD ⊆ weightSet := by
    intro val hval
    simp only [downD, Finset.mem_insert, Finset.mem_singleton] at hval
    rcases hval with rfl | rfl | rfl | rfl
    · exact cfg.hZero
    · exact cfg.hDown _ cfg.hDeg 1 (digitLe_of_small_le (by omega) (by rw [hdegDig 0]; simp))
    · exact cfg.hDown _ cfg.hDeg (prime ^ mid) (by
        simpa [one_mul] using digitLe_mul_pow hbase (by omega : 1 < prime)
          (by rw [hdegDig mid]; simp [show mid ≠ 0 by omega]))
    · exact cfg.hDeg
  let rem := weightSet \ downD
  let invFn : ℕ → ℕ := fun val => (1 + prime ^ mid + (prime ^ height - 1) - val) % (prime ^ height - 1)
  have hremCard : rem.card = 2 := by
    rw [Finset.card_sdiff_of_subset hdownSub, cfg.hCard, hdownCard]
  have hremClosed : ∀ val ∈ rem, invFn val ∈ rem := by
    intro val hval
    have hvalW := (Finset.mem_sdiff.mp hval).1
    have hvalNotD := (Finset.mem_sdiff.mp hval).2
    have hvalLt := cfg.hSub val hvalW
    refine Finset.mem_sdiff.mpr ⟨cfg.hInv val hvalW, ?_⟩
    intro hmemD
    have hback : invFn (invFn val) = val := inv_invol cfg.hdegLt hvalLt
    have hbackInD : invFn (invFn val) ∈ downD := by
      have hdegLt := cfg.hdegLt
      simp only [downD, Finset.mem_insert, Finset.mem_singleton] at hmemD ⊢
      rcases hmemD with heq | heq | heq | heq
      · right; right; right
        rw [heq]
        dsimp [invFn]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hdegLt]
      · right; right; left
        rw [heq]
        dsimp [invFn]
        have hsub : 1 + prime ^ mid + (prime ^ height - 1) - 1 =
            prime ^ mid + (prime ^ height - 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · right; left
        rw [heq]
        dsimp [invFn]
        have hsub : 1 + prime ^ mid + (prime ^ height - 1) - prime ^ mid =
            1 + (prime ^ height - 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · left
        rw [heq]
        dsimp [invFn]
        have hsub : 1 + prime ^ mid + (prime ^ height - 1) - (1 + prime ^ mid) =
            0 + (prime ^ height - 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hback] at hbackInD
    exact hvalNotD hbackInD
  have hremInvol : ∀ val ∈ rem, invFn (invFn val) = val := fun val hval =>
    inv_invol cfg.hdegLt (cfg.hSub val (Finset.mem_sdiff.mp hval).1)
  obtain ⟨elemA, elemB, hneAB, hremEq⟩ := Finset.card_eq_two.mp hremCard
  have hmemA : elemA ∈ rem := by rw [hremEq]; simp
  have hmemB : elemB ∈ rem := by rw [hremEq]; simp
  by_cases hfixA : invFn elemA = elemA
  · -- Fixed-point case: `invFn` fixes both `elemA` and `elemB`.
    have hfixB : invFn elemB = elemB := by
      have hinvB := hremClosed elemB hmemB
      rw [hremEq, Finset.mem_insert, Finset.mem_singleton] at hinvB
      rcases hinvB with heqA | heqB
      · exfalso
        have hswap := hremInvol elemB hmemB
        rw [heqA, hfixA] at hswap
        exact hneAB hswap
      · exact heqB
    have hvalA := inv_fixed_cases cfg.hdegLt (cfg.hSub elemA (Finset.mem_sdiff.mp hmemA).1) hfixA
    have hvalB := inv_fixed_cases cfg.hdegLt (cfg.hSub elemB (Finset.mem_sdiff.mp hmemB).1) hfixB
    set zLow := (1 + prime ^ mid) / 2
    set zHigh := (prime ^ height + prime ^ mid) / 2
    have hevenLow : 2 ∣ 1 + prime ^ mid := by
      obtain ⟨k, hk⟩ := (cfg.hodd.pow : Odd (prime ^ mid))
      exact ⟨k + 1, by omega⟩
    have hevenHigh : 2 ∣ prime ^ height + prime ^ mid := by
      obtain ⟨ka, hka⟩ := (cfg.hodd.pow : Odd (prime ^ height))
      obtain ⟨kb, hkb⟩ := (cfg.hodd.pow : Odd (prime ^ mid))
      exact ⟨ka + kb + 1, by omega⟩
    have hmodGe : 1 ≤ prime ^ height := Nat.one_le_pow _ _ cfg.hprime.pos
    have hzLowEq : 2 * zLow = 1 + prime ^ mid := Nat.mul_div_cancel' hevenLow
    have hzHighEq : 2 * zHigh = prime ^ height + prime ^ mid := Nat.mul_div_cancel' hevenHigh
    have hremFixed : rem = {zLow, zHigh} := by
      have hA : elemA = zLow ∨ elemA = zHigh := by
        rcases hvalA with h | h
        · left; omega
        · right; omega
      have hB : elemB = zLow ∨ elemB = zHigh := by
        rcases hvalB with h | h
        · left; omega
        · right; omega
      rw [hremEq]
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact absurd rfl hneAB
      · rfl
      · exact Finset.pair_comm _ _
      · exact absurd rfl hneAB
    have hzLowInRem : zLow ∈ rem := by rw [hremFixed]; simp
    have hzHighInRem : zHigh ∈ rem := by rw [hremFixed]; simp
    have hzLowMem : zLow ∈ weightSet := (Finset.mem_sdiff.mp hzLowInRem).1
    have hzHighMem : zHigh ∈ weightSet := (Finset.mem_sdiff.mp hzHighInRem).1
    have hzLowForm : zLow = 1 + (prime ^ mid - 1) / 2 := by
      have hpowMid : 1 ≤ prime ^ mid := Nat.one_le_pow _ _ cfg.hprime.pos
      have hevenM : 2 ∣ prime ^ mid - 1 := by
        obtain ⟨k, hk⟩ := (cfg.hodd.pow : Odd (prime ^ mid))
        exact ⟨k, by omega⟩
      omega
    have hdigLow : baseDigit prime 0 zLow = 1 + (prime - 1) / 2 := by
      rw [hzLowForm]
      exact baseDigit_zero_add_half_pow cfg.hprime cfg.hodd hmidPos (by omega)
    have htwoMem : 2 ∈ weightSet :=
      cfg.hDown zLow hzLowMem 2 (digitLe_of_small_le (by omega) (by rw [hdigLow]; omega))
    have htwoNotD : 2 ∉ downD := by
      simp only [downD, Finset.mem_insert, Finset.mem_singleton]
      omega
    have htwoRem : 2 ∈ rem := Finset.mem_sdiff.mpr ⟨htwoMem, htwoNotD⟩
    rw [hremFixed, Finset.mem_insert, Finset.mem_singleton] at htwoRem
    have hzLowLtHigh : zLow < zHigh := by
      have hpowLt : 1 < prime ^ height := by have := cfg.hq; omega
      omega
    have hzLowTwo : zLow = 2 := by
      rcases htwoRem with h | h
      · exact h.symm
      · omega
    have hpowMidThree : prime ^ mid = 3 := by omega
    have hpEqThree : prime = 3 := by
      have hdvd : prime ∣ 3 := by
        rw [← hpowMidThree]
        exact dvd_pow_self prime (by omega)
      have hle : prime ≤ 3 := Nat.le_of_dvd (by omega) hdvd
      omega
    subst hpEqThree
    have hmidEqOne : mid = 1 := by
      by_contra hne
      have hgeTwo : 2 ≤ mid := by omega
      have hgeNine : 9 ≤ 3 ^ mid := by
        calc
          9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ mid := Nat.pow_le_pow_right (by omega) hgeTwo
      omega
    subst hmidEqOne
    have hzHighForm : zHigh = 2 * 3 + ∑ idx ∈ Finset.Ico 2 height, 1 * 3 ^ idx := by
      have hhalfSum := sum_half_digits cfg.hprime cfg.hodd height
      have hsplit :
          ∑ idx ∈ Finset.range height, 1 * 3 ^ idx =
            1 + 3 + ∑ idx ∈ Finset.Ico 2 height, 1 * 3 ^ idx := by
        have htwoLe : 2 ≤ height := by omega
        have hico := Finset.sum_range_add_sum_Ico (fun idx => 1 * 3 ^ idx) htwoLe
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          mul_one] at hico
        omega
      have hhalfEq : (3 ^ height - 1) / 2 = 1 + 3 + ∑ idx ∈ Finset.Ico 2 height, 1 * 3 ^ idx := by
        simpa using hhalfSum.symm.trans hsplit
      have hevenH : 2 ∣ 3 ^ height - 1 := by
        obtain ⟨k, hk⟩ := (cfg.hodd.pow : Odd (3 ^ height))
        exact ⟨k, by omega⟩
      omega
    have hdigHighOne : baseDigit 3 1 zHigh = 2 := by
      let digs : ℕ → ℕ := fun idx => if idx = 0 then 0 else if idx = 1 then 2 else 1
      have hsum : zHigh = ∑ idx ∈ Finset.range height, digs idx * 3 ^ idx := by
        have htwoLe : 2 ≤ height := by omega
        have hico := Finset.sum_range_add_sum_Ico (fun idx => digs idx * 3 ^ idx) htwoLe
        rw [hzHighForm, ← hico]
        have hhead : ∑ idx ∈ Finset.range 2, digs idx * 3 ^ idx = 2 * 3 := by
          simp [digs, Finset.sum_range_succ]
        have htail :
            ∑ idx ∈ Finset.Ico 2 height, 1 * 3 ^ idx =
              ∑ idx ∈ Finset.Ico 2 height, digs idx * 3 ^ idx := by
          refine Finset.sum_congr rfl fun idx hidx => ?_
          have hge := (Finset.mem_Ico.mp hidx).1
          simp [digs, show idx ≠ 0 by omega, show idx ≠ 1 by omega]
        rw [hhead, htail]
      rw [hsum, baseDigit_sum_lt (by omega : 1 < 3) height digs (fun idx _ => by
        dsimp [digs]; split_ifs <;> omega) 1]
      simp [digs, show 1 < height by omega]
    have hsixMem : 6 ∈ weightSet :=
      cfg.hDown zHigh hzHighMem 6 (by
        simpa using digitLe_mul_pow (by omega : 1 < 3) (by omega : 2 < 3) (pos := 1)
          (by rw [hdigHighOne]))
    have hsixNotD : 6 ∉ downD := by simp [downD]
    have hsixRem : 6 ∈ rem := Finset.mem_sdiff.mpr ⟨hsixMem, hsixNotD⟩
    rw [hremFixed, Finset.mem_insert, Finset.mem_singleton] at hsixRem
    have hzHighSix : zHigh = 6 := by
      rcases hsixRem with h | h
      · omega
      · exact h.symm
    have hpowNine : 3 ^ height = 9 := by omega
    have hheightTwo : height = 2 := by
      by_contra hne
      have hgeThree : 3 ≤ height := by omega
      have hgeTwentySeven : 27 ≤ 3 ^ height := by
        calc
          27 = 3 ^ 3 := by norm_num
          _ ≤ 3 ^ height := Nat.pow_le_pow_right (by omega) hgeThree
      omega
    subst hheightTwo
    refine ⟨rfl, rfl, rfl, ?_⟩
    have hunion : downD ∪ rem = weightSet := Finset.union_sdiff_of_subset hdownSub
    rw [← hunion, hremFixed, hzLowTwo, hzHighSix]
    ext val
    simp [downD]
    omega
  · -- Swapped pair case: `invFn elemA = elemB` and `invFn elemB = elemA`.
    exfalso
    have hpair : ∃ small big : ℕ,
        small < big ∧ rem = {small, big} ∧ invFn small = big := by
      have hinvA : invFn elemA = elemB := by
        have hmem := hremClosed elemA hmemA
        rw [hremEq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with heq | heq
        · exact absurd heq hfixA
        · exact heq
      have hinvB : invFn elemB = elemA := by
        rw [← hinvA]
        exact hremInvol elemA hmemA
      rcases lt_or_gt_of_ne hneAB with hlt | hgt
      · exact ⟨elemA, elemB, hlt, hremEq, hinvA⟩
      · exact ⟨elemB, elemA, hgt, hremEq.trans (Finset.pair_comm _ _), hinvB⟩
    obtain ⟨small, big, hltSB, hremSB, hinvSmall⟩ := hpair
    have hsmallMemRem : small ∈ rem := by rw [hremSB]; simp
    have hbigMemRem : big ∈ rem := by rw [hremSB]; simp
    have hsmallW : small ∈ weightSet := (Finset.mem_sdiff.mp hsmallMemRem).1
    have hsmallNotD : small ∉ downD := (Finset.mem_sdiff.mp hsmallMemRem).2
    have hsmallLt : small < prime ^ height - 1 := cfg.hSub small hsmallW
    have hbigW : big ∈ weightSet := (Finset.mem_sdiff.mp hbigMemRem).1
    have hpredInD : ∀ sub : ℕ, sub ≠ small → DigitLe prime sub small → sub ∈ downD := by
      intro sub hneSub hleSub
      have hsubW : sub ∈ weightSet := cfg.hDown small hsmallW sub hleSub
      by_contra hnotD
      have hsubRem : sub ∈ rem := Finset.mem_sdiff.mpr ⟨hsubW, hnotD⟩
      rw [hremSB, Finset.mem_insert, Finset.mem_singleton] at hsubRem
      rcases hsubRem with rfl | rfl
      · exact hneSub rfl
      · have hle := digitLe_le hbase hleSub
        omega
    have hnoTwoBig : ∀ candA candB : ℕ, candA ≠ candB →
        candA ∉ downD → candA ≠ small → DigitLe prime candA big →
        candB ∉ downD → candB ≠ small → DigitLe prime candB big → False := by
      intro candA candB hneCand hANotD hANeS hALe hBNotD hBNeS hBLe
      have hARem : candA ∈ rem := Finset.mem_sdiff.mpr ⟨cfg.hDown big hbigW candA hALe, hANotD⟩
      have hBRem : candB ∈ rem := Finset.mem_sdiff.mpr ⟨cfg.hDown big hbigW candB hBLe, hBNotD⟩
      rw [hremSB, Finset.mem_insert, Finset.mem_singleton] at hARem hBRem
      rcases hARem with h | h
      · exact hANeS h
      · rcases hBRem with h' | h'
        · exact hBNeS h'
        · exact hneCand (h.trans h'.symm)
    have hpowPosH : 1 ≤ prime ^ height := Nat.one_le_pow _ _ cfg.hprime.pos
    have hsmallCases :
        (∃ pos : ℕ, pos < height ∧ pos ≠ 0 ∧ pos ≠ mid ∧ small = prime ^ pos) ∨
        small = 2 ∨ small = 2 * prime ^ mid := by
      by_cases hexOther : ∃ pos < height, pos ≠ 0 ∧ pos ≠ mid ∧ 1 ≤ baseDigit prime pos small
      · obtain ⟨pos, hposLt, hposNeZero, hposNeM, hposDig⟩ := hexOther
        left
        refine ⟨pos, hposLt, hposNeZero, hposNeM, ?_⟩
        have hlePow : DigitLe prime (prime ^ pos) small := by
          simpa [one_mul] using digitLe_mul_pow hbase (by omega : 1 < prime) hposDig
        by_contra hnePow
        have hmemD := hpredInD (prime ^ pos) (Ne.symm hnePow) hlePow
        have hdigPos : baseDigit prime pos (prime ^ pos) = 1 := by
          rw [baseDigit_pow_self hbase pos pos]; simp
        have hzeroDigD : ∀ val ∈ downD, baseDigit prime pos val = 0 := by
          intro val hval
          simp only [downD, Finset.mem_insert, Finset.mem_singleton] at hval
          rcases hval with rfl | rfl | rfl | rfl
          · exact baseDigit_zero_val prime pos
          · rw [show (1 : ℕ) = prime ^ 0 by simp, baseDigit_pow_self hbase 0 pos]
            simp [hposNeZero]
          · rw [baseDigit_pow_self hbase mid pos]
            simp [hposNeM]
          · rw [hdegDig pos]
            simp [hposNeZero, hposNeM]
        have := hzeroDigD (prime ^ pos) hmemD
        omega
      · push Not at hexOther
        have hallZero : ∀ pos < height, pos ≠ 0 → pos ≠ mid → baseDigit prime pos small = 0 := by
          intro pos hposLt hZeroDig hm
          have := hexOther pos hposLt hZeroDig hm
          omega
        by_cases hdigZero : 2 ≤ baseDigit prime 0 small
        · right; left
          have hleTwo : DigitLe prime 2 small := digitLe_of_small_le (by omega) hdigZero
          by_contra hneTwo
          have hmemD := hpredInD 2 (Ne.symm hneTwo) hleTwo
          simp only [downD, Finset.mem_insert, Finset.mem_singleton] at hmemD
          omega
        · by_cases hdigM : 2 ≤ baseDigit prime mid small
          · right; right
            have hleTwoM : DigitLe prime (2 * prime ^ mid) small :=
              digitLe_mul_pow hbase (by omega : 2 < prime) hdigM
            by_contra hneTwoM
            have hmemD := hpredInD (2 * prime ^ mid) (Ne.symm hneTwoM) hleTwoM
            have hdigMVal : baseDigit prime mid (2 * prime ^ mid) = 2 := by
              rw [baseDigit_mul_pow_self hbase (by omega : 2 < prime) mid mid]; simp
            have hdigMD : ∀ val ∈ downD, baseDigit prime mid val ≤ 1 := by
              intro val hval
              simp only [downD, Finset.mem_insert, Finset.mem_singleton] at hval
              rcases hval with rfl | rfl | rfl | rfl
              · simp [baseDigit]
              · rw [show (1 : ℕ) = prime ^ 0 by simp, baseDigit_pow_self hbase 0 mid]
                simp [show mid ≠ 0 by omega]
              · rw [baseDigit_pow_self hbase mid mid]; simp
              · rw [hdegDig mid]; simp [show mid ≠ 0 by omega]
            have := hdigMD (2 * prime ^ mid) hmemD
            omega
          · exfalso
            apply hsmallNotD
            have hsmallLtPow : small < prime ^ height := by omega
            have hsumEq :
                small = baseDigit prime 0 small + baseDigit prime mid small * prime ^ mid := by
              conv_lhs => rw [← sum_baseDigit_mul_pow hbase height small hsmallLtPow]
              have hmemZero : 0 ∈ Finset.range height := Finset.mem_range.mpr (by omega)
              have hmemM : mid ∈ (Finset.range height).erase 0 :=
                Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hmidLt⟩
              rw [← Finset.add_sum_erase _ _ hmemZero, ← Finset.add_sum_erase _ _ hmemM]
              have hrest :
                  ∑ idx ∈ ((Finset.range height).erase 0).erase mid,
                    baseDigit prime idx small * prime ^ idx = 0 := by
                refine Finset.sum_eq_zero fun idx hidx => ?_
                have hneM := (Finset.mem_erase.mp hidx).1
                have hneZero := (Finset.mem_erase.mp (Finset.mem_erase.mp hidx).2).1
                have hltH := Finset.mem_range.mp
                  (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hidx))
                rw [hallZero idx hltH hneZero hneM, zero_mul]
              rw [hrest, add_zero, pow_zero, mul_one]
            have hdZero : baseDigit prime 0 small = 0 ∨ baseDigit prime 0 small = 1 := by omega
            have hdM : baseDigit prime mid small = 0 ∨ baseDigit prime mid small = 1 := by omega
            rcases hdZero with hZeroDig | hZeroDig <;> rcases hdM with hm | hm
            · rw [hZeroDig, hm] at hsumEq; simp at hsumEq; rw [hsumEq]; simp [downD]
            · rw [hZeroDig, hm] at hsumEq; simp at hsumEq; rw [hsumEq]; simp [downD]
            · rw [hZeroDig, hm] at hsumEq; simp at hsumEq; rw [hsumEq]; simp [downD]
            · rw [hZeroDig, hm] at hsumEq; simp at hsumEq; rw [hsumEq]; simp [downD]
    rcases hsmallCases with ⟨pos, hposLt, hposNeZero, hposNeM, rfl⟩ | rfl | rfl
    · -- Case `small = prime ^ pos` (`pos ≠ 0, mid`):
      have hpowPosGe : 3 ≤ prime ^ pos := by
        calc
          3 ≤ prime := hpThree
          _ = prime ^ 1 := (pow_one prime).symm
          _ ≤ prime ^ pos := Nat.pow_le_pow_right cfg.hprime.pos (by omega)
      rcases lt_or_gt_of_ne hposNeM with hposLtM | hposGtM
      · -- Subcase `0 < pos < mid`: `big = 1 + prime ^ mid - prime ^ pos`.
        have hpowLt : prime ^ pos < prime ^ mid := Nat.pow_lt_pow_right hbase hposLtM
        have hdegLt := cfg.hdegLt
        have hbigEq : big = 1 + (prime ^ mid - prime ^ pos) := by
          have hsub : 1 + prime ^ mid + (prime ^ height - 1) - prime ^ pos =
              (1 + (prime ^ mid - prime ^ pos)) + (prime ^ height - 1) := by omega
          dsimp [invFn] at hinvSmall
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hinvSmall
          exact hinvSmall.symm
        let digs : ℕ → ℕ := fun idx =>
          if idx = 0 then 1 else if pos ≤ idx ∧ idx < mid then prime - 1 else 0
        have hbigSum : big = ∑ idx ∈ Finset.range height, digs idx * prime ^ idx := by
          rw [hbigEq, ← sum_max_digits cfg.hprime pos mid (le_of_lt hposLtM)]
          have hmemZero : 0 ∈ Finset.range height := Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ hmemZero]
          have hhead : digs 0 * prime ^ 0 = 1 := by simp [digs]
          rw [hhead]
          congr 1
          have hsubIco : Finset.Ico pos mid ⊆ (Finset.range height).erase 0 := by
            intro idx hidx
            rw [Finset.mem_Ico] at hidx
            exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          rw [← Finset.sum_subset hsubIco]
          · refine Finset.sum_congr rfl fun idx hidx => ?_
            rw [Finset.mem_Ico] at hidx
            simp [digs, show idx ≠ 0 by omega, hidx.1, hidx.2]
          · intro idx hidx hnotIco
            have hneZero := (Finset.mem_erase.mp hidx).1
            rw [Finset.mem_Ico] at hnotIco
            simp [digs, hneZero, hnotIco]
        have hdigBigZero : baseDigit prime 0 big = 1 := by
          rw [hbigSum, baseDigit_sum_lt hbase height digs (fun j _ => by
            dsimp [digs]; split_ifs <;> omega) 0]
          have hposH : 0 < height := by omega
          simp [digs, hposH]
        have hdigBigPos : baseDigit prime pos big = prime - 1 := by
          rw [hbigSum, baseDigit_sum_lt hbase height digs (fun j _ => by
            dsimp [digs]; split_ifs <;> omega) pos]
          simp [digs, hposLt, hposNeZero, hposLtM]
        have hcandALe : DigitLe prime (1 + prime ^ pos) big := by
          simpa [pow_zero] using digitLe_pow_add_pow hbase (Ne.symm hposNeZero)
            (by rw [hdigBigZero]) (by rw [hdigBigPos]; omega)
        have hcandBLe : DigitLe prime (2 * prime ^ pos) big :=
          digitLe_mul_pow hbase (by omega : 2 < prime) (by rw [hdigBigPos]; omega)
        have hcandANotD : 1 + prime ^ pos ∉ downD := by
          simp only [downD, Finset.mem_insert, Finset.mem_singleton]
          omega
        have hcandBNotD : 2 * prime ^ pos ∉ downD := by
          intro hmem
          have hdigB : baseDigit prime pos (2 * prime ^ pos) = 2 := by
            rw [baseDigit_mul_pow_self hbase (by omega : 2 < prime) pos pos]; simp
          simp only [downD, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h | h
          · rw [h, baseDigit_zero_val] at hdigB; omega
          · rw [h, show (1 : ℕ) = prime ^ 0 by simp, baseDigit_pow_self hbase 0 pos] at hdigB
            simp [hposNeZero] at hdigB
          · rw [h, baseDigit_pow_self hbase mid pos] at hdigB
            simp [hposNeM] at hdigB
          · rw [h, hdegDig pos] at hdigB
            simp [hposNeZero, hposNeM] at hdigB
        exact hnoTwoBig (1 + prime ^ pos) (2 * prime ^ pos) (by omega)
          hcandANotD (by omega) hcandALe hcandBNotD (by omega) hcandBLe
      · -- Subcase `mid < pos < height`: `big = prime ^ mid + (prime ^ height - prime ^ pos)`.
        have hpowPosGt : 1 + prime ^ mid < prime ^ pos := by
          have hmul : 3 * prime ^ mid ≤ prime ^ pos := by
            calc
              3 * prime ^ mid ≤ prime * prime ^ mid := Nat.mul_le_mul_right _ hpThree
              _ = prime ^ (mid + 1) := by rw [pow_succ']
              _ ≤ prime ^ pos := Nat.pow_le_pow_right cfg.hprime.pos (by omega)
          omega
        have hpowLeH : prime ^ pos ≤ prime ^ height :=
          Nat.pow_le_pow_right cfg.hprime.pos (le_of_lt hposLt)
        have hbigEq : big = prime ^ mid + (prime ^ height - prime ^ pos) := by
          have hsub : 1 + prime ^ mid + (prime ^ height - 1) - prime ^ pos =
              prime ^ mid + (prime ^ height - prime ^ pos) := by omega
          have hltMod : prime ^ mid + (prime ^ height - prime ^ pos) < prime ^ height - 1 := by omega
          dsimp [invFn] at hinvSmall
          rw [hsub, Nat.mod_eq_of_lt hltMod] at hinvSmall
          exact hinvSmall.symm
        let digs : ℕ → ℕ := fun idx =>
          if idx = mid then 1 else if pos ≤ idx ∧ idx < height then prime - 1 else 0
        have hbigSum : big = ∑ idx ∈ Finset.range height, digs idx * prime ^ idx := by
          rw [hbigEq, ← sum_max_digits cfg.hprime pos height (le_of_lt hposLt)]
          have hmemM : mid ∈ Finset.range height := Finset.mem_range.mpr hmidLt
          rw [← Finset.add_sum_erase _ _ hmemM]
          have hhead : digs mid * prime ^ mid = prime ^ mid := by simp [digs]
          rw [hhead]
          congr 1
          have hsubIco : Finset.Ico pos height ⊆ (Finset.range height).erase mid := by
            intro idx hidx
            rw [Finset.mem_Ico] at hidx
            exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hidx.2⟩
          rw [← Finset.sum_subset hsubIco]
          · refine Finset.sum_congr rfl fun idx hidx => ?_
            rw [Finset.mem_Ico] at hidx
            simp [digs, show idx ≠ mid by omega, hidx.1, hidx.2]
          · intro idx hidx hnotIco
            have hneM := (Finset.mem_erase.mp hidx).1
            rw [Finset.mem_Ico] at hnotIco
            simp [digs, hneM, hnotIco]
        have hdigBigM : baseDigit prime mid big = 1 := by
          rw [hbigSum, baseDigit_sum_lt hbase height digs (fun j _ => by
            dsimp [digs]; split_ifs <;> omega) mid]
          simp [digs, hmidLt]
        have hdigBigPos : baseDigit prime pos big = prime - 1 := by
          rw [hbigSum, baseDigit_sum_lt hbase height digs (fun j _ => by
            dsimp [digs]; split_ifs <;> omega) pos]
          simp [digs, hposLt, hposNeM]
        have hcandALe : DigitLe prime (prime ^ mid + prime ^ pos) big :=
          digitLe_pow_add_pow hbase (Ne.symm hposNeM)
            (by rw [hdigBigM]) (by rw [hdigBigPos]; omega)
        have hcandBLe : DigitLe prime (2 * prime ^ pos) big :=
          digitLe_mul_pow hbase (by omega : 2 < prime) (by rw [hdigBigPos]; omega)
        have hcandANotD : prime ^ mid + prime ^ pos ∉ downD := by
          simp only [downD, Finset.mem_insert, Finset.mem_singleton]
          omega
        have hcandBNotD : 2 * prime ^ pos ∉ downD := by
          simp only [downD, Finset.mem_insert, Finset.mem_singleton]
          omega
        exact hnoTwoBig (prime ^ mid + prime ^ pos) (2 * prime ^ pos) (by omega)
          hcandANotD (by omega) hcandALe hcandBNotD (by omega) hcandBLe
    · -- Case `small = 2`: `big = prime ^ mid - 1`.
      have hbigEq : big = prime ^ mid - 1 := by
        have hsub : 1 + prime ^ mid + (prime ^ height - 1) - 2 =
            (prime ^ mid - 1) + (prime ^ height - 1) := by omega
        dsimp [invFn] at hinvSmall
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := cfg.hdegLt; omega)] at hinvSmall
        exact hinvSmall.symm
      have hicoRange : Finset.Ico 0 mid = Finset.range mid := by
        ext x; simp
      have hbigSum : big = ∑ idx ∈ Finset.range mid, (prime - 1) * prime ^ idx := by
        rw [hbigEq, ← hicoRange]
        simpa using (sum_max_digits cfg.hprime 0 mid (Nat.zero_le mid)).symm
      by_cases hpFive : 5 ≤ prime
      · have hdigZero : baseDigit prime 0 big = prime - 1 := by
          rw [hbigSum, baseDigit_sum_lt hbase mid (fun _ => prime - 1) (fun _ _ => by omega) 0]
          have hposM : 0 < mid := by omega
          simp [hposM]
        have hpowGeFive : 5 ≤ prime ^ mid := by
          calc
            5 ≤ prime := hpFive
            _ = prime ^ 1 := (pow_one prime).symm
            _ ≤ prime ^ mid := Nat.pow_le_pow_right cfg.hprime.pos hmidPos
        exact hnoTwoBig 3 4 (by omega)
          (by simp only [downD, Finset.mem_insert, Finset.mem_singleton]; omega) (by omega)
          (digitLe_of_small_le (by omega) (by rw [hdigZero]; omega))
          (by simp only [downD, Finset.mem_insert, Finset.mem_singleton]; omega) (by omega)
          (digitLe_of_small_le (by omega) (by rw [hdigZero]; omega))
      · have hpEqThree : prime = 3 := by
          obtain ⟨k, hk⟩ := cfg.hodd
          omega
        subst hpEqThree
        have hmidGeTwo : 2 ≤ mid := by
          by_contra hltTwo
          have hmidOne : mid = 1 := by omega
          subst hmidOne
          omega
        have hpowGeNine : 9 ≤ 3 ^ mid := by
          calc
            9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ mid := Nat.pow_le_pow_right (by omega) hmidGeTwo
        have hdigOne : baseDigit 3 1 big = 2 := by
          rw [hbigSum, baseDigit_sum_lt (by omega : 1 < 3) mid (fun _ => 2) (fun _ _ => by omega) 1]
          simp [show 1 < mid by omega]
        have hleThree : DigitLe 3 3 big := by
          have h := digitLe_mul_pow (base := 3) (coeff := 1) (pos := 1) (high := big)
            (by omega) (by omega) (by rw [hdigOne]; omega)
          simpa using h
        have hleSix : DigitLe 3 6 big := by
          have h := digitLe_mul_pow (base := 3) (coeff := 2) (pos := 1) (high := big)
            (by omega) (by omega) (by rw [hdigOne])
          simpa using h
        exact hnoTwoBig 3 6 (by omega)
          (by simp only [downD, Finset.mem_insert, Finset.mem_singleton]; omega) (by omega) hleThree
          (by simp only [downD, Finset.mem_insert, Finset.mem_singleton]; omega) (by omega) hleSix
    · -- Case `small = 2 * prime ^ mid`: `big = prime ^ height - prime ^ mid`.
      have hbigEq : big = prime ^ height - prime ^ mid := by
        have hpowLe : 2 * prime ^ mid ≤ prime ^ height := by
          have hmul : prime * prime ^ mid ≤ prime ^ height := by
            calc
              prime * prime ^ mid = prime ^ (mid + 1) := by rw [pow_succ']
              _ ≤ prime ^ height := Nat.pow_le_pow_right cfg.hprime.pos (by omega)
          omega
        have hsub : 1 + prime ^ mid + (prime ^ height - 1) - 2 * prime ^ mid =
            prime ^ height - prime ^ mid := by omega
        have hltMod : prime ^ height - prime ^ mid < prime ^ height - 1 := by omega
        dsimp [invFn] at hinvSmall
        rw [hsub, Nat.mod_eq_of_lt hltMod] at hinvSmall
        exact hinvSmall.symm
      let digs : ℕ → ℕ := fun idx => if mid ≤ idx ∧ idx < height then prime - 1 else 0
      have hbigSum : big = ∑ idx ∈ Finset.range height, digs idx * prime ^ idx := by
        rw [hbigEq, ← sum_max_digits cfg.hprime mid height (le_of_lt hmidLt)]
        have hsubIco : Finset.Ico mid height ⊆ Finset.range height := by
          intro idx hidx
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hidx).2
        rw [← Finset.sum_subset hsubIco]
        · refine Finset.sum_congr rfl fun idx hidx => ?_
          rw [Finset.mem_Ico] at hidx
          simp [digs, hidx.1, hidx.2]
        · intro idx _ hnotIco
          rw [Finset.mem_Ico] at hnotIco
          simp [digs, hnotIco]
      by_cases hpFive : 5 ≤ prime
      · have hdigM : baseDigit prime mid big = prime - 1 := by
          rw [hbigSum, baseDigit_sum_lt hbase height digs (fun j _ => by
            dsimp [digs]; split_ifs <;> omega) mid]
          simp [digs, hmidLt]
        exact hnoTwoBig (3 * prime ^ mid) (4 * prime ^ mid) (by omega)
          (by simp only [downD, Finset.mem_insert, Finset.mem_singleton]; omega) (by omega)
          (digitLe_mul_pow hbase (by omega : 3 < prime) (by rw [hdigM]; omega))
          (by simp only [downD, Finset.mem_insert, Finset.mem_singleton]; omega) (by omega)
          (digitLe_mul_pow hbase (by omega : 4 < prime) (by rw [hdigM]; omega))
      · have hpEqThree : prime = 3 := by
          obtain ⟨k, hk⟩ := cfg.hodd
          omega
        subst hpEqThree
        have hmidNextLt : mid + 1 < height := by
          by_contra hnotLt
          have heqH : height = mid + 1 := by omega
          subst heqH
          have hpowNext : 3 ^ (mid + 1) = 3 * 3 ^ mid := by rw [pow_succ']
          omega
        have hdigNext : baseDigit 3 (mid + 1) big = 2 := by
          rw [hbigSum, baseDigit_sum_lt (by omega : 1 < 3) height digs (fun j _ => by
            dsimp [digs]; split_ifs <;> omega) (mid + 1)]
          simp [digs, hmidNextLt]
        have hpowNextGe : 3 ^ (mid + 1) = 3 * 3 ^ mid := by rw [pow_succ']
        have hleOneNext : DigitLe 3 (3 ^ (mid + 1)) big := by
          have h := digitLe_mul_pow (base := 3) (coeff := 1) (pos := mid + 1) (high := big)
            (by omega) (by omega) (by rw [hdigNext]; omega)
          simpa using h
        have hleTwoNext : DigitLe 3 (2 * 3 ^ (mid + 1)) big :=
          digitLe_mul_pow (by omega : 1 < 3) (by omega : 2 < 3) (pos := mid + 1) (by rw [hdigNext])
        exact hnoTwoBig (3 ^ (mid + 1)) (2 * 3 ^ (mid + 1)) (by omega)
          (by simp only [downD, Finset.mem_insert, Finset.mem_singleton]; omega) (by omega) hleOneNext
          (by simp only [downD, Finset.mem_insert, Finset.mem_singleton]; omega) (by omega) hleTwoNext

/-- Classification assuming a maximal nonzero digit of `deg` lies at position `0`. -/
lemma classify_rotated {prime height deg : ℕ} {weightSet : Finset ℕ}
    (cfg : WeightSetConfig prime height deg weightSet)
    (hmaxZero : ∀ idx < height, baseDigit prime idx deg ≤ baseDigit prime 0 deg) :
    prime = 3 ∧ height = 2 ∧ deg = 4 ∧ weightSet = {0, 1, 2, 3, 4, 6} := by
  have hbase : 1 < prime := cfg.hprime.one_lt
  have hpowPos : 1 ≤ prime ^ height := Nat.one_le_pow _ _ cfg.hprime.pos
  have hdegLtPow : deg < prime ^ height := by have := cfg.hdegLt; omega
  have hdownSub : downsetFinset prime height deg ⊆ weightSet := by
    intro val hval
    exact cfg.hDown deg cfg.hDeg val (mem_downsetFinset.mp hval).2
  have hprodLe : ∏ idx ∈ Finset.range height, (baseDigit prime idx deg + 1) ≤ 6 := by
    rw [← card_downsetFinset hbase, ← cfg.hCard]
    exact Finset.card_le_card hdownSub
  let nz := (Finset.range height).filter (fun idx => 1 ≤ baseDigit prime idx deg)
  have hdigZeroPos : 1 ≤ baseDigit prime 0 deg := by
    by_contra hzero
    have hallZero : ∀ idx < height, baseDigit prime idx deg = 0 := by
      intro idx hidx
      have hle := hmaxZero idx hidx
      omega
    have hdegZero : deg = 0 := by
      rw [← sum_baseDigit_mul_pow hbase height deg hdegLtPow]
      exact Finset.sum_eq_zero fun idx hidx => by rw [hallZero idx (Finset.mem_range.mp hidx), zero_mul]
    have := cfg.hdegPos
    omega
  have hzeroMemNz : 0 ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr cfg.hheight, hdigZeroPos⟩
  have hprodNz : ∏ idx ∈ nz, (baseDigit prime idx deg + 1) =
      ∏ idx ∈ Finset.range height, (baseDigit prime idx deg + 1) := by
    refine Finset.prod_subset (Finset.filter_subset _ _) fun idx hidx hnot => ?_
    simp only [nz, Finset.mem_filter, not_and] at hnot
    have hzero := hnot hidx
    have : baseDigit prime idx deg = 0 := by omega
    simp [this]
  have hnzCardLe : nz.card ≤ 2 := by
    by_contra hge
    have hpowLe : 2 ^ nz.card ≤ ∏ idx ∈ nz, (baseDigit prime idx deg + 1) := by
      have hstep : ∏ _idx ∈ nz, 2 ≤ ∏ idx ∈ nz, (baseDigit prime idx deg + 1) := by
        refine Finset.prod_le_prod (fun _ _ => by omega) fun idx hidx => ?_
        have hpos := (Finset.mem_filter.mp hidx).2
        omega
      simpa [Finset.prod_const] using hstep
    have hEightLe : 8 ≤ 2 ^ nz.card := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ nz.card := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hevenSum : Even (∑ idx ∈ Finset.range height, baseDigit prime idx deg) :=
    (even_iff_even_sum_baseDigit hbase cfg.hodd hdegLtPow).mp cfg.hdegEven
  have hsumNz : ∑ idx ∈ nz, baseDigit prime idx deg =
      ∑ idx ∈ Finset.range height, baseDigit prime idx deg := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun idx hidx hnot => ?_
    simp only [nz, Finset.mem_filter, not_and] at hnot
    have := hnot hidx
    omega
  have hdegNz : deg = ∑ idx ∈ nz, baseDigit prime idx deg * prime ^ idx := by
    symm
    calc
      ∑ idx ∈ nz, baseDigit prime idx deg * prime ^ idx
          = ∑ idx ∈ Finset.range height, baseDigit prime idx deg * prime ^ idx := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun idx hidx hnot => ?_
            simp only [nz, Finset.mem_filter, not_and] at hnot
            have : baseDigit prime idx deg = 0 := by have := hnot hidx; omega
            simp [this]
      _ = deg := sum_baseDigit_mul_pow hbase height deg hdegLtPow
  have hnzPos : 1 ≤ nz.card := Finset.card_pos.mpr ⟨0, hzeroMemNz⟩
  have hnzCases : nz.card = 1 ∨ nz.card = 2 := by omega
  rcases hnzCases with hcardOne | hcardTwo
  · have hnzEq : nz = {0} := by
      obtain ⟨only, honly⟩ := Finset.card_eq_one.mp hcardOne
      have hZeroDig := hzeroMemNz
      rw [honly, Finset.mem_singleton] at hZeroDig
      rw [honly, hZeroDig]
    rw [hnzEq, Finset.sum_singleton, pow_zero, mul_one] at hdegNz
    rw [hnzEq, Finset.prod_singleton] at hprodNz
    have hdigLeFive : baseDigit prime 0 deg ≤ 5 := by omega
    have hdigLtP : baseDigit prime 0 deg < prime := baseDigit_lt cfg.hprime.pos 0 deg
    have hdegEven := cfg.hdegEven
    have hdegVal : deg = 2 ∨ deg = 4 := by
      obtain ⟨k, hk⟩ := hdegEven
      omega
    rcases hdegVal with hdegTwo | hdegFour
    · subst hdegTwo
      exact absurd (rule_out_deg_two cfg) False.elim
    · subst hdegFour
      exact absurd (rule_out_deg_four cfg (by omega)) False.elim
  · have heraseCard : (nz.erase 0).card = 1 := by
      have := Finset.card_erase_add_one hzeroMemNz
      omega
    obtain ⟨mid, hmidEq⟩ := Finset.card_eq_one.mp heraseCard
    have hmidMemNz : mid ∈ nz := by
      have : mid ∈ nz.erase 0 := by rw [hmidEq]; exact Finset.mem_singleton_self mid
      exact Finset.mem_of_mem_erase this
    have hmidNeZero : mid ≠ 0 := by
      have : mid ∈ nz.erase 0 := by rw [hmidEq]; exact Finset.mem_singleton_self mid
      exact (Finset.mem_erase.mp this).1
    have hmidLt : mid < height := Finset.mem_range.mp (Finset.mem_filter.mp hmidMemNz).1
    have hdigMidPos : 1 ≤ baseDigit prime mid deg := (Finset.mem_filter.mp hmidMemNz).2
    have hnzPair : nz = {0, mid} := by
      have hinsert := Finset.insert_erase hzeroMemNz
      rw [hmidEq] at hinsert
      exact hinsert.symm
    rw [hnzPair, Finset.prod_pair (Ne.symm hmidNeZero)] at hprodNz
    rw [hnzPair, Finset.sum_pair (Ne.symm hmidNeZero)] at hsumNz
    rw [hnzPair, Finset.sum_pair (Ne.symm hmidNeZero), pow_zero, mul_one] at hdegNz
    have hleMax : baseDigit prime mid deg ≤ baseDigit prime 0 deg := hmaxZero mid hmidLt
    have hprodSix : (baseDigit prime 0 deg + 1) * (baseDigit prime mid deg + 1) ≤ 6 := by omega
    have hdigMidEqOne : baseDigit prime mid deg = 1 := by
      by_contra hne
      have hgeTwo : 2 ≤ baseDigit prime mid deg := by omega
      have hgeZero : 2 ≤ baseDigit prime 0 deg := by omega
      nlinarith
    have hdigZeroEqOne : baseDigit prime 0 deg = 1 := by
      rw [hdigMidEqOne] at hprodSix hsumNz
      obtain ⟨k, hk⟩ := hevenSum
      omega
    have hdegForm : deg = 1 + prime ^ mid := by
      rw [hdegNz, hdigZeroEqOne, hdigMidEqOne, one_mul]
    subst hdegForm
    exact classify_deg_one_add_pow cfg (by omega) hmidLt

/-- **Pure base-`p` classification theorem**: the unique `6`-element downward-closed,
involution-invariant weight set with `DigitLe`-maximal positive even degree `deg` over an odd
prime power `prime ^ height ≥ 7` is `{0, 1, 2, 3, 4, 6}` at `prime = 3, height = 2, deg = 4`. -/
theorem baseP_weightSet_classification
    {prime height deg : ℕ} {weightSet : Finset ℕ}
    (hprime : prime.Prime) (hodd : Odd prime) (hheight : 1 ≤ height)
    (hq : 7 ≤ prime ^ height)
    (hdegEven : Even deg) (hdegPos : 1 ≤ deg) (hdegLt : deg < prime ^ height - 1)
    (hSub : ∀ exp ∈ weightSet, exp < prime ^ height - 1)
    (hCard : weightSet.card = 6)
    (hZero : 0 ∈ weightSet)
    (hDeg : deg ∈ weightSet)
    (hDown : ∀ exp ∈ weightSet, ∀ sub, DigitLe prime sub exp → sub ∈ weightSet)
    (hMax : ∀ exp ∈ weightSet, exp ≠ deg → ¬ DigitLe prime deg exp)
    (hInv : ∀ exp ∈ weightSet,
      (deg + (prime ^ height - 1) - exp) % (prime ^ height - 1) ∈ weightSet) :
    prime = 3 ∧ height = 2 ∧ deg = 4 ∧ weightSet = {0, 1, 2, 3, 4, 6} := by
  let cfgInit : WeightSetConfig prime height deg weightSet :=
    { hprime, hodd, hheight, hq, hdegEven, hdegPos, hdegLt, hSub, hCard, hZero, hDeg, hDown, hMax, hInv }
  have hneRange : (Finset.range height).Nonempty := ⟨0, Finset.mem_range.mpr hheight⟩
  obtain ⟨maxPos, hmaxMem, hmaxProp⟩ :=
    Finset.exists_max_image (Finset.range height) (fun idx => baseDigit prime idx deg) hneRange
  have hmaxLt : maxPos < height := Finset.mem_range.mp hmaxMem
  let frobIter : ℕ → ℕ → ℕ := fun steps val => (frobStep prime height)^[steps] val
  have hfrobIterSucc : ∀ steps val, frobIter (steps + 1) val = frobStep prime height (frobIter steps val) :=
    fun steps val => Function.iterate_succ_apply' (frobStep prime height) steps val
  have hfrobCfg : ∀ steps : ℕ,
      WeightSetConfig prime height (frobIter steps deg) (weightSet.image (frobIter steps)) := by
    intro steps
    induction steps with
    | zero => simpa [frobIter] using cfgInit
    | succ prev ih =>
        have hstep := weightSetConfig_frobStep ih
        have hfn : frobIter (prev + 1) = frobStep prime height ∘ frobIter prev := by
          funext val
          exact hfrobIterSucc prev val
        rw [hfn, Finset.image_comp]
        exact hstep
  have hfrobDig : ∀ (steps val : ℕ), val < prime ^ height - 1 →
      ∀ idx < height,
        baseDigit prime ((idx + steps) % height) (frobIter steps val) = baseDigit prime idx val := by
    intro steps
    induction steps with
    | zero =>
        intro val _ idx hidx
        simp [frobIter, Nat.mod_eq_of_lt hidx]
    | succ prev ih =>
        intro val hval idx hidx
        have hprevLt : frobIter prev val < prime ^ height - 1 := by
          cases prev with
          | zero => simpa [frobIter] using hval
          | succ prev' =>
              rw [hfrobIterSucc]
              exact frobStep_lt hprime.one_lt hheight
        rw [hfrobIterSucc, baseDigit_frobStep hprime.one_lt hheight hprevLt]
        set cur := (idx + prev) % height
        have hcurLt : cur < height := Nat.mod_lt _ hheight
        by_cases hlast : cur + 1 = height
        · have hmodZero : (idx + (prev + 1)) % height = 0 := by
            have hadd : (idx + prev) + 1 ≡ cur + 1 [MOD height] :=
              Nat.ModEq.add_right 1 (Nat.mod_modEq _ _).symm
            have hrewrite : idx + (prev + 1) = (idx + prev) + 1 := by omega
            rw [hrewrite]
            change ((idx + prev) + 1) % height = (cur + 1) % height at hadd
            rw [hadd, hlast, Nat.mod_self]
          rw [hmodZero]
          simp only [↓reduceIte]
          have hcurEq : cur = height - 1 := by omega
          rw [← hcurEq]
          exact ih val hval idx hidx
        · have hmodNext : (idx + (prev + 1)) % height = cur + 1 := by
            have hrewrite : idx + (prev + 1) = (idx + prev) + 1 := by omega
            rw [hrewrite, Nat.add_mod]
            have hlt : cur + 1 < height := by omega
            have hOneMod : 1 % height = 1 := Nat.mod_eq_of_lt (by omega)
            rw [hOneMod, Nat.mod_eq_of_lt hlt]
          rw [hmodNext]
          have hltNext : cur + 1 < height := by omega
          simp only [Nat.succ_ne_zero, ↓reduceIte, hltNext, Nat.add_sub_cancel]
          exact ih val hval idx hidx
  let steps := height - maxPos
  have hcfgRot := hfrobCfg steps
  have hmaxAtZero : ∀ idx < height,
      baseDigit prime idx (frobIter steps deg) ≤ baseDigit prime 0 (frobIter steps deg) := by
    intro idx hidx
    have hzeroEq : baseDigit prime 0 (frobIter steps deg) = baseDigit prime maxPos deg := by
      have hmod : (maxPos + steps) % height = 0 := by
        have : maxPos + steps = height := by omega
        rw [this, Nat.mod_self]
      have hd := hfrobDig steps deg hdegLt maxPos hmaxLt
      rwa [hmod] at hd
    let origIdx := (idx + maxPos) % height
    have horigLt : origIdx < height := Nat.mod_lt _ hheight
    have hmodIdx : (origIdx + steps) % height = idx := by
      have hadd : (idx + maxPos) % height + steps ≡ idx + maxPos + steps [MOD height] :=
        Nat.ModEq.add_right steps (Nat.mod_modEq _ _)
      have hsimp : idx + maxPos + steps = idx + height := by omega
      rw [hsimp] at hadd
      change (origIdx + steps) % height = (idx + height) % height at hadd
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
    have hdigIdx : baseDigit prime idx (frobIter steps deg) = baseDigit prime origIdx deg := by
      have hd := hfrobDig steps deg hdegLt origIdx horigLt
      rwa [hmodIdx] at hd
    rw [hdigIdx, hzeroEq]
    exact hmaxProp origIdx (Finset.mem_range.mpr horigLt)
  obtain ⟨hpThree, hhTwo, hrotDeg, hrotSet⟩ := classify_rotated hcfgRot hmaxAtZero
  subst hpThree
  subst hhTwo
  have hfrobThreeTwo_invol : ∀ val < 8, frobStep 3 2 (frobStep 3 2 val) = val := by
    intro val hval
    interval_cases val <;> decide
  have hfrobThreeTwo_iter : ∀ n val, val < 8 →
      frobIter n val = if n % 2 = 0 then val else frobStep 3 2 val := by
    intro n
    induction n with
    | zero => intro val _; simp [frobIter]
    | succ prev ih =>
        intro val hval
        rw [hfrobIterSucc, ih val hval]
        by_cases hpar : prev % 2 = 0
        · have hnext : (prev + 1) % 2 ≠ 0 := by omega
          simp [hpar, hnext]
        · have hnext : (prev + 1) % 2 = 0 := by omega
          simp [hpar, hnext, hfrobThreeTwo_invol val hval]
  have hfrobThreeTwo_four : frobStep 3 2 4 = 4 := by decide
  have hdegEq : deg = 4 := by
    have hltEight : deg < 8 := by simpa using hdegLt
    rw [hfrobThreeTwo_iter steps deg hltEight] at hrotDeg
    split_ifs at hrotDeg with hpar
    · exact hrotDeg
    · have := congr_arg (frobStep 3 2) hrotDeg
      rw [hfrobThreeTwo_invol deg hltEight, hfrobThreeTwo_four] at this
      exact this
  refine ⟨rfl, rfl, hdegEq, ?_⟩
  have hsub : weightSet ⊆ ({0, 1, 2, 3, 4, 6} : Finset ℕ) := by
    intro x hx
    have hltEight : x < 8 := by simpa using hSub x hx
    have himg : frobIter steps x ∈ ({0, 1, 2, 3, 4, 6} : Finset ℕ) := by
      rw [← hrotSet]
      exact Finset.mem_image_of_mem _ hx
    rw [hfrobThreeTwo_iter steps x hltEight] at himg
    split_ifs at himg with hpar
    · exact himg
    · rw [← hfrobThreeTwo_invol x hltEight]
      simp only [Finset.mem_insert, Finset.mem_singleton] at himg ⊢
      rcases himg with h | h | h | h | h | h <;> rw [h] <;> decide
  apply Finset.eq_of_subset_of_card_le hsub
  have hcardSix : ({0, 1, 2, 3, 4, 6} : Finset ℕ).card = 6 := by decide
  omega

end Classification

end OddNearMdsPglCodes
