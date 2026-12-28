module

public import TruthMines.Results.FanSubfieldObstruction.GlynnHeightDirections

/-!
# Packed row arithmetic over the 9-element field

Two bit planes encode each ternary coordinate. A single row operation acts
on all columns and evaluation at a column recovers ordinary field arithmetic.
-/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.GlynnPacked

abbrev Planes (w : Nat) := BitVec w × BitVec w
abbrev Row (w : Nat) := Planes w × Planes w

variable {w : Nat}

def trit (a : Planes w) (i : Fin w) : ZMod 3 :=
  if a.1.getLsbD i.val then 1 else if a.2.getLsbD i.val then -1 else 0

def plus (a b : Planes w) : Planes w :=
  let az := ~~~(a.1 ||| a.2)
  let bz := ~~~(b.1 ||| b.2)
  let an := a.2 &&& ~~~a.1
  let bn := b.2 &&& ~~~b.1
  ((az &&& b.1) ||| (a.1 &&& bz) ||| (an &&& bn),
   (az &&& bn) ||| (an &&& bz) ||| (a.1 &&& b.1))

def opposite (a : Planes w) : Planes w := (a.2 &&& ~~~a.1, a.1)

def times (s : ZMod 3) (a : Planes w) : Planes w :=
  if s = 0 then (0,0) else if s = 1 then a else opposite a

theorem trit_plus (a b : Planes w) (i : Fin w) :
    trit (plus a b) i = trit a i + trit b i := by
  unfold trit plus
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, i.isLt,
    decide_true, Bool.true_and]
  cases a.1.getLsbD i.val <;> cases a.2.getLsbD i.val <;>
    cases b.1.getLsbD i.val <;> cases b.2.getLsbD i.val <;> decide

private theorem trit_opp (a : Planes w) (i : Fin w) : trit (opposite a) i = -trit a i := by
  unfold trit opposite
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
  cases a.1.getLsbD i.val <;> cases a.2.getLsbD i.val <;> decide

private theorem trit_times (s : ZMod 3) (a : Planes w) (i : Fin w) :
    trit (times s a) i = s * trit a i := by
  have hs : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = -1 := by decide
  rcases hs s with rfl | rfl | rfl <;> simp [times, trit_opp, show (-1 : ZMod 3) ≠ 1 by decide]
  simp [trit]

def read (r : Row w) (i : Fin w) : F9 := ⟨trit r.1 i, trit r.2 i⟩
def add (a b : Row w) : Row w := (plus a.1 b.1, plus a.2 b.2)

def scale (s : F9) (a : Row w) : Row w :=
  (plus (times s.re a.1) (opposite (times s.im a.2)),
   plus (times s.re a.2) (times s.im a.1))

theorem read_add (a b : Row w) (i : Fin w) : read (add a b) i = read a i + read b i :=
  F9.ext (trit_plus _ _ _) (trit_plus _ _ _)

theorem read_scale (s : F9) (a : Row w) (i : Fin w) : read (scale s a) i = s * read a i := by
  change F9.mk _ _ = F9.mk _ _
  simp only [scale, trit_plus, trit_opp, trit_times, sub_eq_add_neg, read]

def accumulate (f : Nat → Row w) : Nat → Row w
  | 0 => ((0,0),(0,0))
  | n+1 => add (accumulate f n) (f n)

private theorem read_sum (f : Nat → Row w) (n : Nat) (i : Fin w) :
    read (accumulate f n) i = ∑ j : Fin n, read (f j.val) i := by
  induction n with
  | zero => simp [accumulate,read,trit]; rfl
  | succ n ih => rw [accumulate,read_add,ih,Fin.sum_univ_castSucc]; rfl

/-- Multiply one coefficient row by a packed matrix. -/
def product {n : Nat} (c : Fin n → F9) (M : Fin n → Row w) : Row w :=
  accumulate (fun j => if hj : j < n then scale (c ⟨j,hj⟩) (M ⟨j,hj⟩) else ((0,0),(0,0))) n

theorem read_product {n : Nat} (c : Fin n → F9) (M : Fin n → Row w) (i : Fin w) :
    read (product c M) i = ∑ j, c j * read (M j) i := by
  simp [product,read_sum,read_scale]

/-! ### Pure-`Nat` width-`w` four-plane row arithmetic -/

abbrev NatRow := Nat × Nat × Nat × Nat

def ofNatRow (w : Nat) (r : NatRow) : Row w :=
  ((BitVec.ofNat w r.1, BitVec.ofNat w r.2.1),
   (BitVec.ofNat w r.2.2.1, BitVec.ofNat w r.2.2.2))

private def ofNatPlanes (w a1 a2 : Nat) : Planes w :=
  (BitVec.ofNat w a1, BitVec.ofNat w a2)

def plusW (mask a1 a2 b1 b2 : Nat) : Nat × Nat :=
  let az := mask ^^^ (a1 ||| a2)
  let bz := mask ^^^ (b1 ||| b2)
  let an := a2 &&& (mask ^^^ a1)
  let bn := b2 &&& (mask ^^^ b1)
  ((az &&& b1) ||| (a1 &&& bz) ||| (an &&& bn),
   (az &&& bn) ||| (an &&& bz) ||| (a1 &&& b1))

def oppW (mask a1 a2 : Nat) : Nat × Nat :=
  (a2 &&& (mask ^^^ a1), a1)

def timesW (mask s a1 a2 : Nat) : Nat × Nat :=
  if s == 0 then (0, 0) else if s == 1 then (a1, a2) else oppW mask a1 a2

def scaleW (mask c : Nat) (a : NatRow) : NatRow :=
  let sr := c % 3
  let si := (c / 3) % 3
  let t1 := timesW mask sr a.1 a.2.1
  let t2 := timesW mask si a.2.2.1 a.2.2.2
  let t2o := oppW mask t2.1 t2.2
  let p1 := plusW mask t1.1 t1.2 t2o.1 t2o.2
  let t3 := timesW mask sr a.2.2.1 a.2.2.2
  let t4 := timesW mask si a.1 a.2.1
  let p2 := plusW mask t3.1 t3.2 t4.1 t4.2
  (p1.1, p1.2, p2.1, p2.2)

def addRowW (mask : Nat) (a b : NatRow) : NatRow :=
  let p1 := plusW mask a.1 a.2.1 b.1 b.2.1
  let p2 := plusW mask a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2
  (p1.1, p1.2, p2.1, p2.2)

def eqRowW (mask : Nat) (a b : NatRow) : Bool :=
  (((a.1 ^^^ b.1) ||| (a.2.1 ^^^ b.2.1) ||| (a.2.2.1 ^^^ b.2.2.1) ||| (a.2.2.2 ^^^ b.2.2.2)) &&& mask) == 0

def productWRangeAux (mask : Nat) (c : Nat → Nat) (M : Nat → NatRow) :
    Nat → Nat → Nat → NatRow
  | 0, lo, len => if len == 0 then (0, 0, 0, 0) else scaleW mask (c lo) (M lo)
  | fuel + 1, lo, len =>
    if len == 0 then (0, 0, 0, 0)
    else if len == 1 then scaleW mask (c lo) (M lo)
    else
      let h := len / 2
      addRowW mask
        (productWRangeAux mask c M fuel lo h)
        (productWRangeAux mask c M fuel (lo + h) (len - h))

def productWRange (mask : Nat) (c : Nat → Nat) (M : Nat → NatRow) (lo len : Nat) : NatRow :=
  productWRangeAux mask c M 12 lo len

private def IsCanonPlanes (p : Planes w) : Prop :=
  ∀ k < w, !(p.1.getLsbD k && p.2.getLsbD k)

private def IsCanonRow (r : Row w) : Prop :=
  IsCanonPlanes r.1 ∧ IsCanonPlanes r.2

private theorem plus_isCanon (a b : Planes w) : IsCanonPlanes (plus a b) := by
  intro k hk
  unfold plus
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hk,
    decide_true, Bool.true_and]
  cases a.1.getLsbD k <;> cases a.2.getLsbD k <;>
    cases b.1.getLsbD k <;> cases b.2.getLsbD k <;> rfl

private theorem zero_isCanon : IsCanonRow (((0, 0), (0, 0)) : Row w) :=
  ⟨fun _ _ => by simp, fun _ _ => by simp⟩

private theorem add_isCanon (a b : Row w) : IsCanonRow (add a b) :=
  ⟨plus_isCanon _ _, plus_isCanon _ _⟩

private theorem scale_isCanon (s : F9) (a : Row w) : IsCanonRow (scale s a) :=
  ⟨plus_isCanon _ _, plus_isCanon _ _⟩

private theorem accumulate_isCanon (f : Nat → Row w) (n : Nat) : IsCanonRow (accumulate f n) := by
  induction n with
  | zero => exact zero_isCanon
  | succ _ _ => exact add_isCanon _ _

private theorem planes_eq_of_trit_eq {a b : Planes w} (ha : IsCanonPlanes a)
    (hb : IsCanonPlanes b) (ht : ∀ i : Fin w, trit a i = trit b i) : a = b := by
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have hm10 : (-1 : ZMod 3) ≠ 0 := by decide
  have h1m1 : (1 : ZMod 3) ≠ -1 := by decide
  refine Prod.ext (BitVec.eq_of_getLsbD_eq fun k hk => ?_) (BitVec.eq_of_getLsbD_eq fun k hk => ?_)
  · have h1 := ht ⟨k, hk⟩; have h2 := ha k hk; have h3 := hb k hk
    unfold trit at h1
    cases ha1 : a.1.getLsbD k <;> cases ha2 : a.2.getLsbD k <;>
      cases hb1 : b.1.getLsbD k <;> cases hb2 : b.2.getLsbD k <;>
      simp_all [h10.symm, h1m1.symm]
  · have h1 := ht ⟨k, hk⟩; have h2 := ha k hk; have h3 := hb k hk
    unfold trit at h1
    cases ha1 : a.1.getLsbD k <;> cases ha2 : a.2.getLsbD k <;>
      cases hb1 : b.1.getLsbD k <;> cases hb2 : b.2.getLsbD k <;>
      simp_all [h10.symm, hm10.symm, h1m1.symm]

private theorem row_eq_of_read_eq {u v : Row w} (hu : IsCanonRow u) (hv : IsCanonRow v)
    (h : ∀ i : Fin w, read u i = read v i) : u = v :=
  Prod.ext
    (planes_eq_of_trit_eq hu.1 hv.1 fun i => congrArg F9.re (h i))
    (planes_eq_of_trit_eq hu.2 hv.2 fun i => congrArg F9.im (h i))

theorem product_eq_of_read_eq {w n : Nat} {c : Fin n → F9} {M : Fin n → Row w} {r : Row w}
    (hr : ∀ k < w, !(r.1.1.getLsbD k && r.1.2.getLsbD k) ∧ !(r.2.1.getLsbD k && r.2.2.getLsbD k))
    (h : ∀ i : Fin w, (∑ j, c j * read (M j) i) = read r i) :
    product c M = r :=
  row_eq_of_read_eq (accumulate_isCanon _ _)
    ⟨fun k hk => (hr k hk).1, fun k hk => (hr k hk).2⟩
    fun i => (read_product c M i).trans (h i)

private theorem maskW_testBit (w k : Nat) (hk : k < w) : ((1 <<< w) - 1).testBit k = true := by
  rw [show (1 <<< w) - 1 = 2 ^ w - 1 by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one]
  simp [hk]

private theorem ofNatPlanes_plusW (w a1 a2 b1 b2 : Nat) :
    let p := plusW ((1 <<< w) - 1) a1 a2 b1 b2
    ofNatPlanes w p.1 p.2 = plus (ofNatPlanes w a1 a2) (ofNatPlanes w b1 b2) := by
  refine Prod.ext (BitVec.eq_of_getLsbD_eq fun k hk => ?_) (BitVec.eq_of_getLsbD_eq fun k hk => ?_) <;>
    simp only [ofNatPlanes, plusW, plus, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_ofNat, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_xor, maskW_testBit w k hk, hk, decide_true, Bool.true_and, Bool.true_xor]

private theorem ofNatPlanes_oppW (w a1 a2 : Nat) :
    let p := oppW ((1 <<< w) - 1) a1 a2
    ofNatPlanes w p.1 p.2 = opposite (ofNatPlanes w a1 a2) := by
  refine Prod.ext (BitVec.eq_of_getLsbD_eq fun k hk => ?_) (BitVec.eq_of_getLsbD_eq fun k hk => ?_) <;>
    simp only [ofNatPlanes, oppW, opposite, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_ofNat, Nat.testBit_and, Nat.testBit_xor,
      maskW_testBit w k hk, hk, decide_true, Bool.true_and, Bool.true_xor]

private theorem ofNatPlanes_timesW (w s : Nat) (hs : s < 3) (a1 a2 : Nat) :
    let p := timesW ((1 <<< w) - 1) s a1 a2
    ofNatPlanes w p.1 p.2 = times (s : ZMod 3) (ofNatPlanes w a1 a2) := by
  match s with
  | 0 => simp [timesW, times, ofNatPlanes]
  | 1 => simp [timesW, times]
  | 2 =>
    have h20 : ((2 : Nat) : ZMod 3) ≠ 0 := by decide
    have h21 : ((2 : Nat) : ZMod 3) ≠ 1 := by decide
    simp only [timesW, times, h20, h21, ↓reduceIte]
    exact ofNatPlanes_oppW w a1 a2
  | k + 3 => omega

theorem ofNatRow_addRowW (w : Nat) (a b : NatRow) :
    ofNatRow w (addRowW ((1 <<< w) - 1) a b) = add (ofNatRow w a) (ofNatRow w b) :=
  Prod.ext (ofNatPlanes_plusW w _ _ _ _) (ofNatPlanes_plusW w _ _ _ _)

theorem ofNatRow_scaleW (w c : Nat) (a : NatRow) :
    ofNatRow w (scaleW ((1 <<< w) - 1) c a) = scale (f9OfNat c) (ofNatRow w a) := by
  have ht1 := ofNatPlanes_timesW w (c % 3) (Nat.mod_lt _ (by omega)) a.1 a.2.1
  have ht2 := ofNatPlanes_timesW w ((c / 3) % 3) (Nat.mod_lt _ (by omega)) a.2.2.1 a.2.2.2
  have ht3 := ofNatPlanes_timesW w (c % 3) (Nat.mod_lt _ (by omega)) a.2.2.1 a.2.2.2
  have ht4 := ofNatPlanes_timesW w ((c / 3) % 3) (Nat.mod_lt _ (by omega)) a.1 a.2.1
  refine Prod.ext ?_ ?_
  · exact (ofNatPlanes_plusW w _ _ _ _).trans (by rw [ofNatPlanes_oppW, ht1, ht2]; rfl)
  · exact (ofNatPlanes_plusW w _ _ _ _).trans (by rw [ht3, ht4]; rfl)

theorem ofNatRow_eq_of_eqRowW {w : Nat} (a b : NatRow)
    (heq : eqRowW ((1 <<< w) - 1) a b = true) : ofNatRow w a = ofNatRow w b := by
  have hzero := beq_iff_eq.mp heq
  have hbits (k : Nat) (hk : k < w) :
      a.1.testBit k = b.1.testBit k ∧ a.2.1.testBit k = b.2.1.testBit k ∧
      a.2.2.1.testBit k = b.2.2.1.testBit k ∧ a.2.2.2.testBit k = b.2.2.2.testBit k := by
    have hxor (x y : Bool) : (x ^^ y) = false → x = y := by
      cases x <;> cases y <;> decide
    have htb := congrArg (fun x => x.testBit k) hzero
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit,
      maskW_testBit w k hk, Bool.and_true, Bool.or_eq_false_iff] at htb
    exact ⟨hxor _ _ htb.1.1.1, hxor _ _ htb.1.1.2, hxor _ _ htb.1.2, hxor _ _ htb.2⟩
  refine Prod.ext
    (Prod.ext (BitVec.eq_of_getLsbD_eq fun k hk => ?_) (BitVec.eq_of_getLsbD_eq fun k hk => ?_))
    (Prod.ext (BitVec.eq_of_getLsbD_eq fun k hk => ?_) (BitVec.eq_of_getLsbD_eq fun k hk => ?_)) <;>
    simp only [ofNatRow, BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow,
      hk, decide_true, Bool.true_and]
  · exact (hbits k hk).1
  · exact (hbits k hk).2.1
  · exact (hbits k hk).2.2.1
  · exact (hbits k hk).2.2.2

theorem ofNatRow_productWRange {w n : Nat} (hn : n ≤ 2 ^ 12)
    (c : Nat → Nat) (c' : Fin n → F9) (hc : ∀ i : Fin n, c' i = f9OfNat (c i.val))
    (M : Nat → NatRow) (M' : Fin n → Row w) (hM : ∀ i : Fin n, M' i = ofNatRow w (M i.val)) :
    ofNatRow w (productWRange ((1 <<< w) - 1) c M 0 n) = product c' M' := by
  have hzero_read (lo : Nat) (i : Fin w) :
      read (ofNatRow w (0, 0, 0, 0)) i =
        ∑ j ∈ Finset.Ico lo (lo + 0), f9OfNat (c j) * read (ofNatRow w (M j)) i := by
    simp only [ofNatRow, read, trit, BitVec.getLsbD_ofNat, Nat.zero_testBit,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Finset.Ico_self,
      Finset.sum_empty]
    rfl
  have aux : ∀ fuel lo len, len ≤ 2 ^ fuel →
      IsCanonRow (ofNatRow w (productWRangeAux ((1 <<< w) - 1) c M fuel lo len)) ∧
      ∀ i : Fin w, read (ofNatRow w (productWRangeAux ((1 <<< w) - 1) c M fuel lo len)) i =
        ∑ j ∈ Finset.Ico lo (lo + len), f9OfNat (c j) * read (ofNatRow w (M j)) i := by
    intro fuel
    induction fuel with
    | zero =>
      intro lo len hlen
      unfold productWRangeAux
      by_cases h0 : len = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte]
        exact ⟨zero_isCanon, hzero_read lo⟩
      · have h1 : len = 1 := by omega
        subst h1
        have hne0 : ((1 : Nat) == 0) = false := rfl
        simp only [hne0, Bool.false_eq_true, ↓reduceIte, ofNatRow_scaleW]
        refine ⟨scale_isCanon _ _, fun i => ?_⟩
        rw [read_scale, Nat.Ico_succ_singleton, Finset.sum_singleton]
    | succ fuel ih =>
      intro lo len hlen
      unfold productWRangeAux
      by_cases h0 : len = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte]
        exact ⟨zero_isCanon, hzero_read lo⟩
      · by_cases h1 : len = 1
        · subst h1
          have hne0 : ((1 : Nat) == 0) = false := rfl
          have heq1 : ((1 : Nat) == 1) = true := rfl
          simp only [hne0, heq1, Bool.false_eq_true, ↓reduceIte, ofNatRow_scaleW]
          refine ⟨scale_isCanon _ _, fun i => ?_⟩
          rw [read_scale, Nat.Ico_succ_singleton, Finset.sum_singleton]
        · have hne0 : (len == 0) = false := beq_false_of_ne h0
          have hne1 : (len == 1) = false := beq_false_of_ne h1
          simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte, ofNatRow_addRowW]
          have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          have hhalf1 : len / 2 ≤ 2 ^ fuel := by omega
          have hhalf2 : len - len / 2 ≤ 2 ^ fuel := by omega
          obtain ⟨_, ih1⟩ := ih lo (len / 2) hhalf1
          obtain ⟨_, ih2⟩ := ih (lo + len / 2) (len - len / 2) hhalf2
          refine ⟨add_isCanon _ _, fun i => ?_⟩
          rw [read_add, ih1 i, ih2 i, show lo + len / 2 + (len - len / 2) = lo + len by omega]
          exact Finset.sum_Ico_consecutive _ (by omega) (by omega)
  obtain ⟨hcan, hread⟩ := aux 12 0 n hn
  unfold productWRange
  refine row_eq_of_read_eq hcan (accumulate_isCanon _ _) fun i => ?_
  rw [hread i, read_product, Nat.zero_add, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc j, hM j]

end TruthMines.FanSubfieldObstruction.GlynnPacked
