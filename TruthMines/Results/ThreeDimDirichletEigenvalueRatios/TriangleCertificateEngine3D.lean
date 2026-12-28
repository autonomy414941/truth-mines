module

public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.Full3DSystem
public import TruthMines.Results.DirichletEigenvalueRatioBounds.CertificateBatching

/-!
# Exact 3-Vertex Triangle Semidefinite Certificate Engine for $\mathcal{S}_{3\mathrm{D}}^{\mathrm{full}}(x, y, w; C)$

This module implements the exact kernel-checked 3-vertex triangle certificate verifier for Part II
(`63` moment variables, `16×16 + 4×4 + 3×3` PSD blocks, `6` QR-flag equations, `10` inequalities on
`[0, 1]³`) and proves its full soundness over `ℝ`:

1. **8×8 Hierarchical Flat Accumulator (`Acc8`, `Acc64`) & Upper-Triangular Matrix Accumulation**:
   Accumulates dual combinations in `O(1)` 8-field subrecord updates (`Acc8`) over the upper
   triangle `r ≤ c` only (`136 + 10 + 6 = 152` matrix entries instead of `281`), verified equivalent
   to full matrix trace via symmetry of both `PDWitness.mRows` and `buildFull3DSystem`.
2. **WHNF-Forced `PreTriangleBase3D` Batching (`checkTriangleCellBatch`)**:
   Pre-forces the cell-independent `(num, den)` matrices at all three triangle vertices once per
   batch via `StrictVal`.
3. **3-Vertex Barycentric Convex Interpolation (`certified_triangle_of_batch`)**:
   Verifies multiplier sharing across the three vertices `(v0, v1, v2)` on the 6 `(Q0a, Uk)` Gram
   entries and the 4 `(x, y, w)`-varying inequalities `(Z, Y, X, W)`, establishing infeasibility of
   `SatisfiesFull3DSystem` across the entire affine triangle `conv(v0, v1, v2)` and `[0, 1]³`.
-/


@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.ThreeDimDirichletEigenvalueRatios

/-! ### 8×8 Hierarchical Integer Accumulator (`Acc8`, `Acc64`) -/

structure Acc8 where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a5 : Int
  a6 : Int
  a7 : Int
  deriving DecidableEq, Repr

namespace Acc8

def zero : Acc8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def get (b : Acc8) : Nat → Int
  | 0 => b.a0
  | 1 => b.a1
  | 2 => b.a2
  | 3 => b.a3
  | 4 => b.a4
  | 5 => b.a5
  | 6 => b.a6
  | _ => b.a7

def addAtStrict (b : Acc8) (j : Nat) (d : Int) : Acc8 :=
  match b with
  | ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ =>
    match j with
    | 0 => match forceIntStrict (Int.add a0 d) with | ⟨v⟩ => ⟨v, a1, a2, a3, a4, a5, a6, a7⟩
    | 1 => match forceIntStrict (Int.add a1 d) with | ⟨v⟩ => ⟨a0, v, a2, a3, a4, a5, a6, a7⟩
    | 2 => match forceIntStrict (Int.add a2 d) with | ⟨v⟩ => ⟨a0, a1, v, a3, a4, a5, a6, a7⟩
    | 3 => match forceIntStrict (Int.add a3 d) with | ⟨v⟩ => ⟨a0, a1, a2, v, a4, a5, a6, a7⟩
    | 4 => match forceIntStrict (Int.add a4 d) with | ⟨v⟩ => ⟨a0, a1, a2, a3, v, a5, a6, a7⟩
    | 5 => match forceIntStrict (Int.add a5 d) with | ⟨v⟩ => ⟨a0, a1, a2, a3, a4, v, a6, a7⟩
    | 6 => match forceIntStrict (Int.add a6 d) with | ⟨v⟩ => ⟨a0, a1, a2, a3, a4, a5, v, a7⟩
    | _ => match forceIntStrict (Int.add a7 d) with | ⟨v⟩ => ⟨a0, a1, a2, a3, a4, a5, a6, v⟩

def allZeroB (b : Acc8) : Bool :=
  intEqB b.a0 0 && intEqB b.a1 0 && intEqB b.a2 0 && intEqB b.a3 0 &&
  intEqB b.a4 0 && intEqB b.a5 0 && intEqB b.a6 0 && intEqB b.a7 0

def tail7ZeroB (b : Acc8) : Bool :=
  intEqB b.a1 0 && intEqB b.a2 0 && intEqB b.a3 0 &&
  intEqB b.a4 0 && intEqB b.a5 0 && intEqB b.a6 0 && intEqB b.a7 0

def forceStrict (b : Acc8) : StrictVal Acc8 :=
  match forceIntStrict b.a0, forceIntStrict b.a1, forceIntStrict b.a2, forceIntStrict b.a3,
        forceIntStrict b.a4, forceIntStrict b.a5, forceIntStrict b.a6, forceIntStrict b.a7 with
  | ⟨x0⟩, ⟨x1⟩, ⟨x2⟩, ⟨x3⟩, ⟨x4⟩, ⟨x5⟩, ⟨x6⟩, ⟨x7⟩ =>
    ⟨⟨x0, x1, x2, x3, x4, x5, x6, x7⟩⟩

@[simp]
lemma forceStrict_eq (b : Acc8) : b.forceStrict = ⟨b⟩ := by
  rcases b with ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩
  simp [forceStrict]

@[simp]
lemma get_zero (j : Nat) : zero.get j = 0 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨k, rfl⟩ :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ ∃ k, j = k + 7 := by
    by_cases h : j < 7
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j - 7, by omega⟩))))))
  all_goals rfl

lemma get_addAtStrict (b : Acc8) {j t : Nat} (hj : j < 8) (ht : t < 8) (d : Int) :
    (b.addAtStrict j d).get t = if t = j then b.get j + d else b.get t := by
  rcases b with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  all_goals
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
    all_goals simp [addAtStrict, get, Int.add_def]

lemma allZeroB_eq_true (b : Acc8) (h : b.allZeroB = true) {j : Nat} (hj : j < 8) :
    b.get j = 0 := by
  rcases b with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  unfold allZeroB at h
  simp only [Bool.and_eq_true, intEqB_eq, beq_iff_eq] at h
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  all_goals simp [get, h]

lemma tail7ZeroB_eq_true (b : Acc8) (h : b.tail7ZeroB = true) {j : Nat} (hj0 : 0 < j) (hj : j < 8) :
    b.get j = 0 := by
  rcases b with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  unfold tail7ZeroB at h
  simp only [Bool.and_eq_true, intEqB_eq, beq_iff_eq] at h
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  all_goals simp [get, h]

end Acc8

/-- 64-integer accumulator: slot `0` is the constant term; slots `1..63` hold variables `0..62`. -/
structure Acc64 where
  b0 : Acc8
  b1 : Acc8
  b2 : Acc8
  b3 : Acc8
  b4 : Acc8
  b5 : Acc8
  b6 : Acc8
  b7 : Acc8
  deriving DecidableEq, Repr

namespace Acc64

def zero : Acc64 :=
  ⟨Acc8.zero, Acc8.zero, Acc8.zero, Acc8.zero, Acc8.zero, Acc8.zero, Acc8.zero, Acc8.zero⟩

def getBlock (a : Acc64) : Nat → Acc8
  | 0 => a.b0
  | 1 => a.b1
  | 2 => a.b2
  | 3 => a.b3
  | 4 => a.b4
  | 5 => a.b5
  | 6 => a.b6
  | _ => a.b7

def get (a : Acc64) (s : Nat) : Int :=
  (a.getBlock (s / 8)).get (s % 8)

def constTerm (a : Acc64) : Int := a.b0.a0

lemma get_zero_slot (a : Acc64) : a.get 0 = a.constTerm := rfl

def forceStrict (a : Acc64) : StrictVal Acc64 :=
  match a.b0.forceStrict, a.b1.forceStrict, a.b2.forceStrict, a.b3.forceStrict,
        a.b4.forceStrict, a.b5.forceStrict, a.b6.forceStrict, a.b7.forceStrict with
  | ⟨y0⟩, ⟨y1⟩, ⟨y2⟩, ⟨y3⟩, ⟨y4⟩, ⟨y5⟩, ⟨y6⟩, ⟨y7⟩ =>
    ⟨⟨y0, y1, y2, y3, y4, y5, y6, y7⟩⟩

@[simp]
lemma forceStrict_eq (a : Acc64) : a.forceStrict = ⟨a⟩ := by
  rcases a with ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩
  simp [forceStrict]

def divMod8 (s : Nat) : Nat × Nat :=
  if Nat.ble s 31 then
    if Nat.ble s 15 then
      if Nat.ble s 7 then (0, s) else (1, Nat.sub s 8)
    else
      if Nat.ble s 23 then (2, Nat.sub s 16) else (3, Nat.sub s 24)
  else
    if Nat.ble s 47 then
      if Nat.ble s 39 then (4, Nat.sub s 32) else (5, Nat.sub s 40)
    else
      if Nat.ble s 55 then (6, Nat.sub s 48) else (7, Nat.sub s 56)

lemma divMod8_eq {s : Nat} (hs : s < 64) : divMod8 s = (s / 8, s % 8) := by
  unfold divMod8
  simp only [Nat.ble_eq, Nat.sub_eq]
  split_ifs <;> exact Prod.ext (by omega) (by omega)

def addBlockAtStrict (a : Acc64) (q r : Nat) (d : Int) : Acc64 :=
  match a with
  | ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ =>
    match q with
    | 0 => match (b0.addAtStrict r d).forceStrict with | ⟨b⟩ => ⟨b, b1, b2, b3, b4, b5, b6, b7⟩
    | 1 => match (b1.addAtStrict r d).forceStrict with | ⟨b⟩ => ⟨b0, b, b2, b3, b4, b5, b6, b7⟩
    | 2 => match (b2.addAtStrict r d).forceStrict with | ⟨b⟩ => ⟨b0, b1, b, b3, b4, b5, b6, b7⟩
    | 3 => match (b3.addAtStrict r d).forceStrict with | ⟨b⟩ => ⟨b0, b1, b2, b, b4, b5, b6, b7⟩
    | 4 => match (b4.addAtStrict r d).forceStrict with | ⟨b⟩ => ⟨b0, b1, b2, b3, b, b5, b6, b7⟩
    | 5 => match (b5.addAtStrict r d).forceStrict with | ⟨b⟩ => ⟨b0, b1, b2, b3, b4, b, b6, b7⟩
    | 6 => match (b6.addAtStrict r d).forceStrict with | ⟨b⟩ => ⟨b0, b1, b2, b3, b4, b5, b, b7⟩
    | _ => match (b7.addAtStrict r d).forceStrict with | ⟨b⟩ => ⟨b0, b1, b2, b3, b4, b5, b6, b⟩

def addAtStrict (a : Acc64) (s : Nat) (d : Int) : Acc64 :=
  if intEqB d (Int.ofNat 0) then a
  else
    let qr := divMod8 s
    a.addBlockAtStrict qr.1 qr.2 d

def addTermsStrict (w : Int) : Acc64 → List (Fin 63 × Int) → Acc64
  | acc, [] => acc
  | acc, (idx, coeff) :: rest =>
    match forceIntStrict (Int.mul w coeff) with
    | ⟨prod⟩ =>
      match (acc.addAtStrict (Nat.succ idx.val) prod).forceStrict with
      | ⟨acc'⟩ => addTermsStrict w acc' rest

def addScaledFormStrict (a : Acc64) (w : Int) (f : SparseForm63 Int) : Acc64 :=
  if intEqB w (Int.ofNat 0) then a
  else
    match forceIntStrict (Int.mul w f.const) with
    | ⟨wc⟩ =>
      match (a.addAtStrict 0 wc).forceStrict with
      | ⟨a0⟩ => addTermsStrict w a0 f.terms

def allVarsZeroB (a : Acc64) : Bool :=
  a.b0.tail7ZeroB &&
  a.b1.allZeroB && a.b2.allZeroB && a.b3.allZeroB &&
  a.b4.allZeroB && a.b5.allZeroB && a.b6.allZeroB && a.b7.allZeroB

def evalReal (a : Acc64) (v : Fin 63 → ℝ) : ℝ :=
  (a.get 0 : ℝ) + ∑ k : Fin 63, (a.get (k.val + 1) : ℝ) * v k

@[simp]
lemma evalReal_zero (v : Fin 63 → ℝ) : zero.evalReal v = 0 := by
  have hblk (q : Nat) : zero.getBlock q = Acc8.zero := by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨k, rfl⟩ :
        q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ ∃ k, q = k + 7 := by
      by_cases h : q < 7
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q - 7, by omega⟩))))))
    all_goals rfl
  have hget (s : Nat) : zero.get s = 0 := by
    unfold get
    rw [hblk, Acc8.get_zero]
  unfold evalReal
  simp [hget]

lemma getBlock_addBlockAtStrict (a : Acc64) {q r p : Nat} (hq : q < 8) (hp : p < 8) (d : Int) :
    (a.addBlockAtStrict q r d).getBlock p =
      if p = q then (a.getBlock q).addAtStrict r d else a.getBlock p := by
  rcases a with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  all_goals
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
    all_goals simp [addBlockAtStrict, getBlock]

lemma get_addAtStrict (a : Acc64) {s t : Nat} (hs : s < 64) (ht : t < 64) (d : Int) :
    (a.addAtStrict s d).get t = if t = s then a.get s + d else a.get t := by
  unfold addAtStrict
  rw [divMod8_eq hs]
  change (if intEqB d 0 = true then a else a.addBlockAtStrict (s / 8) (s % 8) d).get t = _
  rw [intEqB_eq]
  by_cases hd : d = 0
  · subst hd
    by_cases hts : t = s <;> simp [hts]
  · have hbeq : (d == 0) = false := beq_false_of_ne hd
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold get
    have hsq : s / 8 < 8 := by omega
    have htq : t / 8 < 8 := by omega
    rw [getBlock_addBlockAtStrict a hsq htq d]
    by_cases hq : t / 8 = s / 8
    · simp only [hq, ↓reduceIte]
      rw [Acc8.get_addAtStrict _ (by omega) (by omega)]
      by_cases hr : t % 8 = s % 8
      · have hts : t = s := by omega
        simp [hts]
      · have hts : t ≠ s := by omega
        simp [hr, hts]
    · simp only [hq, ↓reduceIte]
      have hts : t ≠ s := by omega
      simp [hts]

lemma evalReal_addAtStrict_zero (a : Acc64) (d : Int) (v : Fin 63 → ℝ) :
    (a.addAtStrict 0 d).evalReal v = a.evalReal v + (d : ℝ) := by
  unfold evalReal
  rw [get_addAtStrict a (by omega) (by omega) d]
  simp only [↓reduceIte]
  have hvars :
      (∑ k : Fin 63, ((a.addAtStrict 0 d).get (k.val + 1) : ℝ) * v k) =
        ∑ k : Fin 63, (a.get (k.val + 1) : ℝ) * v k := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hne : k.val + 1 ≠ 0 := by omega
    rw [get_addAtStrict a (by omega) (by have := k.isLt; omega) d]
    simp only [hne, ↓reduceIte]
  rw [hvars]
  push_cast
  ring

lemma evalReal_addAtStrict_var (a : Acc64) (idx : Fin 63) (d : Int) (v : Fin 63 → ℝ) :
    (a.addAtStrict (Nat.succ idx.val) d).evalReal v = a.evalReal v + (d : ℝ) * v idx := by
  unfold evalReal
  have hs : Nat.succ idx.val < 64 := by have := idx.isLt; omega
  have h0ne : (0 : Nat) ≠ Nat.succ idx.val := by omega
  rw [get_addAtStrict a hs (by omega) d]
  simp only [h0ne, ↓reduceIte]
  have hsum :
      (∑ k : Fin 63, ((a.addAtStrict (Nat.succ idx.val) d).get (k.val + 1) : ℝ) * v k) =
        (∑ k : Fin 63, (a.get (k.val + 1) : ℝ) * v k) +
          ∑ k : Fin 63, if k = idx then (d : ℝ) * v k else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [get_addAtStrict a hs (by have := k.isLt; omega) d]
    by_cases hk : k = idx
    · subst hk
      simp only [Nat.succ_eq_add_one, ↓reduceIte]
      push_cast; ring
    · have hval : k.val + 1 ≠ Nat.succ idx.val := fun h => hk (Fin.ext (by omega))
      simp only [hval, hk, ↓reduceIte, add_zero]
  rw [hsum, Finset.sum_ite_eq' Finset.univ idx]
  simp
  ring

lemma evalReal_addScaledFormStrict (a : Acc64) (w : Int) (f : SparseForm63 Int) (v : Fin 63 → ℝ) :
    (a.addScaledFormStrict w f).evalReal v =
      a.evalReal v + (w : ℝ) * (f.map (Int.cast : Int → ℝ)).eval v := by
  unfold addScaledFormStrict
  change (if intEqB w 0 = true then a else _).evalReal v = _
  rw [intEqB_eq]
  by_cases hw : w = 0
  · subst hw; simp
  · have hbeq : (w == 0) = false := beq_false_of_ne hw
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte, forceIntStrict_eq, Acc64.forceStrict_eq, Int.mul_def]
    have hterms :
        ∀ (ts : List (Fin 63 × Int)) (acc : Acc64),
          (addTermsStrict w acc ts).evalReal v =
            acc.evalReal v +
              (w : ℝ) * (ts.map (fun p => (p.2 : ℝ) * v p.1)).sum := by
      intro ts
      induction ts with
      | nil => intro acc; simp [addTermsStrict]
      | cons hd tl ih =>
        intro acc
        rcases hd with ⟨idx, coeff⟩
        simp only [addTermsStrict, forceIntStrict_eq, Acc64.forceStrict_eq, Int.mul_def,
          List.map_cons, List.sum_cons]
        rw [ih, evalReal_addAtStrict_var]
        push_cast
        ring
    rw [hterms f.terms (a.addAtStrict 0 (w * f.const)), evalReal_addAtStrict_zero,
      SparseForm63.eval_map_intCast]
    push_cast
    ring

lemma evalReal_eq_const_of_allVarsZeroB (a : Acc64) (h : a.allVarsZeroB = true) (v : Fin 63 → ℝ) :
    a.evalReal v = (a.constTerm : ℝ) := by
  unfold allVarsZeroB at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  unfold evalReal
  rw [get_zero_slot]
  suffices hsum : (∑ k : Fin 63, (a.get (k.val + 1) : ℝ) * v k) = 0 by linarith
  refine Finset.sum_eq_zero (fun k _ => ?_)
  have hs_pos : 0 < k.val + 1 := by omega
  have hs_lt : k.val + 1 < 64 := by have := k.isLt; omega
  have hzero : a.get (k.val + 1) = 0 := by
    unfold get
    set q := (k.val + 1) / 8
    set r := (k.val + 1) % 8
    have hr : r < 8 := Nat.mod_lt _ (by decide)
    obtain hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 :
        q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
    · rw [hq0]; dsimp only [getBlock]; exact Acc8.tail7ZeroB_eq_true a.b0 h0 (by omega) hr
    · rw [hq1]; dsimp only [getBlock]; exact Acc8.allZeroB_eq_true a.b1 h1 hr
    · rw [hq2]; dsimp only [getBlock]; exact Acc8.allZeroB_eq_true a.b2 h2 hr
    · rw [hq3]; dsimp only [getBlock]; exact Acc8.allZeroB_eq_true a.b3 h3 hr
    · rw [hq4]; dsimp only [getBlock]; exact Acc8.allZeroB_eq_true a.b4 h4 hr
    · rw [hq5]; dsimp only [getBlock]; exact Acc8.allZeroB_eq_true a.b5 h5 hr
    · rw [hq6]; dsimp only [getBlock]; exact Acc8.allZeroB_eq_true a.b6 h6 hr
    · rw [hq7]; dsimp only [getBlock]; exact Acc8.allZeroB_eq_true a.b7 h7 hr
  rw [hzero]
  simp

end Acc64

/-! ### Kernel-Reducible `ℚ` Builder `buildFull3DSystemQ` -/

def formZero63Q : SparseForm63 ℚ := { const := Rat.ofInt 0, terms := [] }

def formConst63Q (c : ℚ) : SparseForm63 ℚ := { const := c, terms := [] }

def formVar63Q (k : Fin 63) : SparseForm63 ℚ := { const := Rat.ofInt 0, terms := [(k, Rat.ofInt 1)] }

def formAdd63Q (a b : SparseForm63 ℚ) : SparseForm63 ℚ :=
  { const := ratAdd a.const b.const, terms := a.terms ++ b.terms }

def formSmul63Q (s : ℚ) (a : SparseForm63 ℚ) : SparseForm63 ℚ :=
  { const := ratMul s a.const, terms := a.terms.map (fun p => (p.1, ratMul s p.2)) }

def formSub63Q (a b : SparseForm63 ℚ) : SparseForm63 ℚ :=
  formAdd63Q a (formSmul63Q (Rat.ofInt (-1)) b)

@[simp] lemma formZero63Q_eq : formZero63Q = (SparseForm63.zero : SparseForm63 ℚ) := rfl
@[simp] lemma formConst63Q_eq (c : ℚ) : formConst63Q c = SparseForm63.ofConst c := rfl
@[simp] lemma formVar63Q_eq (k : Fin 63) : formVar63Q k = (SparseForm63.ofVar k : SparseForm63 ℚ) := rfl

@[simp]
lemma formAdd63Q_eq (a b : SparseForm63 ℚ) : formAdd63Q a b = a.add b := by
  simp [formAdd63Q, SparseForm63.add]

@[simp]
lemma formSmul63Q_eq (s : ℚ) (a : SparseForm63 ℚ) : formSmul63Q s a = a.smul s := by
  simp [formSmul63Q, SparseForm63.smul]

@[simp]
lemma formSub63Q_eq (a b : SparseForm63 ℚ) : formSub63Q a b = a.sub b := by
  simp [formSub63Q, SparseForm63.sub]

def massForm63Q (i j : ModeIdx) : SparseForm63 ℚ :=
  if i = j then formConst63Q (Rat.ofInt 1) else formVar63Q idxM63

@[simp]
lemma massForm63Q_eq (i j : ModeIdx) : massForm63Q i j = massForm63 (F := ℚ) i j := by
  unfold massForm63Q massForm63; split_ifs <;> rfl

def derivForm63Q (beta : ℚ) (i j : ModeIdx) (a b : Axis3D) : SparseForm63 ℚ :=
  match symAxisPair5_3D a b with
  | some s => formVar63Q (idxG_63 i j s)
  | none =>
    formSub63Q
      (formSub63Q
        (formSmul63Q (traceFactorQ beta i j) (massForm63Q i j))
        (formVar63Q (idxG_63 i j ⟨0, by decide⟩)))
      (formVar63Q (idxG_63 i j ⟨3, by decide⟩))

@[simp]
lemma derivForm63Q_eq (beta : ℚ) (i j : ModeIdx) (a b : Axis3D) :
    derivForm63Q beta i j a b = derivForm63 (F := ℚ) beta i j a b := by
  unfold derivForm63Q derivForm63
  cases symAxisPair5_3D a b <;> simp

def gramSlotForm63Q (beta x y : ℚ) : GramSlot3D → GramSlot3D → SparseForm63 ℚ
  | .F i, .F j => massForm63Q i j
  | .F i, .P j a | .P j a, .F i => formVar63Q (idxX1_63 i j a)
  | .F _, .Q _ _ | .Q _ _, .F _ => formZero63Q
  | .F i, .U2 | .U2, .F i => if i.val = 0 then formZero63Q else formVar63Q idxC2_63
  | .F i, .U3 | .U3, .F i => if i.val = 0 then formZero63Q else formVar63Q idxC3_63
  | .P i a, .P j b => formVar63Q (idxX2_63 i j a b)
  | .P i a, .Q j b | .Q j b, .P i a =>
      if a = b then
        let coeff : ℚ := ratDiv (ratNeg (modeExpQ beta j)) (ratAdd (modeExpQ beta i) (modeExpQ beta j))
        formSmul63Q coeff (massForm63Q i j)
      else
        formZero63Q
  | .P i a, .U2 | .U2, .P i a => formVar63Q (idxR2_63 i a)
  | .P i a, .U3 | .U3, .P i a => formVar63Q (idxR3_63 i a)
  | .Q i a, .Q j b => derivForm63Q beta i j a b
  | .Q i a, .U2 | .U2, .Q i a =>
      if i.val = 0 then
        formSmul63Q (ratDiv (ratSub (Rat.ofInt 1) x) (Rat.ofInt 2)) (formVar63Q (idxR2_63 ⟨0, by decide⟩ a))
      else
        formSmul63Q (Rat.ofInt (-1)) (formVar63Q (idxH2_63 a))
  | .Q i a, .U3 | .U3, .Q i a =>
      if i.val = 0 then
        formSmul63Q (ratDiv (ratSub (Rat.ofInt 1) y) (Rat.ofInt 2)) (formVar63Q (idxR3_63 ⟨0, by decide⟩ a))
      else
        formSmul63Q (Rat.ofInt (-1)) (formVar63Q (idxH3_63 a))
  | .U2, .U2 => formConst63Q (Rat.ofInt 1)
  | .U3, .U3 => formConst63Q (Rat.ofInt 1)
  | .U2, .U3 | .U3, .U2 => formZero63Q

@[simp]
lemma gramSlotForm63Q_eq (beta x y : ℚ) (s1 s2 : GramSlot3D) :
    gramSlotForm63Q beta x y s1 s2 = gramSlotForm63 (F := ℚ) beta x y s1 s2 := by
  cases s1 <;> cases s2 <;> simp [gramSlotForm63Q, gramSlotForm63, neg_div]

def chordForm63Q (lo hi : ℚ) (form : SparseForm63 ℚ) : SparseForm63 ℚ :=
  formSub63Q (formSmul63Q (ratAdd lo hi) form) (formConst63Q (ratMul lo hi))

@[simp]
lemma chordForm63Q_eq (lo hi : ℚ) (form : SparseForm63 ℚ) :
    chordForm63Q lo hi form = chordForm63 (F := ℚ) lo hi form := by
  simp [chordForm63Q, chordForm63]

def shiftedEnergyForm63Q (beta : ℚ) (w : ℚ × ℚ) (ax : Axis3D) (shift : ℚ) : SparseForm63 ℚ :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  let term (i j : ModeIdx) (mult : ℚ) : SparseForm63 ℚ :=
    let wi := if i.val = 0 then w.1 else w.2
    let wj := if j.val = 0 then w.1 else w.2
    let weight : ℚ := ratMul (ratMul wi wj) mult
    let fac : ℚ := traceFactorQ beta i j
    let cst : ℚ := ratDiv (ratMul (Rat.ofInt 2) fac) (ratAdd (modeExpQ beta i) (modeExpQ beta j))
    formSmul63Q weight
      (formAdd63Q
        (formSmul63Q (ratSub fac shift) (formVar63Q (idxX2_63 i j ax ax)))
        (formSmul63Q cst (massForm63Q i j)))
  formAdd63Q (formAdd63Q (term m0 m0 (Rat.ofInt 1)) (term m0 m1 (Rat.ofInt 2))) (term m1 m1 (Rat.ofInt 1))

@[simp]
lemma shiftedEnergyForm63Q_eq (beta : ℚ) (w : ℚ × ℚ) (ax : Axis3D) (shift : ℚ) :
    shiftedEnergyForm63Q beta w ax shift = shiftedEnergyForm63 (F := ℚ) beta w ax shift := by
  unfold shiftedEnergyForm63Q shiftedEnergyForm63
  dsimp only
  simp

def buildFull3DSystemQ
    (beta : ℚ) (alZ alY alX : ℚ × ℚ) (x y w : ℚ) (C : CubeCell3D) :
    Full3DSystemForms ℚ :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  let mForm := formVar63Q idxM63
  let c2Form := formVar63Q idxC2_63
  let c3Form := formVar63Q idxC3_63
  let overlapU1 (al : ℚ × ℚ) (ax : Axis3D) : SparseForm63 ℚ :=
    formAdd63Q
      (formSmul63Q al.1 (formVar63Q (idxX1_63 m0 m0 ax)))
      (formSmul63Q al.2 (formVar63Q (idxX1_63 m0 m1 ax)))
  let overlapU2 (al : ℚ × ℚ) (ax : Axis3D) : SparseForm63 ℚ :=
    formAdd63Q
      (formSmul63Q al.1 (formVar63Q (idxR2_63 m0 ax)))
      (formSmul63Q al.2 (formVar63Q (idxR2_63 m1 ax)))
  let overlapU3 (al : ℚ × ℚ) (ax : Axis3D) : SparseForm63 ℚ :=
    formAdd63Q
      (formSmul63Q al.1 (formVar63Q (idxR3_63 m0 ax)))
      (formSmul63Q al.2 (formVar63Q (idxR3_63 m1 ax)))
  let eq0 := overlapU1 alZ .zAxis
  let eq1 := overlapU2 alZ .zAxis
  let eq2 := overlapU3 alZ .zAxis
  let eq3 := overlapU1 alY .yAxis
  let eq4 := overlapU2 alY .yAxis
  let eq5 := overlapU1 alX .xAxis
  let ineqZ := shiftedEnergyForm63Q beta alZ .zAxis w
  let ineqY := shiftedEnergyForm63Q beta alY .yAxis y
  let ineqX := shiftedEnergyForm63Q beta alX .xAxis x
  let ineqW :=
    formAdd63Q
      (formAdd63Q
        (formAdd63Q
          (formSmul63Q (ratSub w (Rat.ofInt 1)) (chordForm63Q C.mLo C.mHi mForm))
          (formSmul63Q (ratSub w x) (chordForm63Q C.c2Lo C.c2Hi c2Form)))
        (formSmul63Q (ratSub w y) (chordForm63Q C.c3Lo C.c3Hi c3Form)))
      (formConst63Q (ratSub (traceFactorQ beta m1 m1) w))
  let ineqMlo := formSub63Q mForm (formConst63Q C.mLo)
  let ineqMhi := formSub63Q (formConst63Q C.mHi) mForm
  let ineqC2lo := formSub63Q c2Form (formConst63Q C.c2Lo)
  let ineqC2hi := formSub63Q (formConst63Q C.c2Hi) c2Form
  let ineqC3lo := formSub63Q c3Form (formConst63Q C.c3Lo)
  let ineqC3hi := formSub63Q (formConst63Q C.c3Hi) c3Form
  { gram16 := fun r s => gramSlotForm63Q beta x y (decodeGramSlot3D r) (decodeGramSlot3D s)
    mixed4 := mixed4Entry3D
    grad3 := fun r s => derivForm63Q beta m0 m1 (Axis3D.ofIdx r) (Axis3D.ofIdx s)
    equations := fun l =>
      match l.val with
      | 0 => eq0
      | 1 => eq1
      | 2 => eq2
      | 3 => eq3
      | 4 => eq4
      | _ => eq5
    inequalities :=
      [ineqZ, ineqY, ineqX, ineqW, ineqMlo, ineqMhi, ineqC2lo, ineqC2hi, ineqC3lo, ineqC3hi] }

theorem buildFull3DSystemQ_eq
    (beta : ℚ) (alZ alY alX : ℚ × ℚ) (x y w : ℚ) (C : CubeCell3D) :
    buildFull3DSystemQ beta alZ alY alX x y w C =
      buildFull3DSystem (F := ℚ) beta alZ alY alX x y w C := by
  unfold buildFull3DSystemQ buildFull3DSystem
  dsimp only
  congr 1
  · funext r s; unfold gram16Entry3D; exact gramSlotForm63Q_eq beta x y _ _
  · funext r s; unfold grad3Entry3D; exact derivForm63Q_eq beta _ _ _ _
  · funext l; fin_cases l <;> simp
  · simp

/-! ### `ℚ → ℝ` Cast Evaluation, Symmetry, and 3-Vertex Barycentric Affinity -/

@[simp]
private lemma map_ratCast63_zero (v : Fin 63 → ℝ) :
    ((SparseForm63.zero : SparseForm63 ℚ).map (Rat.cast : ℚ → ℝ)).eval v = 0 := by
  simp [SparseForm63.zero, SparseForm63.map, SparseForm63.eval]

@[simp]
private lemma map_ratCast63_ofConst (c : ℚ) (v : Fin 63 → ℝ) :
    ((SparseForm63.ofConst c).map (Rat.cast : ℚ → ℝ)).eval v = (c : ℝ) := by
  simp [SparseForm63.ofConst, SparseForm63.map, SparseForm63.eval]

@[simp]
private lemma map_ratCast63_ofVar (k : Fin 63) (v : Fin 63 → ℝ) :
    ((SparseForm63.ofVar k : SparseForm63 ℚ).map (Rat.cast : ℚ → ℝ)).eval v = v k := by
  simp [SparseForm63.ofVar, SparseForm63.map, SparseForm63.eval]

@[simp]
private lemma map_ratCast63_add (a b : SparseForm63 ℚ) (v : Fin 63 → ℝ) :
    ((a.add b).map (Rat.cast : ℚ → ℝ)).eval v =
      (a.map (Rat.cast : ℚ → ℝ)).eval v + (b.map (Rat.cast : ℚ → ℝ)).eval v := by
  rw [SparseForm63.eval_map_ratCast, SparseForm63.eval_map_ratCast, SparseForm63.eval_map_ratCast]
  unfold SparseForm63.add; dsimp only
  induction a.terms with
  | nil => simp; ring
  | cons hd tl ih => simp at ih ⊢; linarith

@[simp]
private lemma map_ratCast63_smul (s : ℚ) (a : SparseForm63 ℚ) (v : Fin 63 → ℝ) :
    ((a.smul s).map (Rat.cast : ℚ → ℝ)).eval v =
      (s : ℝ) * (a.map (Rat.cast : ℚ → ℝ)).eval v := by
  rw [SparseForm63.eval_map_ratCast, SparseForm63.eval_map_ratCast]
  unfold SparseForm63.smul; dsimp only
  induction a.terms with
  | nil => simp
  | cons hd tl ih => simp [List.map_cons] at ih ⊢; linarith

@[simp]
private lemma map_ratCast63_sub (a b : SparseForm63 ℚ) (v : Fin 63 → ℝ) :
    ((a.sub b).map (Rat.cast : ℚ → ℝ)).eval v =
      (a.map (Rat.cast : ℚ → ℝ)).eval v - (b.map (Rat.cast : ℚ → ℝ)).eval v := by
  unfold SparseForm63.sub
  rw [map_ratCast63_add, map_ratCast63_smul]; simp; ring

private lemma massForm63_ratCast_eval (i j : ModeIdx) (v : Fin 63 → ℝ) :
    ((massForm63 (F := ℚ) i j).map (Rat.cast : ℚ → ℝ)).eval v =
      (massForm63 (F := ℝ) i j).eval v := by
  unfold massForm63; split_ifs <;> simp

private lemma derivForm63_ratCast_eval (beta : ℚ) (i j : ModeIdx) (a b : Axis3D) (v : Fin 63 → ℝ) :
    ((derivForm63 (F := ℚ) beta i j a b).map (Rat.cast : ℚ → ℝ)).eval v =
      (derivForm63 (F := ℝ) beta i j a b).eval v := by
  unfold derivForm63
  cases symAxisPair5_3D a b <;> simp [massForm63_ratCast_eval]

private lemma gram16Entry3D_ratCast_eval (beta x y : ℚ) (r c : Fin 16) (v : Fin 63 → ℝ) :
    ((gram16Entry3D (F := ℚ) beta x y r c).map (Rat.cast : ℚ → ℝ)).eval v =
      (gram16Entry3D (F := ℝ) beta (x : ℝ) (y : ℝ) r c).eval v := by
  unfold gram16Entry3D
  generalize decodeGramSlot3D r = s1, decodeGramSlot3D c = s2
  cases s1 with
  | F i =>
    cases s2 <;> simp only [gramSlotForm63] <;>
      (try exact massForm63_ratCast_eval _ _ v) <;> (try split_ifs) <;> simp
  | P i a =>
    cases s2 <;> simp only [gramSlotForm63] <;>
      (try split_ifs) <;> simp [massForm63_ratCast_eval]
  | Q i a =>
    cases s2 <;> simp only [gramSlotForm63] <;>
      (try exact derivForm63_ratCast_eval beta _ _ _ _ v) <;>
      (try split_ifs) <;> simp [massForm63_ratCast_eval]
  | U2 =>
    cases s2 <;> simp only [gramSlotForm63] <;> (try split_ifs) <;> simp
  | U3 =>
    cases s2 <;> simp only [gramSlotForm63] <;> (try split_ifs) <;> simp

private lemma mixed4Entry3D_ratCast_eval (r c : Fin 4) (v : Fin 63 → ℝ) :
    ((mixed4Entry3D (F := ℚ) r c).map (Rat.cast : ℚ → ℝ)).eval v =
      (mixed4Entry3D (F := ℝ) r c).eval v := by
  unfold mixed4Entry3D
  cases decodeMixed4Slot3D r <;> cases decodeMixed4Slot3D c <;> simp

private lemma grad3Entry3D_ratCast_eval (beta : ℚ) (r c : Fin 3) (v : Fin 63 → ℝ) :
    ((grad3Entry3D (F := ℚ) beta r c).map (Rat.cast : ℚ → ℝ)).eval v =
      (grad3Entry3D (F := ℝ) beta r c).eval v := by
  unfold grad3Entry3D
  exact derivForm63_ratCast_eval beta _ _ _ _ v

private lemma shiftedEnergyForm63_ratCast_eval (beta : ℚ) (w : ℚ × ℚ) (ax : Axis3D)
    (shift : ℚ) (v : Fin 63 → ℝ) :
    ((shiftedEnergyForm63 (F := ℚ) beta w ax shift).map (Rat.cast : ℚ → ℝ)).eval v =
      (shiftedEnergyForm63 (F := ℝ) beta w ax (shift : ℝ)).eval v := by
  unfold shiftedEnergyForm63; dsimp only; simp [massForm63_ratCast_eval]

private lemma buildFull3DSystem_eq_ratCast_eval
    (beta : ℚ) (alZ alY alX : ℚ × ℚ) (x y w : ℚ) (C : CubeCell3D) (l : Fin 6)
    (v : Fin 63 → ℝ) :
    (((buildFull3DSystem (F := ℚ) beta alZ alY alX x y w C).equations l).map
      (Rat.cast : ℚ → ℝ)).eval v =
      ((buildFull3DSystem (F := ℝ) beta alZ alY alX (x : ℝ) (y : ℝ) (w : ℝ) C).equations l).eval v := by
  fin_cases l <;> (dsimp [buildFull3DSystem]; simp)

private lemma buildFull3DSystem_ineq_length {F : Type} [Field F]
    (beta : ℚ) (alZ alY alX : ℚ × ℚ) (x y w : F) (C : CubeCell3D) :
    (buildFull3DSystem (F := F) beta alZ alY alX x y w C).inequalities.length = 10 := rfl

private lemma buildFull3DSystem_ineq_ratCast_eval
    (beta : ℚ) (alZ alY alX : ℚ × ℚ) (x y w : ℚ) (C : CubeCell3D) (idx : Fin 10)
    (v : Fin 63 → ℝ) :
    ((((buildFull3DSystem (F := ℚ) beta alZ alY alX x y w C).inequalities.getD idx.val
        SparseForm63.zero).map (Rat.cast : ℚ → ℝ)).eval v) =
      (((buildFull3DSystem (F := ℝ) beta alZ alY alX (x : ℝ) (y : ℝ) (w : ℝ) C).inequalities.getD
        idx.val SparseForm63.zero).eval v) := by
  rcases idx with ⟨i, hi⟩
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  · exact shiftedEnergyForm63_ratCast_eval beta alZ .zAxis w v
  · exact shiftedEnergyForm63_ratCast_eval beta alY .yAxis y v
  · exact shiftedEnergyForm63_ratCast_eval beta alX .xAxis x v
  · dsimp only [buildFull3DSystem, getD_cons_succ, getD_cons_zero]
    simp [chordForm63]
  all_goals
    dsimp only [buildFull3DSystem, getD_cons_succ, getD_cons_zero]
    simp

lemma gramSlotForm63_symm {F : Type} [Field F] (beta : ℚ) (x y : F) (s1 s2 : GramSlot3D) :
    gramSlotForm63 beta x y s1 s2 = gramSlotForm63 beta x y s2 s1 := by
  cases s1 with
  | F i =>
    cases s2 with
    | F j => exact massForm63_symm i j
    | P j a => rfl
    | Q _ _ | U2 | U3 => rfl
  | P i a =>
    cases s2 with
    | F _ | U2 | U3 => rfl
    | P j b => simp [gramSlotForm63, idxX2_63_symm]
    | Q _ _ => rfl
  | Q i a =>
    cases s2 with
    | F _ | P _ _ | U2 | U3 => rfl
    | Q j b => exact derivForm63_symm beta i j a b
  | U2 => cases s2 <;> rfl
  | U3 => cases s2 <;> rfl

lemma gram16Entry3D_symm {F : Type} [Field F] (beta : ℚ) (x y : F) (r c : Fin 16) :
    gram16Entry3D beta x y r c = gram16Entry3D beta x y c r :=
  gramSlotForm63_symm beta x y _ _

lemma mixed4Entry3D_comm {F : Type} [Field F] (r c : Fin 4) :
    mixed4Entry3D (F := F) r c = mixed4Entry3D c r := by
  unfold mixed4Entry3D
  cases decodeMixed4Slot3D r <;> cases decodeMixed4Slot3D c <;> simp [idxX2_63_axis_symm]

lemma derivForm63_axis_symm {F : Type} [Field F] (beta : ℚ) (i j : ModeIdx) (a b : Axis3D) :
    derivForm63 (F := F) beta i j a b = derivForm63 (F := F) beta i j b a := by
  unfold derivForm63
  rw [symAxisPair5_3D_symm a b]

lemma grad3Entry3D_comm {F : Type} [Field F] (beta : ℚ) (r c : Fin 3) :
    grad3Entry3D (F := F) beta r c = grad3Entry3D (F := F) beta c r := by
  unfold grad3Entry3D
  exact derivForm63_axis_symm (F := F) beta _ _ _ _

def isQ0Slot3D : GramSlot3D → Bool
  | .Q i _ => natEqB i.val 0
  | _ => false

def isUkSlot3D : GramSlot3D → Bool
  | .U2 | .U3 => true
  | _ => false

def isSharedGramUpperPair3D (r c : Nat) : Bool :=
  (natEqB r 8 || natEqB r 9 || natEqB r 10) && (natEqB c 14 || natEqB c 15)

def isSharedGramPair3D (r c : Nat) : Bool :=
  isSharedGramUpperPair3D r c || isSharedGramUpperPair3D c r

private lemma isQ0Slot3D_decode (r : Fin 16) :
    isQ0Slot3D (decodeGramSlot3D r) = (natEqB r.val 8 || natEqB r.val 9 || natEqB r.val 10) := by
  fin_cases r <;> rfl

private lemma isUkSlot3D_decode (r : Fin 16) :
    isUkSlot3D (decodeGramSlot3D r) = (natEqB r.val 14 || natEqB r.val 15) := by
  fin_cases r <;> rfl

lemma gram16Entry3D_indep_of_not_shared (beta : ℚ) (x y x' y' : ℝ) (r c : Fin 16)
    (hnot : isSharedGramPair3D r.val c.val = false) :
    gram16Entry3D (F := ℝ) beta x y r c = gram16Entry3D (F := ℝ) beta x' y' r c := by
  have hslot :
      ((isQ0Slot3D (decodeGramSlot3D r) && isUkSlot3D (decodeGramSlot3D c)) ||
        (isQ0Slot3D (decodeGramSlot3D c) && isUkSlot3D (decodeGramSlot3D r))) = false := by
    rwa [isQ0Slot3D_decode, isUkSlot3D_decode, isQ0Slot3D_decode, isUkSlot3D_decode]
  unfold gram16Entry3D
  generalize decodeGramSlot3D r = s1, decodeGramSlot3D c = s2 at hslot ⊢
  cases s1 with
  | F i => cases s2 <;> rfl
  | P i a => cases s2 <;> rfl
  | Q i a =>
    cases s2 with
    | F _ | P _ _ | Q _ _ => rfl
    | U2 | U3 =>
      by_cases hi : i.val = 0
      · simp [isQ0Slot3D, isUkSlot3D, natEqB, hi] at hslot
      · simp [gramSlotForm63, hi]
  | U2 =>
    cases s2 with
    | F _ | P _ _ | U2 | U3 => rfl
    | Q j b =>
      by_cases hj : j.val = 0
      · simp [isQ0Slot3D, isUkSlot3D, natEqB, hj] at hslot
      · simp [gramSlotForm63, hj]
  | U3 =>
    cases s2 with
    | F _ | P _ _ | U2 | U3 => rfl
    | Q j b =>
      by_cases hj : j.val = 0
      · simp [isQ0Slot3D, isUkSlot3D, natEqB, hj] at hslot
      · simp [gramSlotForm63, hj]

lemma gram16Entry3D_bary_eval (beta : ℚ)
    (x0 y0 x1 y1 x2 y2 θ0 θ1 θ2 : ℝ) (hθ : θ0 + θ1 + θ2 = 1)
    (r c : Fin 16) (v : Fin 63 → ℝ) :
    (gram16Entry3D (F := ℝ) beta
        (θ0 * x0 + θ1 * x1 + θ2 * x2) (θ0 * y0 + θ1 * y1 + θ2 * y2) r c).eval v =
      θ0 * (gram16Entry3D (F := ℝ) beta x0 y0 r c).eval v +
      θ1 * (gram16Entry3D (F := ℝ) beta x1 y1 r c).eval v +
      θ2 * (gram16Entry3D (F := ℝ) beta x2 y2 r c).eval v := by
  have hconst (z : ℝ) : z = θ0 * z + θ1 * z + θ2 * z := by
    calc z = (θ0 + θ1 + θ2) * z := by rw [hθ, one_mul]
    _ = θ0 * z + θ1 * z + θ2 * z := by ring
  by_cases hsh : isSharedGramPair3D r.val c.val = true
  · unfold gram16Entry3D
    generalize decodeGramSlot3D r = s1, decodeGramSlot3D c = s2
    cases s1 with
    | F _ | P _ _ =>
      cases s2 <;> (try exact hconst _)
    | Q i a =>
      cases s2 with
      | F _ | P _ _ | Q _ _ => exact hconst _
      | U2 =>
        simp only [gramSlotForm63]
        split_ifs
        · simp only [SparseForm63.eval_smul, SparseForm63.eval_ofVar]
          calc ((1 - (θ0 * x0 + θ1 * x1 + θ2 * x2)) / 2) * v (idxR2_63 ⟨0, by decide⟩ a)
              = (((θ0 + θ1 + θ2) - (θ0 * x0 + θ1 * x1 + θ2 * x2)) / 2) *
                  v (idxR2_63 ⟨0, by decide⟩ a) := by rw [hθ]
            _ = _ := by ring
        · exact hconst _
      | U3 =>
        simp only [gramSlotForm63]
        split_ifs
        · simp only [SparseForm63.eval_smul, SparseForm63.eval_ofVar]
          calc ((1 - (θ0 * y0 + θ1 * y1 + θ2 * y2)) / 2) * v (idxR3_63 ⟨0, by decide⟩ a)
              = (((θ0 + θ1 + θ2) - (θ0 * y0 + θ1 * y1 + θ2 * y2)) / 2) *
                  v (idxR3_63 ⟨0, by decide⟩ a) := by rw [hθ]
            _ = _ := by ring
        · exact hconst _
    | U2 =>
      cases s2 with
      | F _ | P _ _ | U2 | U3 => exact hconst _
      | Q j b =>
        simp only [gramSlotForm63]
        split_ifs
        · simp only [SparseForm63.eval_smul, SparseForm63.eval_ofVar]
          calc ((1 - (θ0 * x0 + θ1 * x1 + θ2 * x2)) / 2) * v (idxR2_63 ⟨0, by decide⟩ b)
              = (((θ0 + θ1 + θ2) - (θ0 * x0 + θ1 * x1 + θ2 * x2)) / 2) *
                  v (idxR2_63 ⟨0, by decide⟩ b) := by rw [hθ]
            _ = _ := by ring
        · exact hconst _
    | U3 =>
      cases s2 with
      | F _ | P _ _ | U2 | U3 => exact hconst _
      | Q j b =>
        simp only [gramSlotForm63]
        split_ifs
        · simp only [SparseForm63.eval_smul, SparseForm63.eval_ofVar]
          calc ((1 - (θ0 * y0 + θ1 * y1 + θ2 * y2)) / 2) * v (idxR3_63 ⟨0, by decide⟩ b)
              = (((θ0 + θ1 + θ2) - (θ0 * y0 + θ1 * y1 + θ2 * y2)) / 2) *
                  v (idxR3_63 ⟨0, by decide⟩ b) := by rw [hθ]
            _ = _ := by ring
        · exact hconst _
  · simp only [Bool.not_eq_true] at hsh
    rw [gram16Entry3D_indep_of_not_shared beta _ _ x0 y0 r c hsh,
        gram16Entry3D_indep_of_not_shared beta x1 y1 x0 y0 r c hsh,
        gram16Entry3D_indep_of_not_shared beta x2 y2 x0 y0 r c hsh]
    exact hconst _

private lemma shiftedEnergyForm63_bary_eval
    (beta : ℚ) (al : ℚ × ℚ) (ax : Axis3D)
    (τ0 τ1 τ2 θ0 θ1 θ2 : ℝ) (hθ : θ0 + θ1 + θ2 = 1) (v : Fin 63 → ℝ) :
    (shiftedEnergyForm63 (F := ℝ) beta al ax (θ0 * τ0 + θ1 * τ1 + θ2 * τ2)).eval v =
      θ0 * (shiftedEnergyForm63 (F := ℝ) beta al ax τ0).eval v +
      θ1 * (shiftedEnergyForm63 (F := ℝ) beta al ax τ1).eval v +
      θ2 * (shiftedEnergyForm63 (F := ℝ) beta al ax τ2).eval v := by
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  have h10 : ¬((1 : Nat) = 0) := by decide
  have hexp (τ : ℝ) :
      (shiftedEnergyForm63 (F := ℝ) beta al ax τ).eval v =
        ((al.1 * al.1 * 1 : ℚ) : ℝ) *
          ((((traceFactor beta m0 m0 : ℚ) : ℝ) - τ) * v (idxX2_63 m0 m0 ax ax) +
           ((2 * traceFactor beta m0 m0 / (modeExp beta m0 + modeExp beta m0) : ℚ) : ℝ) *
             (massForm63 (F := ℝ) m0 m0).eval v) +
        ((al.1 * al.2 * 2 : ℚ) : ℝ) *
          ((((traceFactor beta m0 m1 : ℚ) : ℝ) - τ) * v (idxX2_63 m0 m1 ax ax) +
           ((2 * traceFactor beta m0 m1 / (modeExp beta m0 + modeExp beta m1) : ℚ) : ℝ) *
             (massForm63 (F := ℝ) m0 m1).eval v) +
        ((al.2 * al.2 * 1 : ℚ) : ℝ) *
          ((((traceFactor beta m1 m1 : ℚ) : ℝ) - τ) * v (idxX2_63 m1 m1 ax ax) +
           ((2 * traceFactor beta m1 m1 / (modeExp beta m1 + modeExp beta m1) : ℚ) : ℝ) *
             (massForm63 (F := ℝ) m1 m1).eval v) := by
    unfold shiftedEnergyForm63; dsimp only
    simp only [↓reduceIte, h10, SparseForm63.eval_add, SparseForm63.eval_smul, SparseForm63.eval_ofVar]
    rfl
  rw [hexp (θ0 * τ0 + θ1 * τ1 + θ2 * τ2), hexp τ0, hexp τ1, hexp τ2]
  have h1 : (1 : ℝ) = θ0 + θ1 + θ2 := hθ.symm
  conv_lhs =>
    enter [1, 1, 2, 1, 1, 1]
    rw [← one_mul ((traceFactor beta m0 m0 : ℚ) : ℝ), h1]
  conv_lhs =>
    enter [1, 1, 2, 2]
    rw [← one_mul (((2 * traceFactor beta m0 m0 / (modeExp beta m0 + modeExp beta m0) : ℚ) : ℝ) *
      (massForm63 (F := ℝ) m0 m0).eval v), h1]
  conv_lhs =>
    enter [1, 2, 2, 1, 1, 1]
    rw [← one_mul ((traceFactor beta m0 m1 : ℚ) : ℝ), h1]
  conv_lhs =>
    enter [1, 2, 2, 2]
    rw [← one_mul (((2 * traceFactor beta m0 m1 / (modeExp beta m0 + modeExp beta m1) : ℚ) : ℝ) *
      (massForm63 (F := ℝ) m0 m1).eval v), h1]
  conv_lhs =>
    enter [2, 2, 1, 1, 1]
    rw [← one_mul ((traceFactor beta m1 m1 : ℚ) : ℝ), h1]
  conv_lhs =>
    enter [2, 2, 2]
    rw [← one_mul (((2 * traceFactor beta m1 m1 / (modeExp beta m1 + modeExp beta m1) : ℚ) : ℝ) *
      (massForm63 (F := ℝ) m1 m1).eval v), h1]
  ring

lemma buildFull3DSystem_ineq_indep_ge4
    (beta : ℚ) (alZ alY alX : ℚ × ℚ) (x y w x' y' w' : ℝ) (C : CubeCell3D)
    (idx : Fin 10) (hge : 4 ≤ idx.val) :
    (buildFull3DSystem (F := ℝ) beta alZ alY alX x y w C).inequalities.getD idx.val
        SparseForm63.zero =
      (buildFull3DSystem (F := ℝ) beta alZ alY alX x' y' w' C).inequalities.getD idx.val
        SparseForm63.zero := by
  rcases idx with ⟨i, hi⟩
  dsimp only at hge ⊢
  obtain rfl | rfl | rfl | rfl | rfl | rfl :
      i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  all_goals rfl

lemma buildFull3DSystem_ineq_bary_eval
    (beta : ℚ) (alZ alY alX : ℚ × ℚ)
    (x0 y0 w0 x1 y1 w1 x2 y2 w2 θ0 θ1 θ2 : ℝ) (hθ : θ0 + θ1 + θ2 = 1)
    (C : CubeCell3D) (idx : Fin 10) (hlt : idx.val < 4) (v : Fin 63 → ℝ) :
    let xθ := θ0 * x0 + θ1 * x1 + θ2 * x2
    let yθ := θ0 * y0 + θ1 * y1 + θ2 * y2
    let wθ := θ0 * w0 + θ1 * w1 + θ2 * w2
    (((buildFull3DSystem (F := ℝ) beta alZ alY alX xθ yθ wθ C).inequalities.getD idx.val
        SparseForm63.zero).eval v) =
      θ0 * (((buildFull3DSystem (F := ℝ) beta alZ alY alX x0 y0 w0 C).inequalities.getD idx.val
        SparseForm63.zero).eval v) +
      θ1 * (((buildFull3DSystem (F := ℝ) beta alZ alY alX x1 y1 w1 C).inequalities.getD idx.val
        SparseForm63.zero).eval v) +
      θ2 * (((buildFull3DSystem (F := ℝ) beta alZ alY alX x2 y2 w2 C).inequalities.getD idx.val
        SparseForm63.zero).eval v) := by
  intro xθ yθ wθ
  obtain h0 | h1 | h2 | h3 : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 := by omega
  · rw [h0]; exact shiftedEnergyForm63_bary_eval beta alZ .zAxis w0 w1 w2 θ0 θ1 θ2 hθ v
  · rw [h1]; exact shiftedEnergyForm63_bary_eval beta alY .yAxis y0 y1 y2 θ0 θ1 θ2 hθ v
  · rw [h2]; exact shiftedEnergyForm63_bary_eval beta alX .xAxis x0 x1 x2 θ0 θ1 θ2 hθ v
  · rw [h3]
    dsimp only [buildFull3DSystem, getD_cons_succ, getD_cons_zero, xθ, yθ, wθ]
    simp only [SparseForm63.eval_add, SparseForm63.eval_smul, SparseForm63.eval_ofConst]
    set cm := (chordForm63 (F := ℝ) C.mLo C.mHi (SparseForm63.ofVar idxM63)).eval v
    set cc2 := (chordForm63 (F := ℝ) C.c2Lo C.c2Hi (SparseForm63.ofVar idxC2_63)).eval v
    set cc3 := (chordForm63 (F := ℝ) C.c3Lo C.c3Hi (SparseForm63.ofVar idxC3_63)).eval v
    set tf := ((traceFactor beta ⟨1, by decide⟩ ⟨1, by decide⟩ : ℚ) : ℝ)
    calc ((θ0 * w0 + θ1 * w1 + θ2 * w2 - 1) * cm +
          (θ0 * w0 + θ1 * w1 + θ2 * w2 - (θ0 * x0 + θ1 * x1 + θ2 * x2)) * cc2 +
          (θ0 * w0 + θ1 * w1 + θ2 * w2 - (θ0 * y0 + θ1 * y1 + θ2 * y2)) * cc3 +
          (tf - (θ0 * w0 + θ1 * w1 + θ2 * w2)))
        = ((θ0 * w0 + θ1 * w1 + θ2 * w2 - (θ0 + θ1 + θ2)) * cm +
           (θ0 * w0 + θ1 * w1 + θ2 * w2 - (θ0 * x0 + θ1 * x1 + θ2 * x2)) * cc2 +
           (θ0 * w0 + θ1 * w1 + θ2 * w2 - (θ0 * y0 + θ1 * y1 + θ2 * y2)) * cc3 +
           ((θ0 + θ1 + θ2) * tf - (θ0 * w0 + θ1 * w1 + θ2 * w2))) := by
          rw [hθ]; ring
      _ = _ := by ring

/-! ### Exact Integer Scaling, `PreRat` Caching, and Upper-Triangular Dual Accumulation -/

def scaleTerms63Exact (S : Int) : List (Fin 63 × ℚ) → Option (List (Fin 63 × Int))
  | [] => some []
  | (k, q) :: rest =>
    match scaleRatExactB S q, scaleTerms63Exact S rest with
    | some m, some rest' => some ((k, m) :: rest')
    | _, _ => none

def scaleForm63Exact (S : Int) (f : SparseForm63 ℚ) : Option (SparseForm63 Int) :=
  match scaleRatExactB S f.const, scaleTerms63Exact S f.terms with
  | some c, some ts => some ⟨c, ts⟩
  | _, _ => none

lemma scaleForm63Exact_sound {S : Int} {f : SparseForm63 ℚ} {fi : SparseForm63 Int}
    (h : scaleForm63Exact S f = some fi) (v : Fin 63 → ℝ) :
    (fi.map (Int.cast : Int → ℝ)).eval v =
      (S : ℝ) * (f.map (Rat.cast : ℚ → ℝ)).eval v := by
  unfold scaleForm63Exact at h
  rw [scaleRatExactB_eq] at h
  cases hc : scaleRatExact S f.const with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    cases hts : scaleTerms63Exact S f.terms with
    | none => rw [hts] at h; cases h
    | some ts =>
      rw [hts] at h
      simp only [Option.some.injEq] at h
      subst h
      rw [SparseForm63.eval_map_ratCast, SparseForm63.eval_map_intCast]
      dsimp only
      rw [scaleRatExact_sound hc]
      have hsum :
          ∀ (l : List (Fin 63 × ℚ)) (li : List (Fin 63 × Int)),
            scaleTerms63Exact S l = some li →
            (li.map (fun p => (p.2 : ℝ) * v p.1)).sum =
              (S : ℝ) * (l.map (fun p => (p.2 : ℝ) * v p.1)).sum := by
        intro l
        induction l with
        | nil =>
          intro li hli
          simp only [scaleTerms63Exact, Option.some.injEq] at hli
          subst hli; simp
        | cons hd tl ih =>
          intro li hli
          rcases hd with ⟨k, q⟩
          unfold scaleTerms63Exact at hli
          rw [scaleRatExactB_eq] at hli
          cases hq : scaleRatExact S q with
          | none => rw [hq] at hli; cases hli
          | some mq =>
            rw [hq] at hli
            cases htl : scaleTerms63Exact S tl with
            | none => rw [htl] at hli; cases hli
            | some tli =>
              rw [htl] at hli
              simp only [Option.some.injEq] at hli
              subst hli
              simp only [List.map_cons, List.sum_cons]
              rw [ih tli htl, scaleRatExact_sound hq]
              ring
      rw [hsum f.terms ts hts]
      ring

def scaleFormList63Exact (S : Int) : List (SparseForm63 ℚ) → Option (List (SparseForm63 Int))
  | [] => some []
  | f :: fs =>
    match scaleForm63Exact S f, scaleFormList63Exact S fs with
    | some fi, some fsi => some (fi :: fsi)
    | _, _ => none

lemma scaleFormList63Exact_length {S : Int} :
    ∀ (fs : List (SparseForm63 ℚ)) (fsi : List (SparseForm63 Int)),
      scaleFormList63Exact S fs = some fsi → fsi.length = fs.length
  | [], fsi, h => by simp only [scaleFormList63Exact, Option.some.injEq] at h; subst h; rfl
  | f :: fs, fsi, h => by
    unfold scaleFormList63Exact at h
    cases hf : scaleForm63Exact S f with
    | none => rw [hf] at h; cases h
    | some fi =>
      rw [hf] at h
      cases hfs : scaleFormList63Exact S fs with
      | none => rw [hfs] at h; cases h
      | some rest =>
        rw [hfs] at h
        simp only [Option.some.injEq] at h
        subst h
        simp [scaleFormList63Exact_length fs rest hfs]

lemma scaleFormList63Exact_getD_sound {S : Int} :
    ∀ (fs : List (SparseForm63 ℚ)) (fsi : List (SparseForm63 Int)) (i : Nat) (v : Fin 63 → ℝ),
      scaleFormList63Exact S fs = some fsi → i < fs.length →
      ((fsi.getD i SparseForm63.zero).map (Int.cast : Int → ℝ)).eval v =
        (S : ℝ) * ((fs.getD i SparseForm63.zero).map (Rat.cast : ℚ → ℝ)).eval v
  | [], _, _, _, _, hi => by cases hi
  | f :: fs, fsi, i, v, h, hi => by
    unfold scaleFormList63Exact at h
    cases hf : scaleForm63Exact S f with
    | none => rw [hf] at h; cases h
    | some fi =>
      rw [hf] at h
      cases hfs : scaleFormList63Exact S fs with
      | none => rw [hfs] at h; cases h
      | some rest =>
        rw [hfs] at h
        simp only [Option.some.injEq] at h
        subst h
        cases i with
        | zero => exact scaleForm63Exact_sound hf v
        | succ k =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
          exact scaleFormList63Exact_getD_sound fs rest k v hfs hi

def scaleFormMat63Exact (S : Int) :
    List (List (SparseForm63 ℚ)) → Option (List (List (SparseForm63 Int)))
  | [] => some []
  | r :: rs =>
    match scaleFormList63Exact S r, scaleFormMat63Exact S rs with
    | some ri, some rsi => some (ri :: rsi)
    | _, _ => none

def matFormEntry63 (fRows : List (List (SparseForm63 Int))) (r c : Nat) : SparseForm63 Int :=
  (fRows.getD r []).getD c SparseForm63.zero

lemma scaleFormMat63Exact_entry_sound {n : Nat} {S : Int}
    {B : Fin n → Fin n → SparseForm63 ℚ} {rows : List (List (SparseForm63 Int))}
    (h : scaleFormMat63Exact S
      ((List.finRange n).map (fun r => (List.finRange n).map (fun c => B r c))) = some rows)
    (r c : Fin n) (v : Fin 63 → ℝ) :
    ((matFormEntry63 rows r.val c.val).map (Int.cast : Int → ℝ)).eval v =
      (S : ℝ) * ((B r c).map (Rat.cast : ℚ → ℝ)).eval v := by
  have hgen :
      ∀ (matQ : List (List (SparseForm63 ℚ))) (matI : List (List (SparseForm63 Int)))
        (ri ci : Nat),
        scaleFormMat63Exact S matQ = some matI →
        ri < matQ.length → ci < (matQ.getD ri []).length →
        (((matI.getD ri []).getD ci SparseForm63.zero).map (Int.cast : Int → ℝ)).eval v =
          (S : ℝ) * (((matQ.getD ri []).getD ci SparseForm63.zero).map (Rat.cast : ℚ → ℝ)).eval v := by
    intro matQ
    induction matQ with
    | nil => intros _ _ _ _ hri; cases hri
    | cons rowQ restQ ih =>
      intro matI ri ci hm hri hci
      unfold scaleFormMat63Exact at hm
      cases hrow : scaleFormList63Exact S rowQ with
      | none => rw [hrow] at hm; cases hm
      | some rowI =>
        rw [hrow] at hm
        cases hrest : scaleFormMat63Exact S restQ with
        | none => rw [hrest] at hm; cases hm
        | some restI =>
          rw [hrest] at hm
          simp only [Option.some.injEq] at hm
          subst hm
          cases ri with
          | zero =>
            dsimp only [getD_cons_zero] at hci ⊢
            exact scaleFormList63Exact_getD_sound rowQ rowI ci v hrow hci
          | succ rk =>
            simp only [List.length_cons, Nat.succ_lt_succ_iff] at hri
            dsimp only [getD_cons_succ] at hci ⊢
            exact ih restI rk ci hrest hri hci
  let matQ := (List.finRange n).map (fun ri => (List.finRange n).map (fun ci => B ri ci))
  have hr_lt : r.val < matQ.length := by simp [matQ]
  have hrowQ : matQ.getD r.val [] = (List.finRange n).map (fun ci => B r ci) := by
    dsimp only [matQ]
    rw [getD_map_eq _ (List.finRange n) r.val r [] (by simp), getD_finRange n r.val r r.isLt]
  have hc_lt : c.val < (matQ.getD r.val []).length := by rw [hrowQ]; simp
  have hentryQ : (matQ.getD r.val []).getD c.val SparseForm63.zero = B r c := by
    rw [hrowQ, getD_map_eq _ (List.finRange n) c.val c SparseForm63.zero (by simp),
      getD_finRange n c.val c c.isLt]
  unfold matFormEntry63
  rw [hgen matQ rows r.val c.val h hr_lt hc_lt, hentryQ]

def forceTerms63Strict : List (Fin 63 × Int) → StrictVal (List (Fin 63 × Int))
  | [] => ⟨[]⟩
  | (idx, val) :: ts =>
    match forceIntStrict val, forceTerms63Strict ts with
    | ⟨v'⟩, ⟨ts'⟩ => ⟨(idx, v') :: ts'⟩

@[simp]
lemma forceTerms63Strict_eq (ts : List (Fin 63 × Int)) : forceTerms63Strict ts = ⟨ts⟩ := by
  induction ts with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨idx, val⟩; simp [forceTerms63Strict, ih]

def forceForm63Strict (f : SparseForm63 Int) : StrictVal (SparseForm63 Int) :=
  match forceIntStrict f.const, forceTerms63Strict f.terms with
  | ⟨c'⟩, ⟨ts'⟩ => ⟨⟨c', ts'⟩⟩

@[simp]
lemma forceForm63Strict_eq (f : SparseForm63 Int) : forceForm63Strict f = ⟨f⟩ := by
  rcases f with ⟨c, ts⟩; simp [forceForm63Strict]

def forceFormList63Strict : List (SparseForm63 Int) → StrictVal (List (SparseForm63 Int))
  | [] => ⟨[]⟩
  | f :: fs =>
    match forceForm63Strict f, forceFormList63Strict fs with
    | ⟨f'⟩, ⟨fs'⟩ => ⟨f' :: fs'⟩

@[simp]
lemma forceFormList63Strict_eq (fs : List (SparseForm63 Int)) : forceFormList63Strict fs = ⟨fs⟩ := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [forceFormList63Strict, ih]

def forceFormMat63Strict : List (List (SparseForm63 Int)) → StrictVal (List (List (SparseForm63 Int)))
  | [] => ⟨[]⟩
  | r :: rs =>
    match forceFormList63Strict r, forceFormMat63Strict rs with
    | ⟨r'⟩, ⟨rs'⟩ => ⟨r' :: rs'⟩

@[simp]
lemma forceFormMat63Strict_eq (rs : List (List (SparseForm63 Int))) :
    forceFormMat63Strict rs = ⟨rs⟩ := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [forceFormMat63Strict, ih]

def toPreTerms63 : List (Fin 63 × ℚ) → List (Fin 63 × PreRat)
  | [] => []
  | (k, q) :: ts => (k, toPreRat q) :: toPreTerms63 ts

def forcePreTerms63 : List (Fin 63 × ℚ) → StrictVal (List (Fin 63 × PreRat))
  | [] => ⟨[]⟩
  | (k, q) :: ts =>
    match forcePreRat q, forcePreTerms63 ts with
    | ⟨p⟩, ⟨rest⟩ => ⟨(k, p) :: rest⟩

@[simp]
lemma forcePreTerms63_eq (ts : List (Fin 63 × ℚ)) : forcePreTerms63 ts = ⟨toPreTerms63 ts⟩ := by
  induction ts with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨k, q⟩; simp [forcePreTerms63, toPreTerms63, ih]

def toPreForm63 (f : SparseForm63 ℚ) : SparseForm63 PreRat :=
  ⟨toPreRat f.const, toPreTerms63 f.terms⟩

def forcePreForm63 (f : SparseForm63 ℚ) : StrictVal (SparseForm63 PreRat) :=
  match forcePreRat f.const, forcePreTerms63 f.terms with
  | ⟨c⟩, ⟨ts⟩ => ⟨⟨c, ts⟩⟩

@[simp]
lemma forcePreForm63_eq (f : SparseForm63 ℚ) : forcePreForm63 f = ⟨toPreForm63 f⟩ := by
  rcases f with ⟨c, ts⟩; simp [forcePreForm63, toPreForm63]

def forcePreFormList63 : List (SparseForm63 ℚ) → StrictVal (List (SparseForm63 PreRat))
  | [] => ⟨[]⟩
  | f :: fs =>
    match forcePreForm63 f, forcePreFormList63 fs with
    | ⟨p⟩, ⟨rest⟩ => ⟨p :: rest⟩

@[simp]
lemma forcePreFormList63_eq (fs : List (SparseForm63 ℚ)) :
    forcePreFormList63 fs = ⟨fs.map toPreForm63⟩ := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [forcePreFormList63, ih]

def forcePreFormMat63 : List (List (SparseForm63 ℚ)) → StrictVal (List (List (SparseForm63 PreRat)))
  | [] => ⟨[]⟩
  | r :: rs =>
    match forcePreFormList63 r, forcePreFormMat63 rs with
    | ⟨pr⟩, ⟨prs⟩ => ⟨pr :: prs⟩

@[simp]
lemma forcePreFormMat63_eq (rs : List (List (SparseForm63 ℚ))) :
    forcePreFormMat63 rs = ⟨rs.map (List.map toPreForm63)⟩ := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [forcePreFormMat63, ih]

def scalePreTerms63B (S : Int) : List (Fin 63 × PreRat) → Option (List (Fin 63 × Int))
  | [] => some []
  | (k, p) :: rest =>
    match scalePreRatB S p, scalePreTerms63B S rest with
    | some m, some rest' => some ((k, m) :: rest')
    | _, _ => none

@[simp]
lemma scalePreTerms63B_toPreTerms (S : Int) (ts : List (Fin 63 × ℚ)) :
    scalePreTerms63B S (toPreTerms63 ts) = scaleTerms63Exact S ts := by
  induction ts with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, q⟩
    unfold toPreTerms63 scalePreTerms63B scaleTerms63Exact
    rw [scalePreRatB_toPreRat, scaleRatExactB_eq, ih]

def scalePreForm63B (S : Int) (f : SparseForm63 PreRat) : Option (SparseForm63 Int) :=
  match scalePreRatB S f.const, scalePreTerms63B S f.terms with
  | some c, some ts => some ⟨c, ts⟩
  | _, _ => none

@[simp]
lemma scalePreForm63B_toPreForm (S : Int) (f : SparseForm63 ℚ) :
    scalePreForm63B S (toPreForm63 f) = scaleForm63Exact S f := by
  rcases f with ⟨c, ts⟩
  unfold toPreForm63 scalePreForm63B scaleForm63Exact
  dsimp only
  rw [scalePreRatB_toPreRat, scaleRatExactB_eq, scalePreTerms63B_toPreTerms]

def scalePreFormList63B (S : Int) : List (SparseForm63 PreRat) → Option (List (SparseForm63 Int))
  | [] => some []
  | f :: fs =>
    match scalePreForm63B S f, scalePreFormList63B S fs with
    | some fi, some fsi => some (fi :: fsi)
    | _, _ => none

@[simp]
lemma scalePreFormList63B_map (S : Int) (fs : List (SparseForm63 ℚ)) :
    scalePreFormList63B S (fs.map toPreForm63) = scaleFormList63Exact S fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons]
    unfold scalePreFormList63B scaleFormList63Exact
    rw [scalePreForm63B_toPreForm, ih]

def scalePreFormMat63B (S : Int) :
    List (List (SparseForm63 PreRat)) → Option (List (List (SparseForm63 Int)))
  | [] => some []
  | r :: rs =>
    match scalePreFormList63B S r, scalePreFormMat63B S rs with
    | some ri, some rsi => some (ri :: rsi)
    | _, _ => none

@[simp]
lemma scalePreFormMat63B_map (S : Int) (rs : List (List (SparseForm63 ℚ))) :
    scalePreFormMat63B S (rs.map (List.map toPreForm63)) = scaleFormMat63Exact S rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons]
    unfold scalePreFormMat63B scaleFormMat63Exact
    rw [scalePreFormList63B_map, ih]

/-- Integer-scaled representation of `Full3DSystemForms ℚ`. -/
structure ScaledSystem63Int where
  gram16 : List (List (SparseForm63 Int))
  mixed4 : List (List (SparseForm63 Int))
  grad3 : List (List (SparseForm63 Int))
  equations : List (SparseForm63 Int)
  inequalities : List (SparseForm63 Int)

def scaleFull3DSystemExact (S : Int) (sys : Full3DSystemForms ℚ) : Option ScaledSystem63Int :=
  let rawG16 := (List.finRange 16).map (fun r => (List.finRange 16).map (fun c => sys.gram16 r c))
  let rawM4 := (List.finRange 4).map (fun r => (List.finRange 4).map (fun c => sys.mixed4 r c))
  let rawD3 := (List.finRange 3).map (fun r => (List.finRange 3).map (fun c => sys.grad3 r c))
  let rawEqs := (List.finRange 6).map sys.equations
  match scaleFormMat63Exact S rawG16,
        scaleFormMat63Exact S rawM4,
        scaleFormMat63Exact S rawD3,
        scaleFormList63Exact S rawEqs,
        scaleFormList63Exact S sys.inequalities with
  | some g16, some m4, some d3, some eqs, some ineqs =>
    some ⟨g16, m4, d3, eqs, ineqs⟩
  | _, _, _, _, _ => none

/-! ### Upper-Triangular Matrix Accumulation & Single-Vertex Soundness -/

private lemma getD_zero_eq_headD63 {α : Type} (xs : List α) (d : α) :
    xs.getD 0 d = xs.headD d := by
  cases xs <;> rfl

private lemma getD_succ_eq_tail63 {α : Type} (xs : List α) (k : Nat) (d : α) :
    xs.getD (k + 1) d = xs.tail.getD k d := by
  cases xs <;> rfl

def accumOffDiagCols63Peel :
    Nat → Acc64 → List Int → List (SparseForm63 Int) → Acc64
  | 0, acc, _, _ => acc
  | k + 1, acc, wRow, fRow =>
    let w := wRow.headD (Int.ofNat 0)
    if intEqB w (Int.ofNat 0) then
      accumOffDiagCols63Peel k acc wRow.tail fRow.tail
    else
      match forceIntStrict (Int.mul (Int.ofNat 2) w) with
      | ⟨w2⟩ =>
        match (acc.addScaledFormStrict w2 (fRow.headD SparseForm63.zero)).forceStrict with
        | ⟨acc'⟩ => accumOffDiagCols63Peel k acc' wRow.tail fRow.tail

lemma accumOffDiagCols63Peel_evalReal (k : Nat) (acc : Acc64)
    (wRow : List Int) (fRow : List (SparseForm63 Int)) (v : Fin 63 → ℝ) :
    (accumOffDiagCols63Peel k acc wRow fRow).evalReal v =
      acc.evalReal v +
        ∑ j : Fin k,
          (2 : ℝ) * (wRow.getD j.val 0 : ℝ) *
            ((fRow.getD j.val SparseForm63.zero).map (Int.cast : Int → ℝ)).eval v := by
  induction k generalizing acc wRow fRow with
  | zero => simp [accumOffDiagCols63Peel]
  | succ k ih =>
    unfold accumOffDiagCols63Peel
    dsimp only
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, getD_zero_eq_headD63, getD_succ_eq_tail63,
      Int.ofNat_eq_natCast, Nat.cast_zero, forceIntStrict_eq, Acc64.forceStrict_eq, Int.mul_def]
    by_cases hw : wRow.headD 0 = 0
    · have hbeq : intEqB (wRow.headD 0) 0 = true := by rw [intEqB_eq, hw]; rfl
      rw [hbeq]
      simp only [↓reduceIte, ih]
      rw [hw]
      simp
    · have hbeq : intEqB (wRow.headD 0) 0 = false := by
        rw [intEqB_eq]; exact beq_false_of_ne hw
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, ih, Acc64.evalReal_addScaledFormStrict]
      push_cast
      ring

def accumUpperCols63Peel (skip : Nat) :
    Nat → Acc64 → List Int → List (SparseForm63 Int) → Acc64
  | 0, acc, _, _ => acc
  | k + 1, acc, wRow, fRow =>
    match skip with
    | s + 1 => accumUpperCols63Peel s k acc wRow.tail fRow.tail
    | 0 =>
      match (acc.addScaledFormStrict (wRow.headD (Int.ofNat 0)) (fRow.headD SparseForm63.zero)).forceStrict with
      | ⟨acc'⟩ => accumOffDiagCols63Peel k acc' wRow.tail fRow.tail

lemma accumUpperCols63Peel_evalReal (cols skip : Nat) (acc : Acc64)
    (wRow : List Int) (fRow : List (SparseForm63 Int)) (v : Fin 63 → ℝ) :
    (accumUpperCols63Peel skip cols acc wRow fRow).evalReal v =
      acc.evalReal v +
        ∑ c : Fin cols,
          (if skip < c.val then (2 : ℝ) else if skip = c.val then 1 else 0) *
            (wRow.getD c.val 0 : ℝ) *
            ((fRow.getD c.val SparseForm63.zero).map (Int.cast : Int → ℝ)).eval v := by
  induction cols generalizing skip acc wRow fRow with
  | zero => simp [accumUpperCols63Peel]
  | succ k ih =>
    cases skip with
    | zero =>
      unfold accumUpperCols63Peel
      simp only [Acc64.forceStrict_eq]
      rw [accumOffDiagCols63Peel_evalReal, Acc64.evalReal_addScaledFormStrict, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, getD_zero_eq_headD63, getD_succ_eq_tail63,
        Int.ofNat_eq_natCast, Nat.cast_zero, Nat.not_lt_zero, ↓reduceIte, Nat.zero_lt_succ]
      ring
    | succ s =>
      unfold accumUpperCols63Peel
      rw [ih s, Fin.sum_univ_succ]
      have h0lt : ¬(s + 1 < 0) := by omega
      have h0eq : ¬(s + 1 = 0) := by omega
      simp only [Fin.val_zero, Fin.val_succ, getD_zero_eq_headD63, getD_succ_eq_tail63,
        h0lt, h0eq, ↓reduceIte, zero_mul, zero_add]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hlt_iff : (s + 1 < j.val + 1) ↔ (s < j.val) := by omega
      by_cases h1 : s < j.val
      · simp [hlt_iff.mpr h1, h1]
      · by_cases h2 : s = j.val
        · subst h2
          simp only [lt_self_iff_false, ↓reduceIte]
        · have hnot1 : ¬(s + 1 < j.val + 1) := by omega
          have hnot2 : ¬(s + 1 = j.val + 1) := by omega
          simp only [hnot1, hnot2, h1, h2, ↓reduceIte]

def accumUpperRows63Peel (rIdx cols : Nat) :
    Nat → Acc64 → List (List Int) → List (List (SparseForm63 Int)) → Acc64
  | 0, acc, _, _ => acc
  | k + 1, acc, mRows, fRows =>
    match (accumUpperCols63Peel rIdx cols acc (mRows.headD []) (fRows.headD [])).forceStrict with
    | ⟨acc'⟩ => accumUpperRows63Peel (Nat.succ rIdx) cols k acc' mRows.tail fRows.tail

lemma accumUpperRows63Peel_evalReal (rows rIdx cols : Nat) (acc : Acc64)
    (mRows : List (List Int)) (fRows : List (List (SparseForm63 Int))) (v : Fin 63 → ℝ) :
    (accumUpperRows63Peel rIdx cols rows acc mRows fRows).evalReal v =
      acc.evalReal v +
        ∑ r : Fin rows, ∑ c : Fin cols,
          (if rIdx + r.val < c.val then (2 : ℝ) else if rIdx + r.val = c.val then 1 else 0) *
            (matEntry mRows r.val c.val : ℝ) *
            ((matFormEntry63 fRows r.val c.val).map (Int.cast : Int → ℝ)).eval v := by
  induction rows generalizing rIdx acc mRows fRows with
  | zero => simp [accumUpperRows63Peel]
  | succ k ih =>
    unfold accumUpperRows63Peel
    simp only [Acc64.forceStrict_eq]
    rw [ih (Nat.succ rIdx), accumUpperCols63Peel_evalReal, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, add_zero, matEntry, matFormEntry63,
      getD_zero_eq_headD63, getD_succ_eq_tail63]
    have hshift :
        (∑ x : Fin k, ∑ c : Fin cols,
          (if Nat.succ rIdx + x.val < c.val then (2 : ℝ)
           else if Nat.succ rIdx + x.val = c.val then 1 else 0) *
            ((mRows.tail.getD x.val []).getD c.val 0 : ℝ) *
            (((fRows.tail.getD x.val []).getD c.val SparseForm63.zero).map (Int.cast : Int → ℝ)).eval v) =
        (∑ x : Fin k, ∑ c : Fin cols,
          (if rIdx + (x.val + 1) < c.val then (2 : ℝ)
           else if rIdx + (x.val + 1) = c.val then 1 else 0) *
            ((mRows.tail.getD x.val []).getD c.val 0 : ℝ) *
            (((fRows.tail.getD x.val []).getD c.val SparseForm63.zero).map (Int.cast : Int → ℝ)).eval v) := by
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun c _ => ?_))
      have ha : Nat.succ rIdx + x.val = rIdx + (x.val + 1) := by omega
      rw [ha]
    rw [hshift]
    ring

lemma upper_double_sum_eq_full {n : Nat} (A : Fin n → Fin n → ℝ)
    (hsym : ∀ r c : Fin n, A r c = A c r) :
    (∑ r : Fin n, ∑ c : Fin n,
      (if r.val < c.val then (2 : ℝ) else if r.val = c.val then 1 else 0) * A r c) =
    ∑ r : Fin n, ∑ c : Fin n, A r c := by
  let B (r c : Fin n) : ℝ :=
    (if r.val < c.val then (2 : ℝ) else if r.val = c.val then 1 else 0) * A r c
  have hpair (r c : Fin n) : B r c + B c r = 2 * A r c := by
    dsimp only [B]
    rcases lt_trichotomy r.val c.val with hlt | heq | hgt
    · have hnot_lt : ¬(c.val < r.val) := by omega
      have hnot_eq : ¬(c.val = r.val) := by omega
      simp [hlt, hnot_lt, hnot_eq]
    · have hnot_lt1 : ¬(r.val < c.val) := by omega
      have hnot_lt2 : ¬(c.val < r.val) := by omega
      simp only [heq, lt_self_iff_false, ↓reduceIte, hsym c r]
      ring
    · have hnot_lt : ¬(r.val < c.val) := by omega
      have hnot_eq : ¬(r.val = c.val) := by omega
      simp [hgt, hnot_lt, hnot_eq, hsym c r]
  have h2 :
      2 * (∑ r : Fin n, ∑ c : Fin n, B r c) = 2 * (∑ r : Fin n, ∑ c : Fin n, A r c) := by
    calc 2 * (∑ r : Fin n, ∑ c : Fin n, B r c)
        = (∑ r : Fin n, ∑ c : Fin n, B r c) + (∑ c : Fin n, ∑ r : Fin n, B r c) := by
          rw [Finset.sum_comm]; ring
      _ = (∑ r : Fin n, ∑ c : Fin n, B r c) + (∑ r : Fin n, ∑ c : Fin n, B c r) := rfl
      _ = ∑ r : Fin n, ∑ c : Fin n, (B r c + B c r) := by
          simp_rw [← Finset.sum_add_distrib]
      _ = ∑ r : Fin n, ∑ c : Fin n, (2 * A r c) := by
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => hpair r c))
      _ = 2 * (∑ r : Fin n, ∑ c : Fin n, A r c) := by
          simp_rw [← Finset.mul_sum]
  linarith

def accumList63Peel : Nat → Acc64 → List Int → List (SparseForm63 Int) → Acc64
  | 0, acc, _, _ => acc
  | k + 1, acc, ws, fs =>
    match (acc.addScaledFormStrict (ws.headD (Int.ofNat 0)) (fs.headD SparseForm63.zero)).forceStrict with
    | ⟨acc'⟩ => accumList63Peel k acc' ws.tail fs.tail

lemma accumList63Peel_evalReal (n : Nat) (acc : Acc64)
    (ws : List Int) (fs : List (SparseForm63 Int)) (v : Fin 63 → ℝ) :
    (accumList63Peel n acc ws fs).evalReal v =
      acc.evalReal v +
        ∑ i : Fin n,
          (ws.getD i.val 0 : ℝ) *
            ((fs.getD i.val SparseForm63.zero).map (Int.cast : Int → ℝ)).eval v := by
  induction n generalizing acc ws fs with
  | zero => simp [accumList63Peel]
  | succ k ih =>
    unfold accumList63Peel
    simp only [Acc64.forceStrict_eq]
    rw [ih, Acc64.evalReal_addScaledFormStrict, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, getD_zero_eq_headD63, getD_succ_eq_tail63,
      Int.ofNat_eq_natCast, Nat.cast_zero]
    ring

def checkVertexCertScaledStrict (cert : EndpointCert) (sysI : ScaledSystem63Int) : Bool :=
  intLtB 0 cert.certScale &&
  checkPDWitnessStrict 16 cert.z1 &&
  checkPDWitnessStrict 4 cert.z2 &&
  checkPDWitnessStrict 3 cert.z3 &&
  natEqB cert.mu.length 6 &&
  natEqB cert.nu.length 10 &&
  cert.nu.all (fun w => intLeB 0 w) &&
  match (accumUpperRows63Peel 0 16 16 Acc64.zero cert.z1.mRows sysI.gram16).forceStrict with
  | ⟨a1⟩ =>
    match (accumUpperRows63Peel 0 4 4 a1 cert.z2.mRows sysI.mixed4).forceStrict with
    | ⟨a2⟩ =>
      match (accumUpperRows63Peel 0 3 3 a2 cert.z3.mRows sysI.grad3).forceStrict with
      | ⟨a3⟩ =>
        match (accumList63Peel 6 a3 cert.mu sysI.equations).forceStrict with
        | ⟨a4⟩ =>
          match (accumList63Peel 10 a4 cert.nu sysI.inequalities).forceStrict with
          | ⟨total⟩ => total.allVarsZeroB && intLtB total.constTerm 0

/-- Normalized real dual functional `(1 / certScale)` evaluated on `Full3DSystemForms ℝ`. -/
noncomputable def realDualEval63 (cert : EndpointCert) (sys : Full3DSystemForms ℝ)
    (v : Fin 63 → ℝ) : ℝ :=
  (1 / (cert.certScale : ℝ)) *
    ((∑ r : Fin 16, ∑ c : Fin 16,
        (matEntry cert.z1.mRows r.val c.val : ℝ) * (sys.gram16 r c).eval v) +
     (∑ r : Fin 4, ∑ c : Fin 4,
        (matEntry cert.z2.mRows r.val c.val : ℝ) * (sys.mixed4 r c).eval v) +
     (∑ r : Fin 3, ∑ c : Fin 3,
        (matEntry cert.z3.mRows r.val c.val : ℝ) * (sys.grad3 r c).eval v) +
     (∑ l : Fin 6, (cert.mu.getD l.val 0 : ℝ) * (sys.equations l).eval v) +
     (∑ i : Fin 10,
        (cert.nu.getD i.val 0 : ℝ) * (sys.inequalities.getD i.val SparseForm63.zero).eval v))

private lemma pdWitness_matEntry_symm {n : Nat} {w : PDWitness}
    (hw : checkPDWitness n w = true) (r c : Fin n) :
    matEntry w.mRows r.val c.val = matEntry w.mRows c.val r.val := by
  unfold checkPDWitness at hw
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hw
  exact hw.1.2 r (List.mem_finRange r) c (List.mem_finRange c)

theorem checkVertexCertScaledStrict_sound
    {beta : ℚ} {alZ alY alX : ℚ × ℚ} {x y w : ℚ} {C : CubeCell3D}
    {S : Int} (hS : 0 < S)
    {sysI : ScaledSystem63Int}
    (hscale : scaleFull3DSystemExact S (buildFull3DSystem (F := ℚ) beta alZ alY alX x y w C) = some sysI)
    {cert : EndpointCert}
    (hcert : checkVertexCertScaledStrict cert sysI = true) :
    0 < cert.certScale ∧
    checkPDWitness 16 cert.z1 = true ∧
    checkPDWitness 4 cert.z2 = true ∧
    checkPDWitness 3 cert.z3 = true ∧
    (∀ i : Fin 10, 0 ≤ cert.nu.getD i.val 0) ∧
    ∃ κ : ℝ, 0 < κ ∧
      ∀ v : Fin 63 → ℝ,
        realDualEval63 cert (buildFull3DSystem (F := ℝ) beta alZ alY alX (x : ℝ) (y : ℝ) (w : ℝ) C) v =
          -κ := by
  let sysQ := buildFull3DSystem (F := ℚ) beta alZ alY alX x y w C
  let sysR := buildFull3DSystem (F := ℝ) beta alZ alY alX (x : ℝ) (y : ℝ) (w : ℝ) C
  change scaleFull3DSystemExact S sysQ = some sysI at hscale
  dsimp only [scaleFull3DSystemExact] at hscale
  generalize hg16 :
      scaleFormMat63Exact S
        ((List.finRange 16).map (fun r => (List.finRange 16).map (fun c => sysQ.gram16 r c))) = og16 at hscale
  generalize hm4 :
      scaleFormMat63Exact S
        ((List.finRange 4).map (fun r => (List.finRange 4).map (fun c => sysQ.mixed4 r c))) = om4 at hscale
  generalize hd3 :
      scaleFormMat63Exact S
        ((List.finRange 3).map (fun r => (List.finRange 3).map (fun c => sysQ.grad3 r c))) = od3 at hscale
  generalize heqs :
      scaleFormList63Exact S ((List.finRange 6).map sysQ.equations) = oeqs at hscale
  generalize hineqs :
      scaleFormList63Exact S sysQ.inequalities = oineqs at hscale
  cases og16 with
  | none => simp at hscale
  | some g16I =>
    cases om4 with
    | none => simp at hscale
    | some m4I =>
      cases od3 with
      | none => simp at hscale
      | some d3I =>
        cases oeqs with
        | none => simp at hscale
        | some eqsI =>
          cases oineqs with
          | none => simp at hscale
          | some ineqsI =>
            simp only [Option.some.injEq] at hscale
            subst hscale
            unfold checkVertexCertScaledStrict at hcert
            simp only [Acc64.forceStrict_eq, Bool.and_eq_true, intLtB_eq, checkPDWitnessStrict_eq,
              natEqB_eq, beq_iff_eq, intLeB_eq, decide_eq_true_eq, List.all_eq_true] at hcert
            rcases hcert with ⟨⟨⟨⟨⟨⟨⟨hcs, hz1⟩, hz2⟩, hz3⟩, hmu_len⟩, hnu_len⟩, hnu_nn⟩, hvars0, hconst_neg⟩
            have hnu_get (i : Fin 10) : 0 ≤ cert.nu.getD i.val 0 := by
              have hi : i.val < cert.nu.length := by rw [hnu_len]; exact i.isLt
              exact hnu_nn _ (getD_mem_of_lt cert.nu i.val 0 hi)
            refine ⟨hcs, hz1, hz2, hz3, hnu_get, ?_⟩
            let a1 := accumUpperRows63Peel 0 16 16 Acc64.zero cert.z1.mRows g16I
            let a2 := accumUpperRows63Peel 0 4 4 a1 cert.z2.mRows m4I
            let a3 := accumUpperRows63Peel 0 3 3 a2 cert.z3.mRows d3I
            let a4 := accumList63Peel 6 a3 cert.mu eqsI
            let total := accumList63Peel 10 a4 cert.nu ineqsI
            have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
            have hcs_pos : (0 : ℝ) < (cert.certScale : ℝ) := by exact_mod_cast hcs
            have hc_neg : (total.constTerm : ℝ) < 0 := by exact_mod_cast hconst_neg
            refine ⟨-(total.constTerm : ℝ) / ((S : ℝ) * (cert.certScale : ℝ)),
              div_pos (neg_pos.mpr hc_neg) (mul_pos hS_pos hcs_pos), fun v => ?_⟩
            have htot_const : total.evalReal v = (total.constTerm : ℝ) :=
              Acc64.evalReal_eq_const_of_allVarsZeroB total hvars0 v
            have htot_exp :
                total.evalReal v =
                  (S : ℝ) *
                    ((∑ r : Fin 16, ∑ c : Fin 16,
                        (matEntry cert.z1.mRows r.val c.val : ℝ) * (sysR.gram16 r c).eval v) +
                     (∑ r : Fin 4, ∑ c : Fin 4,
                        (matEntry cert.z2.mRows r.val c.val : ℝ) * (sysR.mixed4 r c).eval v) +
                     (∑ r : Fin 3, ∑ c : Fin 3,
                        (matEntry cert.z3.mRows r.val c.val : ℝ) * (sysR.grad3 r c).eval v) +
                     (∑ l : Fin 6, (cert.mu.getD l.val 0 : ℝ) * (sysR.equations l).eval v) +
                     (∑ i : Fin 10,
                        (cert.nu.getD i.val 0 : ℝ) *
                          (sysR.inequalities.getD i.val SparseForm63.zero).eval v)) := by
              dsimp only [total, a4, a3, a2, a1]
              rw [accumList63Peel_evalReal, accumList63Peel_evalReal,
                accumUpperRows63Peel_evalReal, accumUpperRows63Peel_evalReal,
                accumUpperRows63Peel_evalReal, Acc64.evalReal_zero]
              simp only [zero_add]
              have h16 :
                  (∑ r : Fin 16, ∑ c : Fin 16,
                    (if r.val < c.val then (2 : ℝ) else if r.val = c.val then 1 else 0) *
                      (matEntry cert.z1.mRows r.val c.val : ℝ) *
                      ((matFormEntry63 g16I r.val c.val).map (Int.cast : Int → ℝ)).eval v) =
                  (S : ℝ) * ∑ r : Fin 16, ∑ c : Fin 16,
                    (matEntry cert.z1.mRows r.val c.val : ℝ) * (sysR.gram16 r c).eval v := by
                have hpt (r c : Fin 16) :
                    ((matFormEntry63 g16I r.val c.val).map (Int.cast : Int → ℝ)).eval v =
                      (S : ℝ) * (sysR.gram16 r c).eval v := by
                  rw [scaleFormMat63Exact_entry_sound hg16 r c v]
                  dsimp only [sysQ, sysR, buildFull3DSystem]
                  rw [gram16Entry3D_ratCast_eval]
                simp_rw [hpt, mul_assoc]
                have hassoc :
                    (∑ r : Fin 16, ∑ c : Fin 16,
                      (if r.val < c.val then (2 : ℝ) else if r.val = c.val then 1 else 0) *
                        ((matEntry cert.z1.mRows r.val c.val : ℝ) *
                          ((S : ℝ) * (sysR.gram16 r c).eval v))) =
                    (S : ℝ) * ∑ r : Fin 16, ∑ c : Fin 16,
                      (if r.val < c.val then (2 : ℝ) else if r.val = c.val then 1 else 0) *
                        ((matEntry cert.z1.mRows r.val c.val : ℝ) * (sysR.gram16 r c).eval v) := by
                  simp_rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
                rw [hassoc, upper_double_sum_eq_full]
                intro r c
                rw [pdWitness_matEntry_symm hz1 r c]
                dsimp only [sysR, buildFull3DSystem]
                rw [gram16Entry3D_symm]
              have h4 :
                  (∑ r : Fin 4, ∑ c : Fin 4,
                    (if r.val < c.val then (2 : ℝ) else if r.val = c.val then 1 else 0) *
                      (matEntry cert.z2.mRows r.val c.val : ℝ) *
                      ((matFormEntry63 m4I r.val c.val).map (Int.cast : Int → ℝ)).eval v) =
                  (S : ℝ) * ∑ r : Fin 4, ∑ c : Fin 4,
                    (matEntry cert.z2.mRows r.val c.val : ℝ) * (sysR.mixed4 r c).eval v := by
                have hpt (r c : Fin 4) :
                    ((matFormEntry63 m4I r.val c.val).map (Int.cast : Int → ℝ)).eval v =
                      (S : ℝ) * (sysR.mixed4 r c).eval v := by
                  rw [scaleFormMat63Exact_entry_sound hm4 r c v]
                  dsimp only [sysQ, sysR, buildFull3DSystem]
                  rw [mixed4Entry3D_ratCast_eval]
                simp_rw [hpt, mul_assoc]
                have hassoc :
                    (∑ r : Fin 4, ∑ c : Fin 4,
                      (if r.val < c.val then (2 : ℝ) else if r.val = c.val then 1 else 0) *
                        ((matEntry cert.z2.mRows r.val c.val : ℝ) *
                          ((S : ℝ) * (sysR.mixed4 r c).eval v))) =
                    (S : ℝ) * ∑ r : Fin 4, ∑ c : Fin 4,
                      (if r.val < c.val then (2 : ℝ) else if r.val = c.val then 1 else 0) *
                        ((matEntry cert.z2.mRows r.val c.val : ℝ) * (sysR.mixed4 r c).eval v) := by
                  simp_rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
                rw [hassoc, upper_double_sum_eq_full]
                intro r c
                rw [pdWitness_matEntry_symm hz2 r c]
                dsimp only [sysR, buildFull3DSystem]
                rw [mixed4Entry3D_comm]
              have h3 :
                  (∑ r : Fin 3, ∑ c : Fin 3,
                    (if r.val < c.val then (2 : ℝ) else if r.val = c.val then 1 else 0) *
                      (matEntry cert.z3.mRows r.val c.val : ℝ) *
                      ((matFormEntry63 d3I r.val c.val).map (Int.cast : Int → ℝ)).eval v) =
                  (S : ℝ) * ∑ r : Fin 3, ∑ c : Fin 3,
                    (matEntry cert.z3.mRows r.val c.val : ℝ) * (sysR.grad3 r c).eval v := by
                have hpt (r c : Fin 3) :
                    ((matFormEntry63 d3I r.val c.val).map (Int.cast : Int → ℝ)).eval v =
                      (S : ℝ) * (sysR.grad3 r c).eval v := by
                  rw [scaleFormMat63Exact_entry_sound hd3 r c v]
                  dsimp only [sysQ, sysR, buildFull3DSystem]
                  rw [grad3Entry3D_ratCast_eval]
                simp_rw [hpt, mul_assoc]
                have hassoc :
                    (∑ r : Fin 3, ∑ c : Fin 3,
                      (if r.val < c.val then (2 : ℝ) else if r.val = c.val then 1 else 0) *
                        ((matEntry cert.z3.mRows r.val c.val : ℝ) *
                          ((S : ℝ) * (sysR.grad3 r c).eval v))) =
                    (S : ℝ) * ∑ r : Fin 3, ∑ c : Fin 3,
                      (if r.val < c.val then (2 : ℝ) else if r.val = c.val then 1 else 0) *
                        ((matEntry cert.z3.mRows r.val c.val : ℝ) * (sysR.grad3 r c).eval v) := by
                  simp_rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
                rw [hassoc, upper_double_sum_eq_full]
                intro r c
                rw [pdWitness_matEntry_symm hz3 r c]
                dsimp only [sysR, buildFull3DSystem]
                rw [grad3Entry3D_comm]
              have heq_sum :
                  (∑ l : Fin 6,
                    (cert.mu.getD l.val 0 : ℝ) *
                      ((eqsI.getD l.val SparseForm63.zero).map (Int.cast : Int → ℝ)).eval v) =
                  (S : ℝ) * ∑ l : Fin 6, (cert.mu.getD l.val 0 : ℝ) * (sysR.equations l).eval v := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun l _ => ?_)
                rw [scaleFormList63Exact_getD_sound _ eqsI l.val v heqs (by simp)]
                have hget : ((List.finRange 6).map sysQ.equations).getD l.val SparseForm63.zero =
                    sysQ.equations l := by
                  rw [getD_map_eq _ (List.finRange 6) l.val l SparseForm63.zero (by simp),
                    getD_finRange 6 l.val l l.isLt]
                rw [hget]
                dsimp only [sysQ, sysR]
                rw [buildFull3DSystem_eq_ratCast_eval]
                ring
              have hineq_sum :
                  (∑ i : Fin 10,
                    (cert.nu.getD i.val 0 : ℝ) *
                      ((ineqsI.getD i.val SparseForm63.zero).map (Int.cast : Int → ℝ)).eval v) =
                  (S : ℝ) * ∑ i : Fin 10,
                    (cert.nu.getD i.val 0 : ℝ) *
                      (sysR.inequalities.getD i.val SparseForm63.zero).eval v := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [scaleFormList63Exact_getD_sound _ ineqsI i.val v hineqs i.isLt]
                dsimp only [sysQ, sysR]
                rw [buildFull3DSystem_ineq_ratCast_eval]
                ring
              rw [h16, h4, h3, heq_sum, hineq_sum]
              ring
            unfold realDualEval63
            have hdiv :
                ((∑ r : Fin 16, ∑ c : Fin 16,
                    (matEntry cert.z1.mRows r.val c.val : ℝ) * (sysR.gram16 r c).eval v) +
                 (∑ r : Fin 4, ∑ c : Fin 4,
                    (matEntry cert.z2.mRows r.val c.val : ℝ) * (sysR.mixed4 r c).eval v) +
                 (∑ r : Fin 3, ∑ c : Fin 3,
                    (matEntry cert.z3.mRows r.val c.val : ℝ) * (sysR.grad3 r c).eval v) +
                 (∑ l : Fin 6, (cert.mu.getD l.val 0 : ℝ) * (sysR.equations l).eval v) +
                 (∑ i : Fin 10,
                    (cert.nu.getD i.val 0 : ℝ) *
                      (sysR.inequalities.getD i.val SparseForm63.zero).eval v)) =
                (total.constTerm : ℝ) / (S : ℝ) := by
              rw [← htot_const, htot_exp]
              field_simp [hS_pos.ne']
            rw [hdiv]
            field_simp [hS_pos.ne', hcs_pos.ne']

lemma realDualEval63_nonneg_of_satisfies
    {beta : ℚ} {alZ alY alX : ℚ × ℚ} {x y w : ℝ} {C : CubeCell3D} {v : Fin 63 → ℝ}
    (hsat : SatisfiesFull3DSystem beta alZ alY alX x y w C v)
    {cert : EndpointCert}
    (hcs : 0 < cert.certScale)
    (hz1 : checkPDWitness 16 cert.z1 = true)
    (hz2 : checkPDWitness 4 cert.z2 = true)
    (hz3 : checkPDWitness 3 cert.z3 = true)
    (hnu : ∀ i : Fin 10, 0 ≤ cert.nu.getD i.val 0) :
    0 ≤ realDualEval63 cert (buildFull3DSystem (F := ℝ) beta alZ alY alX x y w C) v := by
  rcases hsat with ⟨hpsd16, hpsd4, hpsd3, heqs, hineqs⟩
  unfold realDualEval63
  have hcs_pos : (0 : ℝ) < (cert.certScale : ℝ) := by exact_mod_cast hcs
  refine mul_nonneg (div_nonneg zero_le_one hcs_pos.le) ?_
  have ht16 := pdWitness_trace_nonneg hz1 hpsd16
  have ht4 := pdWitness_trace_nonneg hz2 hpsd4
  have ht3 := pdWitness_trace_nonneg hz3 hpsd3
  have hteq :
      (∑ l : Fin 6, (cert.mu.getD l.val 0 : ℝ) *
        ((buildFull3DSystem (F := ℝ) beta alZ alY alX x y w C).equations l).eval v) = 0 := by
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [heqs l, mul_zero]
  have htin :
      0 ≤ ∑ i : Fin 10,
        (cert.nu.getD i.val 0 : ℝ) *
          ((buildFull3DSystem (F := ℝ) beta alZ alY alX x y w C).inequalities.getD i.val
            SparseForm63.zero).eval v := by
    refine Finset.sum_nonneg (fun i _ => ?_)
    have hw_nn : (0 : ℝ) ≤ (cert.nu.getD i.val 0 : ℝ) := by exact_mod_cast hnu i
    have hmem :
        (buildFull3DSystem (F := ℝ) beta alZ alY alX x y w C).inequalities.getD i.val
          SparseForm63.zero ∈
        (buildFull3DSystem (F := ℝ) beta alZ alY alX x y w C).inequalities :=
      getD_mem_of_lt _ i.val SparseForm63.zero i.isLt
    exact mul_nonneg hw_nn (hineqs _ hmem)
  linarith

/-! ### 3-Vertex Triangle Certificates, `PreTriangleBase3D` Batching, and Barycentric Soundness -/

/-- Specification of a 2D triangle in `(x, y, w)` with fixed `beta` and QR-flag weights `alZ, alY, alX`. -/
structure TriangleSpec3D where
  beta : ℚ
  alZ : ℚ × ℚ
  alY : ℚ × ℚ
  alX : ℚ × ℚ
  v0 : ℚ × ℚ × ℚ
  v1 : ℚ × ℚ × ℚ
  v2 : ℚ × ℚ × ℚ
  deriving DecidableEq, Repr

def checkTriangleSpec3DB (T : TriangleSpec3D) : Bool :=
  ratLtB (Rat.ofInt 1) T.beta &&
  ratLtB (Rat.ofInt 0) T.alZ.1 && ratLeB (Rat.ofInt 0) T.alZ.2 &&
  ratLtB (Rat.ofInt 0) T.alY.1 && ratLeB (Rat.ofInt 0) T.alY.2 &&
  ratLtB (Rat.ofInt 0) T.alX.1 && ratLeB (Rat.ofInt 0) T.alX.2 &&
  ratLeB (Rat.ofInt 1) T.v0.1 && ratLeB T.v0.1 T.v0.2.1 && ratLtB T.v0.2.1 T.v0.2.2 &&
  ratLeB (Rat.ofInt 1) T.v1.1 && ratLeB T.v1.1 T.v1.2.1 && ratLtB T.v1.2.1 T.v1.2.2 &&
  ratLeB (Rat.ofInt 1) T.v2.1 && ratLeB T.v2.1 T.v2.2.1 && ratLtB T.v2.2.1 T.v2.2.2

/-- 3-vertex cell certificate triple over a `CubeCell3D`. -/
structure CellTripleCert3D where
  cell : CubeCell3D
  sysScale : Int
  c0 : EndpointCert
  c1 : EndpointCert
  c2 : EndpointCert
  deriving DecidableEq, Repr

/-- Verify multiplier sharing between `c0` and `cr` on the 6 `(Q0a, Uk)` Gram entries and the
4 `(x, y, w)`-varying inequalities `(Z, Y, X, W)`. -/
def checkVertexSharing3DB (c0 cr : EndpointCert) : Bool :=
  let s0 := c0.certScale
  let sr := cr.certScale
  intEqB (Int.mul (matEntry c0.z1.mRows 8 14) sr) (Int.mul (matEntry cr.z1.mRows 8 14) s0) &&
  intEqB (Int.mul (matEntry c0.z1.mRows 8 15) sr) (Int.mul (matEntry cr.z1.mRows 8 15) s0) &&
  intEqB (Int.mul (matEntry c0.z1.mRows 9 14) sr) (Int.mul (matEntry cr.z1.mRows 9 14) s0) &&
  intEqB (Int.mul (matEntry c0.z1.mRows 9 15) sr) (Int.mul (matEntry cr.z1.mRows 9 15) s0) &&
  intEqB (Int.mul (matEntry c0.z1.mRows 10 14) sr) (Int.mul (matEntry cr.z1.mRows 10 14) s0) &&
  intEqB (Int.mul (matEntry c0.z1.mRows 10 15) sr) (Int.mul (matEntry cr.z1.mRows 10 15) s0) &&
  intEqB (Int.mul (c0.nu.getD 0 0) sr) (Int.mul (cr.nu.getD 0 0) s0) &&
  intEqB (Int.mul (c0.nu.getD 1 0) sr) (Int.mul (cr.nu.getD 1 0) s0) &&
  intEqB (Int.mul (c0.nu.getD 2 0) sr) (Int.mul (cr.nu.getD 2 0) s0) &&
  intEqB (Int.mul (c0.nu.getD 3 0) sr) (Int.mul (cr.nu.getD 3 0) s0)

private lemma checkVertexSharing3DB_gram16
    {c0 cr : EndpointCert}
    (hsh : checkVertexSharing3DB c0 cr = true)
    (hs0 : 0 < c0.certScale) (hsr : 0 < cr.certScale)
    (hz0 : checkPDWitness 16 c0.z1 = true) (hzr : checkPDWitness 16 cr.z1 = true)
    (r c : Fin 16) (hpair : isSharedGramPair3D r.val c.val = true) :
    (matEntry cr.z1.mRows r.val c.val : ℝ) / (cr.certScale : ℝ) =
      (matEntry c0.z1.mRows r.val c.val : ℝ) / (c0.certScale : ℝ) := by
  unfold checkVertexSharing3DB at hsh
  simp only [Bool.and_eq_true, intEqB_eq, Int.mul_def, beq_iff_eq] at hsh
  rcases hsh with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hg8_14, hg8_15⟩, hg9_14⟩, hg9_15⟩, hg10_14⟩, hg10_15⟩, _⟩, _⟩, _⟩, _⟩
  have hs0_r : (c0.certScale : ℝ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hsr_r : (cr.certScale : ℝ) ≠ 0 := by exact_mod_cast hsr.ne'
  have hupper {i j : Nat} (hu : isSharedGramUpperPair3D i j = true) :
      matEntry c0.z1.mRows i j * cr.certScale = matEntry cr.z1.mRows i j * c0.certScale := by
    unfold isSharedGramUpperPair3D at hu
    simp only [Bool.and_eq_true, Bool.or_eq_true, natEqB_eq, beq_iff_eq] at hu
    rcases hu with ⟨(rfl | rfl) | rfl, rfl | rfl⟩
    · exact hg8_14
    · exact hg8_15
    · exact hg9_14
    · exact hg9_15
    · exact hg10_14
    · exact hg10_15
  have hint :
      matEntry c0.z1.mRows r.val c.val * cr.certScale =
        matEntry cr.z1.mRows r.val c.val * c0.certScale := by
    unfold isSharedGramPair3D at hpair
    rw [Bool.or_eq_true] at hpair
    rcases hpair with hu | hl
    · exact hupper hu
    · rw [pdWitness_matEntry_symm hz0 r c, pdWitness_matEntry_symm hzr r c]
      exact hupper hl
  have hreal :
      (matEntry c0.z1.mRows r.val c.val : ℝ) * (cr.certScale : ℝ) =
        (matEntry cr.z1.mRows r.val c.val : ℝ) * (c0.certScale : ℝ) := by
    exact_mod_cast hint
  rw [div_eq_div_iff hsr_r hs0_r]
  linarith

private lemma checkVertexSharing3DB_nu
    {c0 cr : EndpointCert}
    (hsh : checkVertexSharing3DB c0 cr = true)
    (hs0 : 0 < c0.certScale) (hsr : 0 < cr.certScale)
    (i : Fin 10) (hlt : i.val < 4) :
    (cr.nu.getD i.val 0 : ℝ) / (cr.certScale : ℝ) =
      (c0.nu.getD i.val 0 : ℝ) / (c0.certScale : ℝ) := by
  unfold checkVertexSharing3DB at hsh
  simp only [Bool.and_eq_true, intEqB_eq, Int.mul_def, beq_iff_eq] at hsh
  rcases hsh with ⟨⟨⟨⟨_, hnu0⟩, hnu1⟩, hnu2⟩, hnu3⟩
  have hs0_r : (c0.certScale : ℝ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hsr_r : (cr.certScale : ℝ) ≠ 0 := by exact_mod_cast hsr.ne'
  have hint : c0.nu.getD i.val 0 * cr.certScale = cr.nu.getD i.val 0 * c0.certScale := by
    obtain h0 | h1 | h2 | h3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    · rw [h0]; exact hnu0
    · rw [h1]; exact hnu1
    · rw [h2]; exact hnu2
    · rw [h3]; exact hnu3
  have hreal :
      (c0.nu.getD i.val 0 : ℝ) * (cr.certScale : ℝ) =
        (cr.nu.getD i.val 0 : ℝ) * (c0.certScale : ℝ) := by
    exact_mod_cast hint
  rw [div_eq_div_iff hsr_r hs0_r]
  linarith

def checkTriangleTripleCert (T : TriangleSpec3D) (ct : CellTripleCert3D) : Bool :=
  intLtB 0 ct.sysScale &&
  ratLeB ct.cell.mLo ct.cell.mHi &&
  ratLeB ct.cell.c2Lo ct.cell.c2Hi &&
  ratLeB ct.cell.c3Lo ct.cell.c3Hi &&
  let s0Q := buildFull3DSystem (F := ℚ) T.beta T.alZ T.alY T.alX T.v0.1 T.v0.2.1 T.v0.2.2 ct.cell
  let s1Q := buildFull3DSystem (F := ℚ) T.beta T.alZ T.alY T.alX T.v1.1 T.v1.2.1 T.v1.2.2 ct.cell
  let s2Q := buildFull3DSystem (F := ℚ) T.beta T.alZ T.alY T.alX T.v2.1 T.v2.2.1 T.v2.2.2 ct.cell
  match scaleFull3DSystemExact ct.sysScale s0Q,
        scaleFull3DSystemExact ct.sysScale s1Q,
        scaleFull3DSystemExact ct.sysScale s2Q with
  | some s0I, some s1I, some s2I =>
    checkVertexCertScaledStrict ct.c0 s0I &&
    checkVertexCertScaledStrict ct.c1 s1I &&
    checkVertexCertScaledStrict ct.c2 s2I &&
    checkVertexSharing3DB ct.c0 ct.c1 &&
    checkVertexSharing3DB ct.c0 ct.c2
  | _, _, _ => false

theorem checkTriangleTripleCert_unsat_on_triangle
    {T : TriangleSpec3D} {ct : CellTripleCert3D}
    (hct : checkTriangleTripleCert T ct = true)
    {θ0 θ1 θ2 : ℝ} (hθ0 : 0 ≤ θ0) (hθ1 : 0 ≤ θ1) (hθ2 : 0 ≤ θ2) (hθ : θ0 + θ1 + θ2 = 1)
    (v : Fin 63 → ℝ) :
    let xθ := θ0 * (T.v0.1 : ℝ) + θ1 * (T.v1.1 : ℝ) + θ2 * (T.v2.1 : ℝ)
    let yθ := θ0 * (T.v0.2.1 : ℝ) + θ1 * (T.v1.2.1 : ℝ) + θ2 * (T.v2.2.1 : ℝ)
    let wθ := θ0 * (T.v0.2.2 : ℝ) + θ1 * (T.v1.2.2 : ℝ) + θ2 * (T.v2.2.2 : ℝ)
    ¬ SatisfiesFull3DSystem T.beta T.alZ T.alY T.alX xθ yθ wθ ct.cell v := by
  intro xθ yθ wθ hsat
  let s0Q := buildFull3DSystem (F := ℚ) T.beta T.alZ T.alY T.alX T.v0.1 T.v0.2.1 T.v0.2.2 ct.cell
  let s1Q := buildFull3DSystem (F := ℚ) T.beta T.alZ T.alY T.alX T.v1.1 T.v1.2.1 T.v1.2.2 ct.cell
  let s2Q := buildFull3DSystem (F := ℚ) T.beta T.alZ T.alY T.alX T.v2.1 T.v2.2.1 T.v2.2.2 ct.cell
  unfold checkTriangleTripleCert at hct
  change ((intLtB 0 ct.sysScale && ratLeB ct.cell.mLo ct.cell.mHi &&
    ratLeB ct.cell.c2Lo ct.cell.c2Hi && ratLeB ct.cell.c3Lo ct.cell.c3Hi) &&
    match scaleFull3DSystemExact ct.sysScale s0Q,
          scaleFull3DSystemExact ct.sysScale s1Q,
          scaleFull3DSystemExact ct.sysScale s2Q with
    | some s0I, some s1I, some s2I =>
      checkVertexCertScaledStrict ct.c0 s0I &&
      checkVertexCertScaledStrict ct.c1 s1I &&
      checkVertexCertScaledStrict ct.c2 s2I &&
      checkVertexSharing3DB ct.c0 ct.c1 &&
      checkVertexSharing3DB ct.c0 ct.c2
    | _, _, _ => false) = true at hct
  rw [Bool.and_eq_true] at hct
  rcases hct with ⟨hcell_hdr, hmatch⟩
  simp only [Bool.and_eq_true, intLtB_eq, ratLeB_eq, decide_eq_true_eq] at hcell_hdr
  rcases hcell_hdr with ⟨⟨⟨hS, _⟩, _⟩, _⟩
  generalize hs0I : scaleFull3DSystemExact ct.sysScale s0Q = os0 at hmatch
  generalize hs1I : scaleFull3DSystemExact ct.sysScale s1Q = os1 at hmatch
  generalize hs2I : scaleFull3DSystemExact ct.sysScale s2Q = os2 at hmatch
  cases os0 with
  | none => cases hmatch
  | some s0I =>
    cases os1 with
    | none => cases hmatch
    | some s1I =>
      cases os2 with
      | none => cases hmatch
      | some s2I =>
        simp only [Bool.and_eq_true] at hmatch
        rcases hmatch with ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hsh1⟩, hsh2⟩
        obtain ⟨hcs0, hz0_1, hz0_2, hz0_3, hnu0, κ0, hκ0_pos, hdual0⟩ :=
          checkVertexCertScaledStrict_sound hS hs0I hc0
        obtain ⟨hcs1, hz1_1, hz1_2, hz1_3, hnu1, κ1, hκ1_pos, hdual1⟩ :=
          checkVertexCertScaledStrict_sound hS hs1I hc1
        obtain ⟨hcs2, hz2_1, hz2_2, hz2_3, hnu2, κ2, hκ2_pos, hdual2⟩ :=
          checkVertexCertScaledStrict_sound hS hs2I hc2
        let sysθ := buildFull3DSystem (F := ℝ) T.beta T.alZ T.alY T.alX xθ yθ wθ ct.cell
        let sys0 := buildFull3DSystem (F := ℝ) T.beta T.alZ T.alY T.alX (T.v0.1 : ℝ) (T.v0.2.1 : ℝ) (T.v0.2.2 : ℝ) ct.cell
        let sys1 := buildFull3DSystem (F := ℝ) T.beta T.alZ T.alY T.alX (T.v1.1 : ℝ) (T.v1.2.1 : ℝ) (T.v1.2.2 : ℝ) ct.cell
        let sys2 := buildFull3DSystem (F := ℝ) T.beta T.alZ T.alY T.alX (T.v2.1 : ℝ) (T.v2.2.1 : ℝ) (T.v2.2.2 : ℝ) ct.cell
        have hnn0 := realDualEval63_nonneg_of_satisfies hsat hcs0 hz0_1 hz0_2 hz0_3 hnu0
        have hnn1 := realDualEval63_nonneg_of_satisfies hsat hcs1 hz1_1 hz1_2 hz1_3 hnu1
        have hnn2 := realDualEval63_nonneg_of_satisfies hsat hcs2 hz2_1 hz2_2 hz2_3 hnu2
        have hcomb_nn :
            0 ≤ θ0 * realDualEval63 ct.c0 sysθ v +
                θ1 * realDualEval63 ct.c1 sysθ v +
                θ2 * realDualEval63 ct.c2 sysθ v :=
          add_nonneg (add_nonneg (mul_nonneg hθ0 hnn0) (mul_nonneg hθ1 hnn1)) (mul_nonneg hθ2 hnn2)
        have hbary_alg (lam g0 g1 g2 : ℝ) :
            θ0 * lam * (θ0 * g0 + θ1 * g1 + θ2 * g2) +
              θ1 * lam * (θ0 * g0 + θ1 * g1 + θ2 * g2) +
              θ2 * lam * (θ0 * g0 + θ1 * g1 + θ2 * g2) =
            θ0 * lam * g0 + θ1 * lam * g1 + θ2 * lam * g2 := by
          calc θ0 * lam * (θ0 * g0 + θ1 * g1 + θ2 * g2) +
                θ1 * lam * (θ0 * g0 + θ1 * g1 + θ2 * g2) +
                θ2 * lam * (θ0 * g0 + θ1 * g1 + θ2 * g2)
              = (θ0 + θ1 + θ2) * lam * (θ0 * g0 + θ1 * g1 + θ2 * g2) := by ring
            _ = θ0 * lam * g0 + θ1 * lam * g1 + θ2 * lam * g2 := by rw [hθ]; ring
        -- Termwise barycentric interpolation identity:
        have hG16 :
            θ0 * ((1 / (ct.c0.certScale : ℝ)) * ∑ r : Fin 16, ∑ c : Fin 16,
                (matEntry ct.c0.z1.mRows r.val c.val : ℝ) * (sysθ.gram16 r c).eval v) +
              θ1 * ((1 / (ct.c1.certScale : ℝ)) * ∑ r : Fin 16, ∑ c : Fin 16,
                (matEntry ct.c1.z1.mRows r.val c.val : ℝ) * (sysθ.gram16 r c).eval v) +
              θ2 * ((1 / (ct.c2.certScale : ℝ)) * ∑ r : Fin 16, ∑ c : Fin 16,
                (matEntry ct.c2.z1.mRows r.val c.val : ℝ) * (sysθ.gram16 r c).eval v) =
            θ0 * ((1 / (ct.c0.certScale : ℝ)) * ∑ r : Fin 16, ∑ c : Fin 16,
                (matEntry ct.c0.z1.mRows r.val c.val : ℝ) * (sys0.gram16 r c).eval v) +
              θ1 * ((1 / (ct.c1.certScale : ℝ)) * ∑ r : Fin 16, ∑ c : Fin 16,
                (matEntry ct.c1.z1.mRows r.val c.val : ℝ) * (sys1.gram16 r c).eval v) +
              θ2 * ((1 / (ct.c2.certScale : ℝ)) * ∑ r : Fin 16, ∑ c : Fin 16,
                (matEntry ct.c2.z1.mRows r.val c.val : ℝ) * (sys2.gram16 r c).eval v) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
          by_cases hpair : isSharedGramPair3D r.val c.val = true
          · have hm1 := checkVertexSharing3DB_gram16 hsh1 hcs0 hcs1 hz0_1 hz1_1 r c hpair
            have hm2 := checkVertexSharing3DB_gram16 hsh2 hcs0 hcs2 hz0_1 hz2_1 r c hpair
            have hb := gram16Entry3D_bary_eval T.beta
              (T.v0.1 : ℝ) (T.v0.2.1 : ℝ) (T.v1.1 : ℝ) (T.v1.2.1 : ℝ) (T.v2.1 : ℝ) (T.v2.2.1 : ℝ)
              θ0 θ1 θ2 hθ r c v
            dsimp only [sysθ, sys0, sys1, sys2, buildFull3DSystem, xθ, yθ]
            have hrew (θ m cs g : ℝ) : θ * (1 / cs * (m * g)) = θ * (m / cs) * g := by ring
            rw [hrew θ0, hrew θ1, hrew θ2, hrew θ0, hrew θ1, hrew θ2, hm1, hm2, hb]
            exact hbary_alg _ _ _ _
          · simp only [Bool.not_eq_true] at hpair
            dsimp only [sysθ, sys0, sys1, sys2, buildFull3DSystem]
            rw [gram16Entry3D_indep_of_not_shared T.beta xθ yθ (T.v0.1 : ℝ) (T.v0.2.1 : ℝ) r c hpair,
                gram16Entry3D_indep_of_not_shared T.beta (T.v1.1 : ℝ) (T.v1.2.1 : ℝ) (T.v0.1 : ℝ) (T.v0.2.1 : ℝ) r c hpair,
                gram16Entry3D_indep_of_not_shared T.beta (T.v2.1 : ℝ) (T.v2.2.1 : ℝ) (T.v0.1 : ℝ) (T.v0.2.1 : ℝ) r c hpair]
        have hIneq :
            θ0 * ((1 / (ct.c0.certScale : ℝ)) * ∑ i : Fin 10,
                (ct.c0.nu.getD i.val 0 : ℝ) * (sysθ.inequalities.getD i.val SparseForm63.zero).eval v) +
              θ1 * ((1 / (ct.c1.certScale : ℝ)) * ∑ i : Fin 10,
                (ct.c1.nu.getD i.val 0 : ℝ) * (sysθ.inequalities.getD i.val SparseForm63.zero).eval v) +
              θ2 * ((1 / (ct.c2.certScale : ℝ)) * ∑ i : Fin 10,
                (ct.c2.nu.getD i.val 0 : ℝ) * (sysθ.inequalities.getD i.val SparseForm63.zero).eval v) =
            θ0 * ((1 / (ct.c0.certScale : ℝ)) * ∑ i : Fin 10,
                (ct.c0.nu.getD i.val 0 : ℝ) * (sys0.inequalities.getD i.val SparseForm63.zero).eval v) +
              θ1 * ((1 / (ct.c1.certScale : ℝ)) * ∑ i : Fin 10,
                (ct.c1.nu.getD i.val 0 : ℝ) * (sys1.inequalities.getD i.val SparseForm63.zero).eval v) +
              θ2 * ((1 / (ct.c2.certScale : ℝ)) * ∑ i : Fin 10,
                (ct.c2.nu.getD i.val 0 : ℝ) * (sys2.inequalities.getD i.val SparseForm63.zero).eval v) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hlt : i.val < 4
          · have hn1 := checkVertexSharing3DB_nu hsh1 hcs0 hcs1 i hlt
            have hn2 := checkVertexSharing3DB_nu hsh2 hcs0 hcs2 i hlt
            have hb := buildFull3DSystem_ineq_bary_eval T.beta T.alZ T.alY T.alX
              (T.v0.1 : ℝ) (T.v0.2.1 : ℝ) (T.v0.2.2 : ℝ)
              (T.v1.1 : ℝ) (T.v1.2.1 : ℝ) (T.v1.2.2 : ℝ)
              (T.v2.1 : ℝ) (T.v2.2.1 : ℝ) (T.v2.2.2 : ℝ)
              θ0 θ1 θ2 hθ ct.cell i hlt v
            dsimp only [sysθ, sys0, sys1, sys2] at hb ⊢
            have hrew (θ m cs g : ℝ) : θ * (1 / cs * (m * g)) = θ * (m / cs) * g := by ring
            rw [hrew θ0, hrew θ1, hrew θ2, hrew θ0, hrew θ1, hrew θ2, hn1, hn2, hb]
            exact hbary_alg _ _ _ _
          · have hge : 4 ≤ i.val := by omega
            dsimp only [sysθ, sys0, sys1, sys2]
            rw [buildFull3DSystem_ineq_indep_ge4 T.beta T.alZ T.alY T.alX xθ yθ wθ (T.v0.1 : ℝ) (T.v0.2.1 : ℝ) (T.v0.2.2 : ℝ) ct.cell i hge,
                buildFull3DSystem_ineq_indep_ge4 T.beta T.alZ T.alY T.alX (T.v1.1 : ℝ) (T.v1.2.1 : ℝ) (T.v1.2.2 : ℝ) (T.v0.1 : ℝ) (T.v0.2.1 : ℝ) (T.v0.2.2 : ℝ) ct.cell i hge,
                buildFull3DSystem_ineq_indep_ge4 T.beta T.alZ T.alY T.alX (T.v2.1 : ℝ) (T.v2.2.1 : ℝ) (T.v2.2.2 : ℝ) (T.v0.1 : ℝ) (T.v0.2.1 : ℝ) (T.v0.2.2 : ℝ) ct.cell i hge]
        have hM4_indep : sysθ.mixed4 = sys0.mixed4 ∧ sys1.mixed4 = sys0.mixed4 ∧ sys2.mixed4 = sys0.mixed4 :=
          ⟨rfl, rfl, rfl⟩
        have hD3_indep : sysθ.grad3 = sys0.grad3 ∧ sys1.grad3 = sys0.grad3 ∧ sys2.grad3 = sys0.grad3 :=
          ⟨rfl, rfl, rfl⟩
        have hEq_indep : sysθ.equations = sys0.equations ∧ sys1.equations = sys0.equations ∧ sys2.equations = sys0.equations :=
          ⟨rfl, rfl, rfl⟩
        have hdual_interp :
            θ0 * realDualEval63 ct.c0 sysθ v +
              θ1 * realDualEval63 ct.c1 sysθ v +
              θ2 * realDualEval63 ct.c2 sysθ v =
            θ0 * realDualEval63 ct.c0 sys0 v +
              θ1 * realDualEval63 ct.c1 sys1 v +
              θ2 * realDualEval63 ct.c2 sys2 v := by
          unfold realDualEval63
          rw [hM4_indep.1, hM4_indep.2.1, hM4_indep.2.2,
              hD3_indep.1, hD3_indep.2.1, hD3_indep.2.2,
              hEq_indep.1, hEq_indep.2.1, hEq_indep.2.2]
          linarith [hG16, hIneq]
        rw [hdual0 v, hdual1 v, hdual2 v] at hdual_interp
        have hneg : θ0 * (-κ0) + θ1 * (-κ1) + θ2 * (-κ2) < 0 := by
          have hk_min : 0 < min κ0 (min κ1 κ2) := lt_min hκ0_pos (lt_min hκ1_pos hκ2_pos)
          have h0_le : θ0 * (-κ0) ≤ -θ0 * min κ0 (min κ1 κ2) := by
            have : min κ0 (min κ1 κ2) ≤ κ0 := min_le_left _ _
            nlinarith
          have h1_le : θ1 * (-κ1) ≤ -θ1 * min κ0 (min κ1 κ2) := by
            have : min κ0 (min κ1 κ2) ≤ κ1 := (min_le_right _ _).trans (min_le_left _ _)
            nlinarith
          have h2_le : θ2 * (-κ2) ≤ -θ2 * min κ0 (min κ1 κ2) := by
            have : min κ0 (min κ1 κ2) ≤ κ2 := (min_le_right _ _).trans (min_le_right _ _)
            nlinarith
          have hsum_min :
              -θ0 * min κ0 (min κ1 κ2) + -θ1 * min κ0 (min κ1 κ2) + -θ2 * min κ0 (min κ1 κ2) =
                -(θ0 + θ1 + θ2) * min κ0 (min κ1 κ2) := by ring
          rw [hθ] at hsum_min
          linarith
        linarith [hcomb_nn, hdual_interp, hneg]

/-! ### `PreTriangleBase3D` WHNF-Forced Batch Checker and `[0, 1]³` BSP Coverage Tree -/

structure PreTriangleBase3D where
  g16_0 : List (List (SparseForm63 PreRat))
  g16_1 : List (List (SparseForm63 PreRat))
  g16_2 : List (List (SparseForm63 PreRat))
  m4 : List (List (SparseForm63 PreRat))
  d3 : List (List (SparseForm63 PreRat))
  eqs : List (SparseForm63 PreRat)

def buildPreTriangleBase3D (T : TriangleSpec3D) : StrictVal PreTriangleBase3D :=
  let dummy := fullCubeDomain3D
  let s0 := buildFull3DSystemQ T.beta T.alZ T.alY T.alX T.v0.1 T.v0.2.1 T.v0.2.2 dummy
  let s1 := buildFull3DSystemQ T.beta T.alZ T.alY T.alX T.v1.1 T.v1.2.1 T.v1.2.2 dummy
  let s2 := buildFull3DSystemQ T.beta T.alZ T.alY T.alX T.v2.1 T.v2.2.1 T.v2.2.2 dummy
  let rawG0 := (List.finRange 16).map (fun r => (List.finRange 16).map (fun c => s0.gram16 r c))
  let rawG1 := (List.finRange 16).map (fun r => (List.finRange 16).map (fun c => s1.gram16 r c))
  let rawG2 := (List.finRange 16).map (fun r => (List.finRange 16).map (fun c => s2.gram16 r c))
  let rawM4 := (List.finRange 4).map (fun r => (List.finRange 4).map (fun c => s0.mixed4 r c))
  let rawD3 := (List.finRange 3).map (fun r => (List.finRange 3).map (fun c => s0.grad3 r c))
  let rawEqs := (List.finRange 6).map s0.equations
  match forcePreFormMat63 rawG0, forcePreFormMat63 rawG1, forcePreFormMat63 rawG2,
        forcePreFormMat63 rawM4, forcePreFormMat63 rawD3, forcePreFormList63 rawEqs with
  | ⟨g0⟩, ⟨g1⟩, ⟨g2⟩, ⟨m4⟩, ⟨d3⟩, ⟨eqs⟩ =>
    ⟨⟨g0, g1, g2, m4, d3, eqs⟩⟩

def scaleFull3DWithBaseB (S : Int) (g16 m4 d3 : List (List (SparseForm63 PreRat)))
    (eqs : List (SparseForm63 PreRat)) (ineqsQ : List (SparseForm63 ℚ)) :
    Option ScaledSystem63Int :=
  match scalePreFormMat63B S g16,
        scalePreFormMat63B S m4,
        scalePreFormMat63B S d3,
        scalePreFormList63B S eqs,
        scaleFormList63Exact S ineqsQ with
  | some g16I, some m4I, some d3I, some eqsI, some ineqsI =>
    match forceFormMat63Strict g16I, forceFormMat63Strict m4I, forceFormMat63Strict d3I,
          forceFormList63Strict eqsI, forceFormList63Strict ineqsI with
    | ⟨g16S⟩, ⟨m4S⟩, ⟨d3S⟩, ⟨eqsS⟩, ⟨ineqsS⟩ =>
      some ⟨g16S, m4S, d3S, eqsS, ineqsS⟩
  | _, _, _, _, _ => none

private lemma scaleFull3DWithBaseB_vertex_eq
    (T : TriangleSpec3D) (ve : ℚ × ℚ × ℚ) (S : Int) (C : CubeCell3D) :
    let d := fullCubeDomain3D
    let sd := buildFull3DSystemQ T.beta T.alZ T.alY T.alX ve.1 ve.2.1 ve.2.2 d
    let s0d := buildFull3DSystemQ T.beta T.alZ T.alY T.alX T.v0.1 T.v0.2.1 T.v0.2.2 d
    let sC := buildFull3DSystemQ T.beta T.alZ T.alY T.alX ve.1 ve.2.1 ve.2.2 C
    let g16P := ((List.finRange 16).map (fun r => (List.finRange 16).map (fun c => sd.gram16 r c))).map
      (List.map toPreForm63)
    let m4P := ((List.finRange 4).map (fun r => (List.finRange 4).map (fun c => s0d.mixed4 r c))).map
      (List.map toPreForm63)
    let d3P := ((List.finRange 3).map (fun r => (List.finRange 3).map (fun c => s0d.grad3 r c))).map
      (List.map toPreForm63)
    let eqsP := ((List.finRange 6).map s0d.equations).map toPreForm63
    scaleFull3DWithBaseB S g16P m4P d3P eqsP sC.inequalities =
      scaleFull3DSystemExact S (buildFull3DSystem (F := ℚ) T.beta T.alZ T.alY T.alX ve.1 ve.2.1 ve.2.2 C) := by
  intro d sd s0d sC g16P m4P d3P eqsP
  rw [← buildFull3DSystemQ_eq]
  have hindep : sd.gram16 = sC.gram16 ∧ s0d.mixed4 = sC.mixed4 ∧
      s0d.grad3 = sC.grad3 ∧ s0d.equations = sC.equations := ⟨rfl, rfl, rfl, rfl⟩
  dsimp only [g16P, m4P, d3P, eqsP]
  rw [hindep.1, hindep.2.1, hindep.2.2.1, hindep.2.2.2]
  unfold scaleFull3DWithBaseB scaleFull3DSystemExact
  dsimp only [sC]
  rw [scalePreFormMat63B_map, scalePreFormMat63B_map, scalePreFormMat63B_map,
    scalePreFormList63B_map]
  cases scaleFormMat63Exact S _ <;>
    cases scaleFormMat63Exact S _ <;>
    cases scaleFormMat63Exact S _ <;>
    cases scaleFormList63Exact S _ <;>
    cases scaleFormList63Exact S _ <;>
    simp

def checkTriangleCellWithBaseB (T : TriangleSpec3D) (base : PreTriangleBase3D)
    (ct : CellTripleCert3D) : Bool :=
  intLtB 0 ct.sysScale &&
  ratLeB ct.cell.mLo ct.cell.mHi &&
  ratLeB ct.cell.c2Lo ct.cell.c2Hi &&
  ratLeB ct.cell.c3Lo ct.cell.c3Hi &&
  let ineq0 := (buildFull3DSystemQ T.beta T.alZ T.alY T.alX T.v0.1 T.v0.2.1 T.v0.2.2 ct.cell).inequalities
  let ineq1 := (buildFull3DSystemQ T.beta T.alZ T.alY T.alX T.v1.1 T.v1.2.1 T.v1.2.2 ct.cell).inequalities
  let ineq2 := (buildFull3DSystemQ T.beta T.alZ T.alY T.alX T.v2.1 T.v2.2.1 T.v2.2.2 ct.cell).inequalities
  match scaleFull3DWithBaseB ct.sysScale base.g16_0 base.m4 base.d3 base.eqs ineq0,
        scaleFull3DWithBaseB ct.sysScale base.g16_1 base.m4 base.d3 base.eqs ineq1,
        scaleFull3DWithBaseB ct.sysScale base.g16_2 base.m4 base.d3 base.eqs ineq2 with
  | some s0I, some s1I, some s2I =>
    match forceEndpointCertStrict ct.c0, forceEndpointCertStrict ct.c1, forceEndpointCertStrict ct.c2 with
    | ⟨c0⟩, ⟨c1⟩, ⟨c2⟩ =>
      checkVertexCertScaledStrict c0 s0I &&
      checkVertexCertScaledStrict c1 s1I &&
      checkVertexCertScaledStrict c2 s2I &&
      checkVertexSharing3DB c0 c1 &&
      checkVertexSharing3DB c0 c2
  | _, _, _ => false

lemma checkTriangleCellWithBaseB_eq (T : TriangleSpec3D) (b : PreTriangleBase3D)
    (hb : ⟨b⟩ = buildPreTriangleBase3D T) (ct : CellTripleCert3D) :
    checkTriangleCellWithBaseB T b ct = checkTriangleTripleCert T ct := by
  unfold buildPreTriangleBase3D at hb
  simp only [forcePreFormMat63_eq, forcePreFormList63_eq, StrictVal.mk.injEq] at hb
  subst hb
  unfold checkTriangleCellWithBaseB checkTriangleTripleCert
  dsimp only
  rw [scaleFull3DWithBaseB_vertex_eq T T.v0 ct.sysScale ct.cell,
      scaleFull3DWithBaseB_vertex_eq T T.v1 ct.sysScale ct.cell,
      scaleFull3DWithBaseB_vertex_eq T T.v2 ct.sysScale ct.cell]
  cases scaleFull3DSystemExact ct.sysScale
    (buildFull3DSystem (F := ℚ) T.beta T.alZ T.alY T.alX T.v0.1 T.v0.2.1 T.v0.2.2 ct.cell) <;>
    cases scaleFull3DSystemExact ct.sysScale
      (buildFull3DSystem (F := ℚ) T.beta T.alZ T.alY T.alX T.v1.1 T.v1.2.1 T.v1.2.2 ct.cell) <;>
    cases scaleFull3DSystemExact ct.sysScale
      (buildFull3DSystem (F := ℚ) T.beta T.alZ T.alY T.alX T.v2.1 T.v2.2.1 T.v2.2.2 ct.cell) <;>
    simp [forceEndpointCertStrict_eq]

def checkTriangleCellBatch (T : TriangleSpec3D) (cts : List CellTripleCert3D) : Bool :=
  match buildPreTriangleBase3D T with
  | ⟨base⟩ => cts.all (checkTriangleCellWithBaseB T base)

lemma checkTriangleCellBatch_eq_all (T : TriangleSpec3D) (cts : List CellTripleCert3D) :
    checkTriangleCellBatch T cts = cts.all (checkTriangleTripleCert T) := by
  unfold checkTriangleCellBatch
  cases hb : buildPreTriangleBase3D T with
  | mk base =>
    dsimp only
    congr 1
    funext ct
    exact checkTriangleCellWithBaseB_eq T base hb.symm ct

lemma checkTriangleCellBatch_append {T : TriangleSpec3D} {a b : List CellTripleCert3D}
    (ha : checkTriangleCellBatch T a = true) (hb : checkTriangleCellBatch T b = true) :
    checkTriangleCellBatch T (a ++ b) = true := by
  rw [checkTriangleCellBatch_eq_all] at ha hb ⊢
  rw [List.all_append, Bool.and_eq_true]
  exact ⟨ha, hb⟩

/-- Axis-aligned BSP coverage tree over `(m, c2, c3) ∈ [0, 1]³`. -/
inductive CubeCoverTree3D
  | leaf : Nat → CubeCoverTree3D
  | splitM : ℚ → CubeCoverTree3D → CubeCoverTree3D → CubeCoverTree3D
  | splitC2 : ℚ → CubeCoverTree3D → CubeCoverTree3D → CubeCoverTree3D
  | splitC3 : ℚ → CubeCoverTree3D → CubeCoverTree3D → CubeCoverTree3D
  deriving DecidableEq, Repr

def cubeCellContainsBoxB (C box : CubeCell3D) : Bool :=
  ratLeB C.mLo box.mLo && ratLeB box.mHi C.mHi &&
  ratLeB C.c2Lo box.c2Lo && ratLeB box.c2Hi C.c2Hi &&
  ratLeB C.c3Lo box.c3Lo && ratLeB box.c3Hi C.c3Hi

def checkCubeCoverTree3DB (cells : List CubeCell3D) (box : CubeCell3D) : CubeCoverTree3D → Bool
  | .leaf idx =>
    match cells[idx]? with
    | none => false
    | some C => cubeCellContainsBoxB C box
  | .splitM cut lo hi =>
    checkCubeCoverTree3DB cells { box with mHi := cut } lo &&
      checkCubeCoverTree3DB cells { box with mLo := cut } hi
  | .splitC2 cut lo hi =>
    checkCubeCoverTree3DB cells { box with c2Hi := cut } lo &&
      checkCubeCoverTree3DB cells { box with c2Lo := cut } hi
  | .splitC3 cut lo hi =>
    checkCubeCoverTree3DB cells { box with c3Hi := cut } lo &&
      checkCubeCoverTree3DB cells { box with c3Lo := cut } hi

theorem checkCubeCoverTree3DB_covers_box
    {cells : List CubeCell3D} {box : CubeCell3D} {tree : CubeCoverTree3D}
    (hcov : checkCubeCoverTree3DB cells box tree = true)
    {m c2 c3 : ℝ} (hbox : box.Contains m c2 c3) :
    ∃ C ∈ cells, C.Contains m c2 c3 := by
  induction tree generalizing box with
  | leaf idx =>
    unfold checkCubeCoverTree3DB at hcov
    cases hget : cells[idx]? with
    | none => rw [hget] at hcov; cases hcov
    | some C =>
      rw [hget] at hcov
      unfold cubeCellContainsBoxB at hcov
      simp only [Bool.and_eq_true, ratLeB_eq, decide_eq_true_eq] at hcov
      rcases hcov with ⟨⟨⟨⟨⟨hm0, hm1⟩, hc20⟩, hc21⟩, hc30⟩, hc31⟩
      rcases hbox with ⟨hbm0, hbm1, hbc20, hbc21, hbc30, hbc31⟩
      refine ⟨C, List.mem_of_getElem? hget, ?_⟩
      exact ⟨le_trans (by exact_mod_cast hm0) hbm0, le_trans hbm1 (by exact_mod_cast hm1),
             le_trans (by exact_mod_cast hc20) hbc20, le_trans hbc21 (by exact_mod_cast hc21),
             le_trans (by exact_mod_cast hc30) hbc30, le_trans hbc31 (by exact_mod_cast hc31)⟩
  | splitM cut lo hi ihLo ihHi =>
    unfold checkCubeCoverTree3DB at hcov
    rw [Bool.and_eq_true] at hcov
    rcases le_total m (cut : ℝ) with hle | hge
    · exact ihLo hcov.1 ⟨hbox.1, hle, hbox.2.2.1, hbox.2.2.2.1, hbox.2.2.2.2.1, hbox.2.2.2.2.2⟩
    · exact ihHi hcov.2 ⟨hge, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, hbox.2.2.2.2.1, hbox.2.2.2.2.2⟩
  | splitC2 cut lo hi ihLo ihHi =>
    unfold checkCubeCoverTree3DB at hcov
    rw [Bool.and_eq_true] at hcov
    rcases le_total c2 (cut : ℝ) with hle | hge
    · exact ihLo hcov.1 ⟨hbox.1, hbox.2.1, hbox.2.2.1, hle, hbox.2.2.2.2.1, hbox.2.2.2.2.2⟩
    · exact ihHi hcov.2 ⟨hbox.1, hbox.2.1, hge, hbox.2.2.2.1, hbox.2.2.2.2.1, hbox.2.2.2.2.2⟩
  | splitC3 cut lo hi ihLo ihHi =>
    unfold checkCubeCoverTree3DB at hcov
    rw [Bool.and_eq_true] at hcov
    rcases le_total c3 (cut : ℝ) with hle | hge
    · exact ihLo hcov.1 ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, hbox.2.2.2.2.1, hle⟩
    · exact ihHi hcov.2 ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, hge, hbox.2.2.2.2.2⟩

/-- Certified conclusion of `certified_triangle_of_batch` at a barycentric point `(x, y, w)`. -/
def TriangleCertified3D (T : TriangleSpec3D) (cts : List CellTripleCert3D)
    (x y w : ℝ) : Prop :=
  (1 < T.beta ∧ 0 < T.alZ.1 ∧ 0 ≤ T.alZ.2 ∧ 0 < T.alY.1 ∧ 0 ≤ T.alY.2 ∧
    0 < T.alX.1 ∧ 0 ≤ T.alX.2) ∧
  1 ≤ x ∧ x ≤ y ∧ y < w ∧
  w ≤ max (T.v0.2.2 : ℝ) (max (T.v1.2.2 : ℝ) (T.v2.2.2 : ℝ)) ∧
  x + y + w ≤
    max ((T.v0.1 : ℝ) + (T.v0.2.1 : ℝ) + (T.v0.2.2 : ℝ))
      (max ((T.v1.1 : ℝ) + (T.v1.2.1 : ℝ) + (T.v1.2.2 : ℝ))
           ((T.v2.1 : ℝ) + (T.v2.2.1 : ℝ) + (T.v2.2.2 : ℝ))) ∧
  ∀ (v : Fin 63 → ℝ) {m c2 c3 : ℝ},
    0 ≤ m → m ≤ 1 → 0 ≤ c2 → c2 ≤ 1 → 0 ≤ c3 → c3 ≤ 1 →
    ∃ C ∈ cts.map CellTripleCert3D.cell, C.Contains m c2 c3 ∧
      ¬ SatisfiesFull3DSystem T.beta T.alZ T.alY T.alX x y w C v

/-- Master proof-free `Bool` batch soundness theorem for a 2D triangle certificate batch. -/
theorem certified_triangle_of_batch
    {T : TriangleSpec3D} (hT : checkTriangleSpec3DB T = true)
    {cts : List CellTripleCert3D} {tree : CubeCoverTree3D}
    (hcov : checkCubeCoverTree3DB (cts.map CellTripleCert3D.cell) fullCubeDomain3D tree = true)
    (hbatch : checkTriangleCellBatch T cts = true)
    {θ0 θ1 θ2 : ℝ} (hθ0 : 0 ≤ θ0) (hθ1 : 0 ≤ θ1) (hθ2 : 0 ≤ θ2) (hθ : θ0 + θ1 + θ2 = 1) :
    TriangleCertified3D T cts
      (θ0 * (T.v0.1 : ℝ) + θ1 * (T.v1.1 : ℝ) + θ2 * (T.v2.1 : ℝ))
      (θ0 * (T.v0.2.1 : ℝ) + θ1 * (T.v1.2.1 : ℝ) + θ2 * (T.v2.2.1 : ℝ))
      (θ0 * (T.v0.2.2 : ℝ) + θ1 * (T.v1.2.2 : ℝ) + θ2 * (T.v2.2.2 : ℝ)) := by
  unfold checkTriangleSpec3DB at hT
  simp only [Bool.and_eq_true, ratLtB_eq, ratLeB_eq, decide_eq_true_eq,
    ratOfInt_one, ratOfInt_zero] at hT
  rcases hT with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbeta, hz0⟩, hz1⟩, hy0⟩, hy1⟩, hx0⟩, hx1⟩,
    hv0_1⟩, hv0_xy⟩, hv0_yw⟩, hv1_1⟩, hv1_xy⟩, hv1_yw⟩, hv2_1⟩, hv2_xy⟩, hv2_yw⟩
  have hr0_1 : (1 : ℝ) ≤ (T.v0.1 : ℝ) := by exact_mod_cast hv0_1
  have hr1_1 : (1 : ℝ) ≤ (T.v1.1 : ℝ) := by exact_mod_cast hv1_1
  have hr2_1 : (1 : ℝ) ≤ (T.v2.1 : ℝ) := by exact_mod_cast hv2_1
  have hr0_xy : (T.v0.1 : ℝ) ≤ (T.v0.2.1 : ℝ) := by exact_mod_cast hv0_xy
  have hr1_xy : (T.v1.1 : ℝ) ≤ (T.v1.2.1 : ℝ) := by exact_mod_cast hv1_xy
  have hr2_xy : (T.v2.1 : ℝ) ≤ (T.v2.2.1 : ℝ) := by exact_mod_cast hv2_xy
  have hr0_yw : (T.v0.2.1 : ℝ) < (T.v0.2.2 : ℝ) := by exact_mod_cast hv0_yw
  have hr1_yw : (T.v1.2.1 : ℝ) < (T.v1.2.2 : ℝ) := by exact_mod_cast hv1_yw
  have hr2_yw : (T.v2.2.1 : ℝ) < (T.v2.2.2 : ℝ) := by exact_mod_cast hv2_yw
  set xθ := θ0 * (T.v0.1 : ℝ) + θ1 * (T.v1.1 : ℝ) + θ2 * (T.v2.1 : ℝ)
  set yθ := θ0 * (T.v0.2.1 : ℝ) + θ1 * (T.v1.2.1 : ℝ) + θ2 * (T.v2.2.1 : ℝ)
  set wθ := θ0 * (T.v0.2.2 : ℝ) + θ1 * (T.v1.2.2 : ℝ) + θ2 * (T.v2.2.2 : ℝ)
  have hx_ge1 : 1 ≤ xθ := by
    have : 1 = θ0 * 1 + θ1 * 1 + θ2 * 1 := by linarith
    dsimp only [xθ]; nlinarith
  have hxy : xθ ≤ yθ := by dsimp only [xθ, yθ]; nlinarith
  have hyw : yθ < wθ := by
    set δ := min ((T.v0.2.2 : ℝ) - (T.v0.2.1 : ℝ))
      (min ((T.v1.2.2 : ℝ) - (T.v1.2.1 : ℝ)) ((T.v2.2.2 : ℝ) - (T.v2.2.1 : ℝ)))
    have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hd0 : δ ≤ (T.v0.2.2 : ℝ) - (T.v0.2.1 : ℝ) := min_le_left _ _
    have hd1 : δ ≤ (T.v1.2.2 : ℝ) - (T.v1.2.1 : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
    have hd2 : δ ≤ (T.v2.2.2 : ℝ) - (T.v2.2.1 : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
    have hdiff :
        wθ - yθ ≥ (θ0 + θ1 + θ2) * δ := by
      dsimp only [yθ, wθ]; nlinarith
    rw [hθ, one_mul] at hdiff
    linarith
  have hw_max : wθ ≤ max (T.v0.2.2 : ℝ) (max (T.v1.2.2 : ℝ) (T.v2.2.2 : ℝ)) := by
    set M := max (T.v0.2.2 : ℝ) (max (T.v1.2.2 : ℝ) (T.v2.2.2 : ℝ))
    have hm0 : (T.v0.2.2 : ℝ) ≤ M := le_max_left _ _
    have hm1 : (T.v1.2.2 : ℝ) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hm2 : (T.v2.2.2 : ℝ) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hM1 : (θ0 + θ1 + θ2) * M = M := by rw [hθ, one_mul]
    dsimp only [wθ]; nlinarith
  have hsum_max :
      xθ + yθ + wθ ≤
        max ((T.v0.1 : ℝ) + (T.v0.2.1 : ℝ) + (T.v0.2.2 : ℝ))
          (max ((T.v1.1 : ℝ) + (T.v1.2.1 : ℝ) + (T.v1.2.2 : ℝ))
               ((T.v2.1 : ℝ) + (T.v2.2.1 : ℝ) + (T.v2.2.2 : ℝ))) := by
    set M :=
      max ((T.v0.1 : ℝ) + (T.v0.2.1 : ℝ) + (T.v0.2.2 : ℝ))
        (max ((T.v1.1 : ℝ) + (T.v1.2.1 : ℝ) + (T.v1.2.2 : ℝ))
             ((T.v2.1 : ℝ) + (T.v2.2.1 : ℝ) + (T.v2.2.2 : ℝ)))
    have hm0 : (T.v0.1 : ℝ) + (T.v0.2.1 : ℝ) + (T.v0.2.2 : ℝ) ≤ M := le_max_left _ _
    have hm1 : (T.v1.1 : ℝ) + (T.v1.2.1 : ℝ) + (T.v1.2.2 : ℝ) ≤ M :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hm2 : (T.v2.1 : ℝ) + (T.v2.2.1 : ℝ) + (T.v2.2.2 : ℝ) ≤ M :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hM1 : (θ0 + θ1 + θ2) * M = M := by rw [hθ, one_mul]
    dsimp only [xθ, yθ, wθ]; nlinarith
  refine ⟨⟨hbeta, hz0, hz1, hy0, hy1, hx0, hx1⟩, hx_ge1, hxy, hyw, hw_max, hsum_max,
    fun v {m c2 c3} hm0 hm1 hc20 hc21 hc30 hc31 => ?_⟩
  have hbox : fullCubeDomain3D.Contains m c2 c3 := by
    unfold fullCubeDomain3D CubeCell3D.Contains
    norm_num
    exact ⟨hm0, hm1, hc20, hc21, hc30, hc31⟩
  obtain ⟨C, hC_mem, hC_cont⟩ := checkCubeCoverTree3DB_covers_box hcov hbox
  rw [checkTriangleCellBatch_eq_all, List.all_eq_true] at hbatch
  rw [List.mem_map] at hC_mem
  rcases hC_mem with ⟨ct, hct_mem, rfl⟩
  refine ⟨ct.cell, List.mem_map_of_mem hct_mem, hC_cont, ?_⟩
  exact checkTriangleTripleCert_unsat_on_triangle (hbatch ct hct_mem) hθ0 hθ1 hθ2 hθ v

/-! ### `O(n²)` Division-Free Upper/Lower Peeler Constructor `fastPDWitness` -/

def splitAtFast : Nat → List Int → List Int × List Int
  | 0, xs => ([], xs)
  | _ + 1, [] => ([], [])
  | k + 1, x :: xs =>
    let p := splitAtFast k xs
    (x :: p.1, p.2)

def zerosFast : Nat → List Int
  | 0 => []
  | k + 1 => Int.ofNat 0 :: zerosFast k

def buildSymRowsFast : Nat → List (List Int) → List Int → List (List Int)
  | 0, _, _ => []
  | k + 1, prevTails, flat =>
    let pref := prevTails.map (fun t => t.headD (Int.ofNat 0))
    let prevTails' := prevTails.map List.tail
    let p := splitAtFast (k + 1) flat
    (pref ++ p.1) :: buildSymRowsFast k (prevTails' ++ [p.1.tail]) p.2

def buildLowerRowsFast (take : Nat) : Nat → List Int → List (List Int)
  | 0, _ => []
  | rem + 1, flat =>
    let p := splitAtFast take flat
    (p.1 ++ zerosFast rem) :: buildLowerRowsFast (Nat.succ take) rem p.2

def fastPDWitness (n : Nat) (shift : Int) (upperM lowerL : List Int) : PDWitness :=
  { shift := shift
    mRows := buildSymRowsFast n [] upperM
    lRows := buildLowerRowsFast 1 n lowerL }

end TruthMines.ThreeDimDirichletEigenvalueRatios
