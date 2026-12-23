module

public import TruthMines.Core.Complexity.ArithmeticCircuit.WallaceProduct.Numerical

/-!
# Physical carry-save cells on the existing gate array

A row supplies a bit wire at every position and carries the original
numerical meaning of each wire. Groups of three rows use the same
XOR/AND gates and ports as the already verified parallel adder.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.WallaceProduct
open Brent BinaryAddition

variable {n m w t u : ℕ} {D : ADag n m}

abbrev zeroMeaning (n : ℕ) : Meaning n := fun _ _ => false

structure Row {n m : ℕ} (D : ADag n m) (w t : ℕ) where
  digits : Fin w → Meaning n
  wire : ∀ i, Signal D (digits i) t

def Row.value (A : Row D w t) (x y : BitVec n) : ℕ :=
  weight (fun i => A.digits i x y)

def Row.keep (A : Row D w t) (E : Builder D) : Row E.dag w t :=
  ⟨A.digits,fun i => (A.wire i).keep E⟩

def Row.later (A : Row D w t) (h : t≤u) : Row D w u :=
  ⟨A.digits,fun i => (A.wire i).later h⟩

def Row.zeros (z : Signal D (zeroMeaning n) t) : Row D w t :=
  ⟨fun _ => zeroMeaning n,fun _ => z⟩

@[simp] theorem Row.value_keep (A : Row D w t) (E : Builder D) (x y : BitVec n) :
    (A.keep E).value x y=A.value x y := rfl

@[simp] theorem Row.value_later (A : Row D w t) (h : t≤u) (x y : BitVec n) :
    (A.later h).value x y=A.value x y := rfl

@[simp] theorem Row.value_zeros (z : Signal D (zeroMeaning n) t) (x y : BitVec n) :
    (Row.zeros (w:=w) z).value x y=0 := by simp [Row.value,Row.zeros,zeroMeaning,weight]

/-- Wiring for the carry shift. Its new least-significant coordinate
uses the existing known zero; no gate is allocated by the shift. -/
def Row.shift (A : Row D w t) (z : Signal D (zeroMeaning n) t) : Row D w t := by
  refine ⟨fun i x y => shiftCarry (fun j => A.digits j x y) i,?_⟩
  intro i
  cases w with
  | zero => exact i.elim0
  | succ w =>
    induction i using Fin.cases with
    | zero => exact z
    | succ j => exact A.wire j.castSucc

private theorem xorAt {f g : Meaning n} (a : Signal D f t) (b : Signal D g t) :
    ∃ E : Expansion D 1 (t+1),
      Nonempty (Signal E.dag (fun x y => f x y ^^ g x y) (t+1)) := by
  obtain ⟨E,⟨v⟩⟩ := xorGate a b
  exact ⟨E.relax le_rfl (by omega),⟨v.later (by omega)⟩⟩

private theorem andAt {f g : Meaning n} (a : Signal D f t) (b : Signal D g t) :
    ∃ E : Expansion D 1 (t+1),
      Nonempty (Signal E.dag (fun x y => f x y && g x y) (t+1)) := by
  obtain ⟨E,⟨v⟩⟩ := andGate a b
  exact ⟨E.relax le_rfl (by omega),⟨v.later (by omega)⟩⟩

/-- One genuine cell has five actual gates and three physical layers.
The first XOR feeds both of its outputs. -/
theorem cell {a b c : Meaning n} (A : Signal D a t) (B : Signal D b t) (C : Signal D c t) :
    ∃ E : Expansion D 5 (t+3), Nonempty
      (Signal E.dag (fun x y => loBit (a x y) (b x y) (c x y)) (t+3) ×
       Signal E.dag (fun x y => hiBit (a x y) (b x y) (c x y)) (t+3)) := by
  obtain ⟨E,⟨p⟩⟩ := xorAt A B
  obtain ⟨F,⟨g⟩⟩ := andAt (A.keep E.toBuilder) (B.keep E.toBuilder)
  let P := E.follow F
  let q := (C.keep P.toBuilder).later (u:=t+1) (by omega)
  obtain ⟨G,⟨lo⟩⟩ := xorAt (p.keep F.toBuilder) q
  obtain ⟨H,⟨cross⟩⟩ := andAt ((p.keep F.toBuilder).keep G.toBuilder) (q.keep G.toBuilder)
  obtain ⟨I,⟨hi⟩⟩ := xorAt
    ((g.keep (G.follow H).toBuilder).later (u:=t+1+1) (by omega)) cross
  let Big := (((P.follow G).follow H).follow I).relax (w':=5) (by decide) (t':=t+3) (by omega)
  refine ⟨Big,⟨?_,?_⟩⟩
  · change Signal I.dag _ (t+3)
    exact (lo.keep (H.follow I).toBuilder).later (by omega)
  · change Signal I.dag _ (t+3)
    exact hi

private structure Columns (A B C : Row D w t) (k : ℕ) where
  ext : Expansion D (5*k) (t+3)
  low (i : Fin w) (h : i.val<k) :
    Signal ext.dag (fun x y => loBit (A.digits i x y) (B.digits i x y) (C.digits i x y)) (t+3)
  high (i : Fin w) (h : i.val<k) :
    Signal ext.dag (fun x y => hiBit (A.digits i x y) (B.digits i x y) (C.digits i x y)) (t+3)

private theorem columns (A B C : Row D w t) (k : ℕ) (hk : k≤w) :
    Nonempty (Columns A B C k) := by
  induction k with
  | zero =>
    exact ⟨⟨(Expansion.ident D).relax le_rfl (Nat.zero_le _),fun i h => False.elim (by omega),
      fun i h => False.elim (by omega)⟩⟩
  | succ k ih =>
    obtain ⟨P⟩ := ih (by omega)
    let j : Fin w := ⟨k,by omega⟩
    obtain ⟨F,⟨lo,hi⟩⟩ := cell ((A.wire j).keep P.ext.toBuilder)
      ((B.wire j).keep P.ext.toBuilder) ((C.wire j).keep P.ext.toBuilder)
    let E := (P.ext.follow F).relax (w':=5*(k+1)) (by omega) (t':=t+3) (by omega)
    refine ⟨⟨E,?_,?_⟩⟩
    · intro i h
      by_cases e : i.val<k
      · exact (P.low i e).keep F.toBuilder
      · have eq : i=j := Fin.ext (by dsimp [j]; omega)
        subst i; exact lo
    · intro i h
      by_cases e : i.val<k
      · exact (P.high i e).keep F.toBuilder
      · have eq : i=j := Fin.ext (by dsimp [j]; omega)
        subst i; exact hi

/-- Compress a supplied triple on one real array. The output rows
preserve the exact sum whenever the incoming triple fits the row width. -/
theorem compressRows (hw : 0<w) (z : Signal D (zeroMeaning n) t) (A B C : Row D w t) :
    ∃ (E : Expansion D (5*w) (t+3)) (L H : Row E.dag w (t+3)),
      ∀ x y, A.value x y+B.value x y+C.value x y<2^w →
        L.value x y+H.value x y=A.value x y+B.value x y+C.value x y := by
  obtain ⟨P⟩ := columns A B C w le_rfl
  let L : Row P.ext.dag w (t+3) := ⟨_,fun i => P.low i i.isLt⟩
  let H : Row P.ext.dag w (t+3) := ⟨_,fun i => P.high i i.isLt⟩
  let H' := H.shift ((z.keep P.ext.toBuilder).later (by omega : t≤t+3))
  exact ⟨P.ext,L,H',fun x y => compress_in_range hw (fun i => A.digits i x y)
    (fun i => B.digits i x y) (fun i => C.digits i x y)⟩

end TruthMines.Core.Complexity.DivisionFree.WallaceProduct
