-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Tags
public import Mathlib.Data.Nat.Pairing

/-!
# A presentation of length-bounded many-one reductions

The initial family of maps is arbitrary and countable. The grammar closes
it under fixed syntactic operations on the tagged complete languages. No
Boolean closure property of any semantic language class is assumed.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle
open Rates

structure Seeds where
  run : ℕ → Key → Key
  size : ℕ → Seq
  poly : ∀ e, Poly (size e)
  bound : ∀ e x, (run e x).1 ≤ size e x.1

inductive MapExpr where
  | basic (e : ℕ)
  | ident
  | empty
  | cell (z : MapExpr) (b : Bool)
  | gate (f : Bool) (a b c d : MapExpr)

namespace MapExpr

/-- Store a height as well as the tree so decoding is total even on
malformed input. The diagonal uses the enumeration on all naturals. -/
def depth : MapExpr → ℕ
  | .basic _ | .ident | .empty => 1
  | .cell z _ => depth z + 1
  | .gate _ a b c d => depth a + depth b + depth c + depth d + 1

def code : MapExpr → ℕ
  | .basic e => Nat.pair 0 e
  | .ident => Nat.pair 1 0
  | .empty => Nat.pair 2 0
  | .cell z b => Nat.pair 3 (Nat.pair b.toNat (code z))
  | .gate f a b c d => Nat.pair 4 (Nat.pair f.toNat
    (Nat.pair (code a) (Nat.pair (code b) (Nat.pair (code c) (code d)))))

def parse : ℕ → ℕ → MapExpr
  | 0, _ => .ident
  | k+1, i =>
    let z := Nat.unpair i
    let v := Nat.unpair z.2
    match z.1 with
    | 0 => .basic z.2
    | 1 => .ident
    | 2 => .empty
    | 3 => .cell (parse k v.2) (decide (v.1 = 1))
    | _ =>
      let a := Nat.unpair v.2
      let b := Nat.unpair a.2
      let c := Nat.unpair b.2
      .gate (decide (v.1 = 1)) (parse k a.1) (parse k b.1) (parse k c.1) (parse k c.2)

lemma parse_code (e : MapExpr) {k : ℕ} (hk : e.depth ≤ k) : parse k e.code = e := by
  induction e generalizing k with
  | basic e | ident | empty =>
    cases k <;> simp [depth,code,parse] at *
  | cell z b ih =>
    cases k with
    | zero => simp [depth] at hk
    | succ k =>
      simp only [depth] at hk
      cases b <;> simp [parse,code,ih (k := k) (by omega)]
  | gate f a b c d ha hb hc hd =>
    cases k with
    | zero => simp [depth] at hk
    | succ k =>
      simp only [depth] at hk
      cases f <;> simp [parse,code,ha (k := k) (by omega),hb (k := k) (by omega),
        hc (k := k) (by omega),hd (k := k) (by omega)]

def encode (e : MapExpr) := Nat.pair e.depth e.code
def enum (i : ℕ) := parse (Nat.unpair i).1 (Nat.unpair i).2

@[simp] lemma enum_encode (e : MapExpr) : enum e.encode = e := by
  simp [enum,encode,parse_code]

variable (F : Seeds)

def apply : MapExpr → Key → Key
  | .basic e => F.run e
  | .ident => id
  | .empty => fun _ ↦ Request.empty.encode
  | .cell z b => fun x ↦ (Request.cell (apply z x) b).encode
  | .gate f a b c d => fun x ↦
    (Command.gate f (apply a x) (apply b x) (apply c x) (apply d x)).encode

def clock : MapExpr → Seq
  | .basic e => F.size e
  | .ident => fun n ↦ n
  | .empty => fun _ ↦ 0
  | .cell z _ => fun n ↦ 2*clock z n+1+pad (clock z n)+3
  | .gate _ a b c d => fun n ↦ 2*clock a n+2*clock b n+2*clock c n+clock d n+5

lemma polynomial (e : MapExpr) : Poly (clock F e) := by
  induction e with
  | basic i => exact F.poly i
  | ident => exact Poly.id
  | empty => exact Poly.const 0
  | cell _ _ h =>
    exact ((((Poly.const 2).mul h).add (.const 1)).add ((h.add (.const 10)).pow 2)).add (.const 3)
  | gate _ _ _ _ _ ha hb hc hd =>
    have h2 := Poly.const 2
    exact ((((h2.mul ha).add (h2.mul hb)).add (h2.mul hc)).add hd).add (.const 5)

lemma bound (e : MapExpr) (x : Key) : (apply F e x).1 ≤ clock F e x.1 := by
  induction e with
  | basic i => exact F.bound i x
  | ident => exact le_rfl
  | empty => exact le_rfl
  | cell _ _ h =>
    simp only [apply,Request.cell_length,clock,pad]
    have hp := Nat.pow_le_pow_left (Nat.add_le_add_right h 10) 2
    omega
  | gate _ _ _ _ _ ha hb hc hd =>
    simp only [apply,Command.gate_length,clock]
    omega

end MapExpr
end TruthMines.BooleanOracle.Oracle
