module

public import TruthMines.Results.TriangularPacking.Products
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularPacking

/-!
## Cyclic sum construction and two-letter extension

At width `8*t+1` the three shifts 1, 2 and 4 encode the bits
in the sum of the letters. After adjoining a pair, partition
by the positions in the new pair and use the same construction
in the remaining dimensions.
-/

abbrev RingPart (t : ℕ) := ZMod (8*t+1)
abbrev Extended (t : ℕ) := RingPart t ⊕ Bool

variable {t : ℕ}

private theorem cast_unique {a b : ℕ} (ha : a < 8*t+1) (hb : b < 8*t+1)
    (h : (a : RingPart t) = b) : a = b := by
  have p := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at p

private theorem bit_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

private def cube (p : RingPart t × RingPart t × Fin t) : Box (RingPart t) :=
  ⟨fun a => p.1 + (a.toNat : RingPart t),
   fun b => p.2.1 + ↑(2*b.toNat),
   fun c => ↑(8*p.2.2.val + 4*c.toNat) - (p.1 + p.2.1)⟩

private theorem cube_sum (p : RingPart t × RingPart t × Fin t) (a b c : Bool) :
    (cube p).x a + (cube p).y b + (cube p).z c =
      ↑(8*p.2.2.val + 4*c.toNat + 2*b.toNat + a.toNat) := by
  simp only [cube, Nat.cast_add]
  ring

theorem cyclic (t : ℕ) :
    Fits (fun _ _ _ : RingPart t => True) ((8*t+1)*((8*t+1)*t)) := by
  refine ⟨RingPart t × RingPart t × Fin t, inferInstance, cube,
    by simp [RingPart, ZMod.card], ?_, fun _ _ _ _ => trivial⟩
  rintro ⟨x, y, i⟩ ⟨x', y', j⟩ a b c d e f hx hy hz
  have h := (cube_sum (x, y, i) a b c).symm.trans
    ((congrArg₂ (· + ·) (congrArg₂ (· + ·) hx hy) hz).trans (cube_sum (x', y', j) d e f))
  have p := a.toNat_le
  have q := b.toNat_le
  have r := c.toNat_le
  have p' := d.toNat_le
  have q' := e.toNat_le
  have r' := f.toNat_le
  have he := cast_unique (t := t) (a := 8*i.val + 4*c.toNat + 2*b.toNat + a.toNat)
    (b := 8*j.val + 4*f.toNat + 2*e.toNat + d.toNat) (by omega) (by omega) h
  obtain rfl : i = j := by omega
  obtain rfl : a = d := bit_inj (by omega)
  obtain rfl : b = e := bit_inj (by omega)
  obtain rfl : c = f := bit_inj (by omega)
  simp only [cube, add_left_inj] at hx hy
  subst x' y'
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem reach1 (t : ℕ) : Feasible (8*t+1) (bound (8*t+1)) := by
  have a : (8*t+1) / 2 = 4*t := by omega
  unfold bound
  rw [a, show (8*t+1)*(4*t) = (8*t+1)*(2*t)*2 by ring, Nat.mul_div_cancel _ (by decide),
    show (8*t+1)*((8*t+1)*(2*t)) = (8*t+1)*((8*t+1)*t)*2 by ring,
    Nat.mul_div_cancel _ (by decide)]
  exact (cyclic t).full (ZMod.card _)

private def pattern (t : ℕ) (a b c : Bool) (x y z : Extended t) :=
  x.isRight = a ∧ y.isRight = b ∧ z.isRight = c

private theorem cycle_pattern {a b c : Bool} {m : ℕ} (h : Fits (pattern t a b c) m) :
    Fits (pattern t c a b) m :=
  h.rotate.mono (fun _ _ _ p => ⟨p.2.2, p.1, p.2.1⟩)

private def square (p : RingPart t × Fin (2*t)) : Box (Extended t) :=
  ⟨fun a => .inl (p.1 + (a.toNat : RingPart t)),
   fun b => .inl (↑(4*p.2.val + 2*b.toNat) - p.1), fun c => .inr c⟩

private theorem squares (t : ℕ) :
    Fits (pattern t false false true) ((8*t+1)*(2*t)) := by
  refine ⟨RingPart t × Fin (2*t), inferInstance, square,
    by simp [RingPart, ZMod.card], ?_, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  rintro ⟨x, i⟩ ⟨y, j⟩ a b c d e f hx hy hz
  simp only [square, Sum.inl.injEq, Sum.inr.injEq] at hx hy hz
  have p := a.toNat_le
  have q := b.toNat_le
  have p' := d.toNat_le
  have q' := e.toNat_le
  have he : 4*i.val + 2*b.toNat + a.toNat = 4*j.val + 2*e.toNat + d.toNat := by
    apply cast_unique (t := t) (by omega) (by omega)
    rw [Nat.cast_add, Nat.cast_add (4*j.val + _)]
    calc
      _ = (x + ↑a.toNat) + (↑(4*i.val + 2*b.toNat) - x) := by ring
      _ = (y + ↑d.toNat) + (↑(4*j.val + 2*e.toNat) - y) := congrArg₂ _ hx hy
      _ = _ := by ring
  obtain rfl : i = j := by omega
  obtain rfl : a = d := bit_inj (by omega)
  obtain rfl : b = e := bit_inj (by omega)
  obtain rfl := add_right_cancel hx
  exact ⟨rfl, rfl, rfl, hz⟩

private def newPair (t : ℕ) (p : Unit × Bool) : Extended t := .inr p.2

private theorem newPair_inj (t : ℕ) : Function.Injective (newPair t) :=
  fun _ _ h => Prod.ext (Subsingleton.elim ..) (Sum.inr.inj h)

private theorem lines (t : ℕ) : Fits (pattern t false true true) (4*t) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (4*t) × Bool) (β := RingPart t) (by simp [RingPart, ZMod.card]; omega)
  have g : Function.Injective (fun p => (Sum.inl (f p) : Extended t)) :=
    fun _ _ h => f.injective (Sum.inl.inj h)
  simpa using bricks (P := pattern t false true true) g (newPair_inj t) (newPair_inj t)
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩)

private def sizes (t : ℕ) : Bool × Bool × Bool → ℕ
  | (false, false, false) => (8*t+1)*((8*t+1)*t)
  | (false, false, true) | (false, true, false) | (true, false, false) => (8*t+1)*(2*t)
  | (true, true, true) => 1
  | _ => 4*t

private theorem pieces (t : ℕ) (p : Bool × Bool × Bool) :
    Fits (pattern t p.1 p.2.1 p.2.2) (sizes t p) := by
  rcases p with ⟨_|_, _|_, _|_⟩
  · have g : Function.Injective (fun a : RingPart t => (Sum.inl a : Extended t)) :=
      fun _ _ h => Sum.inl.inj h
    exact (cyclic t).map g g g (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩)
  · exact squares t
  · exact cycle_pattern (cycle_pattern (squares t))
  · exact lines t
  · exact cycle_pattern (squares t)
  · exact cycle_pattern (lines t)
  · exact cycle_pattern (cycle_pattern (lines t))
  · simpa [sizes] using bricks (P := pattern t true true true) (newPair_inj t)
      (newPair_inj t) (newPair_inj t) (fun _ _ _ => ⟨rfl, rfl, rfl⟩)

theorem reach3 (t : ℕ) : Feasible (8*t+3) (bound (8*t+3)) := by
  have h := Fits.family univ (fun p : Bool × Bool × Bool => pattern t p.1 p.2.1 p.2.2)
    (sizes t) (fun p _ => pieces t p) (by
      rintro ⟨a, b, c⟩ _ ⟨d, e, f⟩ _ x y z ⟨ha, hb, hc⟩ ⟨hd, he, hf⟩
      exact Prod.ext (ha.symm.trans hd) (Prod.ext (hb.symm.trans he) (hc.symm.trans hf)))
  have a : (8*t+3) / 2 = 4*t+1 := by omega
  have b : (8*t+3)*(4*t+1)/2 = 16*t^2+10*t+1 := by
    rw [show (8*t+3)*(4*t+1) = 2*(16*t^2+10*t+1)+1 by ring]
    omega
  have c : (8*t+3)*(16*t^2+10*t+1) = 2*(∑ p, sizes t p)+1 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, sizes]
    ring
  unfold bound
  rw [a, b, c, show (2*(∑ p, sizes t p)+1) / 2 = ∑ p, sizes t p by omega]
  exact h.full (by simp [Extended, RingPart, ZMod.card])

end TruthMines.Results.TriangularPacking
