import TruthMines.FanSubfieldObstruction.GlynnPackedMatrices

namespace TruthMines.FanSubfieldObstruction.GlynnFast

open GlynnPacked

def radix : Nat := 4096^77


def bitsWord (width : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => bitsWord width f n + (f n <<< (width*n))

def planeWord (v : Planes 77) : Nat :=
  bitsWord 12 (fun j => if v.1.toNat.testBit j then 1 else if v.2.toNat.testBit j then 2 else 0) 77

def encode (v : Row 77) : Nat := planeWord v.1 + radix * planeWord v.2


def coeff (d : Nat) : F9 := ⟨(d % 3 : Nat), (d / 3 % 3 : Nat)⟩


def entry (c j : Nat) := (c >>> (4*j)) % 16

def mulWord (d x : Nat) :=
  (d%3)*x + (d/3%3)*(2*(x/radix) + radix*(x%radix))


def product (c : Nat) (M : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let d := entry c n
    if d = 0 then product c M n else product c M n + mulWord d (M n)


def lane (x j : Nat) := (x >>> (12*j)) % 4096


def small (x : Nat) := bitsWord 2 (fun j => (lane x j) % 3) 77


def compressed (x : Nat) := (small (x%radix), small (x/radix))


def checkRow (n c : Nat) (M : Nat → Nat) (d y : Nat) : Prop :=
  compressed (product c M n) = compressed (mulWord d y)


instance (n c : Nat) (M : Nat → Nat) (d y : Nat) : Decidable (checkRow n c M d y) :=
  inferInstanceAs (Decidable (_ = _))


def unitWord (j : Fin 77) : Nat := 1 <<< (12*j.val)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unitWord_eq_encode : ∀ j : Fin 77,
    unitWord j = encode (GlynnBoundary.packedUnit j) := by
  decide +kernel

end TruthMines.FanSubfieldObstruction.GlynnFast
