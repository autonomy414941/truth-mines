module

public import TruthMines.VanDerWaerdenSeventeen.Windows
public meta import Lean.Elab.Term

/-!
# Packed window certificates for length seventeen

Row `c` marks the powers `u^(c+j*h)` modulo `p`. For the length-seventeen
inputs below, `u = 2`. The two-label case here stores the first row and
recovers the other by complementation away from zero.

The generator supplies only natural number literals. The proofs check the
properties of the resulting bit sets directly by kernel reduction. Packing
in chunks avoids copying a multi-million-bit number for each bit set.
-/

namespace TruthMines.VanDerWaerdenSeventeen

public meta def residueRow (p h c : Nat) (u : Nat := 2) : Nat := Id.run do
  let mut chunks := Array.replicate ((p+511)/512) (0 : Nat)
  let mut x := u^c%p
  let step := u^h
  for _ in [:(p-1)/h] do
    let j := x / 512
    let v := chunks[j]!
    chunks := chunks.set! j (v ||| (1 <<< (x%512)))
    x := x*step%p
  let mut w := 0
  for v in chunks.reverse do
    w := (w <<< 512) ||| v
  return w

@[expose] public section

/- Suppress code generation for the large integer. Kernel reduction still
checks the literal in `binary_windows`. -/
noncomputable def squares : Nat := by_elab return Lean.mkRawNatLit (residueRow 2899861 2 0)

noncomputable def binary (c : Nat) : Nat :=
  if c = 0 then squares else squares ^^^ (low 2899861 - 1)

theorem binary_windows : Windows 2899861 2 1 binary :=
  check_sound (n := 22) (by decide) (by decide +kernel)

def cubic : Nat → Nat
  | 0 => by_elab return Lean.mkRawNatLit (residueRow 5557 3 0)
  | 1 => by_elab return Lean.mkRawNatLit (residueRow 5557 3 1)
  | 2 => by_elab return Lean.mkRawNatLit (residueRow 5557 3 2)
  | _ => 0

theorem cubic_windows : Windows 5557 3 3 cubic :=
  check_sound (n := 13) (by decide) (by decide +kernel)

def quartic : Nat → Nat
  | 0 => by_elab return Lean.mkRawNatLit (residueRow 1301 4 0)
  | 1 => by_elab return Lean.mkRawNatLit (residueRow 1301 4 1)
  | 2 => by_elab return Lean.mkRawNatLit (residueRow 1301 4 2)
  | 3 => by_elab return Lean.mkRawNatLit (residueRow 1301 4 3)
  | _ => 0

theorem quartic_windows : Windows 1301 4 1 quartic :=
  check_sound (n := 11) (by decide) (by decide +kernel)

def quintic : Nat → Nat
  | 0 => by_elab return Lean.mkRawNatLit (residueRow 61 5 0)
  | 1 => by_elab return Lean.mkRawNatLit (residueRow 61 5 1)
  | 2 => by_elab return Lean.mkRawNatLit (residueRow 61 5 2)
  | 3 => by_elab return Lean.mkRawNatLit (residueRow 61 5 3)
  | 4 => by_elab return Lean.mkRawNatLit (residueRow 61 5 4)
  | _ => 0

theorem quintic_windows : Windows 61 5 1 quintic :=
  check_sound (n := 6) (by decide) (by decide +kernel)

end

end TruthMines.VanDerWaerdenSeventeen
