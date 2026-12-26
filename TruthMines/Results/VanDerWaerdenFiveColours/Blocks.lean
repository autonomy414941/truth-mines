module

public import TruthMines.Core.Combinatorics.VanDerWaerden.Palette

/-!
# Five-label cyclic blocks

The checker verifies disjointness and coverage of all five classes directly.
In particular it tests nonunit steps as well, including for the composite
period 65. Any unassigned residues get label zero by default.
-/

@[expose] public section

namespace TruthMines.Results.VanDerWaerdenFiveColours

open TruthMines.Core.Combinatorics.VanDerWaerden

/-- Check each nonzero step, testing all starting points in parallel. -/
def cyclicCheck (q h k : ℕ) (w : ℕ → ℕ) : Bool :=
  allBelow (fun c =>
    allBelow (fun j => (w c &&& w j) == 0) c &&
    allBelow (fun d => d == 0 ||
      (stepHits q d (fun _ => w c) k &&& low q) == low q) q) h

theorem cyclicCheck_sound {q h k : ℕ} {w : ℕ → ℕ} (hq : 0 < q) (hh : 0 < h)
    (ok : cyclicCheck q h k w = true) : Polychromatic q h k := by
  unfold cyclicCheck at ok
  have row := fun c (hc : c < h) => allBelow_spec ok hc
  simp only [Bool.and_eq_true] at row
  have unique := unique_of_disjoint (w := w) (h := h) (fun c hc => (row c hc).1)
  refine ⟨fun a => label h hh w (a%q), fun a => by simp only [Nat.mod_mod], ?_⟩
  intro a d hd c
  have test := allBelow_spec (row c c.isLt).2 (Nat.mod_lt d hq)
  simp only [Bool.or_eq_true, beq_iff_eq, hd, false_or] at test
  have hit := congrArg (fun v : ℕ => v.testBit (a%q)) test
  simp only [Nat.testBit_and, bit_low, decide_eq_true (Nat.mod_lt a hq), Bool.and_true] at hit
  obtain ⟨i, hi, bit⟩ := stepHits_spec (Nat.mod_lt a hq) hit
  rw [Nat.mod_add_mod, ← Nat.add_mod_mod a, Nat.mul_mod_mod, Nat.add_mod_mod] at bit
  exact ⟨i, hi, Fin.ext (label_of_bit unique hh c.isLt bit)⟩

def mask (xs : List ℕ) : ℕ := xs.foldl (fun w x => w ||| (1 <<< x)) 0

/-- A partition found by enumerating hitting sets up to affine symmetry
and looking for disjoint copies. -/
def masks14 : ℕ → ℕ
  | 0 => mask [0, 1, 8, 15, 17, 20, 26, 30]
  | 1 => mask [2, 7, 12, 19, 22, 23, 25, 31]
  | 2 => mask [3, 4, 5, 6, 9, 13, 16, 21, 32]
  | 3 => mask [10, 14, 27, 28, 33, 35, 36, 38, 42]
  | 4 => mask [11, 18, 24, 29, 34, 37, 39, 40, 41]
  | _ => 0

theorem block_14 : Polychromatic 43 5 14 :=
  cyclicCheck_sound (w := masks14) (by decide) (by decide) (by decide +kernel)

/-- Translate a transversal of the orbits of addition by 13 modulo 65. -/
def masks15 (c : ℕ) : ℕ :=
  mask ([26, 1, 41, 16, 56, 57, 58, 46, 34, 35, 36, 11, 51].map fun x => (x+13*c)%65)

theorem block_15 : Polychromatic 65 5 15 :=
  cyclicCheck_sound (w := masks15) (by decide) (by decide) (by decide +kernel)

/-- Five disjoint hitting sets modulo 79 for 16-term progressions, packed
from three affine images of sampled hitting sets and backtracking on the
remaining residues. -/
def masks16 : ℕ → ℕ
  | 0 => 0x4d10200080c28000843
  | 1 => 0x2004008ac00112640210
  | 2 => 0x5a000400122040898084
  | 3 => 0x2a8841214081026008
  | 4 => 0x1007134049204101520
  | _ => 0

theorem block_16 : Polychromatic 79 5 16 :=
  cyclicCheck_sound (w := masks16) (by decide) (by decide) (by decide +kernel)

/-- Five disjoint hitting sets modulo 139 for 17-term progressions, packed
from orbits of the multiplicative subgroup of order 3 on nonzero residues. -/
def masks17 : ℕ → ℕ
  | 0 => 0x300de50041080802204402241004800902
  | 1 => 0x400901202aa0610010200300800085b00c4
  | 2 => 0x2040008210020c0048888c413c50000d020
  | 3 => 0xc0220058148125d0110000c00a51000200
  | 4 => 0x10b400084005002284433090020a2242419
  | _ => 0

theorem block_17 : Polychromatic 139 5 17 :=
  cyclicCheck_sound (w := masks17) (by decide) (by decide) (by decide +kernel)

end TruthMines.Results.VanDerWaerdenFiveColours
