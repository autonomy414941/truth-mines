module

public import TruthMines.VanDerWaerdenSeventeen.Blocks

/-!
# Five-label cyclic blocks

The checker verifies disjointness and coverage of all five classes directly.
In particular it tests nonunit steps as well, even for the composite
periods 65 and 121. Any unassigned residues get label zero by default.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenFiveColours

open VanDerWaerdenSeventeen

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
def fourteen : ℕ → ℕ
  | 0 => mask [0, 1, 8, 15, 17, 20, 26, 30]
  | 1 => mask [2, 7, 12, 19, 22, 23, 25, 31]
  | 2 => mask [3, 4, 5, 6, 9, 13, 16, 21, 32]
  | 3 => mask [10, 14, 27, 28, 33, 35, 36, 38, 42]
  | 4 => mask [11, 18, 24, 29, 34, 37, 39, 40, 41]
  | _ => 0

theorem block_fourteen : Polychromatic 43 5 14 :=
  cyclicCheck_sound (w := fourteen) (by decide) (by decide) (by decide +kernel)

/-- Translate a transversal of the orbits of addition by 13 modulo 65. -/
def fifteen (c : ℕ) : ℕ :=
  mask ([26, 1, 41, 16, 56, 57, 58, 46, 34, 35, 36, 11, 51].map fun x => (x+13*c)%65)

theorem block_fifteen : Polychromatic 65 5 15 :=
  cyclicCheck_sound (w := fifteen) (by decide) (by decide) (by decide +kernel)

/-- Mark the `c`-th dilate of the chosen representatives. -/
def orbitRow (q g : ℕ) (reps : List ℕ) (c : ℕ) : ℕ :=
  mask (reps.map fun x => (g^c*x)%q)

theorem block_sixteen : Polychromatic 71 5 16 :=
  cyclicCheck_sound (w := orbitRow 71 5
    [5, 50, 15, 6, 33, 16, 11, 13, 66, 19, 34, 47, 27, 67])
    (by decide) (by decide) (by decide +kernel)

theorem block_seventeen : Polychromatic 121 5 17 :=
  cyclicCheck_sound (w := orbitRow 121 3
    [3, 18, 82, 5, 21, 43, 30, 33, 109, 69, 46, 87,
     56, 110, 70, 49, 37, 71, 73, 53, 94, 65, 80, 79])
    (by decide) (by decide) (by decide +kernel)

end TruthMines.VanDerWaerdenFiveColours
