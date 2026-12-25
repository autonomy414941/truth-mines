module

public import TruthMines.Results.Martin.Tree
public import TruthMines.Results.Martin.Machines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Three signal comparisons on a free Bernoulli coordinate -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


def height (g : Γ) : ℤ :=
  Multiplicative.toAdd (FreeGroup.lift (fun _ : Alphabet => Multiplicative.ofAdd (1:ℤ)) g)

theorem height_succ (s : ℕ) (g : Γ) : height (letter s * g) = 1 + height g := by
  simp [height,letter]

@[simp] theorem height_one : height 1 = 0 := by simp [height]

def Signal (x y : X) (u : Stream) :=
  ∀ n : ℕ, 0 ≤ height (idx n) → x none n + y none n = u (height (idx n)).toNat

variable {x y : X} {u : Stream}

theorem Signal.first (h : Signal x y u) : x none 0 + y none 0 = u 0 := by
  simpa using h 0 (by simp)

theorem Signal.child {k : ℕ} (h : Signal x y u) (s : Path k) :
    Signal (child k s x) (child k s y) (dropBit u) := by
  intro n hn
  have he : height (idx (left (letter s) n)) = 1 + height (idx n) := by
    rw [idx_left,height_succ]
  have hh := h (left (letter s) n) (by omega)
  rw [show (height (idx (left (letter s) n))).toNat =
    (height (idx n)).toNat+1 by omega] at hh
  exact hh

def extra (r : Row) : Γ := FreeGroup.of (Sum.inr r)
def pattern (u : Stream) : X := fun j n => if j = none then u (height (idx n)).toNat else 0
def auxShift (r : Row) := relabel (fun i => if i = none then Equiv.refl ℕ else left (extra r))
def compareAt (b : X) (r : Row) (x : X) := auxShift r x + pattern (b r)

theorem compare_law (b : X) (r : Row) : MeasurePreserving (compareAt b r) fair fair :=
  (measurePreserving_add_right fair (pattern (b r))).comp
    (relabel_law (fun i => if i = none then Equiv.refl ℕ else left (extra r)))

theorem signal_compare (b : X) (r : Row) (x : X) :
    Signal x (compareAt b r x) (b r) := by
  intro n _
  simp [compareAt,auxShift,relabel,pattern,← add_assoc,CharTwo.add_self_eq_zero]

end TruthMines.Results.Martin
