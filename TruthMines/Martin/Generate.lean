module

public import TruthMines.Martin.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # From low shifts to all shear and translation masks -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin

variable {n : ℕ}


def src (b : Bool) (x : Word n) : Word n := if b then x else unitWord n 0
def source (b : Bool) (x : Stream) : Stream := if b then x else monomial 0

def test (i j : Row) (b : Bool) (r : Fin 5) : Block n → Block n :=
  rowOp i j (fun x => lag r.val (src b x))

/-- Each generator is a computable involution for distinct i,j. At coefficient k it
only reads bits through k. -/
def gen (i j : Row) (b : Bool) (r : Fin 5) : X → X :=
  rowOp i j (fun x => shift r.val (source b x))

def mask (i j : Row) (b : Bool) (a : Word n) : Block n → Block n :=
  rowOp i j (fun x => conv a (src b x))

def changeRow (i j : Row) (b : Bool) (a : Stream) : X → X :=
  rowOp i j (fun x => mult a (source b x))

theorem cut_source (n : ℕ) (b : Bool) (x : Stream) :
    cut n (source b x) = src b (cut n x) := by cases b <;> rfl

theorem trunc_gen (n : ℕ) (i j : Row) (b : Bool) (r : Fin 5) (x : X) :
    trunc n (gen i j b r x) = test i j b r (trunc n x) :=
  trunc_row _ _ _ (fun u => by rw [cut_shift, cut_source]) x

theorem trunc_change (n : ℕ) (i j : Row) (b : Bool) (a : Stream) (x : X) :
    trunc n (changeRow i j b a x) = mask i j b (cut n a) (trunc n x) :=
  trunc_row _ _ _ (fun u => by rw [cut_mult, cut_source]) x

theorem mult_monomial (a : Stream) : mult a (monomial 0) = a := by
  funext k
  exact congrFun ((cut_mult (k+1) a (monomial 0)).trans
    (conv_one (cut (k+1) a))) ⟨k,by omega⟩

theorem row_perm {i j : Row} (h : i ≠ j) :
    ∃ e : Equiv.Perm Row, e (some true) = i ∧ e none = j := by
  let f := Equiv.swap (none : Row) j
  have hf : f none = j := Equiv.swap_apply_left _ _
  have hn : f (some true) ≠ j := by rw [← hf]; exact f.injective.ne (by simp)
  refine ⟨f.trans (Equiv.swap (f (some true)) i), Equiv.swap_apply_left _ _, ?_⟩
  rw [Equiv.trans_apply,hf,Equiv.swap_apply_of_ne_of_ne hn.symm h.symm]

theorem generate (v : Block n × Block n → ℝ) {δ : ℝ}
    (h : ∀ i j, i ≠ j → ∀ b r, energy v (both (test i j b r)) ≤ δ)
    {i j : Row} (hij : i ≠ j) (b : Bool) (a : Word n) :
    energy v (both (mask i j b a)) ≤ 96*δ := by
  obtain ⟨e,hi,hj⟩ := row_perm hij
  rw [← hi,← hj, mask, ← panel_solo]
  apply (rowFrame e (src b)).relative_gap
  · intro l k
    simp only [rowFrame, panel_unit]
    exact h _ _ (by simp) b ⟨k.val,by omega⟩
  · intro l k
    exact h (e (some l)) (e (some (!l))) (by simp) true ⟨k.val+1,by omega⟩

end TruthMines.Martin
