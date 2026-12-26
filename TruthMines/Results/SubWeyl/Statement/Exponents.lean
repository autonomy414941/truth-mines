module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The classical A and B processes

Words act from right to left, starting at (0,1).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

structure Pair where
  k : ℝ
  l : ℝ

namespace Pair

def easy : Pair := ⟨0,1⟩
def A (w : Pair) : Pair := ⟨w.k/(2*(1+w.k)),(1+w.k+w.l)/(2*(1+w.k))⟩
def B (w : Pair) : Pair := ⟨w.l-1/2,w.k+1/2⟩

end Pair

def Pair.central (w : Pair) := (w.k+w.l)/2 - 1/4

inductive Word
  | start
  | A (w : Word)
  | B (w : Word)

def Word.pair : Word → Pair
  | .start => .easy
  | .A w => w.pair.A
  | .B w => w.pair.B

end TruthMines.Results.SubWeyl
