module

public import TruthMines.Results.TriangulatedCycle.Waves

/-!
# A simultaneous bound on six projected determinants

The differences of an integer short function on one triangle belong
to the seven lattice points of a unit hexagon. The following finite
inequality is checked exhaustively in the kernel.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.TriangulatedCycle

abbrev Vector2 := ℤ × ℤ

def options : List Vector2 :=
  [(0,0), (1,0), (1,1), (0,1), (-1,0), (-1,-1), (0,-1)]

def rev (a : Vector2) : Vector2 := (-a.1, -a.2)

def row (a b c d : Vector2) : ℕ :=
  (a.1 * (5*(b.2+c.2)+3*d.2) - a.2 * (5*(b.1+c.1)+3*d.1)).natAbs

def score (a b c d e f : Vector2) : ℕ :=
  row a b f d + row b c (rev a) e + row c d (rev b) f +
  row d e (rev c) (rev a) + row e f (rev d) (rev b) + row f (rev a) (rev e) (rev c)

set_option maxHeartbeats 5000000 in
private theorem exhaustive :
    (options.all fun a ↦ options.all fun b ↦ options.all fun c ↦
      options.all fun d ↦ options.all fun e ↦ options.all fun f ↦
        decide (score a b c d e f ≤ 48)) = true := by
  decide +kernel

theorem score_bound {a b c d e f : Vector2}
    (ha : a ∈ options) (hb : b ∈ options) (hc : c ∈ options)
    (hd : d ∈ options) (he : e ∈ options) (hf : f ∈ options) :
    score a b c d e f ≤ 48 := by
  have hh := exhaustive
  simp only [List.all_eq_true, decide_eq_true_eq] at hh
  exact hh a ha b hb c hc d hd e he f hf

end TruthMines.Results.TriangulatedCycle
