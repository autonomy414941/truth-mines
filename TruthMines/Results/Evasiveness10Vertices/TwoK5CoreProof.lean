module

public import TruthMines.Results.Evasiveness10Vertices.Statement.TwoK5Core
public import TruthMines.Results.Evasiveness10Vertices.GraphComplex

/-!
# Refutation Data for `twoK5Core`
-/

@[expose] public section

namespace TruthMines.Results.Evasiveness10Vertices

/-- The conditions of the certificate, as `Certificate.conditions` computes them. -/
def twoK5CoreConditions : List Cond :=
  [.eq 1 [(1, 0)], .eq 0 [(1, 1)], .le 7 12, .le 8 6, .le 8 10, .le 11 3, .le 13 4, .le 14 16,
  .le 17 9, .eq 0 [(-1, 15), (2, 2), (-1, 14), (1, 9), (-2, 18), (1, 0)],
  .eq 0 [(-1, 1), (2, 7), (1, 5), (-2, 3), (-1, 6), (1, 0)],
  .eq 0 [(-1, 1), (2, 17), (1, 4), (-2, 16), (-1, 8), (1, 0)],
  .eq 0 [(-1, 15), (1, 14), (1, 13), (-1, 12), (1, 11), (-1, 10), (-1, 9), (1, 0)]]

theorem twoK5CoreConditions_eq : twoK5Core.conditions = twoK5CoreConditions := by
  decide +kernel

/-- A tree that refutes the value 0 of class 4. -/
def twoK5CoreTree4 : Tree :=
  .chain [(13, false, 6)] (.node 17 (.chain [(16, true, 11), (8, true, 11), (10, true, 4), (6, true,
  3), (9, true, 8)] (.node 7 (.chain [(12, true, 2), (15, false, 12), (14, true, 12), (2, false, 9),
  (18, false, 9)] (.leaf 9)) (.chain [(3, false, 10), (11, false, 5), (15, false, 12), (14, true,
  12), (2, false, 9), (18, false, 9)] (.leaf 9)))) (.chain [(16, false, 11), (8, true, 11), (10,
  true, 4), (6, true, 3), (14, false, 7)] (.node 7 (.chain [(12, true, 2), (15, false, 12), (11,
  true, 12), (9, false, 12), (2, false, 9), (18, false, 9)] (.leaf 9)) (.chain [(3, false, 10), (11,
  false, 5), (15, false, 12), (12, false, 12), (9, false, 12), (2, false, 9), (18, false, 9)] (.leaf
  9)))))

/-- The forced values `(class, value, tree)`, in the order in which `checkAll` proves
them. -/
def twoK5CoreTrees : List (Nat × Bool × Tree) :=
  [(1, false, .leaf 1), (0, true, .leaf 0), (4, true, twoK5CoreTree4), (17, false, .leaf 11),
  (16, true, .leaf 11), (8, false, .leaf 11)]

/-- The trees pass the test. -/
theorem twoK5Core_checked : checkAll twoK5CoreConditions twoK5CoreTrees = true := by
  decide +kernel

/-- The graphs with forced values: `(graph, whether it is a face)`. -/
def twoK5CoreDecided : List (Nat × Bool) :=
  [(633515663914742881158342637566, false), (0, true), (48541196103660935219628250662, true),
  (633254129343796118712005687294, false), (48279661532714172773291300390, true),
  (584974467811081945938714386904, false)]

theorem twoK5CoreDecided_eq :
    twoK5CoreDecided = twoK5CoreTrees.map fun e => (twoK5Core.reps.getD e.1 0, e.2.1) := by
  decide +kernel

/-- One solution of the conditions: the value of every class. -/
def twoK5CoreSolution : List Bool :=
  [true, false, true, true, true, true, false, false, false, true, true, true, true, true, true,
  true, true, false, true]

/-- The conditions have a solution, so the forced values do not come from
contradictory conditions. -/
theorem twoK5Core_satisfiable : Sat twoK5CoreConditions (valuesOf twoK5CoreSolution) :=
  sat_of_test (by decide +kernel)

end TruthMines.Results.Evasiveness10Vertices
