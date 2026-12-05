import TruthMines.EvasivenessTenVertices.GraphComplex

/-!
# The certificate `twoK5Core` (data)

This file is written by `experiments/evasiveness-ten-vertices/write_lean_certificate.py`
from `two-k5-core.json`: 19 classes, 7 covers, 4 states, and
6 refutation trees with 9 leaves and 35 steps in all.
-/

namespace TruthMines.EvasivenessTenVertices

/-- The representatives of the classes. -/
def twoK5CoreReps : List Nat :=
  [0, 633515663914742881158342637566, 628559063327340224650937362426,
  438883696129350400082433418326, 48541196103660935219628250662, 623573456791046471774963169150,
  9942207123696409383379468416, 448825903253046809465812886742, 584974467811081945938714386904,
  6195750734253320633988421626, 505817701410140725974969769984, 512013452144394046608958191610,
  121502211770348834549383397376, 127697962504602155183371819002, 627319913180489560524353167360,
  633515663914742881158341588986, 48279661532714172773291300390, 633254129343796118712005687294,
  1239150146850664126584195066]

/-- The covers `(big, small, map of small into big)`. -/
def twoK5CoreCovers : List (Nat × Nat × Nat) :=
  [(7, 12, 7856142309), (8, 6, 7934865210), (8, 10, 5762143809), (11, 3, 8926574310),
  (13, 4, 9874632510), (14, 16, 6027589431), (17, 9, 128764539)]

/-- State 0. -/
def twoK5CoreState0 : State where
  modulus := 0
  base := 0
  orbits :=
    [627319913180489560524353167360, 4956600587402656507404226560, 1239150146850664126584195066]
  terms :=
    [(0, 9876543210), (18, 9876543210), (18, 9876543012), (9, 9876543210), (14, 9876543210),
    (2, 9876543210), (2, 9876543102), (15, 9876543210)]

/-- State 1. -/
def twoK5CoreState1 : State where
  modulus := 0
  base := 0
  orbits :=
    [505707688861657516853692883304, 2485570411559295815601618948, 125322404641526068489048135314]
  terms :=
    [(0, 9876543210), (3, 6849325710), (6, 6498532710), (7, 6849325710), (3, 9684251730),
    (5, 6498532710), (7, 9684251730), (1, 9876543210)]

/-- State 2. -/
def twoK5CoreState2 : State where
  modulus := 0
  base := 0
  orbits :=
    [261534570946762446336950272, 584974467811081945938714386904, 48279661532714172773291300390]
  terms :=
    [(0, 9876543210), (16, 9876543210), (8, 9876543210), (17, 9876543210), (16, 8952710643),
    (4, 9876543210), (17, 8952710643), (1, 9876543210)]

/-- State 3. -/
def twoK5CoreState3 : State where
  modulus := 0
  base := 0
  orbits :=
    [121502211770348834549383397376, 505817701410140725974969769984, 6195750734253320633988421626]
  terms :=
    [(0, 9876543210), (9, 9876543210), (10, 9876543210), (11, 9876543210), (12, 9876543210),
    (13, 9876543210), (14, 9876543210), (15, 9876543210)]

/-- The data of the certificate. -/
def twoK5Core : Certificate where
  reps := twoK5CoreReps
  empty := 0
  complete := 1
  covers := twoK5CoreCovers
  states :=
    [twoK5CoreState0, twoK5CoreState1, twoK5CoreState2, twoK5CoreState3]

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

end TruthMines.EvasivenessTenVertices
