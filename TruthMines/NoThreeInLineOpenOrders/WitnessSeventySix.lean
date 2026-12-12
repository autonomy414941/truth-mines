import TruthMines.NoThreeInLineOpenOrders.WitnessSeventyFour

set_option autoImplicit false

/-!
# Pure-Kernel `152`-Point Lower-Bound Witness (`76 × 76 ⊆ 77 × 77`)

Zero-Mathlib-import kernel reduction certificate for Heule's `2 × 76 = 152` no-three-in-line
configuration (August 2026) via bottom-up tournament radial merge-sort over `Nat`.
-/

namespace TruthMines.NoThreeInLineOpenOrders

/-- Explicit 152-point configuration on `76 × 76 ⊆ 77 × 77` (Marijn Heule, Aug 2026). -/
def seventySixWitnessCoords : List (Nat × Nat) :=
[
  (0, 37), (0, 42), (1, 24), (1, 50), (2, 30), (2, 32), (3, 37), (3, 47), (4, 19), (4, 50),
  (5, 42), (5, 54), (6, 21), (6, 59), (7, 20), (7, 46), (8, 51), (8, 61), (9, 22), (9, 35),
  (10, 20), (10, 45), (11, 52), (11, 61), (12, 18), (12, 31), (13, 59), (13, 60), (14, 8), (14, 11),
  (15, 13), (15, 46), (16, 6), (16, 13), (17, 22), (17, 40), (18, 43), (18, 63), (19, 26), (19, 71),
  (20, 65), (20, 68), (21, 5), (21, 69), (22, 58), (22, 66), (23, 11), (23, 31), (24, 8), (24, 74),
  (25, 1), (25, 4), (26, 48), (26, 56), (27, 26), (27, 39), (28, 3), (28, 36), (29, 7), (29, 15),
  (30, 10), (30, 73), (31, 52), (31, 63), (32, 18), (32, 73), (33, 0), (33, 5), (34, 34), (34, 41),
  (35, 17), (35, 66), (36, 27), (36, 47), (37, 72), (37, 75), (38, 0), (38, 3), (39, 28), (39, 48),
  (40, 9), (40, 58), (41, 34), (41, 41), (42, 70), (42, 75), (43, 2), (43, 57), (44, 12), (44, 23),
  (45, 2), (45, 65), (46, 60), (46, 68), (47, 39), (47, 72), (48, 36), (48, 49), (49, 19), (49, 27),
  (50, 71), (50, 74), (51, 1), (51, 67), (52, 44), (52, 64), (53, 9), (53, 17), (54, 6), (54, 70),
  (55, 7), (55, 10), (56, 4), (56, 49), (57, 12), (57, 32), (58, 35), (58, 53), (59, 62), (59, 69),
  (60, 29), (60, 62), (61, 64), (61, 67), (62, 15), (62, 16), (63, 44), (63, 57), (64, 14), (64, 23),
  (65, 30), (65, 55), (66, 40), (66, 53), (67, 14), (67, 24), (68, 29), (68, 55), (69, 16), (69, 54),
  (70, 21), (70, 33), (71, 25), (71, 56), (72, 28), (72, 38), (73, 43), (73, 45), (74, 25), (74, 51),
  (75, 33), (75, 38)
]

set_option maxHeartbeats 2000000 in
/-- Kernel-reduced radial-uniqueness certificate for `seventySixWitnessCoords`. -/
theorem seventySix_anchors_fast : checkAnchorsFast seventySixWitnessCoords = true := by rfl

end TruthMines.NoThreeInLineOpenOrders
