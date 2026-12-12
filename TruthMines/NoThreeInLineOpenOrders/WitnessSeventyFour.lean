set_option autoImplicit false

/-!
# Pure-Kernel `148`-Point Lower-Bound Witness (`74 × 74 ⊆ 75 × 75`)

Zero-Mathlib-import kernel reduction certificate for Radcliffe's `2 × 74 = 148` no-three-in-line
configuration via bottom-up tournament radial merge-sort over `Nat`.
-/

namespace TruthMines.NoThreeInLineOpenOrders

/-- Pure-`Nat` strict radial-angle comparator around anchor `p` on `p.1 ≤ u.1, v.1`. -/
def radialLtNat (p u v : Nat × Nat) : Bool :=
  let dxU := u.1 - p.1
  let dxV := v.1 - p.1
  if Nat.ble p.2 u.2 then
    if Nat.ble p.2 v.2 then Nat.ble (dxV * (u.2 - p.2) + 1) (dxU * (v.2 - p.2))
    else false
  else
    if Nat.ble p.2 v.2 then Nat.ble 1 (dxV * (p.2 - u.2) + dxU * (v.2 - p.2))
    else Nat.ble (dxU * (p.2 - v.2) + 1) (dxV * (p.2 - u.2))

/-- Fuel-bounded merge of two lists sorted under `radialLtNat p`. -/
def mergeRadialNat (p : Nat × Nat) : Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      if radialLtNat p x y then x :: mergeRadialNat p fuel xs (y :: ys)
      else y :: mergeRadialNat p fuel (x :: xs) ys

/-- Bottom-up tournament merge of adjacent runs (`fuel = 256` covers runs up to total size `256`). -/
def mergePairsNat (p : Nat × Nat) : List (List (Nat × Nat)) → List (List (Nat × Nat))
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeRadialNat p 256 a b :: mergePairsNat p rest

/-- Concatenation of a list of runs (fallback at `depth = 0`). -/
def concatRuns : List (List (Nat × Nat)) → List (Nat × Nat)
  | [] => []
  | r :: rs => r ++ concatRuns rs

/-- Tournament merge-all with unconditional membership preservation. -/
def mergeAllNat (p : Nat × Nat) : Nat → List (List (Nat × Nat)) → List (Nat × Nat)
  | _, [] => []
  | _, [a] => a
  | 0, runs => concatRuns runs
  | depth + 1, runs => mergeAllNat p depth (mergePairsNat p runs)

/-- Fast linear-variable-usage radial sort (`depth = 9` covers up to `512` points). -/
def sortRadialFast (p : Nat × Nat) (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  mergeAllNat p 9 (xs.map (fun x => [x]))

/-- Strict radial-angle monotonicity check over `Nat`. -/
def isRadialSortedNat (p : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => radialLtNat p u v && isRadialSortedNat p (v :: rest)

/-- Checks that every anchor `p` has pairwise distinct radial directions across its suffix. -/
def checkAnchorsFast : List (Nat × Nat) → Bool
  | [] => true
  | p :: rest => isRadialSortedNat p (sortRadialFast p rest) && checkAnchorsFast rest

/-- Explicit 148-point configuration on `74 × 74 ⊆ 75 × 75` (Radcliffe / Flammenkamp archive). -/
def seventyFourWitnessCoords : List (Nat × Nat) :=
[
  (0, 25), (0, 45), (1, 44), (1, 54), (2, 22), (2, 40), (3, 15), (3, 69), (4, 3), (4, 18),
  (5, 30), (5, 50), (6, 36), (6, 46), (7, 40), (7, 50), (8, 19), (8, 55), (9, 11), (9, 53),
  (10, 37), (10, 44), (11, 32), (11, 64), (12, 21), (12, 25), (13, 14), (13, 27), (14, 51), (14, 60),
  (15, 42), (15, 70), (16, 16), (16, 57), (17, 39), (17, 53), (18, 8), (18, 69), (19, 1), (19, 65),
  (20, 9), (20, 17), (21, 45), (21, 61), (22, 14), (22, 71), (23, 5), (23, 7), (24, 26), (24, 30),
  (25, 61), (25, 73), (26, 34), (26, 49), (27, 6), (27, 60), (28, 0), (28, 21), (29, 1), (29, 10),
  (30, 49), (30, 68), (31, 15), (31, 38), (32, 35), (32, 62), (33, 2), (33, 7), (34, 17), (34, 47),
  (35, 31), (35, 41), (36, 10), (36, 67), (37, 6), (37, 63), (38, 32), (38, 42), (39, 26), (39, 56),
  (40, 66), (40, 71), (41, 11), (41, 38), (42, 35), (42, 58), (43, 5), (43, 24), (44, 63), (44, 72),
  (45, 52), (45, 73), (46, 13), (46, 67), (47, 24), (47, 39), (48, 0), (48, 12), (49, 43), (49, 47),
  (50, 66), (50, 68), (51, 2), (51, 59), (52, 12), (52, 28), (53, 56), (53, 64), (54, 8), (54, 72),
  (55, 4), (55, 65), (56, 20), (56, 34), (57, 16), (57, 57), (58, 3), (58, 31), (59, 13), (59, 22),
  (60, 46), (60, 59), (61, 48), (61, 52), (62, 9), (62, 41), (63, 29), (63, 36), (64, 20), (64, 62),
  (65, 18), (65, 54), (66, 23), (66, 33), (67, 27), (67, 37), (68, 23), (68, 43), (69, 55), (69, 70),
  (70, 4), (70, 58), (71, 33), (71, 51), (72, 19), (72, 29), (73, 28), (73, 48)
]

set_option maxHeartbeats 2000000 in
/-- Kernel-reduced radial-uniqueness certificate for `seventyFourWitnessCoords`. -/
theorem seventyFour_anchors_fast : checkAnchorsFast seventyFourWitnessCoords = true := by rfl

end TruthMines.NoThreeInLineOpenOrders
