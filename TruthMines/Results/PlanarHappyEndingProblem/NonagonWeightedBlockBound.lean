module

public import TruthMines.Results.PlanarHappyEndingProblem.BlockCompressedResidualBounds

/-!
# Weighted Overlapping Horizontal 4-Cap Block Certificate for Convex 9-Gons (`ES(9) ≤ 1443`)

This module proves the explicit nonagon upper bound **`ES(9) ≤ 1443`** (`erdos_szekeres_9_le_1443`,
strictly improving the best known published explicit upper bound `ES(9) ≤ 1508` of
H. Nassajian Mojarrad & G. Vlachos, *Discrete Comput. Geom.* 56 (2016), 165–180, Theorem 1.1; see
also O. Aichholzer et al., `arXiv:2603.05339`, March 2026, Lemma 10, p. 13, by **`65` points**) in
pure Lean 4 kernel (`0 sorry`, `0` extra `axiom`, `0 native_decide`).

## Method

For `n = 9`, the allowed two-sided residual profile universe `allowedResidualProfiles 9` consists
of `C(12, 5) - C(10, 4) = 792 - 210 = 582` antitone row-width profiles `w : Fin 7 → Fin 6` with
`w 6 ≠ 1`. Each valid `7`-row horizontal `4`-cap block threshold map `T : ValidBlockThresholdMap 9`
embeds `antitoneProfiles 2 7` (`C(9, 2) = 36` states) injectively into `allowedResidualProfiles 9`,
and `missing_in_genBlock_ge` (`BlockCompressedResidualBounds.lean`) guarantees that at least
`9 - 2 = 7` profiles in `genBlockImage T` are absent from the occupied profile set `occ`.

Using an explicit integer-weighted LP dual certificate `cert9` of `142` valid `7`-row threshold
maps with total weight `sumW = 21994` and maximum pointwise coverage `maxCov = 2403` over all `582`
states of `allowedResidualProfiles 9`:
`7 * 21994 = 153958 > 153792 = 64 * 2403`,
double counting forces at least `65` missing profiles (`(allowedResidualProfiles 9 \ occ).card ≥ 65`),
yielding `D_9 ≤ 582 - 65 = 517` (`residual_9_le_517`) and
`ES(9) ≤ C(12, 6) + 517 + 2 = 924 + 517 + 2 = 1443` (`erdos_szekeres_9_le_1443`).
-/

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

open scoped Classical
open OrderedPlanarConfig

/-! ## Section A: Pure-Kernel Boolean Checker for Weighted 7-Row Threshold Certificates -/

abbrev RowTriple := Nat × Nat × Nat

@[inline] def natLt (a b : Nat) : Bool := !Nat.ble b a

def validRowTriple (maxW : Nat) (t : RowTriple) : Bool :=
  natLt t.1 t.2.1 && natLt t.2.1 t.2.2 && Nat.ble t.2.2 maxW

def validTopTriple (t : RowTriple) : Bool :=
  !Nat.beq t.1 1 && !Nat.beq t.2.1 1 && !Nat.beq t.2.2 1

def validRowStep (t1 t2 : RowTriple) : Bool :=
  Nat.ble t2.1 t1.1 && Nat.ble t2.2.1 t1.2.1 && Nat.ble t2.2.2 t1.2.2 &&
  Nat.ble t2.2.1 (t1.1 + 1) && Nat.ble t2.2.2 (t1.2.1 + 1)

def validBlockRows (maxW : Nat) : List RowTriple → Bool
  | [] => false
  | [t] => validRowTriple maxW t && validTopTriple t
  | t1 :: t2 :: rest =>
    validRowTriple maxW t1 && validRowStep t1 t2 && validBlockRows maxW (t2 :: rest)

def validAllCerts (maxW numRows : Nat) : List (Nat × List RowTriple) → Nat → Option Nat
  | [], acc => some acc
  | (wt, rows) :: cs, acc =>
    if Nat.beq rows.length numRows && validBlockRows maxW rows then
      validAllCerts maxW numRows cs (acc + wt)
    else none

abbrev ActiveBlock := Nat × Nat × List RowTriple

def stepActiveBlocks (v : Nat) : List ActiveBlock → List ActiveBlock
  | [] => []
  | (wt, maxC, (a, b, c) :: ts) :: rest =>
    if Nat.ble 2 maxC && Nat.beq v c then (wt, 2, ts) :: stepActiveBlocks v rest
    else if Nat.ble 1 maxC && Nat.beq v b then (wt, 1, ts) :: stepActiveBlocks v rest
    else if Nat.beq v a then (wt, 0, ts) :: stepActiveBlocks v rest
    else stepActiveBlocks v rest
  | _ :: rest => stepActiveBlocks v rest

def sumActiveWeights : List ActiveBlock → Nat
  | [] => 0
  | (wt, _, _) :: rest => wt + sumActiveWeights rest

def loopFilteredVals (step : Nat → List ActiveBlock → Bool) (active : List ActiveBlock) :
    Nat → Bool
  | 0 => step 0 (stepActiveBlocks 0 active)
  | v + 1 => step (v + 1) (stepActiveBlocks (v + 1) active) && loopFilteredVals step active v

def checkFilteredAntitone (maxCov : Nat) : Nat → Nat → Nat → List ActiveBlock → Bool
  | 0, lastV, _, active =>
    if Nat.beq lastV 1 then true
    else Nat.ble (sumActiveWeights active) maxCov
  | r + 1, _, prevW, active =>
    loopFilteredVals (fun v act => checkFilteredAntitone maxCov r v v act) active prevW

def initActiveBlocks : List (Nat × List RowTriple) → List ActiveBlock
  | [] => []
  | (wt, rows) :: cs => (wt, 2, rows) :: initActiveBlocks cs

def verifyWeightedBlocks9 (certs : List (Nat × List RowTriple)) (maxCov saving : Nat) : Bool :=
  natLt 0 maxCov &&
  match validAllCerts 5 7 certs 0 with
  | none => false
  | some sumW =>
    natLt (saving * maxCov) (7 * sumW) &&
    checkFilteredAntitone maxCov 7 0 5 (initActiveBlocks certs)

/-! ## Section B: Explicit 142-Block Weighted Certificate (`sumW = 21994`, `maxCov = 2403`) -/

def cert9_p1 : List (Nat × List (Nat × Nat × Nat)) := [
  (800, [(1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (10, [(1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (781, [(1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (371, [(1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (438, [(1, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (200, [(2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (219, [(2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (162, [(2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (38, [(2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (200, [(2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (190, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (210, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (22, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (134, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (32, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (211, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (102, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (211, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 3)]),
  (86, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 4)]),
  (109, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4)]),
  (291, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (400, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (19, [(2, 3, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (19, [(2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)])
]

def cert9_p2 : List (Nat × List (Nat × Nat × Nat)) := [
  (181, [(2, 3, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (190, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (10, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (42, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (115, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (43, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (91, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (11, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (98, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 4)]),
  (109, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 3)]),
  (91, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (200, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (342, [(2, 4, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (29, [(2, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (200, [(2, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (190, [(2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (102, [(2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 3)]),
  (101, [(2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (200, [(2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (10, [(2, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (19, [(2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (157, [(2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (53, [(2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (107, [(2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 4)])
]

def cert9_p3 : List (Nat × List (Nat × Nat × Nat)) := [
  (21, [(2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 3)]),
  (88, [(2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4)]),
  (10, [(2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (58, [(3, 4, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (342, [(3, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (304, [(3, 4, 5), (1, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (77, [(3, 4, 5), (1, 4, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (10, [(3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (10, [(3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (200, [(3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (98, [(3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 4)]),
  (99, [(3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (190, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (102, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (101, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (200, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (400, [(3, 4, 5), (2, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (29, [(3, 4, 5), (2, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (56, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (134, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (134, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (56, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (190, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 3)]),
  (190, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)])
]

def cert9_p4 : List (Nat × List (Nat × Nat × Nat)) := [
  (19, [(3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (19, [(3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (22, [(3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (16, [(3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (38, [(3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 4)]),
  (38, [(3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4)]),
  (229, [(3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (362, [(3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (400, [(3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (190, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (19, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (118, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (72, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (102, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (88, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 4)]),
  (70, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 3)]),
  (120, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (342, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (62, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (109, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (30, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 4)]),
  (62, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (102, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (38, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (0, 2, 3)])
]

def cert9_p5 : List (Nat × List (Nat × Nat × Nat)) := [
  (109, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 2, 3)]),
  (171, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (362, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (438, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3), (0, 2, 3)]),
  (141, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 3)]),
  (109, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (171, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (48, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (64, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (0, 2, 3)]),
  (96, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (34, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (253, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 2, 5), (1, 2, 3), (0, 2, 3)]),
  (118, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (205, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (10, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 3, 4), (0, 2, 4)]),
  (26, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (26, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (109, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (0, 2, 4)]),
  (80, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (0, 3, 4)]),
  (189, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4)]),
  (61, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (6, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (422, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 4), (0, 2, 3)]),
  (291, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 5), (0, 2, 3)])
]

def cert9_p6 : List (Nat × List (Nat × Nat × Nat)) := [
  (186, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 3, 4), (0, 2, 4)]),
  (170, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (170, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (86, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 3, 4), (0, 2, 4)]),
  (195, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 5), (0, 2, 4)]),
  (211, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (0, 3, 4)]),
  (211, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4)]),
  (86, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (0, 3, 4)]),
  (86, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4)]),
  (241, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (0, 2, 3)]),
  (255, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 2, 4)]),
  (218, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 2, 5)]),
  (36, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 2, 4)]),
  (59, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 3, 4)]),
  (168, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4)]),
  (182, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 2, 3)]),
  (232, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 3, 5)]),
  (341, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5)]),
  (605, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 4, 5)]),
  (96, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5)]),
  (291, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5)]),
  (618, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5)])
]

def cert9 : List (Nat × List (Nat × Nat × Nat)) := cert9_p1 ++ cert9_p2 ++ cert9_p3 ++ cert9_p4 ++ cert9_p5 ++ cert9_p6

set_option maxRecDepth 4096 in
theorem verifyWeightedBlocks9_cert9 : verifyWeightedBlocks9 cert9 2403 64 = true := by
  decide

/-! ## Section C: Soundness of `verifyWeightedBlocks9` and Proof of `ES(9) ≤ 1443` -/

private lemma natLt_iff (a b : ℕ) : natLt a b = true ↔ a < b := by
  unfold natLt
  cases h : Nat.ble b a
  · have h' : ¬ b ≤ a := by intro hle; rw [Nat.ble_eq.mpr hle] at h; cases h
    simp; omega
  · have h' : b ≤ a := Nat.ble_eq.mp h
    simp; omega

private lemma nat_beq_false_iff (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp; intro hEq; subst hEq; simp at h
  · have hEq : a = b := Nat.beq_eq.mp h
    simp [hEq]

private lemma validRowTriple_iff (maxW : ℕ) (t : RowTriple) :
    validRowTriple maxW t = true ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ maxW := by
  unfold validRowTriple
  simp only [Bool.and_eq_true, natLt_iff, Nat.ble_eq]
  tauto

private lemma validTopTriple_iff (t : RowTriple) :
    validTopTriple t = true ↔ t.1 ≠ 1 ∧ t.2.1 ≠ 1 ∧ t.2.2 ≠ 1 := by
  unfold validTopTriple
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_false_iff]
  tauto

private lemma validRowStep_iff (t1 t2 : RowTriple) :
    validRowStep t1 t2 = true ↔
      t2.1 ≤ t1.1 ∧ t2.2.1 ≤ t1.2.1 ∧ t2.2.2 ≤ t1.2.2 ∧
      t2.2.1 ≤ t1.1 + 1 ∧ t2.2.2 ≤ t1.2.1 + 1 := by
  unfold validRowStep
  simp only [Bool.and_eq_true, Nat.ble_eq]
  tauto

/-- Column lookup `c ∈ {0, 1, 2}` in a `RowTriple`. -/
def rowTripleCol (t : RowTriple) (c : Fin 3) : ℕ :=
  if c.1 = 0 then t.1 else if c.1 = 1 then t.2.1 else t.2.2

/-- Row lookup by `Nat` index in a `List RowTriple` (defaulting to `(0, 0, 0)` out of bounds). -/
def rowTripleAtNat (rows : List RowTriple) (r : ℕ) : RowTriple :=
  rows.getD r (0, 0, 0)

private lemma row_idx_cases {n : ℕ} (hn : n = 9) (r : Fin (n - 2)) :
    r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2 ∨ r.1 = 3 ∨ r.1 = 4 ∨ r.1 = 5 ∨ r.1 = 6 := by
  have hr : r.1 < n - 2 := r.2
  omega

private lemma fin3_val_cases (c : Fin 3) : c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 := by
  rcases c with ⟨v, hv⟩
  omega

/-- Every `7`-element `rows` passing `validBlockRows 5` defines a `ValidBlockThresholdMap n`
for `n = 9` (kept symbolic in `n` to avoid concrete `Fin 7 → Fin 6` `Fintype` unfolding). -/
def thresholdMapOfRows {n : ℕ} (hn : n = 9) (rows : List RowTriple)
    (hLen : rows.length = 7) (hVal : validBlockRows 5 rows = true) :
    ValidBlockThresholdMap n where
  val := fun r c => rowTripleCol (rowTripleAtNat rows r.1) c
  strict_row := by
    rcases rows with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hLen)
    simp only [validBlockRows, Bool.and_eq_true, validRowTriple_iff, validRowStep_iff,
      validTopTriple_iff] at hVal
    intro r
    rcases row_idx_cases hn r with hr | hr | hr | hr | hr | hr | hr <;>
      simp only [rowTripleAtNat, hr, List.getD_cons_zero, List.getD_cons_succ, rowTripleCol,
        Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
        (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)] <;>
      omega
  top_ne_one := by
    rcases rows with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hLen)
    simp only [validBlockRows, Bool.and_eq_true, validRowTriple_iff, validRowStep_iff,
      validTopTriple_iff] at hVal
    intro r c hr
    have hr6 : r.1 = 6 := by omega
    rcases fin3_val_cases c with hc | hc | hc <;>
      simp only [rowTripleAtNat, hr6, List.getD_cons_zero, List.getD_cons_succ, rowTripleCol,
        hc, ↓reduceIte,
        (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)] <;>
      omega
  antitone_row := by
    rcases rows with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hLen)
    simp only [validBlockRows, Bool.and_eq_true, validRowTriple_iff, validRowStep_iff,
      validTopTriple_iff] at hVal
    intro r₁ r₂ c hr
    have hr12 : r₁.1 ≤ r₂.1 := hr
    rcases row_idx_cases hn r₁ with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases row_idx_cases hn r₂ with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
    (try omega) <;>
    (rcases fin3_val_cases c with hc | hc | hc <;>
      simp only [rowTripleAtNat, h1, h2, List.getD_cons_zero, List.getD_cons_succ, rowTripleCol,
        hc, ↓reduceIte,
        (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)];
      all_goals omega)
  cross_step := by
    rcases rows with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hLen)
    simp only [validBlockRows, Bool.and_eq_true, validRowTriple_iff, validRowStep_iff,
      validTopTriple_iff] at hVal
    intro r₁ r₂ hr
    have hr12 : r₁.1 < r₂.1 := hr
    rcases row_idx_cases hn r₁ with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases row_idx_cases hn r₂ with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
    (try omega) <;>
    (simp only [rowTripleAtNat, h1, h2, List.getD_cons_zero, List.getD_cons_succ, rowTripleCol,
      Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
      (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)];
      all_goals omega)

def sumCertWeights : List (Nat × List RowTriple) → ℕ
  | [] => 0
  | (wt, _) :: cs => wt + sumCertWeights cs

private lemma validAllCerts_spec :
    ∀ (cs : List (Nat × List RowTriple)) (acc sumW : ℕ),
      validAllCerts 5 7 cs acc = some sumW →
      sumW = acc + sumCertWeights cs ∧
      ∀ p ∈ cs, p.2.length = 7 ∧ validBlockRows 5 p.2 = true
  | [], acc, sumW, h => by
    simp only [validAllCerts, Option.some.injEq] at h
    exact ⟨by simp [sumCertWeights, h], fun _ hp => nomatch hp⟩
  | (wt, rows) :: cs, acc, sumW, h => by
    unfold validAllCerts at h
    split_ifs at h with hCond
    · simp only [Bool.and_eq_true, Nat.beq_eq] at hCond
      obtain ⟨hSum, hAll⟩ := validAllCerts_spec cs (acc + wt) sumW h
      refine ⟨by simp [sumCertWeights]; omega, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hTail
      · exact hCond
      · exact hAll p hTail

/-- Tail-matching predicate characterizing when a remaining list of row triples matches a list of
target values via a non-increasing column sequence bounded above by `maxC`. -/
def MatchesAntitoneTail : ℕ → List RowTriple → List ℕ → Prop
  | _, [], [] => True
  | maxC, (a, b, c) :: ts, v :: vs =>
    (2 ≤ maxC ∧ v = c ∧ MatchesAntitoneTail 2 ts vs) ∨
    (1 ≤ maxC ∧ v = b ∧ MatchesAntitoneTail 1 ts vs) ∨
    (v = a ∧ MatchesAntitoneTail 0 ts vs)
  | _, _, _ => False

private noncomputable def sumMatchingWeights (vs : List ℕ) : List ActiveBlock → ℕ
  | [] => 0
  | (wt, maxC, ts) :: rest =>
    (if MatchesAntitoneTail maxC ts vs then wt else 0) + sumMatchingWeights vs rest

private def AllActiveStrict : List ActiveBlock → Prop
  | [] => True
  | (_, _, ts) :: rest => (∀ t ∈ ts, t.1 < t.2.1 ∧ t.2.1 < t.2.2) ∧ AllActiveStrict rest

private lemma validBlockRows_strict :
    ∀ (rows : List RowTriple), validBlockRows 5 rows = true →
      ∀ t ∈ rows, t.1 < t.2.1 ∧ t.2.1 < t.2.2
  | [], h => by simp [validBlockRows] at h
  | [t], h => by
    simp only [validBlockRows, Bool.and_eq_true, validRowTriple_iff] at h
    intro x hx; simp at hx; subst hx; exact ⟨h.1.1, h.1.2.1⟩
  | t1 :: t2 :: rest, h => by
    simp only [validBlockRows, Bool.and_eq_true, validRowTriple_iff] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hTail
    · exact ⟨h.1.1.1, h.1.1.2.1⟩
    · exact validBlockRows_strict (t2 :: rest) h.2 x hTail

private lemma initActiveBlocks_strict :
    ∀ (cs : List (Nat × List RowTriple)),
      (∀ p ∈ cs, p.2.length = 7 ∧ validBlockRows 5 p.2 = true) →
      AllActiveStrict (initActiveBlocks cs)
  | [], _ => trivial
  | (wt, rows) :: cs, hAll =>
    ⟨validBlockRows_strict rows (hAll (wt, rows) (by simp)).2,
      initActiveBlocks_strict cs (fun p hp => hAll p (List.mem_cons_of_mem _ hp))⟩

private lemma stepActiveBlocks_strict (v : ℕ) :
    ∀ (active : List ActiveBlock), AllActiveStrict active →
      AllActiveStrict (stepActiveBlocks v active)
  | [], _ => trivial
  | (_, _, []) :: rest, ⟨_, hRest⟩ => stepActiveBlocks_strict v rest hRest
  | (wt, maxC, (a, b, c) :: ts) :: rest, ⟨hTs, hRest⟩ => by
    have hSub : ∀ t ∈ ts, t.1 < t.2.1 ∧ t.2.1 < t.2.2 :=
      fun t ht => hTs t (List.mem_cons_of_mem _ ht)
    have hIH := stepActiveBlocks_strict v rest hRest
    unfold stepActiveBlocks
    split_ifs
    · exact ⟨hSub, hIH⟩
    · exact ⟨hSub, hIH⟩
    · exact ⟨hSub, hIH⟩
    · exact hIH

private lemma sumMatchingWeights_step (v : ℕ) (vs : List ℕ) :
    ∀ (active : List ActiveBlock), AllActiveStrict active →
      sumMatchingWeights (v :: vs) active ≤ sumMatchingWeights vs (stepActiveBlocks v active)
  | [], _ => le_rfl
  | (wt, maxC, []) :: rest, ⟨_, hRest⟩ => by
    simp only [sumMatchingWeights, MatchesAntitoneTail, ↓reduceIte, zero_add, stepActiveBlocks]
    exact sumMatchingWeights_step v vs rest hRest
  | (wt, maxC, (a, b, c) :: ts) :: rest, ⟨hTs, hRest⟩ => by
    have habc := hTs (a, b, c) (by simp)
    dsimp at habc
    have hIH := sumMatchingWeights_step v vs rest hRest
    simp only [sumMatchingWeights, stepActiveBlocks]
    split_ifs with hM hI1 hI2 hI3 hI1 hI2 hI3
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hI1
      have hTail : MatchesAntitoneTail 2 ts vs := by
        rcases hM with ⟨_, _, hT⟩ | ⟨_, hvb, _⟩ | ⟨hva, _⟩
        · exact hT
        · omega
        · omega
      simp only [sumMatchingWeights, hTail, ↓reduceIte]; omega
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hI2
      have hTail : MatchesAntitoneTail 1 ts vs := by
        rcases hM with ⟨_, hvc, _⟩ | ⟨_, _, hT⟩ | ⟨hva, _⟩
        · omega
        · exact hT
        · omega
      simp only [sumMatchingWeights, hTail, ↓reduceIte]; omega
    · simp only [Nat.beq_eq] at hI3
      have hTail : MatchesAntitoneTail 0 ts vs := by
        rcases hM with ⟨_, hvc, _⟩ | ⟨_, hvb, _⟩ | ⟨_, hT⟩
        · omega
        · omega
        · exact hT
      simp only [sumMatchingWeights, hTail, ↓reduceIte]; omega
    · exfalso
      rcases hM with ⟨h2, hvc, _⟩ | ⟨h1, hvb, _⟩ | ⟨hva, _⟩
      · exact hI1 (by simp [Nat.ble_eq, h2, hvc])
      · exact hI2 (by simp [Nat.ble_eq, h1, hvb])
      · exact hI3 (by simp [hva])
    · simp only [sumMatchingWeights]; split_ifs <;> omega
    · simp only [sumMatchingWeights]; split_ifs <;> omega
    · simp only [sumMatchingWeights]; split_ifs <;> omega
    · omega

private lemma sumMatchingWeights_nil_le :
    ∀ (active : List ActiveBlock), sumMatchingWeights [] active ≤ sumActiveWeights active
  | [] => le_rfl
  | (wt, maxC, ts) :: rest => by
    have hIH := sumMatchingWeights_nil_le rest
    simp only [sumMatchingWeights, sumActiveWeights]
    split_ifs <;> omega

private lemma loopFilteredVals_at (step : Nat → List ActiveBlock → Bool)
    (active : List ActiveBlock) :
    ∀ (prevW v : ℕ), v ≤ prevW → loopFilteredVals step active prevW = true →
      step v (stepActiveBlocks v active) = true
  | 0, v, hv, hLoop => by
    have hv0 : v = 0 := by omega
    subst hv0
    simpa [loopFilteredVals] using hLoop
  | prevW + 1, v, hv, hLoop => by
    simp only [loopFilteredVals, Bool.and_eq_true] at hLoop
    by_cases hEq : v = prevW + 1
    · subst hEq; exact hLoop.1
    · exact loopFilteredVals_at step active prevW v (by omega) hLoop.2

private def ValidAntitoneVals : ℕ → ℕ → List ℕ → Prop
  | _, lastV, [] => lastV ≠ 1
  | prevW, _, v :: vs => v ≤ prevW ∧ ValidAntitoneVals v v vs

private lemma checkFilteredAntitone_sound (maxCov : ℕ) :
    ∀ (r : ℕ) (vs : List ℕ) (lastV prevW : ℕ) (active : List ActiveBlock),
      vs.length = r →
      AllActiveStrict active →
      checkFilteredAntitone maxCov r lastV prevW active = true →
      ValidAntitoneVals prevW lastV vs →
      sumMatchingWeights vs active ≤ maxCov
  | 0, [], lastV, prevW, active, _, _, hChk, hLast => by
    unfold checkFilteredAntitone at hChk
    have hNe : Nat.beq lastV 1 = false := (nat_beq_false_iff lastV 1).mpr hLast
    rw [hNe] at hChk
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at hChk
    exact le_trans (sumMatchingWeights_nil_le active) hChk
  | r + 1, [], _, _, _, hLen, _, _, _ => by simp at hLen
  | r + 1, v :: vs, lastV, prevW, active, hLen, hStrict, hChk, ⟨hvLe, hTailCond⟩ => by
    unfold checkFilteredAntitone at hChk
    have hStepChk := loopFilteredVals_at
      (fun u act => checkFilteredAntitone maxCov r u u act) active prevW v hvLe hChk
    have hIH := checkFilteredAntitone_sound maxCov r vs v v (stepActiveBlocks v active)
      (by simp at hLen; exact hLen) (stepActiveBlocks_strict v active hStrict) hStepChk hTailCond
    exact le_trans (sumMatchingWeights_step v vs active hStrict) hIH

private def profileVals {n : ℕ} (hn : n = 9) (w : Fin (n - 2) → Fin (n - 4 + 1)) : List ℕ :=
  [(w ⟨0, by omega⟩).1, (w ⟨1, by omega⟩).1, (w ⟨2, by omega⟩).1,
   (w ⟨3, by omega⟩).1, (w ⟨4, by omega⟩).1, (w ⟨5, by omega⟩).1, (w ⟨6, by omega⟩).1]

private lemma step_match_one_row (maxC : ℕ) (t : RowTriple) (c : Fin 3)
    (hc : c.1 ≤ maxC) {ts : List RowTriple} {vs : List ℕ}
    (hTail : MatchesAntitoneTail c.1 ts vs) :
    MatchesAntitoneTail maxC (t :: ts) (rowTripleCol t c :: vs) := by
  rcases t with ⟨a, b, d⟩
  rcases fin3_val_cases c with h0 | h1 | h2
  · right; right
    refine ⟨?_, by simpa [h0] using hTail⟩
    simp [rowTripleCol, h0]
  · right; left
    refine ⟨by omega, ?_, by simpa [h1] using hTail⟩
    simp [rowTripleCol, h1]
  · left
    refine ⟨by omega, ?_, by simpa [h2] using hTail⟩
    simp [rowTripleCol, h2]

private lemma matchesAntitoneTail_of_mem_genBlockImage {n : ℕ} (hn : n = 9)
    (rows : List RowTriple) (hLen : rows.length = 7) (hVal : validBlockRows 5 rows = true)
    {w : Fin (n - 2) → Fin (n - 4 + 1)}
    (hw : w ∈ genBlockImage (thresholdMapOfRows hn rows hLen hVal)) :
    MatchesAntitoneTail 2 rows (profileVals hn w) := by
  rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
  have huAnti := (Finset.mem_filter.mp hu).2
  let r0 : Fin (n - 2) := ⟨0, by omega⟩
  let r1 : Fin (n - 2) := ⟨1, by omega⟩
  let r2 : Fin (n - 2) := ⟨2, by omega⟩
  let r3 : Fin (n - 2) := ⟨3, by omega⟩
  let r4 : Fin (n - 2) := ⟨4, by omega⟩
  let r5 : Fin (n - 2) := ⟨5, by omega⟩
  let r6 : Fin (n - 2) := ⟨6, by omega⟩
  have h20 : (u r0).1 ≤ 2 := by have := (u r0).2; omega
  have h01 : (u r1).1 ≤ (u r0).1 := huAnti r0 r1 (show (0 : ℕ) ≤ 1 by omega)
  have h12 : (u r2).1 ≤ (u r1).1 := huAnti r1 r2 (show (1 : ℕ) ≤ 2 by omega)
  have h23 : (u r3).1 ≤ (u r2).1 := huAnti r2 r3 (show (2 : ℕ) ≤ 3 by omega)
  have h34 : (u r4).1 ≤ (u r3).1 := huAnti r3 r4 (show (3 : ℕ) ≤ 4 by omega)
  have h45 : (u r5).1 ≤ (u r4).1 := huAnti r4 r5 (show (4 : ℕ) ≤ 5 by omega)
  have h56 : (u r6).1 ≤ (u r5).1 := huAnti r5 r6 (show (5 : ℕ) ≤ 6 by omega)
  rcases rows with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hLen)
  dsimp [profileVals, genBlockProfileMap, thresholdMapOfRows, rowTripleAtNat]
  exact step_match_one_row 2 t0 (u r0) h20
    (step_match_one_row (u r0).1 t1 (u r1) h01
      (step_match_one_row (u r1).1 t2 (u r2) h12
        (step_match_one_row (u r2).1 t3 (u r3) h23
          (step_match_one_row (u r3).1 t4 (u r4) h34
            (step_match_one_row (u r4).1 t5 (u r5) h45
              (step_match_one_row (u r5).1 t6 (u r6) h56 trivial))))))

private lemma profileVals_valid_of_mem_allowed {n : ℕ} (hn : n = 9)
    {w : Fin (n - 2) → Fin (n - 4 + 1)}
    (hw : w ∈ allowedResidualProfiles n) :
    ValidAntitoneVals 5 0 (profileVals hn w) := by
  have hPos : 0 < n - 2 := by omega
  simp only [allowedResidualProfiles, hPos, ↓reduceDIte, Finset.mem_filter] at hw
  have hwAnti := (Finset.mem_filter.mp hw.1).2
  let r0 : Fin (n - 2) := ⟨0, by omega⟩
  let r1 : Fin (n - 2) := ⟨1, by omega⟩
  let r2 : Fin (n - 2) := ⟨2, by omega⟩
  let r3 : Fin (n - 2) := ⟨3, by omega⟩
  let r4 : Fin (n - 2) := ⟨4, by omega⟩
  let r5 : Fin (n - 2) := ⟨5, by omega⟩
  let r6 : Fin (n - 2) := ⟨6, by omega⟩
  have h0 : (w r0).1 ≤ 5 := by have := (w r0).2; omega
  have h01 : (w r1).1 ≤ (w r0).1 := hwAnti r0 r1 (show (0 : ℕ) ≤ 1 by omega)
  have h12 : (w r2).1 ≤ (w r1).1 := hwAnti r1 r2 (show (1 : ℕ) ≤ 2 by omega)
  have h23 : (w r3).1 ≤ (w r2).1 := hwAnti r2 r3 (show (2 : ℕ) ≤ 3 by omega)
  have h34 : (w r4).1 ≤ (w r3).1 := hwAnti r3 r4 (show (3 : ℕ) ≤ 4 by omega)
  have h45 : (w r5).1 ≤ (w r4).1 := hwAnti r4 r5 (show (4 : ℕ) ≤ 5 by omega)
  have h56 : (w r6).1 ≤ (w r5).1 := hwAnti r5 r6 (show (5 : ℕ) ≤ 6 by omega)
  have hTopEq : (⟨n - 3, Nat.sub_lt_sub_left (by omega) (by omega)⟩ : Fin (n - 2)) = r6 := by
    apply Fin.ext; dsimp [r6]; omega
  have hTop : (w r6).1 ≠ 1 := by rw [← hTopEq]; exact hw.2
  exact ⟨h0, h01, h12, h23, h34, h45, h56, hTop⟩

private noncomputable def certCoverSum {n : ℕ} (hn : n = 9) (w : Fin (n - 2) → Fin (n - 4 + 1)) :
    ∀ (cs : List (Nat × List RowTriple)),
      (∀ p ∈ cs, p.2.length = 7 ∧ validBlockRows 5 p.2 = true) → ℕ
  | [], _ => 0
  | (wt, rows) :: cs, hAll =>
    let hp := hAll (wt, rows) (by simp)
    (if w ∈ genBlockImage (thresholdMapOfRows hn rows hp.1 hp.2) then wt else 0) +
      certCoverSum hn w cs (fun p hp' => hAll p (List.mem_cons_of_mem _ hp'))

private lemma certCoverSum_le_sumMatching {n : ℕ} (hn : n = 9) (w : Fin (n - 2) → Fin (n - 4 + 1)) :
    ∀ (cs : List (Nat × List RowTriple))
      (hAll : ∀ p ∈ cs, p.2.length = 7 ∧ validBlockRows 5 p.2 = true),
      certCoverSum hn w cs hAll ≤ sumMatchingWeights (profileVals hn w) (initActiveBlocks cs)
  | [], _ => le_rfl
  | (wt, rows) :: cs, hAll => by
    let hp := hAll (wt, rows) (by simp)
    have hIH := certCoverSum_le_sumMatching hn w cs
      (fun p hp' => hAll p (List.mem_cons_of_mem _ hp'))
    simp only [certCoverSum, initActiveBlocks, sumMatchingWeights]
    by_cases hw : w ∈ genBlockImage (thresholdMapOfRows hn rows hp.1 hp.2)
    · have hM := matchesAntitoneTail_of_mem_genBlockImage hn rows hp.1 hp.2 hw
      simp only [hw, hM, ↓reduceIte]
      omega
    · simp only [hw, ↓reduceIte, zero_add]
      split_ifs <;> omega

private lemma double_count_missing {n : ℕ} (hn : n = 9)
    (Miss : Finset (Fin (n - 2) → Fin (n - 4 + 1))) :
    ∀ (cs : List (Nat × List RowTriple))
      (hAll : ∀ p ∈ cs, p.2.length = 7 ∧ validBlockRows 5 p.2 = true),
      (∀ (rows : List RowTriple) (h1 : rows.length = 7) (h2 : validBlockRows 5 rows = true),
        7 ≤ (Miss ∩ genBlockImage (thresholdMapOfRows hn rows h1 h2)).card) →
      7 * sumCertWeights cs ≤ ∑ w ∈ Miss, certCoverSum hn w cs hAll
  | [], _, _ => by simp [sumCertWeights, certCoverSum]
  | (wt, rows) :: cs, hAll, hEach => by
    let hp := hAll (wt, rows) (by simp)
    let Im := genBlockImage (thresholdMapOfRows hn rows hp.1 hp.2)
    have hIH := double_count_missing hn Miss cs
      (fun p hp' => hAll p (List.mem_cons_of_mem _ hp')) hEach
    have h7 : 7 ≤ (Miss ∩ Im).card := hEach rows hp.1 hp.2
    have hHeadSum : ∑ w ∈ Miss, (if w ∈ Im then wt else 0) = wt * (Miss ∩ Im).card := by
      have hFilter : Miss ∩ Im = Miss.filter (fun w => w ∈ Im) := by
        ext w; simp
      rw [hFilter, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hSplitSum :
        ∑ w ∈ Miss, certCoverSum hn w ((wt, rows) :: cs) hAll =
        (∑ w ∈ Miss, if w ∈ Im then wt else 0) +
        (∑ w ∈ Miss, certCoverSum hn w cs (fun p hp' => hAll p (List.mem_cons_of_mem _ hp'))) := by
      rw [← Finset.sum_add_distrib]
      rfl
    rw [hSplitSum, hHeadSum]
    have hMul : 7 * wt ≤ wt * (Miss ∩ Im).card := by
      rw [Nat.mul_comm 7 wt]
      exact Nat.mul_le_mul_left wt h7
    simp only [sumCertWeights, Nat.mul_add]
    omega

/-- Parametric soundness of `verifyWeightedBlocks9` (kept symbolic in `n = 9` so all `Finset`s share
the uniform `Classical.typeDecidableEq` instance without unfolding `Fin 7 → Fin 6`). -/
theorem verifyWeightedBlocks9_sound {n : ℕ} (hn : n = 9)
    {certs : List (Nat × List RowTriple)} {maxCov saving : ℕ}
    (hVer : verifyWeightedBlocks9 certs maxCov saving = true)
    {N : ℕ} {cfg : OrderedPlanarConfig N} (hAvoid : AvoidsResidualJunction n cfg) :
    N ≤ 582 - (saving + 1) := by
  unfold verifyWeightedBlocks9 at hVer
  simp only [Bool.and_eq_true, natLt_iff] at hVer
  rcases hVer with ⟨hMaxPos, hMatch⟩
  cases hV : validAllCerts 5 7 certs 0 with
  | none => rw [hV] at hMatch; simp at hMatch
  | some sumW =>
    rw [hV] at hMatch
    simp only [Bool.and_eq_true, natLt_iff] at hMatch
    rcases hMatch with ⟨hStrictMul, hChk⟩
    obtain ⟨hSumEq, hAll⟩ := validAllCerts_spec certs 0 sumW hV
    rw [zero_add] at hSumEq
    have hn6 : 6 ≤ n := by omega
    have hn7 : 7 ≤ n := by omega
    let U := allowedResidualProfiles n
    let prof := residualProfile cfg hn6 hAvoid
    have hProfMem := (residualProfile_mem_and_step cfg hn6 hAvoid).1
    have hProfInj := residualProfile_injective cfg hn6 hAvoid
    let occ : Finset (Fin (n - 2) → Fin (n - 4 + 1)) := Finset.univ.image prof
    have hOccCard : occ.card = N := by
      rw [Finset.card_image_of_injective _ hProfInj, Finset.card_univ, Fintype.card_fin]
    have hOccSub : occ ⊆ U := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩; exact hProfMem v
    let Miss := U \ occ
    have hEach : ∀ (rows : List RowTriple) (h1 : rows.length = 7) (h2 : validBlockRows 5 rows = true),
        7 ≤ (Miss ∩ genBlockImage (thresholdMapOfRows hn rows h1 h2)).card := by
      intro rows h1 h2
      have hM : n - 2 ≤ (Miss ∩ genBlockImage (thresholdMapOfRows hn rows h1 h2)).card :=
        missing_in_genBlock_ge hn7 hAvoid (thresholdMapOfRows hn rows h1 h2)
      omega
    have hDC := double_count_missing hn Miss certs hAll hEach
    rw [← hSumEq] at hDC
    have hPtwise : ∀ w ∈ Miss, certCoverSum hn w certs hAll ≤ maxCov := by
      intro w hw
      have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1
      have hCond := profileVals_valid_of_mem_allowed hn hwU
      have hChkLe := checkFilteredAntitone_sound maxCov 7 (profileVals hn w) 0 5
        (initActiveBlocks certs) (by simp [profileVals]) (initActiveBlocks_strict certs hAll)
        hChk hCond
      exact le_trans (certCoverSum_le_sumMatching hn w certs hAll) hChkLe
    have hSumLe : ∑ w ∈ Miss, certCoverSum hn w certs hAll ≤ Miss.card * maxCov := by
      calc ∑ w ∈ Miss, certCoverSum hn w certs hAll
          ≤ ∑ _w ∈ Miss, maxCov := Finset.sum_le_sum hPtwise
        _ = Miss.card * maxCov := by simp
    have hMissGt : saving < Miss.card := by
      by_contra hLe
      have : Miss.card * maxCov ≤ saving * maxCov := Nat.mul_le_mul_right maxCov (by omega)
      omega
    have hSplit : U.card = occ.card + Miss.card := by
      have hInter : U ∩ occ = occ := Finset.inter_eq_right.mpr hOccSub
      have h1 := Finset.card_inter_add_card_sdiff U occ
      rw [hInter] at h1
      exact h1.symm
    have hUCard : U.card = 582 := by
      have hC : U.card = (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) :=
        card_allowedResidualProfiles n hn6
      rw [hC, hn]
      decide
    omega

/-- **Weighted Horizontal `4`-Cap Block Residual Bound for `n = 9` (`D_9 ≤ 517`)**:
Every abscissa-ordered planar configuration `cfg : OrderedPlanarConfig N` avoiding `7`-caps,
convex `9`-gons, and `(7-cup, 6-cap)` junctions has size `N ≤ 517`. -/
theorem residual_9_le_517 {N : ℕ} {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsResidualJunction 9 cfg) :
    N ≤ 517 :=
  verifyWeightedBlocks9_sound rfl verifyWeightedBlocks9_cert9 hAvoid

/-- **Explicit Convex 9-Gon Upper Bound (`ES(9) ≤ 1443`)**:
Every general-position set of `1443` points in `ℝ²` contains `9` points in convex position,
strictly improving the best known explicit upper bound `ES(9) ≤ 1508` (Nassajian Mojarrad &
Vlachos, *Discrete Comput. Geom.* 56 (2016), 165–180, Theorem 1.1) by `65` points. -/
theorem erdos_szekeres_9_le_1443 : ErdosSzekeresForcing 9 1443 := by
  have hC : ∀ cfg : OrderedPlanarConfig (924 + 1), ¬ AvoidsCapCupGon 9 8 8 cfg := by
    intro cfg hAv
    have hB := balanced_cap_cup_le_choose (n := 9) (by decide) hAv
    have h924 : (2 * 9 - 6).choose (9 - 3) = 924 := by decide
    omega
  have hD : ∀ cfg : OrderedPlanarConfig (517 + 1), ¬ AvoidsResidualJunction 9 cfg := by
    intro cfg hAv
    have := residual_9_le_517 hAv
    omega
  have hMain := erdos_szekeres_le_balanced_add_residual_add_two (n := 9) (by decide) hC hD
  simpa using hMain

end TruthMines.Results.PlanarHappyEndingProblem
