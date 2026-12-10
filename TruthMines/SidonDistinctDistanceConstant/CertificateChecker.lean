module

/-!
# Mathlib-Free First-Order Certificate Verifiers for the Sidon Reciprocal Sum

Defines pure Lean `Init` (`Nat`, `Bool`, `List`, `CertTree`, `BitTrie`) certificate structures and
boolean verifiers for both the upper-bound branch-and-bound witness tree (`verifyCompactTree`) and
the `130`-element Kleinwaks positive Sidon lower-bound prefix (`checkPositiveSidonTrie`,
`sumFloorRecipScaled`). Keeping these data structures and `rfl` reductions independent of Mathlib
avoids `OfNat` typeclass synthesis overhead while preserving standard pure-kernel reduction.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SidonDistinctDistanceConstant

/-- A greedy extension step `(aNext, gapWits)` certifying that every valid candidate in
`[req, aNext - 1]` conflicts with `chosen`. -/
abbrev GreedyStepCert := Nat × List Nat

/-- Compact witness certificate tree over `[1, certCutoff]`. -/
inductive CertTree where
  | lf (freeDiffs : List Nat) (steps : List GreedyStepCert) (endWits : List Nat) : CertTree
  | br (cand : Nat) (skipWits : List Nat) (takeChild : CertTree) (skipSibling : CertTree) : CertTree

/-- Fixed-point denominator `10^{12}` for upper-bounding reciprocals in `Nat`. -/
def certScale : Nat := 1000000000000

/-- Search cutoff `M = 1000` separating the branch-and-bound prefix from the Lindström tail. -/
def certCutoff : Nat := 1000

/-- Explicit index cutoff `N = 1000` before the two-block telescoping tail. -/
def explicitTailCutoff : Nat := 1000

/-- Split index `B = 5000` between the two odd-order telescoping blocks. -/
def midBlockCutoff : Nat := 5000

/-- Ceiling fixed-point reciprocal `⌈certScale / x⌉`. -/
def recipUpper (x : Nat) : Nat := (certScale + x - 1) / x

/-- Primitive boolean maximum on `Nat` using `Nat.ble`. -/
def maxNat (a b : Nat) : Nat := if Nat.ble a b then b else a

/-- Primitive boolean membership on `List Nat` using `Nat.beq`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNat x ys

/-- Prepends `{cand - s | s ∈ chosen}` onto `usedDiffs`. -/
def prependDiffs (cand : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | s :: ss, acc => prependDiffs cand ss ((cand - s) :: acc)

/-- Certifies `z ∉ F` via `c ∈ chosen` with `c < z` and `z - c ∈ usedDiffs`. -/
def isConflictWitness (chosen usedDiffs : List Nat) (z c : Nat) : Bool :=
  memNat c chosen && Nat.blt c z && memNat (z - c) usedDiffs

/-- Certifies that every integer in `[lo, hi - 1]` conflicts with `chosen`. -/
def checkRangeConflicts (chosen usedDiffs : List Nat) : Nat → Nat → List Nat → Bool
  | lo, hi, [] => Nat.ble hi lo
  | lo, hi, c :: cs =>
    if Nat.ble hi lo then true
    else isConflictWitness chosen usedDiffs lo c &&
      checkRangeConflicts chosen usedDiffs (lo + 1) hi cs

/-- Certifies that `start, start + 1, ..., start + rem - 1` all belong to `usedDiffs`. -/
def allUsedFrom (usedDiffs : List Nat) (start : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 => memNat start usedDiffs && allUsedFrom usedDiffs (start + 1) rem

/-- Certifies that `freeDiffs` is strictly increasing from `≥ curD` and skips only elements of
`usedDiffs`. -/
def checkFreePrefix (usedDiffs : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | curD, f :: fs =>
    Nat.ble curD f &&
      allUsedFrom usedDiffs curD (f - curD) &&
      checkFreePrefix usedDiffs (f + 1) fs

/-- Verifies steps `t ≥ 2` of the greedy extension lower-bound sequence at a leaf. -/
def checkLeafSteps (chosen usedDiffs : List Nat) (target aFirst g : Nat) :
    List GreedyStepCert → List Nat → List Nat → Nat → Nat → Nat → List Nat → List Nat → Bool
  | [], endWits, fNext :: _, prevA, fdSum, _, lNext :: _, _ =>
    let reqEnd := maxNat (prevA + g) (maxNat (aFirst + (fdSum + fNext)) lNext)
    checkRangeConflicts chosen usedDiffs reqEnd (certCutoff + 1) endWits
  | [], _, [], _, _, _, _, _ => false
  | [], _, _ :: _, _, _, _, [], _ => false
  | (aNext, gapWits) :: moreSteps, endWits, fNext :: freeMore, prevA, fdSum, curAcc,
      lNext :: lindNext, tNext :: tailNext =>
    let fdSum' := fdSum + fNext
    let req := maxNat (prevA + g) (maxNat (aFirst + fdSum') lNext)
    Nat.ble req aNext && Nat.ble aNext certCutoff &&
      checkRangeConflicts chosen usedDiffs req aNext gapWits &&
      let curAcc' := curAcc + recipUpper aNext
      Nat.blt (curAcc' + tNext) target &&
        checkLeafSteps chosen usedDiffs target aFirst g moreSteps endWits
          freeMore aNext fdSum' curAcc' lindNext tailNext
  | _ :: _, _, _, _, _, _, _, _ => false

/-- Verifies a leaf certificate at state `(chosen, usedDiffs, curSum, nextCand)`. -/
def checkLeaf (chosen usedDiffs : List Nat) (target curSum nextCand : Nat)
    (freeDiffs : List Nat) (steps : List GreedyStepCert) (endWits : List Nat)
    (lindRem tailRem : List Nat) : Bool :=
  match tailRem with
  | [] => false
  | tZero :: tailRest =>
    Nat.blt (curSum + tZero) target &&
    match steps, lindRem, tailRest with
    | [], lFirst :: _, _ =>
      let reqFirst := maxNat nextCand lFirst
      checkRangeConflicts chosen usedDiffs reqFirst (certCutoff + 1) endWits
    | (aFirst, gapWitsFirst) :: moreSteps, lFirst :: lindMore, tFirst :: tailMore =>
      let reqFirst := maxNat nextCand lFirst
      Nat.ble reqFirst aFirst && Nat.ble aFirst certCutoff &&
        checkRangeConflicts chosen usedDiffs reqFirst aFirst gapWitsFirst &&
        let curAcc := curSum + recipUpper aFirst
        Nat.blt (curAcc + tFirst) target &&
        checkFreePrefix usedDiffs 1 freeDiffs &&
        match freeDiffs with
        | [] => false
        | g :: freeRest =>
          checkLeafSteps chosen usedDiffs target aFirst g moreSteps endWits
            (g :: freeRest) aFirst 0 curAcc lindMore tailMore
    | _, _, _ => false

/-- Recursive verifier for the compact witness tree. -/
def verifyCompactTree (target : Nat) :
    CertTree → List Nat → List Nat → Nat → Nat → Nat → List Nat → List Nat → Bool
  | .lf freeDiffs steps endWits, chosen, usedDiffs, _, curSum, nextCand, lindRem, tailRem =>
    checkLeaf chosen usedDiffs target curSum nextCand freeDiffs steps endWits lindRem tailRem
  | .br cand skipWits takeChild skipSibling,
      chosen, usedDiffs, lastChosen, curSum, nextCand, lindRem, tailRem =>
    match lindRem, tailRem with
    | _ :: lindNext, tZero :: tailRest =>
      Nat.blt (curSum + tZero) target &&
      Nat.blt lastChosen cand &&
      Nat.ble nextCand cand && Nat.ble cand certCutoff &&
      checkRangeConflicts chosen usedDiffs nextCand cand skipWits &&
      let nextUsed := prependDiffs cand chosen usedDiffs
      verifyCompactTree target takeChild (cand :: chosen) nextUsed cand
        (curSum + recipUpper cand) (cand + 1) lindNext tailRest &&
      verifyCompactTree target skipSibling chosen usedDiffs lastChosen curSum
        (cand + 1) lindRem tailRem
    | _, _ => false

/-- Scaled target `2.189999 * 10^{12} < (219 / 100) * 10^{12}`. -/
def sidonUpperTargetScaled : Nat := 2189999000000

/-- Precomputed `lindstromLower k` table for `1 ≤ k ≤ 40`. -/
def sidonLindstromTable : List Nat := [1, 2, 4, 7, 11, 17, 24, 32, 42, 53, 66, 81, 97, 114, 133, 154, 176, 200, 226, 253, 282, 313, 345, 379, 414, 451, 490, 531, 574, 618, 664, 712, 761, 812, 865, 919, 975, 1033, 1093, 1155]

/-- Precomputed scaled tail upper bounds for `0 ≤ k ≤ 40`. -/
def sidonTailTable : List Nat := [55573152744, 55571498988, 55562710211, 55539366727, 55494915707, 55423445718, 55319545890, 55178611324, 54997064089, 54771006157, 54499429303, 54179185615, 53810014690, 53391795252, 52925408660, 52410439381, 51849675323, 51241913756, 50593626741, 49901458639, 49172993504, 48410163878, 47612079281, 46783429806, 45932339408, 45049726874, 44152060805, 43230327479, 42292241175, 41342573558, 40381942622, 39405380122, 38422095952, 37432976268, 36439927608, 35443911671, 34445907678, 33446906678, 32478852466, 31563939382, 30698138516]


/-- Binary trie over natural numbers indexed least-significant-bit first. -/
inductive BitTrie where
  | empty : BitTrie
  | node (here : Bool) (evenSub oddSub : BitTrie) : BitTrie

/-- Fueled insertion of `n` into a `BitTrie`. -/
def insertBitPure : Nat → Nat → BitTrie → BitTrie
  | 0, n, .empty =>
    if Nat.beq n 0 then .node true .empty .empty else .empty
  | 0, n, .node here evenSub oddSub =>
    if Nat.beq n 0 then .node true evenSub oddSub else .node here evenSub oddSub
  | fuel + 1, n, .empty =>
    if Nat.beq n 0 then .node true .empty .empty
    else if Nat.beq (n % 2) 0 then
      .node false (insertBitPure fuel (n / 2) .empty) .empty
    else
      .node false .empty (insertBitPure fuel (n / 2) .empty)
  | fuel + 1, n, .node here evenSub oddSub =>
    if Nat.beq n 0 then .node true evenSub oddSub
    else if Nat.beq (n % 2) 0 then
      .node here (insertBitPure fuel (n / 2) evenSub) oddSub
    else
      .node here evenSub (insertBitPure fuel (n / 2) oddSub)

/-- Counts occupied entries (`here = true`) in a `BitTrie`. -/
def countBitTrie : BitTrie → Nat
  | .empty => 0
  | .node here evenSub oddSub =>
    (if here then 1 else 0) + (countBitTrie evenSub + countBitTrie oddSub)

/-- Inserts `{ x + y | y ∈ ys }` into `trie`. -/
def insertRowTrie (fuel x : Nat) : List Nat → BitTrie → BitTrie
  | [], trie => trie
  | y :: ys, trie => insertRowTrie fuel x ys (insertBitPure fuel (x + y) trie)

/-- Inserts all upper-triangular pairwise sums `a + b` (`a ≤ b`) from `xs` into `trie`. -/
def buildSidonTrie (fuel : Nat) : List Nat → BitTrie → BitTrie
  | [], trie => trie
  | x :: xs, trie => buildSidonTrie fuel xs (insertRowTrie fuel x (x :: xs) trie)

/-- Counts upper-triangular pairs `(i, j)` (`i ≤ j`) in a list (`n * (n + 1) / 2`). -/
def countPairs : List Nat → Nat → Nat
  | [], acc => acc
  | _ :: xs, acc => countPairs xs (acc + (xs.length + 1))

/-- Checks in tail-recursive `List.rec` that `zs` is strictly increasing with all entries `≥ lo`. -/
def isStrictlyIncreasingFrom : Nat → List Nat → Bool
  | _, [] => true
  | lo, z :: zs => Nat.ble lo z && isStrictlyIncreasingFrom (z + 1) zs

/-- Pure-kernel `BitTrie` verifier for a strictly increasing positive Sidon list `xs`. -/
def checkPositiveSidonTrie (fuel : Nat) (xs : List Nat) : Bool :=
  isStrictlyIncreasingFrom 1 xs &&
    Nat.beq (countBitTrie (buildSidonTrie fuel xs .empty)) (countPairs xs 0)

/-- Fixed-point denominator `10^{12}` for lower-bounding reciprocals in `Nat`. -/
def lowerScale : Nat := 1000000000000

/-- Accumulates `⌊lowerScale / x⌋` over `xs`. -/
def sumFloorRecipScaled : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => sumFloorRecipScaled xs (acc + lowerScale / x)

/-- First `130` terms of L. J. Kleinwaks's Sidon sequence (`OEIS A384729`, June 2025). -/
def kleinwaksInitialList : List Nat :=
  [1, 2, 4, 8, 13, 21, 31, 45, 66, 81, 97, 123, 148, 182, 204, 252, 291, 324, 352, 415,
   486, 540, 651, 706, 792, 838, 928, 1046, 1134, 1228, 1358, 1407, 1512, 1624, 1869, 1938,
   2087, 2170, 2367, 2480, 2608, 2765, 3033, 3080, 3232, 3567, 3605, 3797, 3950, 4267, 4505,
   4677, 5064, 5290, 5480, 5655, 6059, 6507, 6892, 6967, 7134, 7323, 7776, 8305, 8574, 8941,
   9067, 9896, 10056, 10385, 10710, 11074, 11477, 12230, 12380, 13019, 13125, 13224, 13869,
   14201, 14935, 15391, 15813, 16403, 16700, 17546, 17739, 18890, 19648, 19857, 20269, 20425,
   21097, 21554, 22305, 23204, 23877, 24971, 25606, 25825, 26895, 27053, 27459, 28007, 29003,
   30265, 30665, 30924, 31838, 32972, 34073, 34806, 35769, 36509, 37591, 38322, 39210, 40145,
   40671, 42055, 43002, 43785, 44980, 45492, 47057, 47365, 48315, 49156, 50361, 50670]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem kleinwaksInitialList_sidon_valid :
    checkPositiveSidonTrie 17 kleinwaksInitialList = true := rfl

set_option maxRecDepth 4096 in
theorem kleinwaksInitialList_floor_gt :
    Nat.blt 2160050000000 (sumFloorRecipScaled kleinwaksInitialList 0) = true := rfl

end TruthMines.SidonDistinctDistanceConstant
