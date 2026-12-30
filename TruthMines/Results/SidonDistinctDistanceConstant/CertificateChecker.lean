module

public import TruthMines.Core.Verification.PureKernelStreamEngine

/-!
# Mathlib-Free Bitmask and Trie Certificate Verifiers for the Sidon Reciprocal Sum

Defines pure Lean `Init` (`Nat`, `Bool`, `List`, `MaskTree`, `BitTrie`) certificate structures and
boolean verifiers for both the upper-bound branch-and-bound witness tree (`verifyMaskTree`, built
on the shared pure-kernel bitmask and WHNF-forcing primitives in
`TruthMines.Core.Verification.PureKernelStreamEngine`) and the `130`-element Kleinwaks positive Sidon
lower-bound prefix (`checkPositiveSidonTrie`, `sumFloorRecipScaled`). Keeping these data structures
and `rfl` reductions independent of Mathlib avoids `OfNat` typeclass synthesis overhead while
preserving standard pure-kernel reduction.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SidonDistinctDistanceConstant

export TruthMines.Core.Verification.PureKernelStream (
  maxNat withNat withVal bitIsSet allBitsSet addNewDiffs shiftOrList skipOnes
)

/-- Compact branch-and-bound witness tree with deterministic bitmask leaf closure. -/
inductive MaskTree where
  | lf : MaskTree
  | br (cand : Nat) (takeChild : MaskTree) (skipSibling : MaskTree) : MaskTree

/-- Fixed-point denominator `10^{12}` for upper-bounding reciprocals in `Nat`. -/
def certScale : Nat := 1000000000000

/-- Greedy-extension index horizon `L = 90` at each leaf. -/
def leafStepCutoff : Nat := 90

/-- Explicit index cutoff `N = 8000` before the two-block telescoping tail. -/
def explicitTailCutoff : Nat := 8000

/-- Split index `B = 32000` between the two odd-order telescoping blocks. -/
def midBlockCutoff : Nat := 32000

/-- Ceiling fixed-point reciprocal `⌈certScale / x⌉`. -/
abbrev recipUpper (x : Nat) : Nat :=
  TruthMines.Core.Verification.PureKernelStream.recipUpperScale certScale x

/-- Deterministic greedy lower-bound extension loop at a leaf for steps `m ≥ 2`. -/
def leafLoop (conflictMask usedMask lastChosen target aFirst g : Nat)
    (lindShift : List Nat) : List Nat → List Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _, _ => false
  | _, [], _, _, _, _ => false
  | lNext :: lindMore, tNext :: tailMore, prevA, fdSum, curD, acc =>
    match lindShift with
    | [] => false
    | lsHead :: lsMore =>
      withNat (if Nat.ble curD lastChosen then
          skipOnes usedMask lastChosen (lastChosen + 1 - curD) curD
        else curD) fun fNext =>
      withNat (fdSum + fNext) fun fdSum' =>
      withNat (maxNat (maxNat (prevA + g) (aFirst + fdSum'))
        (maxNat ((aFirst - 1) + lsHead) lNext)) fun lb =>
      withNat (if Nat.ble lb (2 * lastChosen) then
          skipOnes conflictMask (2 * lastChosen) (2 * lastChosen + 1 - lb) lb
        else lb) fun aNext =>
      withNat (fNext + 1) fun nextD =>
      withNat (acc + recipUpper aNext) fun acc' =>
      if Nat.blt (acc' + tNext) target then true
      else leafLoop conflictMask usedMask lastChosen target aFirst g lsMore
        lindMore tailMore aNext fdSum' nextD acc'

/-- Verifies a leaf certificate at state `(usedMask, conflictMask, lastChosen, curSum, nextCand)`. -/
def checkMaskLeaf (conflictMask usedMask lastChosen target curSum nextCand : Nat)
    (lindShiftFull lindRem tailRem : List Nat) : Bool :=
  match tailRem with
  | [] => false
  | t0 :: tail1 =>
    if Nat.blt (curSum + t0) target then true
    else match lindRem, tail1, lindShiftFull with
    | l1 :: lindMore, t1 :: tailMore, _ :: lindShift2 =>
      withNat (maxNat nextCand l1) fun req1 =>
      withNat (if Nat.ble req1 (2 * lastChosen) then
          skipOnes conflictMask (2 * lastChosen) (2 * lastChosen + 1 - req1) req1
        else req1) fun aFirst =>
      withNat (curSum + recipUpper aFirst) fun acc1 =>
      if Nat.blt (acc1 + t1) target then true
      else
        withNat (skipOnes usedMask lastChosen lastChosen 1) fun g =>
        leafLoop conflictMask usedMask lastChosen target aFirst g lindShift2
          lindMore tailMore aFirst 0 1 acc1
    | _, _, _ => false

/-- Recursive verifier for the compact bitmask witness tree. -/
def verifyMaskTree (target : Nat) (lindShiftFull : List Nat) :
    MaskTree → List Nat → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → Bool
  | .lf, _, usedMask, conflictMask, lastChosen, curSum, nextCand, lindRem, tailRem =>
    checkMaskLeaf conflictMask usedMask lastChosen target curSum nextCand
      lindShiftFull lindRem tailRem
  | .br cand takeChild skipSibling,
      chosen, usedMask, conflictMask, lastChosen, curSum, nextCand, lindRem, tailRem =>
    match lindRem, tailRem with
    | _ :: lindNext, _ :: tailRest =>
      Nat.blt lastChosen cand && Nat.ble nextCand cand &&
      allBitsSet conflictMask nextCand cand &&
      withNat (addNewDiffs cand chosen 0) fun newDiffs =>
      withNat (Nat.lor usedMask newDiffs) fun nextUsed =>
      withNat (shiftOrList newDiffs chosen
        (Nat.lor conflictMask (Nat.shiftLeft nextUsed cand))) fun nextConflict =>
      withNat (curSum + recipUpper cand) fun nextSum =>
      verifyMaskTree target lindShiftFull takeChild (cand :: chosen) nextUsed nextConflict
        cand nextSum (cand + 1) lindNext tailRest &&
      verifyMaskTree target lindShiftFull skipSibling chosen usedMask conflictMask
        lastChosen curSum (cand + 1) lindRem tailRem
    | _, _ => false

/-- Compositional branch step lemma avoiding re-reduction of verified child subtrees. -/
theorem verifyMaskTree_br_step {target cand : Nat} {lindShiftFull : List Nat}
    {takeChild skipSibling : MaskTree} {chosen : List Nat}
    {usedMask conflictMask lastChosen curSum nextCand lHead tZero : Nat}
    {lindNext tailRest : List Nat} {nextUsed nextConflict nextSum : Nat}
    (hguard : (Nat.blt lastChosen cand && Nat.ble nextCand cand &&
      allBitsSet conflictMask nextCand cand) = true)
    (hused : Nat.lor usedMask (addNewDiffs cand chosen 0) = nextUsed)
    (hconf : shiftOrList (addNewDiffs cand chosen 0) chosen
      (Nat.lor conflictMask (Nat.shiftLeft nextUsed cand)) = nextConflict)
    (hsum : curSum + recipUpper cand = nextSum)
    (htake : verifyMaskTree target lindShiftFull takeChild (cand :: chosen)
      nextUsed nextConflict cand nextSum (cand + 1) lindNext tailRest = true)
    (hskip : verifyMaskTree target lindShiftFull skipSibling chosen
      usedMask conflictMask lastChosen curSum (cand + 1)
      (lHead :: lindNext) (tZero :: tailRest) = true) :
    verifyMaskTree target lindShiftFull (.br cand takeChild skipSibling)
      chosen usedMask conflictMask lastChosen curSum nextCand
      (lHead :: lindNext) (tZero :: tailRest) = true := by
  have hw : ∀ (x : Nat) (k : Nat → Bool), withNat x k = k x := fun _ _ => rfl
  unfold verifyMaskTree
  dsimp only
  rw [hw, hw, hw, hw, hused, hconf, hsum, htake, hskip]
  revert hguard
  cases (Nat.blt lastChosen cand && Nat.ble nextCand cand && allBitsSet conflictMask nextCand cand) <;> decide

/-- Scaled target `2.183999 * 10^{12} < (273 / 125) * 10^{12}`. -/
def sidonUpperTargetScaled : Nat := 2183999000000

/-- Precomputed `lindstromLower k` table for `1 ≤ k ≤ 90`. -/
def sidonLindstromTable : List Nat := [1, 2, 4, 7, 11, 17, 24, 32, 42, 53, 66, 81, 97, 114, 133, 154, 176, 200, 226, 253, 282, 313, 345, 379, 414, 451, 490, 531, 574, 618, 664, 712, 761, 812, 865, 919, 975, 1033, 1093, 1155, 1219, 1284, 1351, 1420, 1490, 1562, 1636, 1712, 1789, 1868, 1949, 2032, 2117, 2204, 2293, 2383, 2475, 2569, 2664, 2761, 2860, 2961, 3064, 3168, 3274, 3382, 3492, 3604, 3718, 3834, 3951, 4071, 4192, 4314, 4439, 4565, 4693, 4823, 4955, 5088, 5224, 5361, 5500, 5641, 5784, 5929, 6076, 6225, 6375, 6527]

/-- Precomputed scaled tail upper bounds for `0 ≤ k ≤ 90`. -/
def sidonTailTable : List Nat := [2304199583602, 1304199583602, 804199583602, 554199583602, 411342440744, 320433349834, 261609820422, 219943153755, 188693153755, 164883629945, 146015705416, 130864190264, 118518511251, 108209232900, 99437303075, 91918506082, 85424999588, 79743181406, 74743181406, 70318402644, 66365833474, 62819734183, 59624846004, 56726295279, 54087772851, 51672313913, 49455019012, 47414202685, 45530963513, 43788803234, 42170680256, 40664656159, 39260161776, 37946101329, 36714574235, 35558504870, 34470365588, 33444724562, 32476670350, 31561757266, 30695956400, 29875611855, 29096795655, 28356603204, 27652377851, 26981236911, 26341032045, 25729785101, 25145672951, 24586701458, 24051369552, 23538285919, 23046159934, 22573793377, 22120072868, 21683962968, 21264323857, 20860283452, 20471026931, 20095651555, 19733463941, 19383813591, 19046089849, 18719719091, 18404062525, 18098625750, 17802942722, 17516573878, 17239104399, 16970142591, 16709318386, 16456217905, 16210578013, 15972028394, 15740224963, 15514948999, 15295890948, 15082807632, 14875467802, 14673651454, 14477110573, 14285686376, 14099154012, 13917335830, 13740062296, 13567171562, 13398509055, 13233927093, 13073284522, 12916421776, 12763212031]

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

end TruthMines.Results.SidonDistinctDistanceConstant
