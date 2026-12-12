import TruthMines.NoThreeInLineOpenOrders.LratEngine

set_option autoImplicit false

/-!
# Pure-`Nat` Orbit-Pruning and Clause-Tag Verifier for Heule `rct4` Barriers

Zero-Mathlib-import kernel checker validating:
1. Canonical `rct4` fundamental-domain orbit representatives `(i, j)` on `i ≤ m, j < m, i + j ≠ 2m`.
2. Pairwise-disjoint `(K + 1)`-blocker collinearity pruning certificates excluding non-seed orbits
   whenever at most `K` seed orbits are deleted.
3. Initial CNF clause soundness certificates (`collin`, `rowAlo`, `diagAlo`) over surviving active
   orbit variables.
-/

namespace TruthMines.NoThreeInLineOpenOrders

/-- Canonical fundamental-domain representative in `{(i, j) | i ≤ m ∧ j < m}` on `Fin (2m+1)²`. -/
def canonRep (m r c : Nat) : Nat × Nat :=
  if Nat.ble r m && Nat.ble (c + 1) m then (r, c)
  else if Nat.ble (r + 1) m && Nat.ble m c then (2 * m - c, r)
  else if Nat.ble m r && Nat.ble (m + 1) c then (2 * m - r, 2 * m - c)
  else (c, 2 * m - r)

/-- Boolean validity check for a canonical representative `(i, j)` with `m < 64`. -/
def isValidRep (m : Nat) (rep : Nat × Nat) : Bool :=
  Nat.ble (m + 1) 64 &&
  Nat.ble rep.1 m &&
  Nat.ble (rep.2 + 1) m &&
  !(Nat.beq (rep.1 + rep.2) (2 * m))

/-- Unique 12-bit trie key `i * 64 + j < 4096` for `i, j < 64`. -/
def repKey (rep : Nat × Nat) : Nat :=
  rep.1 * 64 + rep.2

/-- Coordinates in the canonical `rct4` orbit of `(i, j)` on `{0, ..., 2m}²`. -/
def orbitCoords (m : Nat) (rep : Nat × Nat) : List (Nat × Nat) :=
  if Nat.beq rep.1 rep.2 then
    [(rep.1, rep.1), (2 * m - rep.1, 2 * m - rep.1)]
  else
    [(rep.1, rep.2), (rep.2, 2 * m - rep.1),
     (2 * m - rep.1, 2 * m - rep.2), (2 * m - rep.2, rep.1)]

/-- Typeclass-free equality test on `Nat × Nat`. -/
def coordEq (p q : Nat × Nat) : Bool :=
  Nat.beq p.1 q.1 && Nat.beq p.2 q.2

/-- Typeclass-free membership test in a coordinate list. -/
def memCoords (p : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => false
  | q :: qs => coordEq p q || memCoords p qs

/-- Typeclass-free membership test in a `List Nat`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNat x ys

/-- Subtraction-free `Nat` check that `p, q, r ∈ {0, ..., 2m}²` are pairwise distinct and collinear. -/
def isDistinctCollinearTriple (m : Nat) (p q r : Nat × Nat) : Bool :=
  Nat.ble p.1 (2 * m) && Nat.ble p.2 (2 * m) &&
  Nat.ble q.1 (2 * m) && Nat.ble q.2 (2 * m) &&
  Nat.ble r.1 (2 * m) && Nat.ble r.2 (2 * m) &&
  !(coordEq p q) && !(coordEq p r) && !(coordEq q r) &&
  Nat.beq (q.1 * r.2 + q.2 * p.1 + p.2 * r.1) (q.2 * r.1 + q.1 * p.2 + p.1 * r.2)

/-- Build an indexed `NatTrie (Nat × Nat)` mapping `idx + off ↦ coords[off]`. -/
def buildIndexedRepTrie (idx : Nat) : List (Nat × Nat) → NatTrie (Nat × Nat)
  | [] => .empty
  | rep :: rest =>
      withStrictTrie (buildIndexedRepTrie (idx + 1) rest) (fun t =>
        if Nat.ble (idx + 1) trieCap then trieSet t idx rep else t)

/-- Status of a canonical orbit representative in the domain partition. -/
inductive DomainStatus : Type where
  | active : Nat → DomainStatus
  | pruned : DomainStatus
  deriving Repr, DecidableEq

/-- Insert active orbits `(vid = idx, idx + 1, ...)` into `domainTrie` after validating `isValidRep`. -/
def insertActiveDomain (m idx : Nat) (dom : NatTrie DomainStatus) :
    List (Nat × Nat) → Option (NatTrie DomainStatus)
  | [] => some dom
  | rep :: rest =>
      if isValidRep m rep && Nat.ble (idx + 1) trieCap then
        withStrictTrie (trieSet dom (repKey rep) (.active idx)) (fun dom' =>
          insertActiveDomain m (idx + 1) dom' rest)
      else none

/-- Single seed-blocker certificate: 1 or 2 seed orbit indices plus a collinear triple. -/
structure BlockerCert : Type where
  seedIdxs : List Nat
  ptA : Nat × Nat
  ptB : Nat × Nat
  ptC : Nat × Nat
  deriving Repr

/-- Pruning certificate for a non-seed orbit `rep` via `maxDel + 1` disjoint seed blockers. -/
structure PrunedCert : Type where
  rep : Nat × Nat
  blockers : List BlockerCert
  deriving Repr

/-- Checks whether coordinate `p` belongs to `orbitCoords m rep` or `orbitCoords m seed[s]` (`s ∈ sidxs`). -/
def inRepOrSeeds (m : Nat) (seedTrie : NatTrie (Nat × Nat))
    (rep : Nat × Nat) (p : Nat × Nat) : List Nat → Bool
  | [] => memCoords p (orbitCoords m rep)
  | s :: ss =>
      let inSeed := match trieGet seedTrie s with
        | none => false
        | some srep => isValidRep m srep && memCoords p (orbitCoords m srep)
      inSeed || inRepOrSeeds m seedTrie rep p ss

/-- Accumulates `sidxs` into `seen` while checking `< numSeeds` and pairwise disjointness. -/
def addDisjointSeeds (numSeeds : Nat) : List Nat → List Nat → Option (List Nat)
  | seen, [] => some seen
  | seen, s :: ss =>
      if Nat.ble (s + 1) numSeeds && !(memNat s seen) then
        addDisjointSeeds numSeeds (s :: seen) ss
      else none

/-- Walks a list of `BlockerCert`s, checking disjoint seed indices and valid collinear triples. -/
def checkBlockerList (m numSeeds : Nat) (seedTrie : NatTrie (Nat × Nat))
    (rep : Nat × Nat) : List Nat → List BlockerCert → Bool
  | _, [] => true
  | seen, b :: bs =>
      match addDisjointSeeds numSeeds seen b.seedIdxs with
      | none => false
      | some seen' =>
          isDistinctCollinearTriple m b.ptA b.ptB b.ptC &&
          inRepOrSeeds m seedTrie rep b.ptA b.seedIdxs &&
          inRepOrSeeds m seedTrie rep b.ptB b.seedIdxs &&
          inRepOrSeeds m seedTrie rep b.ptC b.seedIdxs &&
          checkBlockerList m numSeeds seedTrie rep seen' bs

/-- Validates a `PrunedCert` (`maxDel + 1` disjoint blockers). -/
def checkPrunedCert (m numSeeds maxDel : Nat) (seedTrie : NatTrie (Nat × Nat))
    (cert : PrunedCert) : Bool :=
  isValidRep m cert.rep &&
  Nat.beq cert.blockers.length (maxDel + 1) &&
  checkBlockerList m numSeeds seedTrie cert.rep [] cert.blockers

/-- Validates every `PrunedCert` in `prunedTree` and inserts `.pruned` into `domainTrie`. -/
def insertPrunedTree (m numSeeds maxDel : Nat) (seedTrie : NatTrie (Nat × Nat)) :
    NatTrie DomainStatus → ProofTree PrunedCert → Option (NatTrie DomainStatus)
  | dom, .leaf cert =>
      if checkPrunedCert m numSeeds maxDel seedTrie cert then
        withStrictTrie (trieSet dom (repKey cert.rep) .pruned) some
      else none
  | dom, .node l r =>
      match insertPrunedTree m numSeeds maxDel seedTrie dom l with
      | none => none
      | some dom' => insertPrunedTree m numSeeds maxDel seedTrie dom' r

/-- Semantic justification tag for an initial CNF clause. -/
inductive ClauseTag : Type where
  | collin : (Nat × Nat) → (Nat × Nat) → (Nat × Nat) → ClauseTag
  | rowAlo : Nat → Nat → ClauseTag
  | diagAlo : ClauseTag
  deriving Repr

/-- Tagged initial CNF clause `(cid, clause, tag)`. -/
structure TaggedClause : Type where
  cid : Nat
  clause : List Lit
  tag : ClauseTag
  deriving Repr

/-- Checks that `clause` contains `¬x_vid` for some active `vid` whose orbit contains `p`. -/
def hasNegOrbitCovering (m : Nat) (activeTrie : NatTrie (Nat × Nat))
    (p : Nat × Nat) : List Lit → Bool
  | [] => false
  | l :: ls =>
      let hit := (!l.1) && match trieGet activeTrie l.2 with
        | none => false
        | some rep => isValidRep m rep && memCoords p (orbitCoords m rep)
      hit || hasNegOrbitCovering m activeTrie p ls

/-- Checks that `clause` contains `+x_vid`. -/
def hasPosVar (vid : Nat) : List Lit → Bool
  | [] => false
  | l :: ls => (l.1 && Nat.beq l.2 vid) || hasPosVar vid ls

/-- Checks columns `0 .. colFuel - 1` of row `r` (omitting `cOmit` and anti-diagonal `r + c = 2m`). -/
def checkRowCols (m : Nat) (dom : NatTrie DomainStatus)
    (clause : List Lit) (r cOmit : Nat) : Nat → Bool
  | 0 => true
  | c + 1 =>
      let okHere :=
        if Nat.beq c cOmit || Nat.beq (r + c) (2 * m) then true
        else
          match trieGet dom (repKey (canonRep m r c)) with
          | none => false
          | some .pruned => true
          | some (.active vid) => hasPosVar vid clause
      okHere && checkRowCols m dom clause r cOmit c

/-- Checks main-diagonal cells `(t, t)` for `t ∈ 0 .. diagFuel - 1`. -/
def checkDiagCols (dom : NatTrie DomainStatus) (clause : List Lit) : Nat → Bool
  | 0 => true
  | t + 1 =>
      let okHere :=
        match trieGet dom (repKey (t, t)) with
        | none => false
        | some .pruned => true
        | some (.active vid) => hasPosVar vid clause
      okHere && checkDiagCols dom clause t

/-- Validates a single `TaggedClause` against `activeTrie` and `domainTrie`. -/
def checkTaggedClause (m : Nat) (activeTrie : NatTrie (Nat × Nat))
    (dom : NatTrie DomainStatus) (tc : TaggedClause) : Bool :=
  match tc.tag with
  | .collin pA pB pC =>
      isDistinctCollinearTriple m pA pB pC &&
      hasNegOrbitCovering m activeTrie pA tc.clause &&
      hasNegOrbitCovering m activeTrie pB tc.clause &&
      hasNegOrbitCovering m activeTrie pC tc.clause
  | .rowAlo r cOmit =>
      Nat.ble r (2 * m) &&
      checkRowCols m dom tc.clause r cOmit (2 * m + 1)
  | .diagAlo =>
      checkDiagCols dom tc.clause m

/-- Strips tags from `ProofTree TaggedClause` to obtain `ProofTree (Nat × List Lit)`. -/
def untagClauseTree : ProofTree TaggedClause → ProofTree (Nat × List Lit)
  | .leaf tc => .leaf (tc.cid, tc.clause)
  | .node l r => .node (untagClauseTree l) (untagClauseTree r)

/-- Validates all pruned orbits and all initial tagged clauses, returning `true` on success. -/
def checkFrontEndSetup (m maxDel : Nat)
    (seedOrbs survOther : List (Nat × Nat))
    (prunedTree : ProofTree PrunedCert)
    (taggedClauses : ProofTree TaggedClause) : Bool :=
  let activeOrbs := seedOrbs ++ survOther
  withStrictTrie (buildIndexedRepTrie 0 seedOrbs) (fun seedTrie =>
    withStrictTrie (buildIndexedRepTrie 1 activeOrbs) (fun activeTrie =>
      match insertActiveDomain m 1 .empty activeOrbs with
      | none => false
      | some domA =>
          withStrictTrie domA (fun domAS =>
            match insertPrunedTree m seedOrbs.length maxDel seedTrie domAS prunedTree with
            | none => false
            | some domFull =>
                withStrictTrie domFull (fun domFullS =>
                  proofTreeAll (checkTaggedClause m activeTrie domFullS) taggedClauses))))

/-- Decodes pairs of printable ASCII characters (`35..84`, `'#'..'T'`) into `List Nat` (`0..2499`),
with zero divisions, zero modulos, and strictly linear variable usage. -/
def decodeBaseFiftyPairs : List Char → List Nat
  | cA :: cB :: rest => ((cA.toNat - 35) * 50 + (cB.toNat - 35)) :: decodeBaseFiftyPairs rest
  | _ => []

def parseBlockersFromNums : List Nat → List BlockerCert
  | sA :: sB :: ax :: ay :: bx :: by_ :: cx :: cy :: rest =>
      let sidxs :=
        if Nat.beq sA 0 then []
        else if Nat.beq sB 0 then [sA - 1]
        else [sA - 1, sB - 1]
      { seedIdxs := sidxs, ptA := (ax, ay), ptB := (bx, by_), ptC := (cx, cy) } ::
        parseBlockersFromNums rest
  | _ => []

def decodePrunedStr (s : String) : PrunedCert :=
  match decodeBaseFiftyPairs s.toList with
  | rx :: ry :: rest => { rep := (rx, ry), blockers := parseBlockersFromNums rest }
  | _ => { rep := (0, 0), blockers := [] }

def decodePrunedStrTree : ProofTree String → ProofTree PrunedCert
  | .leaf s => .leaf (decodePrunedStr s)
  | .node l r => .node (decodePrunedStrTree l) (decodePrunedStrTree r)

def decodeLitsFromNums : List Nat → List Lit
  | [] => []
  | sign :: v :: rest => (Nat.beq sign 1, v) :: decodeLitsFromNums rest
  | [_] => []

def decodeTaggedStr (s : String) : TaggedClause :=
  match decodeBaseFiftyPairs s.toList with
  | cid :: 0 :: ax :: ay :: bx :: by_ :: cx :: cy :: rest =>
      { cid := cid, clause := decodeLitsFromNums rest, tag := .collin (ax, ay) (bx, by_) (cx, cy) }
  | cid :: 1 :: r :: cOmit :: rest =>
      { cid := cid, clause := decodeLitsFromNums rest, tag := .rowAlo r cOmit }
  | cid :: 2 :: rest =>
      { cid := cid, clause := decodeLitsFromNums rest, tag := .diagAlo }
  | _ => { cid := 0, clause := [], tag := .diagAlo }

def decodeTaggedStrTree : ProofTree String → ProofTree TaggedClause
  | .leaf s => .leaf (decodeTaggedStr s)
  | .node l r => .node (decodeTaggedStrTree l) (decodeTaggedStrTree r)

def takeDropLits : Nat → List Nat → List Lit × List Nat
  | 0, xs => ([], xs)
  | k + 1, sign :: v :: rest =>
      match takeDropLits k rest with
      | (ls, hs) => ((Nat.beq sign 1, v) :: ls, hs)
  | _, _ => ([], [])

def decodeLratStepStr (s : String) : LratStep :=
  match decodeBaseFiftyPairs s.toList with
  | cid :: nLits :: rest =>
      match takeDropLits nLits rest with
      | (cl, hs) => { cid := cid, clause := cl, hints := hs }
  | _ => { cid := 0, clause := [], hints := [] }

def decodeLratStrTree : ProofTree String → ProofTree LratStep
  | .leaf s => .leaf (decodeLratStepStr s)
  | .node l r => .node (decodeLratStrTree l) (decodeLratStrTree r)


def decodePrunedNums : List Nat → PrunedCert
  | rx :: ry :: rest => { rep := (rx, ry), blockers := parseBlockersFromNums rest }
  | _ => { rep := (0, 0), blockers := [] }

def decodePrunedNumsTree : ProofTree (List Nat) → ProofTree PrunedCert
  | .leaf ns => .leaf (decodePrunedNums ns)
  | .node l r => .node (decodePrunedNumsTree l) (decodePrunedNumsTree r)

def decodeTaggedNums : List Nat → TaggedClause
  | cid :: 0 :: ax :: ay :: bx :: by_ :: cx :: cy :: rest =>
      { cid := cid, clause := decodeLitsFromNums rest, tag := .collin (ax, ay) (bx, by_) (cx, cy) }
  | cid :: 1 :: r :: cOmit :: rest =>
      { cid := cid, clause := decodeLitsFromNums rest, tag := .rowAlo r cOmit }
  | cid :: 2 :: rest =>
      { cid := cid, clause := decodeLitsFromNums rest, tag := .diagAlo }
  | _ => { cid := 0, clause := [], tag := .diagAlo }

def decodeTaggedNumsTree : ProofTree (List Nat) → ProofTree TaggedClause
  | .leaf ns => .leaf (decodeTaggedNums ns)
  | .node l r => .node (decodeTaggedNumsTree l) (decodeTaggedNumsTree r)

def decodeLratStepNums : List Nat → LratStep
  | cid :: nLits :: rest =>
      match takeDropLits nLits rest with
      | (cl, hs) => { cid := cid, clause := cl, hints := hs }
  | _ => { cid := 0, clause := [], hints := [] }

def decodeLratNumsTree : ProofTree (List Nat) → ProofTree LratStep
  | .leaf ns => .leaf (decodeLratStepNums ns)
  | .node l r => .node (decodeLratNumsTree l) (decodeLratNumsTree r)

def checkPrunedChunk (m maxDel : Nat) (seedOrbs : List (Nat × Nat))
    (prunedTree : ProofTree PrunedCert) : Bool :=
  withStrictTrie (buildIndexedRepTrie 0 seedOrbs) (fun seedTrie =>
    proofTreeAll (checkPrunedCert m seedOrbs.length maxDel seedTrie) prunedTree)

def insertPrunedRepsOnly (m : Nat) :
    NatTrie DomainStatus → ProofTree PrunedCert → Option (NatTrie DomainStatus)
  | dom, .leaf cert =>
      if isValidRep m cert.rep then
        withStrictTrie (trieSet dom (repKey cert.rep) .pruned) some
      else none
  | dom, .node l r =>
      match insertPrunedRepsOnly m dom l with
      | none => none
      | some dom' => insertPrunedRepsOnly m dom' r

def checkTaggedSetup (m : Nat) (seedOrbs survOther : List (Nat × Nat))
    (prunedTree : ProofTree PrunedCert)
    (taggedClauses : ProofTree TaggedClause) : Bool :=
  let activeOrbs := seedOrbs ++ survOther
  withStrictTrie (buildIndexedRepTrie 1 activeOrbs) (fun activeTrie =>
    match insertActiveDomain m 1 .empty activeOrbs with
    | none => false
    | some domA =>
        withStrictTrie domA (fun domAS =>
          match insertPrunedRepsOnly m domAS prunedTree with
          | none => false
          | some domFull =>
              withStrictTrie domFull (fun domFullS =>
                proofTreeAll (checkTaggedClause m activeTrie domFullS) taggedClauses)))

end TruthMines.NoThreeInLineOpenOrders
