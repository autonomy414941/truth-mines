module

/-!
# Pure-Kernel Quotient-DAG Verifier for Batch Insertion

This pure-`Init` module implements a pure-kernel (`0 native_decide`), zero-allocation static-trie
Quotient-DAG decision-tree verifier (`verifyRange` and `verifyRootOfDag`) for unordered
`k`-element batch insertion (`k ≤ 5`) into a sorted `m`-element chain, using direct C++ kernel
`Nat` primitives (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.ble`, `Nat.beq`)
without polymorphic arithmetic typeclass dictionaries or `let`-zeta duplication. Its complete
soundness theorem `verifyQuotientDag_sound` is proved in `QuotientDagBridge.lean`.
-/

@[expose] public section

namespace TruthMines.MinimumComparisonSorting

/-! ## Direct Kernel-Primitive Combinators and Five-Element Tuples -/

def natMin (a b : Nat) : Nat :=
  if Nat.ble a b then a else b

def natMax (a b : Nat) : Nat :=
  if Nat.ble a b then b else a

def powTwo5 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | _ => 32

def hasBit (mask idx : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.div mask (powTwo5 idx)) 2) 1

def setBit (mask idx : Nat) : Nat :=
  if hasBit mask idx then mask else Nat.add mask (powTwo5 idx)

def bitOrTerm (maskA maskB p : Nat) : Nat :=
  if Nat.beq (Nat.mod (Nat.div maskA p) 2) 1 then p
  else if Nat.beq (Nat.mod (Nat.div maskB p) 2) 1 then p
  else 0

def orMask5 (maskA maskB : Nat) : Nat :=
  Nat.add
    (Nat.add (bitOrTerm maskA maskB 1) (bitOrTerm maskA maskB 2))
    (Nat.add (bitOrTerm maskA maskB 4)
      (Nat.add (bitOrTerm maskA maskB 8) (bitOrTerm maskA maskB 16)))

/-- Structural `∀ i < n, f i = true` without list allocation. -/
def forallLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | Nat.succ n, f => forallLt n f && f n

/-- Bounded $\lceil \log_2(\mathrm{len}) \rceil$ without well-founded division recursion. -/
def ceilLogFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, acc, _ => acc
  | Nat.succ fuel, powVal, acc, len =>
      if Nat.ble len powVal then acc
      else ceilLogFuel fuel (Nat.mul powVal 2) (Nat.succ acc) len

def fastCeilLog (len : Nat) : Nat :=
  ceilLogFuel 8 1 0 len

/-- Fixed 5-slot natural-number tuple for $k \le 5$ active elements. -/
structure Tuple5 where
  slot0 : Nat
  slot1 : Nat
  slot2 : Nat
  slot3 : Nat
  slot4 : Nat
  deriving DecidableEq, Repr

def Tuple5.zero : Tuple5 := ⟨0, 0, 0, 0, 0⟩

def Tuple5.get (t : Tuple5) : Nat → Nat
  | 0 => t.slot0
  | 1 => t.slot1
  | 2 => t.slot2
  | 3 => t.slot3
  | _ => t.slot4

def Tuple5.set (t : Tuple5) (idx val : Nat) : Tuple5 :=
  match t with
  | ⟨s0, s1, s2, s3, s4⟩ =>
      match idx with
      | 0 => ⟨val, s1, s2, s3, s4⟩
      | 1 => ⟨s0, val, s2, s3, s4⟩
      | 2 => ⟨s0, s1, val, s3, s4⟩
      | 3 => ⟨s0, s1, s2, val, s4⟩
      | _ => ⟨s0, s1, s2, s3, val⟩

/-- Knowledge state for inserting `numIns` ($\le 5$) elements into a chain of length `chainLen`. -/
structure DagState where
  numIns : Nat
  chainLen : Nat
  loBound : Tuple5
  hiBound : Tuple5
  ordMask : Tuple5
  deriving DecidableEq, Repr

/-- Symmetry witness morphism from a closed child state to a canonical target DAG node. -/
structure DagMorphism where
  shift : Nat
  flip : Bool
  perm : Tuple5
  deriving DecidableEq, Repr

/-- Directed Quotient-DAG edge: `targetCode = 0` is the `k = 1` binary-search base case,
`targetCode = 1` is an inconsistent or fully resolved leaf (`0` comparisons),
and `targetCode = u + 2` references topologically earlier DAG node `u < curIdx`. -/
structure DagEdge where
  targetCode : Nat
  morph : DagMorphism
  deriving DecidableEq, Repr

/-- Read-only binary radix trie over natural-number node indices ($O(\log N)$ lookup). -/
inductive StaticTrie where
  | empty : StaticTrie
  | leaf (here : Nat) : StaticTrie
  | node (here : Option Nat) (evenSub oddSub : StaticTrie) : StaticTrie
  deriving DecidableEq, Repr

def StaticTrie.lookup : Nat → StaticTrie → Nat → Option Nat
  | _, .empty, _ => none
  | _, .leaf here, idx => if Nat.beq idx 0 then some here else none
  | 0, .node here _ _, idx => if Nat.beq idx 0 then here else none
  | Nat.succ fuel, .node here evenSub oddSub, idx =>
      if Nat.beq idx 0 then
        here
      else if Nat.beq (Nat.mod idx 2) 0 then
        StaticTrie.lookup fuel evenSub (Nat.div idx 2)
      else
        StaticTrie.lookup fuel oddSub (Nat.div idx 2)

/-! ## Pure-Kernel Closure, Morphism Checking, and Topological Verifier -/

def stateConsistentBool (st : DagState) : Bool :=
  forallLt st.numIns (fun i =>
    Nat.ble (st.loBound.get i) (st.hiBound.get i) &&
    Nat.ble (st.hiBound.get i) st.chainLen &&
    !hasBit (st.ordMask.get i) i)

def closePairStepRel (i j : Nat) (st : DagState) : DagState :=
  match st with
  | ⟨ni, cl, lo, hi, om⟩ =>
      if Nat.ble (Nat.succ (hi.get i)) (lo.get j) then
        ⟨ni, cl, lo, hi, om.set i (setBit (om.get i) j)⟩
      else
        ⟨ni, cl, lo, hi, om⟩

def closePairStepProp (i j : Nat) (stRel : DagState) : DagState :=
  match stRel with
  | ⟨ni, cl, lo, hi, om⟩ =>
      if hasBit (om.get i) j then
        ⟨ni, cl,
         lo.set j (natMax (lo.get j) (lo.get i)),
         hi.set i (natMin (hi.get i) (hi.get j)),
         om.set i (orMask5 (om.get i) (om.get j))⟩
      else
        ⟨ni, cl, lo, hi, om⟩

/-- Atomic transitive/interval propagation step for ordered index pair `(i, j)`. -/
def closePairStep (i j : Nat) (st : DagState) : DagState :=
  if Nat.beq i j || !Nat.ble (Nat.succ i) st.numIns || !Nat.ble (Nat.succ j) st.numIns then
    st
  else
    closePairStepProp i j (closePairStepRel i j st)

def sweepCols (i : Nat) : Nat → DagState → DagState
  | 0, st => st
  | Nat.succ col, st => closePairStep i col (sweepCols i col st)

def sweepRows (numCols : Nat) : Nat → DagState → DagState
  | 0, st => st
  | Nat.succ row, st => sweepCols row numCols (sweepRows numCols row st)

/-- Single sweep of interval/order closure followed by consistency check. -/
def closeOnePass (st : DagState) : Option DagState :=
  if !stateConsistentBool st then
    none
  else
    match sweepRows st.numIns st.numIns st with
    | ⟨ni, cl, lo, hi, om⟩ =>
        if stateConsistentBool ⟨ni, cl, lo, hi, om⟩ then some ⟨ni, cl, lo, hi, om⟩ else none

/-- Fixed two-pass closure (sufficient for all $k \le 5$ Quotient-DAG transitions). -/
def closeTwoPasses (st : DagState) : Option DagState :=
  match closeOnePass st with
  | none => none
  | some mid => closeOnePass mid

/-- Check whether every element's chain slot is uniquely pinned and all pairs are ordered. -/
def isResolvedBool (st : DagState) : Bool :=
  forallLt st.numIns (fun i => Nat.beq (st.loBound.get i) (st.hiBound.get i)) &&
  forallLt st.numIns (fun i =>
    forallLt st.numIns (fun j =>
      Nat.beq i j || hasBit (st.ordMask.get i) j || hasBit (st.ordMask.get j) i))

/-- Check that `perm` restricts to a bijection on `0 .. k - 1`. -/
def isPermBool (k : Nat) (perm : Tuple5) : Bool :=
  forallLt k (fun a => Nat.ble (Nat.succ (perm.get a)) k) &&
  forallLt k (fun a =>
    forallLt k (fun b =>
      Nat.beq a b || !Nat.beq (perm.get a) (perm.get b)))

/-- Check that `mp` is a valid knowledge-forgetting morphism from `ch` to `tgt`. -/
def checkMorphismBool (ch tgt : DagState) (mp : DagMorphism) : Bool :=
  Nat.beq ch.numIns tgt.numIns &&
  Nat.ble (Nat.add mp.shift tgt.chainLen) ch.chainLen &&
  isPermBool tgt.numIns mp.perm &&
  forallLt tgt.numIns (fun a =>
    Nat.ble
      (if mp.flip then Nat.sub (Nat.add mp.shift tgt.chainLen) (tgt.hiBound.get a)
       else Nat.add mp.shift (tgt.loBound.get a))
      (ch.loBound.get (mp.perm.get a)) &&
    Nat.ble
      (ch.hiBound.get (mp.perm.get a))
      (if mp.flip then Nat.sub (Nat.add mp.shift tgt.chainLen) (tgt.loBound.get a)
       else Nat.add mp.shift (tgt.hiBound.get a)) &&
    forallLt tgt.numIns (fun b =>
      if hasBit (tgt.ordMask.get a) b then
        if mp.flip then hasBit (ch.ordMask.get (mp.perm.get b)) (mp.perm.get a)
        else hasBit (ch.ordMask.get (mp.perm.get a)) (mp.perm.get b)
      else
        true))

/-- Build the sub-state + original-index map for elements matching `keepOne` in `mask`. -/
def collectSplitIndices (k mask : Nat) (keepOne : Bool) : Nat → Nat × Tuple5
  | 0 => (0, Tuple5.zero)
  | Nat.succ idx =>
      match collectSplitIndices k mask keepOne idx with
      | (cnt, orig) =>
          if Bool.beq (hasBit mask idx) keepOne then
            (Nat.succ cnt, orig.set cnt idx)
          else
            (cnt, orig)

def buildSplitRelRow (st : DagState) (subK : Nat) (orig : Tuple5) (a : Nat) : Nat → Nat
  | 0 => 0
  | Nat.succ b =>
      if hasBit (st.ordMask.get (orig.get a)) (orig.get b) then
        setBit (buildSplitRelRow st subK orig a b) b
      else
        buildSplitRelRow st subK orig a b

def fillSplitState (st : DagState) (subK : Nat) (orig : Tuple5) :
    Nat → Tuple5 × Tuple5 × Tuple5
  | 0 => (Tuple5.zero, Tuple5.zero, Tuple5.zero)
  | Nat.succ a =>
      match fillSplitState st subK orig a with
      | (loAcc, hiAcc, relAcc) =>
          (loAcc.set a (st.loBound.get (orig.get a)),
           hiAcc.set a (st.hiBound.get (orig.get a)),
           relAcc.set a (buildSplitRelRow st subK orig a subK))

def splitSubstate (st : DagState) (mask : Nat) (keepOne : Bool) : DagState × Tuple5 :=
  match collectSplitIndices st.numIns mask keepOne st.numIns with
  | (subK, orig) =>
      match fillSplitState st subK orig subK with
      | (loSub, hiSub, relSub) =>
          ({ numIns := subK
             chainLen := st.chainLen
             loBound := loSub
             hiBound := hiSub
             ordMask := relSub }, orig)

def addRelEdge (st : DagState) (a b : Nat) : DagState :=
  match st with
  | ⟨ni, cl, lo, hi, om⟩ => ⟨ni, cl, lo, hi, om.set a (setBit (om.get a) b)⟩

def tightenHiEdge (st : DagState) (a q : Nat) : DagState :=
  match st with
  | ⟨ni, cl, lo, hi, om⟩ => ⟨ni, cl, lo, hi.set a (natMin (hi.get a) q), om⟩

def tightenLoEdge (st : DagState) (a qSucc : Nat) : DagState :=
  match st with
  | ⟨ni, cl, lo, hi, om⟩ => ⟨ni, cl, lo.set a (natMax (lo.get a) qSucc), hi, om⟩

/-! ## Packed Node Decoding (`let`-Free Direct Powers of Two) -/

def unpackTuple5 (p : Nat) : Tuple5 :=
  ⟨Nat.mod p 64,
   Nat.mod (Nat.div p 64) 64,
   Nat.mod (Nat.div p 4096) 64,
   Nat.mod (Nat.div p 262144) 64,
   Nat.mod (Nat.div p 16777216) 64⟩

def unpackMorphism (p : Nat) : DagMorphism :=
  { shift := Nat.mod p 64
    flip := Nat.beq (Nat.mod (Nat.div p 64) 64) 1
    perm := unpackTuple5 (Nat.div p 4096) }

def unpackEdge (p : Nat) : DagEdge :=
  { targetCode := Nat.mod p 262144
    morph := unpackMorphism (Nat.div p 262144) }

def unpackStateOnly (p : Nat) : DagState :=
  { numIns := Nat.mod p 64
    chainLen := Nat.mod (Nat.div p 64) 64
    loBound := unpackTuple5 (Nat.div p 4096)
    hiBound := unpackTuple5 (Nat.div p 4398046511104)
    ordMask := unpackTuple5 (Nat.div p 4722366482869645213696) }

def unpackBudOnly (p : Nat) : Nat :=
  Nat.mod (Nat.div p 5070602400912917605986812821504) 64

structure DagNode where
  st : DagState
  bud : Nat
  kind : Nat
  actA : Nat
  actB : Nat
  edgeFirst : DagEdge
  edgeSecond : DagEdge
  deriving DecidableEq, Repr

def unpackDagNode (p : Nat) : DagNode :=
  { st := unpackStateOnly p
    bud := unpackBudOnly p
    kind := Nat.mod (Nat.div p 324518553658426726783156020576256) 64
    actA := Nat.mod (Nat.div p 20769187434139310514121985316880384) 64
    actB := Nat.mod (Nat.div p 1329227995784915872903807060280344576) 64
    edgeFirst := unpackEdge (Nat.div p 85070591730234615865843651857942052864)
    edgeSecond := unpackEdge (Nat.div p 98079714615416886934934209737619787751599303819750539264) }

def trieFuel : Nat := 15

/-- Verify an outgoing Quotient-DAG edge from unclosed child `rawChild` of node `curIdx`,
enforcing strict topological acyclicity `ed.targetCode - 2 < curIdx`. -/
def verifyEdgeAt (dag : StaticTrie) (curIdx : Nat) (rawChild : DagState) (ed : DagEdge) :
    Option Nat :=
  match closeTwoPasses rawChild with
  | none =>
      if Nat.beq ed.targetCode 1 then some 0 else none
  | some ch =>
      if Nat.beq ed.targetCode 1 then
        if isResolvedBool ch then some 0 else none
      else if Nat.beq ed.targetCode 0 then
        if Nat.beq ch.numIns 1 &&
           Nat.ble (Nat.succ (Nat.sub (ch.hiBound.get 0) (ch.loBound.get 0))) 256 then
          some (fastCeilLog (Nat.succ (Nat.sub (ch.hiBound.get 0) (ch.loBound.get 0))))
        else
          none
      else
        if !Nat.ble (Nat.succ (Nat.sub ed.targetCode 2)) curIdx then
          none
        else
          match StaticTrie.lookup trieFuel dag (Nat.sub ed.targetCode 2) with
          | none => none
          | some tgtPacked =>
              if checkMorphismBool ch (unpackStateOnly tgtPacked) ed.morph then
                some (unpackBudOnly tgtPacked)
              else
                none

/-- Verify node `idx` inside static Quotient-DAG `dag`. -/
def verifyNodeAt (dag : StaticTrie) (idx : Nat) : Bool :=
  match StaticTrie.lookup trieFuel dag idx with
  | none => false
  | some packed =>
      match unpackDagNode packed with
      | ⟨st, bud, kind, actA, actB, edgeFirst, edgeSecond⟩ =>
          if !Nat.ble 1 st.numIns || !Nat.ble st.numIns 5 || !stateConsistentBool st then
            false
          else if Nat.beq kind 0 then
            if Nat.ble (Nat.succ actA) st.numIns && Nat.ble (Nat.succ actB) st.numIns &&
               !Nat.beq actA actB then
              match verifyEdgeAt dag idx (addRelEdge st actA actB) edgeFirst,
                    verifyEdgeAt dag idx (addRelEdge st actB actA) edgeSecond with
              | some cFirst, some cSecond => Nat.ble (Nat.succ (natMax cFirst cSecond)) bud
              | _, _ => false
            else
              false
          else if Nat.beq kind 1 then
            if Nat.ble (Nat.succ actA) st.numIns && Nat.ble (Nat.succ actB) st.chainLen then
              match verifyEdgeAt dag idx (tightenHiEdge st actA actB) edgeFirst,
                    verifyEdgeAt dag idx (tightenLoEdge st actA (Nat.succ actB)) edgeSecond with
              | some cFirst, some cSecond => Nat.ble (Nat.succ (natMax cFirst cSecond)) bud
              | _, _ => false
            else
              false
          else if Nat.beq kind 2 then
            match splitSubstate st actA true, splitSubstate st actA false with
            | (stLeft, _), (stRight, _) =>
                if Nat.ble 1 stLeft.numIns && Nat.ble 1 stRight.numIns &&
                   forallLt st.numIns (fun i =>
                     forallLt st.numIns (fun j =>
                       if hasBit actA i && !hasBit actA j then
                         hasBit (st.ordMask.get i) j
                       else
                         true)) then
                  match verifyEdgeAt dag idx stLeft edgeFirst,
                        verifyEdgeAt dag idx stRight edgeSecond with
                  | some cLeft, some cRight => Nat.ble (Nat.add cLeft cRight) bud
                  | _, _ => false
                else
                  false
          else
            false

/-- Verify `cnt` consecutive Quotient-DAG nodes starting at `start`. -/
def verifyRange (dag : StaticTrie) : Nat → Nat → Bool
  | _, 0 => true
  | start, Nat.succ cnt =>
      verifyNodeAt dag start && verifyRange dag (Nat.succ start) cnt

def initHi5 (m k : Nat) : Tuple5 :=
  { slot0 := if Nat.ble 1 k then m else 0
    slot1 := if Nat.ble 2 k then m else 0
    slot2 := if Nat.ble 3 k then m else 0
    slot3 := if Nat.ble 4 k then m else 0
    slot4 := if Nat.ble 5 k then m else 0 }

def initialRootState (m k : Nat) : DagState :=
  { numIns := k
    chainLen := m
    loBound := Tuple5.zero
    hiBound := initHi5 m k
    ordMask := Tuple5.zero }

/-- Verify that `rootIdx < numNodes` in `dag` witnesses `BatchInsertable m k d`. -/
def verifyRootOfDag (dag : StaticTrie) (numNodes rootIdx packedRootMorph m k d : Nat) : Bool :=
  Nat.ble 1 k && Nat.ble k 5 && Nat.ble (Nat.succ rootIdx) numNodes &&
  match StaticTrie.lookup trieFuel dag rootIdx with
  | none => false
  | some rootPacked =>
      Nat.ble (unpackBudOnly rootPacked) d &&
      checkMorphismBool (initialRootState m k) (unpackStateOnly rootPacked)
        (unpackMorphism packedRootMorph)

end TruthMines.MinimumComparisonSorting
