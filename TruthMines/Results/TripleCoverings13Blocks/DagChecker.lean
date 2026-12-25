module


/-!
# Kernel-Evaluated DAG Checker for Seven-Light Six-Heavy Profiles

Decidable finite-state DAG verifier for refuting `ValidSevenSixProfile` on `Fin 13` via
`by decide +kernel`. Every function in this module uses direct structural recursion without
`WellFounded.fix`, `Nat.div`, or derived `DecidableEq` instances so that Lean's kernel reduces
`checkDagSlice` cleanly.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TripleCoverings13Blocks

/-- Explicit 13-bit mask representing a subset of `{0, ..., 12}`. -/
structure Mask13 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool

def Mask13.empty : Mask13 :=
  ⟨false, false, false, false, false, false, false, false, false, false, false, false, false⟩

def Mask13.firstSix : Mask13 :=
  ⟨true, true, true, true, true, true, false, false, false, false, false, false, false⟩

def Mask13.secondOverlapThree : Mask13 :=
  ⟨true, true, true, false, false, false, true, true, true, false, false, false, false⟩

def Mask13.secondOverlapFour : Mask13 :=
  ⟨true, true, true, true, false, false, true, true, false, false, false, false, false⟩

def Mask13.setTrue (m : Mask13) : Nat → Mask13
  | 0 => { m with b0 := true }
  | 1 => { m with b1 := true }
  | 2 => { m with b2 := true }
  | 3 => { m with b3 := true }
  | 4 => { m with b4 := true }
  | 5 => { m with b5 := true }
  | 6 => { m with b6 := true }
  | 7 => { m with b7 := true }
  | 8 => { m with b8 := true }
  | 9 => { m with b9 := true }
  | 10 => { m with b10 := true }
  | 11 => { m with b11 := true }
  | 12 => { m with b12 := true }
  | _ => m

def Mask13.beq (a b : Mask13) : Bool :=
  Bool.beq a.b0 b.b0 && Bool.beq a.b1 b.b1 && Bool.beq a.b2 b.b2 &&
  Bool.beq a.b3 b.b3 && Bool.beq a.b4 b.b4 && Bool.beq a.b5 b.b5 &&
  Bool.beq a.b6 b.b6 && Bool.beq a.b7 b.b7 && Bool.beq a.b8 b.b8 &&
  Bool.beq a.b9 b.b9 && Bool.beq a.b10 b.b10 && Bool.beq a.b11 b.b11 &&
  Bool.beq a.b12 b.b12

def Mask13.getIdx (m : Mask13) : Nat → Bool
  | 0 => m.b0
  | 1 => m.b1
  | 2 => m.b2
  | 3 => m.b3
  | 4 => m.b4
  | 5 => m.b5
  | 6 => m.b6
  | 7 => m.b7
  | 8 => m.b8
  | 9 => m.b9
  | 10 => m.b10
  | 11 => m.b11
  | 12 => m.b12
  | _ => false

def b2n (b : Bool) : Nat := if b then 1 else 0

def Mask13.interCount (a b : Mask13) : Nat :=
  b2n (a.b0 && b.b0) + b2n (a.b1 && b.b1) + b2n (a.b2 && b.b2) +
  b2n (a.b3 && b.b3) + b2n (a.b4 && b.b4) + b2n (a.b5 && b.b5) +
  b2n (a.b6 && b.b6) + b2n (a.b7 && b.b7) + b2n (a.b8 && b.b8) +
  b2n (a.b9 && b.b9) + b2n (a.b10 && b.b10) + b2n (a.b11 && b.b11) +
  b2n (a.b12 && b.b12)

def Mask13.meets3 (a b c : Mask13) : Bool :=
  (a.b0 && b.b0 && c.b0) || (a.b1 && b.b1 && c.b1) || (a.b2 && b.b2 && c.b2) ||
  (a.b3 && b.b3 && c.b3) || (a.b4 && b.b4 && c.b4) || (a.b5 && b.b5 && c.b5) ||
  (a.b6 && b.b6 && c.b6) || (a.b7 && b.b7 && c.b7) || (a.b8 && b.b8 && c.b8) ||
  (a.b9 && b.b9 && c.b9) || (a.b10 && b.b10 && c.b10) || (a.b11 && b.b11 && c.b11) ||
  (a.b12 && b.b12 && c.b12)

def Mask13.pairMeetsComp (a b c : Mask13) : Bool :=
  (a.b0 && b.b0 && !c.b0) || (a.b1 && b.b1 && !c.b1) || (a.b2 && b.b2 && !c.b2) ||
  (a.b3 && b.b3 && !c.b3) || (a.b4 && b.b4 && !c.b4) || (a.b5 && b.b5 && !c.b5) ||
  (a.b6 && b.b6 && !c.b6) || (a.b7 && b.b7 && !c.b7) || (a.b8 && b.b8 && !c.b8) ||
  (a.b9 && b.b9 && !c.b9) || (a.b10 && b.b10 && !c.b10) || (a.b11 && b.b11 && !c.b11) ||
  (a.b12 && b.b12 && !c.b12)

/-- Accumulated total count and per-column incidence counts across a list of masks. -/
structure Counts13 where
  total : Nat
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat
  c8 : Nat
  c9 : Nat
  c10 : Nat
  c11 : Nat
  c12 : Nat

def Counts13.zero : Counts13 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Counts13.getCol (cc : Counts13) : Nat → Nat
  | 0 => cc.c0
  | 1 => cc.c1
  | 2 => cc.c2
  | 3 => cc.c3
  | 4 => cc.c4
  | 5 => cc.c5
  | 6 => cc.c6
  | 7 => cc.c7
  | 8 => cc.c8
  | 9 => cc.c9
  | 10 => cc.c10
  | 11 => cc.c11
  | 12 => cc.c12
  | _ => 0

def Counts13.addMask (m : Mask13) (acc : Counts13) : Counts13 :=
  ⟨acc.total + 1,
   acc.c0 + b2n m.b0, acc.c1 + b2n m.b1, acc.c2 + b2n m.b2, acc.c3 + b2n m.b3,
   acc.c4 + b2n m.b4, acc.c5 + b2n m.b5, acc.c6 + b2n m.b6, acc.c7 + b2n m.b7,
   acc.c8 + b2n m.b8, acc.c9 + b2n m.b9, acc.c10 + b2n m.b10, acc.c11 + b2n m.b11,
   acc.c12 + b2n m.b12⟩

def sumMaskCounts : List Mask13 → Counts13 → Counts13
  | [], acc => acc
  | m :: ms, acc => sumMaskCounts ms (Counts13.addMask m acc)

/-- Explicit permutation table on `{0, ..., 12}`. -/
structure ColPerm13 where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  p6 : Nat
  p7 : Nat
  p8 : Nat
  p9 : Nat
  p10 : Nat
  p11 : Nat
  p12 : Nat

def ColPerm13.getIdx (p : ColPerm13) : Nat → Nat
  | 0 => p.p0
  | 1 => p.p1
  | 2 => p.p2
  | 3 => p.p3
  | 4 => p.p4
  | 5 => p.p5
  | 6 => p.p6
  | 7 => p.p7
  | 8 => p.p8
  | 9 => p.p9
  | 10 => p.p10
  | 11 => p.p11
  | 12 => p.p12
  | _ => 13

def ColPerm13.valid13 (p : ColPerm13) : Bool :=
  Nat.blt p.p0 13 && Nat.blt p.p1 13 && Nat.blt p.p2 13 && Nat.blt p.p3 13 &&
  Nat.blt p.p4 13 && Nat.blt p.p5 13 && Nat.blt p.p6 13 && Nat.blt p.p7 13 &&
  Nat.blt p.p8 13 && Nat.blt p.p9 13 && Nat.blt p.p10 13 && Nat.blt p.p11 13 &&
  Nat.blt p.p12 13

def ColPerm13.isLeftInv (fwd inv : ColPerm13) : Bool :=
  Nat.beq (inv.getIdx fwd.p0) 0 && Nat.beq (inv.getIdx fwd.p1) 1 &&
  Nat.beq (inv.getIdx fwd.p2) 2 && Nat.beq (inv.getIdx fwd.p3) 3 &&
  Nat.beq (inv.getIdx fwd.p4) 4 && Nat.beq (inv.getIdx fwd.p5) 5 &&
  Nat.beq (inv.getIdx fwd.p6) 6 && Nat.beq (inv.getIdx fwd.p7) 7 &&
  Nat.beq (inv.getIdx fwd.p8) 8 && Nat.beq (inv.getIdx fwd.p9) 9 &&
  Nat.beq (inv.getIdx fwd.p10) 10 && Nat.beq (inv.getIdx fwd.p11) 11 &&
  Nat.beq (inv.getIdx fwd.p12) 12

def Mask13.permByInv (inv : ColPerm13) (m : Mask13) : Mask13 :=
  ⟨m.getIdx inv.p0, m.getIdx inv.p1, m.getIdx inv.p2, m.getIdx inv.p3,
   m.getIdx inv.p4, m.getIdx inv.p5, m.getIdx inv.p6, m.getIdx inv.p7,
   m.getIdx inv.p8, m.getIdx inv.p9, m.getIdx inv.p10, m.getIdx inv.p11,
   m.getIdx inv.p12⟩

def allIndexes13 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

def chooseFromIndices : List Nat → Nat → Mask13 → List Mask13 → List Mask13
  | _, 0, m, acc => m :: acc
  | [], _ + 1, _, acc => acc
  | idx :: rest, k + 1, m, acc =>
    chooseFromIndices rest (k + 1) m (chooseFromIndices rest k (Mask13.setTrue m idx) acc)

def allMasks6 : List Mask13 :=
  chooseFromIndices allIndexes13 6 Mask13.empty []

def splitClassByRow (r : Mask13) : List Nat → List Nat × List Nat
  | [] => ([], [])
  | i :: is =>
    let p := splitClassByRow r is
    if r.getIdx i then (i :: p.1, p.2) else (p.1, i :: p.2)

def refineClassesByRow (r : Mask13) : List (List Nat) → List (List Nat)
  | [] => []
  | cls :: rest =>
    let p := splitClassByRow r cls
    match p.1, p.2 with
    | [], [] => refineClassesByRow r rest
    | c1, [] => c1 :: refineClassesByRow r rest
    | [], c0 => c0 :: refineClassesByRow r rest
    | c1, c0 => c1 :: c0 :: refineClassesByRow r rest

def classesOfRowsAux : List Mask13 → List (List Nat) → List (List Nat)
  | [], cls => cls
  | r :: rs, cls => classesOfRowsAux rs (refineClassesByRow r cls)

def classesOfRows (rows : List Mask13) : List (List Nat) :=
  classesOfRowsAux rows [allIndexes13]

def extendByClass : List Nat → Mask13 → Nat → (Mask13 → Nat → List Mask13) → List Mask13
  | [], m, rem, k => k m rem
  | _ :: _, m, 0, k => k m 0
  | idx :: rest, m, r + 1, k =>
    k m (r + 1) ++ extendByClass rest (Mask13.setTrue m idx) r k

def genInitialSegFrom : List (List Nat) → Mask13 → Nat → List Mask13
  | [], m, 0 => [m]
  | [], _, _ + 1 => []
  | cls :: rest, m, rem =>
    extendByClass cls m rem (fun m' rem' => genInitialSegFrom rest m' rem')

def genInitialSegMasks (cls : List (List Nat)) : List Mask13 :=
  genInitialSegFrom cls Mask13.empty 6

def demNat (a : Nat) : Nat :=
  2 + (if Nat.ble 2 a then 1 else 0) + (if Nat.ble 6 a then 1 else 0)

def freeNat (a rem : Nat) : Nat :=
  if Nat.ble 6 a then rem
  else if Nat.ble 2 a then Nat.min rem (5 - a)
  else Nat.min rem (1 - a)

def earlyDemandCounts (rc : Counts13) : Bool :=
  Nat.ble rc.total 7 &&
  let rem := 7 - rc.total
  let td :=
    demNat rc.c0 + demNat rc.c1 + demNat rc.c2 + demNat rc.c3 + demNat rc.c4 +
    demNat rc.c5 + demNat rc.c6 + demNat rc.c7 + demNat rc.c8 + demNat rc.c9 +
    demNat rc.c10 + demNat rc.c11 + demNat rc.c12
  let fsum :=
    freeNat rc.c0 rem + freeNat rc.c1 rem + freeNat rc.c2 rem + freeNat rc.c3 rem +
    freeNat rc.c4 rem + freeNat rc.c5 rem + freeNat rc.c6 rem + freeNat rc.c7 rem +
    freeNat rc.c8 rem + freeNat rc.c9 rem + freeNat rc.c10 rem + freeNat rc.c11 rem +
    freeNat rc.c12 rem
  Nat.ble td 36 && Nat.ble (6 * rem) (fsum + (36 - td) * rem)

def compAvailCounts (rc cc : Counts13) : Bool :=
  Nat.ble 6 cc.total &&
  Nat.ble (demNat rc.c0) cc.c0 && Nat.ble (demNat rc.c1) cc.c1 &&
  Nat.ble (demNat rc.c2) cc.c2 && Nat.ble (demNat rc.c3) cc.c3 &&
  Nat.ble (demNat rc.c4) cc.c4 && Nat.ble (demNat rc.c5) cc.c5 &&
  Nat.ble (demNat rc.c6) cc.c6 && Nat.ble (demNat rc.c7) cc.c7 &&
  Nat.ble (demNat rc.c8) cc.c8 && Nat.ble (demNat rc.c9) cc.c9 &&
  Nat.ble (demNat rc.c10) cc.c10 && Nat.ble (demNat rc.c11) cc.c11 &&
  Nat.ble (demNat rc.c12) cc.c12

def allInter3 (c : Mask13) : List Mask13 → Bool
  | [] => true
  | r :: rs => Nat.beq (Mask13.interCount r c) 3 && allInter3 c rs

def allWithOneMeetsComp (r1 c : Mask13) : List Mask13 → Bool
  | [] => true
  | r2 :: rs => Mask13.pairMeetsComp r1 r2 c && allWithOneMeetsComp r1 c rs

def allPairsMeetComp (c : Mask13) : List Mask13 → Bool
  | [] => true
  | r1 :: rs => allWithOneMeetsComp r1 c rs && allPairsMeetComp c rs

def filterValidCompsAcc (rows : List Mask13) : List Mask13 → List Mask13 → List Mask13
  | [], acc => acc
  | c :: cs, acc =>
    if allInter3 c rows && allPairsMeetComp c rows then
      filterValidCompsAcc rows cs (c :: acc)
    else
      filterValidCompsAcc rows cs acc

def countStepComps (rows : List Mask13) (x : Mask13) : List Mask13 → Counts13 → Counts13
  | [], acc => acc
  | c :: cs, acc =>
    if Nat.beq (Mask13.interCount x c) 3 && allWithOneMeetsComp x c rows then
      countStepComps rows x cs (Counts13.addMask c acc)
    else
      countStepComps rows x cs acc

def allWithOneMeets3 (x r1 : Mask13) : List Mask13 → Bool
  | [] => true
  | r2 :: rs => Mask13.meets3 x r1 r2 && allWithOneMeets3 x r1 rs

def allPairsMeet3 (x : Mask13) : List Mask13 → Bool
  | [] => true
  | r1 :: rs => allWithOneMeets3 x r1 rs && allPairsMeet3 x rs

/-- Directed edge in the symmetry-reduced search DAG carrying an explicit bidirectional
column-permutation witness `(fwd, inv)`. -/
structure DagEdge where
  cand : Mask13
  offset : Nat
  fwd : ColPerm13
  inv : ColPerm13

/-- Branching node in the symmetry-reduced search DAG. -/
structure DagNode where
  rows : List Mask13
  edges : List DagEdge

def listContainsMask (m : Mask13) : List Mask13 → Bool
  | [] => false
  | x :: xs => Mask13.beq m x || listContainsMask m xs

def allInMaskList (ys : List Mask13) : List Mask13 → Bool
  | [] => true
  | x :: xs => listContainsMask x ys && allInMaskList ys xs

def pairwiseNeMasks : List Mask13 → Bool
  | [] => true
  | x :: xs => !listContainsMask x xs && pairwiseNeMasks xs

def mapPermByInv (inv : ColPerm13) : List Mask13 → List Mask13
  | [] => []
  | m :: ms => Mask13.permByInv inv m :: mapPermByInv inv ms

def nthDagNode : List DagNode → Nat → Option DagNode
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthDagNode xs n

def checkEdgeMatch (rows : List Mask13) (cand : Mask13) (suffix : List DagNode) :
    List DagEdge → Bool
  | [] => false
  | e :: es =>
    if Mask13.beq e.cand cand then
      match nthDagNode suffix e.offset with
      | none => false
      | some target =>
        ColPerm13.valid13 e.fwd && ColPerm13.valid13 e.inv &&
        ColPerm13.isLeftInv e.fwd e.inv && ColPerm13.isLeftInv e.inv e.fwd &&
        Nat.beq target.rows.length (rows.length + 1) &&
        let mapped := mapPermByInv e.inv (cand :: rows)
        allInMaskList target.rows mapped && allInMaskList mapped target.rows
    else
      checkEdgeMatch rows cand suffix es

def checkCandsLoop (rows : List Mask13) (rowCounts : Counts13)
    (baseComps : List Mask13) (edges : List DagEdge) (suffix : List DagNode) :
    List Mask13 → Bool
  | [] => true
  | x :: xs =>
    let okHere :=
      if allInter3 x rows && allPairsMeet3 x rows then
        let nxtCounts := Counts13.addMask x rowCounts
        if earlyDemandCounts nxtCounts then
          let cc := countStepComps rows x baseComps Counts13.zero
          if compAvailCounts nxtCounts cc then
            checkEdgeMatch rows x suffix edges
          else true
        else true
      else true
    okHere && checkCandsLoop rows rowCounts baseComps edges suffix xs

def withForcedMasks (xs : List Mask13) (k : List Mask13 → Bool) : Bool :=
  match xs with
  | [] => k []
  | m :: ms => k (m :: ms)

def checkNode (masks6 : List Mask13) (node : DagNode) (suffix : List DagNode) : Bool :=
  Nat.ble 2 node.rows.length && Nat.ble node.rows.length 6 &&
  pairwiseNeMasks node.rows &&
  let rowCounts := sumMaskCounts node.rows Counts13.zero
  let cands := genInitialSegMasks (classesOfRows node.rows)
  withForcedMasks (filterValidCompsAcc node.rows masks6 []) fun baseComps =>
    checkCandsLoop node.rows rowCounts baseComps node.edges suffix cands

def checkDagRange (masks6 : List Mask13) : Nat → Nat → List DagNode → Bool
  | _, 0, _ => true
  | _, _ + 1, [] => false
  | 0, c + 1, n :: ns => checkNode masks6 n ns && checkDagRange masks6 0 c ns
  | s + 1, c + 1, _ :: ns => checkDagRange masks6 s (c + 1) ns

def checkDagSlice (dag : List DagNode) (start count : Nat) : Bool :=
  withForcedMasks allMasks6 fun masks6 =>
    checkDagRange masks6 start count dag

def checkDagAux (masks6 : List Mask13) : List DagNode → Bool
  | [] => true
  | n :: ns => checkNode masks6 n ns && checkDagAux masks6 ns

def checkDag (dag : List DagNode) : Bool :=
  withForcedMasks allMasks6 fun masks6 =>
    checkDagAux masks6 dag

theorem checkDagRange_append (masks6 : List Mask13) :
    ∀ (a start b : Nat) (dag : List DagNode),
      checkDagRange masks6 start a dag = true →
      checkDagRange masks6 (start + a) b dag = true →
      checkDagRange masks6 start (a + b) dag = true
  | 0, start, b, dag, _, h2 => by
    have hs : start + 0 = start := Nat.add_zero start
    have hb : 0 + b = b := Nat.zero_add b
    rw [hs] at h2
    rw [hb]
    exact h2
  | a + 1, start, _, [], h1, _ => by
    cases start <;> simp [checkDagRange] at h1
  | a + 1, 0, 0, _ :: _, h1, _ => by
    have ha : a + 1 + 0 = a + 1 := Nat.add_zero (a + 1)
    rw [ha]
    exact h1
  | a + 1, 0, b + 1, n :: ns, h1, h2 => by
    have h0 : 0 + (a + 1) = a + 1 := Nat.zero_add (a + 1)
    rw [h0] at h2
    simp only [checkDagRange] at h2
    have h0a : 0 + a = a := Nat.zero_add a
    have h2' : checkDagRange masks6 (0 + a) (b + 1) ns = true := by
      rw [h0a]; exact h2
    have hab : a + 1 + (b + 1) = (a + (b + 1)) + 1 := by omega
    rw [hab]
    simp only [checkDagRange, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, checkDagRange_append masks6 a 0 (b + 1) ns h1.2 h2'⟩
  | a + 1, s + 1, 0, _ :: _, h1, _ => by
    have ha : a + 1 + 0 = a + 1 := Nat.add_zero (a + 1)
    rw [ha]
    exact h1
  | a + 1, s + 1, b + 1, _ :: ns, h1, h2 => by
    have hsa : s + 1 + (a + 1) = (s + (a + 1)) + 1 := Nat.succ_add s (a + 1)
    rw [hsa] at h2
    simp only [checkDagRange] at h1 h2 ⊢
    exact checkDagRange_append masks6 (a + 1) s (b + 1) ns h1 h2

theorem checkDagRange_full_eq_aux (masks6 : List Mask13) :
    ∀ (dag : List DagNode), checkDagRange masks6 0 dag.length dag = checkDagAux masks6 dag
  | [] => rfl
  | n :: ns => by
    simp only [List.length_cons, checkDagRange, checkDagAux]
    rw [checkDagRange_full_eq_aux masks6 ns]

theorem checkDag_of_slices (dag : List DagNode) (a b : Nat) (hlen : a + b = dag.length)
    (h1 : checkDagSlice dag 0 a = true) (h2 : checkDagSlice dag a b = true) :
    checkDag dag = true := by
  unfold checkDag
  unfold checkDagSlice at h1 h2
  have h0a : 0 + a = a := Nat.zero_add a
  cases h : allMasks6 with
  | nil =>
    simp only [h, withForcedMasks] at h1 h2 ⊢
    rw [← checkDagRange_full_eq_aux [] dag, ← hlen]
    exact checkDagRange_append [] a 0 b dag h1 (by rw [h0a]; exact h2)
  | cons m0 ms =>
    simp only [h, withForcedMasks] at h1 h2 ⊢
    rw [← checkDagRange_full_eq_aux (m0 :: ms) dag, ← hlen]
    exact checkDagRange_append (m0 :: ms) a 0 b dag h1 (by rw [h0a]; exact h2)

end TruthMines.Results.TripleCoverings13Blocks
