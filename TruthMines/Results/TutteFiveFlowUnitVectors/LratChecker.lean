module



/-!
# Pure-Kernel Static-DAG Propositional LRAT Checker for `S^2` `6`-Flows

Verifies RUP/LRAT proofs over a static pre-built `ClauseTrie` of learned clauses with strict
topological ordering (`h - 22754 < stepIdx`), eliminating all runtime `ClauseTrie.insert` mutations
and enabling constant-memory sliced pure-kernel verification (`decide +kernel`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowUnitVectors

def oppLit (l : Nat) : Nat :=
  if l % 2 == 0 then l + 1 else l - 1

inductive BoolTrie where
  | empty : BoolTrie
  | tr : BoolTrie
  | node : BoolTrie → BoolTrie → BoolTrie

def mkBoolNodeL (l r : BoolTrie) : BoolTrie :=
  match l with
  | .empty => .node .empty r
  | .tr => .node .tr r
  | .node a b => .node (.node a b) r

def mkBoolNodeR (l r : BoolTrie) : BoolTrie :=
  match r with
  | .empty => .node l .empty
  | .tr => .node l .tr
  | .node a b => .node l (.node a b)

def BoolTrie.set : Nat → Nat → BoolTrie → BoolTrie
  | 0, _, _ => .tr
  | d + 1, k, .empty =>
    if k % 2 == 0 then mkBoolNodeL (set d (k / 2) .empty) .empty
    else mkBoolNodeR .empty (set d (k / 2) .empty)
  | d + 1, k, .tr =>
    if k % 2 == 0 then mkBoolNodeL (set d (k / 2) .empty) .empty
    else mkBoolNodeR .empty (set d (k / 2) .empty)
  | d + 1, k, .node l r =>
    if k % 2 == 0 then mkBoolNodeL (set d (k / 2) l) r
    else mkBoolNodeR l (set d (k / 2) r)

def BoolTrie.get : Nat → Nat → BoolTrie → Bool
  | _, _, .empty => false
  | 0, _, .tr => true
  | d + 1, k, .node l r =>
    if k % 2 == 0 then get d (k / 2) l else get d (k / 2) r
  | _, _, _ => false

inductive ClauseTrie where
  | empty : ClauseTrie
  | leaf : List Nat → ClauseTrie
  | node : ClauseTrie → ClauseTrie → ClauseTrie

def ClauseTrie.lookup : Nat → Nat → ClauseTrie → Option (List Nat)
  | 0, _, .leaf c => some c
  | d + 1, k, .node l r =>
    if k % 2 == 0 then lookup d (k / 2) l else lookup d (k / 2) r
  | _, _, _ => none

abbrev SignedTriple := (Nat × Bool) × (Nat × Bool) × (Nat × Bool)

inductive TripleTrie where
  | empty : TripleTrie
  | leaf : SignedTriple → TripleTrie
  | node : TripleTrie → TripleTrie → TripleTrie

def TripleTrie.lookup : Nat → Nat → TripleTrie → Option SignedTriple
  | 0, _, .leaf t => some t
  | d + 1, k, .node l r =>
    if k % 2 == 0 then lookup d (k / 2) l else lookup d (k / 2) r
  | _, _, _ => none

def configTripleTrie : TripleTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ((0, true), (6, false), (9, false))) (.leaf ((7, true), (71, false), (73, false)))) (.node (.leaf ((2, true), (88, false), (89, false))) (.leaf ((13, true), (39, false), (112, false))))) (.node (.node (.leaf ((1, true), (55, false), (56, true))) (.leaf ((9, true), (63, true), (93, false)))) (.node (.leaf ((4, true), (91, false), (112, false))) .empty))) (.node (.node (.node (.leaf ((0, true), (34, false), (35, false))) (.leaf ((8, true), (72, false), (77, false)))) (.node (.leaf ((3, true), (49, false), (99, false))) (.leaf ((14, true), (59, false), (82, false))))) (.node (.node (.leaf ((2, true), (7, false), (10, false))) (.leaf ((10, true), (100, true), (106, false)))) (.node (.leaf ((6, true), (79, true), (105, false))) .empty)))) (.node (.node (.node (.node (.leaf ((0, true), (22, false), (23, false))) (.leaf ((8, true), (35, false), (46, true)))) (.node (.leaf ((3, true), (28, false), (30, false))) (.leaf ((13, true), (54, false), (118, false))))) (.node (.node (.leaf ((1, true), (67, false), (68, true))) (.leaf ((10, true), (11, false), (12, true)))) (.node (.leaf ((6, true), (27, false), (69, false))) .empty))) (.node (.node (.node (.leaf ((1, true), (3, false), (13, true))) (.leaf ((9, true), (51, false), (68, false)))) (.node (.leaf ((4, true), (83, false), (98, false))) (.leaf ((14, true), (89, false), (96, false))))) (.node (.node (.leaf ((2, true), (58, false), (60, false))) (.leaf ((10, true), (116, false), (117, false)))) (.node (.leaf ((7, true), (34, false), (36, true))) .empty))))) (.node (.node (.node (.node (.node (.leaf ((0, true), (17, false), (18, false))) (.leaf ((7, true), (87, false), (108, false)))) (.node (.leaf ((3, true), (24, false), (83, false))) (.leaf ((13, true), (45, false), (109, false))))) (.node (.node (.leaf ((1, true), (61, true), (62, false))) (.leaf ((9, true), (77, false), (115, false)))) (.node (.leaf ((4, true), (93, false), (110, true))) .empty))) (.node (.node (.node (.leaf ((0, true), (40, false), (41, false))) (.leaf ((8, true), (107, true), (114, false)))) (.node (.leaf ((4, true), (8, true), (14, false))) (.leaf ((14, true), (65, false), (80, false))))) (.node (.node (.leaf ((2, true), (22, false), (24, false))) (.leaf ((10, true), (102, false), (104, false)))) (.node (.leaf ((6, true), (81, false), (103, true))) .empty)))) (.node (.node (.node (.node (.leaf ((0, true), (28, false), (29, false))) (.leaf ((8, true), (41, true), (48, false)))) (.node (.leaf ((3, true), (47, false), (101, false))) (.leaf ((14, true), (23, false), (54, false))))) (.node (.node (.leaf ((1, true), (71, false), (72, true))) (.leaf ((10, true), (96, false), (113, false)))) (.node (.leaf ((6, true), (73, false), (97, false))) .empty))) (.node (.node (.node (.leaf ((1, true), (16, true), (18, false))) (.leaf ((9, true), (57, false), (92, true)))) (.node (.leaf ((4, true), (85, false), (87, false))) .empty)) (.node (.node (.leaf ((2, true), (64, false), (66, false))) (.leaf ((13, true), (29, false), (52, false)))) (.node (.leaf ((7, true), (40, true), (42, false))) .empty)))))) (.node (.node (.node (.node (.node (.node (.leaf ((0, true), (15, false), (16, false))) (.leaf ((7, true), (74, false), (76, false)))) (.node (.leaf ((3, true), (21, false), (84, false))) (.leaf ((13, true), (42, false), (110, false))))) (.node (.node (.leaf ((1, true), (58, false), (59, true))) (.leaf ((9, true), (66, true), (94, false)))) (.node (.leaf ((4, true), (92, false), (111, false))) .empty))) (.node (.node (.node (.leaf ((0, true), (37, false), (38, false))) (.leaf ((8, true), (75, false), (78, false)))) (.node (.leaf ((4, true), (5, false), (12, false))) (.leaf ((14, true), (62, false), (79, false))))) (.node (.node (.leaf ((2, true), (19, false), (21, false))) (.leaf ((10, true), (101, false), (103, false)))) (.node (.leaf ((6, true), (80, true), (106, false))) .empty)))) (.node (.node (.node (.node (.leaf ((0, true), (25, false), (26, false))) (.leaf ((8, true), (38, false), (47, true)))) (.node (.leaf ((3, true), (46, false), (102, false))) (.leaf ((14, true), (20, false), (53, false))))) (.node (.node (.leaf ((1, true), (69, false), (70, true))) (.leaf ((10, true), (95, false), (114, false)))) (.node (.leaf ((6, true), (30, false), (67, false))) .empty))) (.node (.node (.node (.leaf ((1, true), (15, false), (17, true))) (.leaf ((9, true), (52, false), (70, false)))) (.node (.leaf ((4, true), (84, false), (97, false))) .empty)) (.node (.node (.leaf ((2, true), (61, false), (63, false))) (.leaf ((13, true), (26, false), (51, false)))) (.node (.leaf ((7, true), (37, false), (39, true))) .empty))))) (.node (.node (.node (.node (.node (.leaf ((0, true), (19, false), (20, false))) (.leaf ((7, true), (90, false), (107, false)))) (.node (.leaf ((3, true), (25, false), (27, false))) (.leaf ((13, true), (53, false), (117, false))))) (.node (.node (.leaf ((1, true), (64, true), (65, false))) (.leaf ((9, true), (78, false), (116, false)))) (.node (.leaf ((4, true), (94, false), (109, true))) .empty))) (.node (.node (.node (.leaf ((0, true), (43, false), (44, false))) (.leaf ((8, true), (108, true), (113, false)))) (.node (.leaf ((4, true), (31, false), (33, false))) (.leaf ((14, true), (86, false), (95, false))))) (.node (.node (.leaf ((2, true), (55, false), (57, false))) (.leaf ((10, true), (115, false), (118, false)))) (.node (.leaf ((6, true), (82, false), (104, true))) .empty)))) (.node (.node (.node (.node (.leaf ((0, true), (31, false), (32, false))) (.leaf ((8, true), (44, true), (49, false)))) (.node (.leaf ((3, true), (48, false), (100, false))) (.leaf ((14, true), (56, false), (81, false))))) (.node (.node (.leaf ((1, true), (74, false), (75, true))) (.leaf ((10, true), (99, true), (105, false)))) (.node (.leaf ((6, true), (76, false), (98, false))) .empty))) (.node (.node (.node (.leaf ((1, true), (33, false), (50, true))) (.leaf ((9, true), (60, false), (91, true)))) (.node (.leaf ((4, true), (88, false), (90, false))) .empty)) (.node (.node (.leaf ((2, true), (85, false), (86, false))) (.leaf ((13, true), (36, false), (111, false)))) (.node (.leaf ((7, true), (43, true), (45, false))) .empty)))))))

def domPlus10At (idx : Nat) : Nat :=
  if idx < 5 then idx + 5 else idx + 6

def firstGeIdxFast (v : Nat) : Nat :=
  if v ≤ 5 then 0
  else if v ≤ 9 then v - 5
  else if v ≤ 11 then 5
  else if v ≤ 15 then v - 6
  else 10

inductive SymLit where
  | constTrue : SymLit
  | constFalse : SymLit
  | lit : Nat → SymLit

def SymLit.neg : SymLit → SymLit
  | .constTrue => .constFalse
  | .constFalse => .constTrue
  | .lit u => .lit (oppLit u)

def sgeLitFast (i : Nat) (pos : Bool) (valPlus10 : Nat) : SymLit :=
  let idx := firstGeIdxFast valPlus10
  if idx == 0 then .constTrue
  else if 10 ≤ idx then .constFalse
  else if pos then .lit (2 * (i * 9 + (idx - 1)))
  else .lit (2 * (i * 9 + (9 - idx)) + 1)

def symClauseToList (l1 l2 l3 : SymLit) : Option (List Nat) :=
  match l1, l2, l3 with
  | .constTrue, _, _ => none
  | _, .constTrue, _ => none
  | _, _, .constTrue => none
  | _, _, _ =>
    let c3 := match l3 with | .lit u => [u] | _ => []
    let c2 := match l2 with | .lit u => u :: c3 | _ => c3
    let c1 := match l1 with | .lit u => u :: c2 | _ => c2
    some c1

-- Static topological lookup: at `stepIdx`, learned clause `r = code - 22754` is allowed ONLY if `r < stepIdx`!
def lookupAllowedClause (triples : TripleTrie) (vIdx : Nat) (learned : ClauseTrie)
    (stepIdx : Nat) (code : Nat) : Option (List Nat) :=
  if code < 952 then
    let i := code / 8
    let k := (code % 8) + 2
    some [2 * (i * 9 + (k - 1)) + 1, 2 * (i * 9 + (k - 2))]
  else if code == 952 then
    some [2 * (vIdx - 1)]
  else if code == 953 then
    if vIdx ≤ 8 then some [2 * vIdx + 1] else none
  else if code < 22754 then
    let rem := code - 954
    let bIdx := rem % 10
    let rem1 := rem / 10
    let aIdx := rem1 % 10
    let rem2 := rem1 / 10
    let sf   := rem2 % 2
    let tid  := rem2 / 2
    match triples.lookup 7 tid with
    | none => none
    | some ((i1, s1), (i2, s2), (i3, s3)) =>
      let t1  := if sf == 0 then s1 else !s1
      let t2  := if sf == 0 then s2 else !s2
      let nt3 := if sf == 0 then !s3 else s3
      let a10 := domPlus10At aIdx
      let b10 := domPlus10At bIdx
      symClauseToList
        (sgeLitFast i1 t1 a10).neg
        (sgeLitFast i2 t2 b10).neg
        (sgeLitFast i3 nt3 ((a10 + b10) - 10))
  else
    let r := code - 22754
    if r < stepIdx then learned.lookup 12 r else none

def assumeNeg : BoolTrie → List Nat → BoolTrie
  | assign, [] => assign
  | assign, l :: ls =>
    match assign.set 12 (oppLit l) with
    | .empty => assumeNeg .empty ls
    | assign' => assumeNeg assign' ls

inductive PropRes where
  | conflict : PropRes
  | unit : Nat → PropRes
  | invalid : PropRes

def propClause (assign : BoolTrie) : List Nat → Option Nat → PropRes
  | [], none => .conflict
  | [], some u => .unit u
  | l :: ls, none =>
    if assign.get 12 (oppLit l) then propClause assign ls none
    else propClause assign ls (some l)
  | l :: ls, some u =>
    if assign.get 12 (oppLit l) then propClause assign ls (some u)
    else if l == u then propClause assign ls (some u)
    else .invalid

def splitPows64 : List Nat := [0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x10000000000000000000000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000, 0x10000000000000000, 0x100000000, 0x10000]

def unpackPow64 : List Nat → Nat → List Nat → List Nat
  | [], w, acc => (w % 65536) :: acc
  | modPow :: ps, w, acc =>
    let acc' := unpackPow64 ps (w / modPow) acc
    unpackPow64 ps (w % modPow) acc'

def unpackSliceWords : List Nat → List Nat → List Nat
  | [], acc => acc
  | w :: ws, acc => unpackSliceWords ws (unpackPow64 splitPows64 w acc)

-- Check one hint sub-block of `<= 32` hints from an already-unpacked small slice list `xs` (length <= ~1500)!
def runSliceHintSub (triples : TripleTrie) (vIdx : Nat) (learned : ClauseTrie) (stepIdx : Nat) :
    Nat → BoolTrie → List Nat → Option (Bool × BoolTrie × List Nat)
  | 0, assign, xs => some (false, assign, xs)
  | _ + 1, _, [] => none
  | hcnt + 1, assign, h :: xs =>
    match lookupAllowedClause triples vIdx learned stepIdx h with
    | none => none
    | some cls =>
      match propClause assign cls none with
      | .conflict =>
        if hcnt == 0 then some (true, assign, xs) else none
      | .unit u =>
        match assign.set 12 u with
        | .empty => runSliceHintSub triples vIdx learned stepIdx hcnt .empty xs
        | assign' => runSliceHintSub triples vIdx learned stepIdx hcnt assign' xs
      | .invalid => none

def runSliceHints (triples : TripleTrie) (vIdx : Nat) (learned : ClauseTrie) (stepIdx : Nat) :
    Nat → Nat → BoolTrie → List Nat → Option (Bool × List Nat)
  | 0, remH, assign, xs =>
    match runSliceHintSub triples vIdx learned stepIdx remH assign xs with
    | some (ok, _, xs') => some (ok, xs')
    | none => none
  | b + 1, remH, assign, xs =>
    match runSliceHintSub triples vIdx learned stepIdx 32 assign xs with
    | some (false, assign', xs') => runSliceHints triples vIdx learned stepIdx b remH assign' xs'
    | _ => none

-- Verify `cnt` consecutive RUP steps `[startIdx, startIdx + cnt)` against static `learned`!
-- Note `cnt <= 64` per slice -> zero deep Nat.rec, small unpacked list `<= 2500` ints!
def checkSliceStepsAux (triples : TripleTrie) (vIdx : Nat) (learned : ClauseTrie) :
    Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => false
  | cnt + 1, stepIdx, lenH :: xs =>
    if lenH == 0 then false
    else
      match learned.lookup 12 stepIdx with
      | none => false
      | some cls =>
        let assign0 := assumeNeg .empty cls
        match runSliceHints triples vIdx learned stepIdx ((lenH - 1) / 32) ((lenH - 1) % 32 + 1) assign0 xs with
        | some (true, xs') => checkSliceStepsAux triples vIdx learned cnt (stepIdx + 1) xs'
        | _ => false

def verifyStepSlice (vIdx : Nat) (learned : ClauseTrie) (startIdx cnt : Nat)
    (packedWordsRev : List Nat) : Bool :=
  let stream := unpackSliceWords packedWordsRev []
  checkSliceStepsAux configTripleTrie vIdx learned cnt startIdx stream

end TruthMines.Results.TutteFiveFlowUnitVectors
