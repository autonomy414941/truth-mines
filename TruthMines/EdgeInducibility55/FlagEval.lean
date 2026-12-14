module

public import TruthMines.EdgeInducibility55.Canon8Soundness
public import TruthMines.EdgeInducibility55.DoubleCounting
public import TruthMines.EdgeInducibility55.PackedSOS

/-!
# Pure-Kernel Flag-Algebra SOS Certificate Schema and Fast `127`-Subset Orbit Evaluator

Defines the pure-kernel sum-of-squares flag-algebra certificate (`TypeSOSCert`, `FlagSOSCert`)
for `N = 8` (`k ∈ {0, 2, 4, 6}`) and its fast subset-dispatched orbit evaluator (`evalOrbitQuad`),
used by the sharded kernel orbit checks (`decide +kernel`, zero `native_decide`) and proved
sound in `FlagSoundness.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.EdgeInducibility55

/-! ## 1. Pair-Bit Decoding, Octal Permutations, and Sublist Enumeration -/

/-- Invert `pairBitIdx i j = j * (j - 1) / 2 + i` (`0 ≤ i < j`) by stripping row lengths `j ≥ 1`. -/
def decodePairAux (bit j : Nat) : Nat × Nat :=
  if _ : j = 0 then (0, 1)
  else if bit < j then (bit, j)
  else decodePairAux (bit - j) (j + 1)
termination_by bit
decreasing_by omega

def decodePair (bit : Nat) : Nat × Nat :=
  decodePairAux bit 1

/-- Pull back `adj : Nat → Nat → Bool` to an `r`-vertex bitmask `< 2 ^ (r * (r - 1) / 2)`. -/
def pullbackMask (r : Nat) (adj : Nat → Nat → Bool) : Nat :=
  encodeBits (fun b => let p := decodePair b; adj p.1 p.2) (r * (r - 1) / 2)

/-- Pack a list of octal digits `< 8` into a `pCode` compatible with `permDigit`. -/
def encodePermList : List Nat → Nat
  | [] => 0
  | d :: ds => d + 8 * encodePermList ds

def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

/-- All `r!` permutation lists of `[0, ..., r - 1]`. -/
def allPermLists : Nat → List (List Nat)
  | 0 => [[]]
  | r + 1 => (allPermLists r).flatMap (insertEverywhere r)

/-- All `r!` octal permutation codes on `Fin r`. -/
def allPermCodes (r : Nat) : List Nat :=
  (allPermLists r).map encodePermList

/-- Pull back an `r`-vertex bitmask `m` along `i ↦ permDigit pCode i`. -/
def permuteMask (r m pCode : Nat) : Nat :=
  pullbackMask r (fun a b => maskAdj m (permDigit pCode a) (permDigit pCode b))

/-- All strictly-increasing `c`-element sublists of `xs`. -/
def sublistsOfLen : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | c + 1, x :: xs =>
    (sublistsOfLen c xs).map (x :: ·) ++ sublistsOfLen (c + 1) xs

/-! ## 2. Direct `O(1)` Canonization of `4`-Subsets and `6`-Subsets via `Canon8Cert` -/

/-- Direct `O(1)` lookup `(i4, p4)` mapping `maskGraph 4 (C.g4[i4])` onto `maskGraph 4 m4`. -/
def canon4Of (C : Canon8Cert) (m4 : Nat) : Nat × Nat :=
  let w4 := C.wit4.lookup 0 m4
  (w4 / 33554432, w4 % 16777216)

/-- Direct 3-lookup `O(1)` canonization `(i6, q6)` mapping `maskGraph 6 (C.g6[i6])`
onto `maskGraph 6 m6` (`m6 < 32768`) by composing `wit4`, `wit5`, and `wit6`. -/
def canon6Of (C : Canon8Cert) (m6 : Nat) : Nat × Nat :=
  let m4 := m6 % 64
  let w4 := C.wit4.lookup 0 m4
  let i4 := w4 / 33554432
  let p4 := w4 % 16777216
  let e4 := encodeBits (fun b => maskAdj m6 (permDigit p4 b) 4) 4
  let w5 := C.wit5.lookup 0 (i4 * 16 + e4)
  let i5 := w5 / 33554432
  let p5 := w5 % 16777216
  let q5 (b : Nat) : Nat :=
    let x := permDigit p5 b
    if x < 4 then permDigit p4 x else 4
  let e5 := encodeBits (fun b => maskAdj m6 (q5 b) 5) 5
  let w6 := C.wit6.lookup 0 (i5 * 32 + e5)
  let i6 := w6 / 33554432
  let p6 := w6 % 16777216
  let q6List := (List.range 6).map (fun b =>
    let x := permDigit p6 b
    if x < 5 then q5 x else 5)
  (i6, encodePermList q6List)

/-- One-time pure-kernel check that `canon4Of` and `canon6Of` produce valid isomorphisms on all
`64` 4-vertex masks and all `32,768` 6-vertex masks, and that `C.g4` and `C.g6` are strictly
increasing canonical orbit minima (hence pairwise non-isomorphic). -/
def checkCanonTables46 (C : Canon8Cert) : Bool :=
  (List.range 10).all (fun i => decide (C.g4.lookup 0 i < C.g4.lookup 0 (i + 1))) &&
  (List.range 11).all (fun i =>
    let gm := C.g4.lookup 0 i
    (allPermCodes 4).all (fun p => decide (gm ≤ permuteMask 4 gm p))) &&
  (List.range 64).all (fun m4 =>
    let cp := canon4Of C m4
    decide (cp.1 < 11) && checkPermIso 4 m4 (C.g4.lookup 0 cp.1) cp.2) &&
  (List.range 155).all (fun i => decide (C.g6.lookup 0 i < C.g6.lookup 0 (i + 1))) &&
  (List.range 156).all (fun i =>
    let gm := C.g6.lookup 0 i
    (allPermCodes 6).all (fun p => decide (gm ≤ permuteMask 6 gm p))) &&
  (List.range 32768).all (fun m6 =>
    let cp := canon6Of C m6
    decide (cp.1 < 156) && checkPermIso 6 m6 (C.g6.lookup 0 cp.1) cp.2)

/-! ## 3. Per-Type Sum-of-Squares Certificate `TypeSOSCert` -/

/-- Exact integer sum-of-squares certificate for one rooted flag-algebra type `(k, tauMask)` with
petal size `s` (`k + 2 * s = 8`, `m = k + s`). The integer PSD matrix is
`Q_int(a, b) = bulkScale * symQ Q_bulk a b + ∑_{(W, z) ∈ pivots} W * z[a] * z[b]`. -/
structure TypeSOSCert where
  k          : Nat
  s          : Nat
  tauMask    : Nat
  canonIdx   : Nat
  nf         : Nat
  extToFlag  : PTree Nat
  B          : Nat
  off        : Nat
  M          : Nat
  Q_bulk     : PTree Int
  sqs        : List (Nat × List Nat)
  pivots     : List (Nat × List Int)
  autPerms   : List (Nat × List Nat)
  Q_sym_bulk : PTree Int

/-- Map an `ebits`-bit extension mask `ext` on `T.tauMask` to its flag index `< T.nf`. -/
def TypeSOSCert.flagOfExt (T : TypeSOSCert) (ext : Nat) : Nat :=
  if T.k == 6 then ext else T.extToFlag.lookup 0 ext

/-- Evaluate the exact pivot rank-1 sum `∑_{(W, z) ∈ T.pivots} W * z[a] * z[b]`. -/
def evalPivots (pivs : List (Nat × List Int)) (a b : Nat) : Int :=
  pivs.foldr (fun p acc => (p.1 : Int) * p.2.getD a 0 * p.2.getD b 0 + acc) 0

/-- Full integer matrix entry `Q_int(a, b)` of `T` given global `bulkScale`. -/
def TypeSOSCert.evalQ (T : TypeSOSCert) (bulkScale a b : Nat) : Int :=
  (bulkScale : Int) * symQ T.Q_bulk a b + evalPivots T.pivots a b

/-- Extract the `ebits`-bit extension mask of `va : Nat → Nat` inside bitmask `hm`. -/
def extractExtDirect (hm k s : Nat) (va : Nat → Nat) : Nat :=
  let m := k + s
  let kbits := k * (k - 1) / 2
  let ebits := m * (m - 1) / 2 - kbits
  encodeBits (fun b =>
    let p := decodePair (kbits + b)
    maskAdj hm (va p.1) (va p.2)) ebits

/-- Permute the `s` petal vertices of `(k, s, tauMask, ext)` by `pPetal` (`Fin s → Fin s`). -/
def permutePetalExt (k s tauMask ext pPetal : Nat) : Nat :=
  let kbits := k * (k - 1) / 2
  let fullM := tauMask + ext * 2 ^ kbits
  let va (idx : Nat) : Nat := if idx < k then idx else k + permDigit pPetal (idx - k)
  extractExtDirect fullM k s va

/-- Permute the `k` root vertices of `(k, s, tauMask, ext)` by `pRoot ∈ Aut(tauMask)`. -/
def permuteRootExt (k s tauMask ext pRoot : Nat) : Nat :=
  let kbits := k * (k - 1) / 2
  let fullM := tauMask + ext * 2 ^ kbits
  let va (idx : Nat) : Nat := if idx < k then permDigit pRoot idx else idx
  extractExtDirect fullM k s va

/-- Validate one `TypeSOSCert`:
1. Dimensions (`k + 2 * s == 8`, `1 ≤ s`, `s ≤ 4`, `tauMask` matches `canonIdx`),
2. `checkPackedSOS` on `Q_bulk` and well-formed `pivots`,
3. `flagOfExt` maps `< 2 ^ ebits` into `< nf` and is invariant under all `s!` petal permutations,
4. `autPerms` lists all and only the automorphisms of `tauMask` together with their exact action
   on `0 .. nf - 1`, and `Q_sym_bulk` equals the `Aut(tauMask)`-sum of `Q_bulk`. -/
def TypeSOSCert.valid (C : Canon8Cert) (T : TypeSOSCert) : Bool :=
  let m := T.k + T.s
  let kbits := T.k * (T.k - 1) / 2
  let ebits := m * (m - 1) / 2 - kbits
  let nExt := 2 ^ ebits
  (T.k + 2 * T.s == 8) &&
  decide (1 ≤ T.s) && decide (T.s ≤ 4) &&
  (if T.k == 0 then (T.canonIdx == 0) && (T.tauMask == 0)
   else if T.k == 2 then (T.canonIdx == 0) && (T.tauMask == 0)
   else if T.k == 4 then decide (T.canonIdx < 11) && (T.tauMask == C.g4.lookup 0 T.canonIdx)
   else if T.k == 6 then decide (T.canonIdx < 156) && (T.tauMask == C.g6.lookup 0 T.canonIdx) && (T.nf == 64)
   else false) &&
  checkPackedSOS T.nf T.B T.off T.M T.Q_bulk T.sqs &&
  T.pivots.all (fun p => p.2.length == T.nf) &&
  (List.range nExt).all (fun ext =>
    let f0 := T.flagOfExt ext
    decide (f0 < T.nf) &&
    (allPermCodes T.s).all (fun ps => T.flagOfExt (permutePetalExt T.k T.s T.tauMask ext ps) == f0)) &&
  (T.autPerms.map Prod.fst ==
    (allPermCodes T.k).filter (fun pr => checkPermIso T.k T.tauMask T.tauMask pr)) &&
  T.autPerms.all (fun ag =>
    (ag.2.length == T.nf) &&
    ag.2.all (fun y => decide (y < T.nf)) &&
    (List.range nExt).all (fun ext =>
      T.flagOfExt (permuteRootExt T.k T.s T.tauMask ext ag.1) == ag.2.getD (T.flagOfExt ext) 0)) &&
  (List.range T.nf).all (fun b =>
    (List.range (b + 1)).all (fun a =>
      T.Q_sym_bulk.lookup 0 (b * (b + 1) / 2 + a) ==
        T.autPerms.foldr (fun ag acc =>
          symQ T.Q_bulk (ag.2.getD a 0) (ag.2.getD b 0) + acc) 0))

/-! ## 4. Global `N = 8` Flag-Algebra Certificate and Fast `127`-Subset Orbit Evaluator -/

/-- Bundled `N = 8` flag-algebra sum-of-squares certificate organized by root size `k ∈ {0, 2, 4, 6}`
for `O(1)` subset dispatch. -/
structure FlagSOSCert where
  D_cert    : Nat
  bulkScale : Nat
  type0     : Option TypeSOSCert
  type2     : Option TypeSOSCert
  types4    : List TypeSOSCert
  types6    : List TypeSOSCert

def lookupTypeByCanon (ts : List TypeSOSCert) (cIdx : Nat) : Option TypeSOSCert :=
  ts.find? (fun T => T.canonIdx == cIdx)

/-- Accumulate `(bulkAcc, pivotAccList)` for one matched subset `(R, pRoot, rem)` on `T`.
Uses half-splits `r0 ∈ S₁` (`rem = r0 :: remTail`) multiplied by `2`. -/
/-- Half-split flag-index pairs `(fa, fb)` (`r0 ∈ S₁` for `rem = r0 :: remTail`) on one matched
`k`-subset with canonical root embedding `rootFn : Nat → Nat`. -/
def matchedFlagPairs (hm : Nat) (T : TypeSOSCert) (rootFn : Nat → Nat) (rem : List Nat) :
    List (Nat × Nat) :=
  match rem with
  | [] => []
  | r0 :: remTail =>
    (sublistsOfLen (T.s - 1) remTail).map (fun A =>
      let S1 := r0 :: A
      let S2 := remTail.filter (fun v => !(A.contains v))
      let va1 (idx : Nat) : Nat := if idx < T.k then rootFn idx else S1.getD (idx - T.k) 0
      let va2 (idx : Nat) : Nat := if idx < T.k then rootFn idx else S2.getD (idx - T.k) 0
      (T.flagOfExt (extractExtDirect hm T.k T.s va1),
       T.flagOfExt (extractExtDirect hm T.k T.s va2)))

/-- Evaluate `T` on a list of half-split flag-index pairs `(fa, fb)`, keeping big integers
(`bulkScale` and pivot weights `W_p`) outside all inner sums. -/
def evalTypeFromPairs (bulkScale : Nat) (T : TypeSOSCert) (pairs : List (Nat × Nat)) : Int :=
  let bulkSum : Int := (pairs.map (fun ab => 2 * symQ T.Q_sym_bulk ab.1 ab.2)).sum
  let pivSum : Int :=
    (T.pivots.map (fun p =>
      (p.1 : Int) *
        (pairs.map (fun ab =>
          2 * (T.autPerms.map (fun ag =>
            p.2.getD (ag.2.getD ab.1 0) 0 * p.2.getD (ag.2.getD ab.2 0) 0)).sum)).sum)).sum
  (bulkScale : Int) * bulkSum + pivSum

/-- Fast subset-dispatched evaluation of `⟨acc(hm), Q_int⟩` on a single 8-vertex mask `hm`
(without complement), keeping `bulkScale` and big pivot weights `W_p` outside all inner loops. -/
def evalSingleMaskQuad (C : Canon8Cert) (cert : FlagSOSCert) (hm : Nat) : Int :=
  let v8 := List.range 8
  -- k = 0 (1 subset)
  let sum0 : Int :=
    match cert.type0 with
    | none => 0
    | some T => evalTypeFromPairs cert.bulkScale T (matchedFlagPairs hm T (fun _ => 0) v8)
  -- k = 2 (28 subsets)
  let sum2 : Int :=
    match cert.type2 with
    | none => 0
    | some T =>
      let pairs2 := (sublistsOfLen 2 v8).flatMap (fun R =>
        if maskAdj hm (R.getD 0 0) (R.getD 1 0) then []
        else
          let rem := v8.filter (fun x => !(R.contains x))
          matchedFlagPairs hm T (fun i => R.getD i 0) rem)
      evalTypeFromPairs cert.bulkScale T pairs2
  -- k = 4 (70 subsets)
  let sub4Results : List (Nat × Nat × List Nat × List Nat) :=
    (sublistsOfLen 4 v8).map (fun R =>
      let m4 := pullbackMask 4 (fun a b => maskAdj hm (R.getD a 0) (R.getD b 0))
      let (i4, p4) := canon4Of C m4
      let rem := v8.filter (fun x => !(R.contains x))
      (i4, p4, R, rem))
  let sum4 : Int :=
    (cert.types4.map (fun T =>
      let pairs4 := sub4Results.flatMap (fun item =>
        if item.1 == T.canonIdx then
          let p4 := item.2.1
          let R := item.2.2.1
          let rem := item.2.2.2
          matchedFlagPairs hm T (fun i => R.getD (permDigit p4 i) 0) rem
        else [])
      evalTypeFromPairs cert.bulkScale T pairs4)).sum
  -- k = 6 (28 subsets)
  let sub6Results : List (Nat × Nat × List Nat × List Nat) :=
    (sublistsOfLen 6 v8).map (fun R =>
      let m6 := pullbackMask 6 (fun a b => maskAdj hm (R.getD a 0) (R.getD b 0))
      let (i6, p6) := canon6Of C m6
      let rem := v8.filter (fun x => !(R.contains x))
      (i6, p6, R, rem))
  let sum6 : Int :=
    (cert.types6.map (fun T =>
      let pairs6 := sub6Results.flatMap (fun item =>
        if item.1 == T.canonIdx then
          let p6 := item.2.1
          let R := item.2.2.1
          let rem := item.2.2.2
          matchedFlagPairs hm T (fun i => R.getD (permDigit p6 i) 0) rem
        else [])
      evalTypeFromPairs cert.bulkScale T pairs6)).sum
  sum0 + sum2 + sum4 + sum6

/-- Full complement-symmetrized orbit quadratic form `⟨acc(m8) + acc(m8ᶜ), Q_int⟩`. -/
def evalOrbitQuad (C : Canon8Cert) (cert : FlagSOSCert) (m8 : Nat) : Int :=
  evalSingleMaskQuad C cert m8 + evalSingleMaskQuad C cert (complementMask 8 m8)

/-- All active types stored in `cert`. -/
def FlagSOSCert.allTypes (cert : FlagSOSCert) : List TypeSOSCert :=
  cert.type0.toList ++ cert.type2.toList ++ cert.types4 ++ cert.types6

/-- Header validation of `FlagSOSCert` (independent of the 6,178 orbit checks). -/
def FlagSOSCert.validHeader (C : Canon8Cert) (cert : FlagSOSCert) : Bool :=
  decide (0 < cert.D_cert) &&
  (match cert.type0 with | none => true | some T => (T.k == 0) && T.valid C) &&
  (match cert.type2 with | none => true | some T => (T.k == 2) && T.valid C) &&
  cert.types4.all (fun T => (T.k == 4) && T.valid C) &&
  cert.types6.all (fun T => (T.k == 6) && T.valid C) &&
  ((List.range 11).all (fun i => decide ((cert.types4.filter (fun T => T.canonIdx == i)).length ≤ 1))) &&
  ((List.range 156).all (fun i => decide ((cert.types6.filter (fun T => T.canonIdx == i)).length ≤ 1)))

/-- Sharded orbit inequality check over `i8 ∈ [lo, lo + count)`:
`16 * D_cert * maskCount55 m8 + 896 * evalOrbitQuad C cert m8 ≤ 315 * D_cert`. -/
def checkOrbitRange (C : Canon8Cert) (cert : FlagSOSCert) (lo count : Nat) : Bool :=
  (List.range count).all (fun d =>
    let i8 := lo + d
    let m8 := C.orb8.lookup 0 i8
    let lhs : Int :=
      16 * (cert.D_cert : Int) * (maskCount55 m8 : Int) + 896 * evalOrbitQuad C cert m8
    decide (lhs ≤ 315 * (cert.D_cert : Int)))

theorem checkOrbitRange_append {C : Canon8Cert} {cert : FlagSOSCert} {lo c1 c2 : Nat}
    (h1 : checkOrbitRange C cert lo c1 = true)
    (h2 : checkOrbitRange C cert (lo + c1) c2 = true) :
    checkOrbitRange C cert lo (c1 + c2) = true := by
  unfold checkOrbitRange at h1 h2 ⊢
  simp only [List.all_eq_true, List.mem_range] at h1 h2 ⊢
  intro d hd
  by_cases hlt : d < c1
  · exact h1 d hlt
  · have hge : c1 ≤ d := by omega
    have hsub : d - c1 < c2 := by omega
    have h := h2 (d - c1) hsub
    have heq : (lo + c1) + (d - c1) = lo + d := by omega
    rwa [heq] at h

end TruthMines.EdgeInducibility55
