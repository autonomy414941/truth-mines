import TruthMines.HigherMahlerMeasure.SubgoldenFourTermVerifier

/-!
# Fast Pure-Bitshift Kronecker SOS Evaluation (`<<<` / `>>>` GMP Primitives)

Proves `compileFullCertFast_eq : compileFullCertFast fc = compileFullCert fc` by replacing
`Nat.pow`, `Nat.div`, and `Nat.mod` on multi-hundred-kilobit Kronecker integers with native GMP
`<<<` / `>>>` bitshifts and balanced binary tail splitting (`scanKronTailTree`).
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

private lemma kronBase_eq_two_pow : kronBase = 2 ^ 96 := by decide

private lemma chunkBase_eq_two_pow : (18446744073709551616 : ℕ) = 2 ^ 64 := by decide

private lemma u32Base_eq_two_pow : (4294967296 : ℕ) = 2 ^ 32 := by decide

@[inline] def fastLowBits (x b : ℕ) : ℕ :=
  x - ((x >>> b) <<< b)

private lemma fastLowBits_eq_mod (x b : ℕ) : fastLowBits x b = x % (2 ^ b) := by
  dsimp [fastLowBits]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, mul_comm (x / 2 ^ b) (2 ^ b)]
  have h := Nat.div_add_mod x (2 ^ b)
  omega

private lemma fastLowBits_64 (x : ℕ) : fastLowBits x 64 = x % 18446744073709551616 := by
  rw [fastLowBits_eq_mod, chunkBase_eq_two_pow]

private lemma fastLowBits_96 (x : ℕ) : fastLowBits x 96 = x % kronBase := by
  rw [fastLowBits_eq_mod, kronBase_eq_two_pow]

private lemma fastLowBits_96_mul (x h : ℕ) : fastLowBits x (96 * h) = x % (kronBase ^ h) := by
  rw [fastLowBits_eq_mod, kronBase_eq_two_pow, ← Nat.pow_mul]

private lemma shiftRight_96_mul (x h : ℕ) : x >>> (96 * h) = x / (kronBase ^ h) := by
  rw [Nat.shiftRight_eq_div_pow, kronBase_eq_two_pow, ← Nat.pow_mul]

private lemma shiftLeft_96_mul (x d : ℕ) : x <<< (96 * d) = x * (kronBase ^ d) := by
  rw [Nat.shiftLeft_eq, kronBase_eq_two_pow, ← Nat.pow_mul]

private lemma mod_pow_succ_div (x B h : ℕ) :
    (x % (B ^ (h + 1))) / B = (x / B) % (B ^ h) := by
  rw [Nat.pow_succ, mul_comm (B ^ h) B, Nat.mod_mul_right_div_self]

private lemma mod_pow_succ_mod (x B h : ℕ) :
    (x % (B ^ (h + 1))) % B = x % B := by
  rw [Nat.pow_succ, mul_comm (B ^ h) B]
  exact Nat.mod_mul_right_mod x B (B ^ h)

def zeroBlobAcc : BlobEvalAcc := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def addBlobAcc (a b : BlobEvalAcc) : BlobEvalAcc :=
  { xpR := a.xpR + b.xpR
    xmR := a.xmR + b.xmR
    ypR := a.ypR + b.ypR
    ymR := a.ymR + b.ymR
    xrpR := a.xrpR + b.xrpR
    xrmR := a.xrmR + b.xrmR
    yrpR := a.yrpR + b.yrpR
    yrmR := a.yrmR + b.yrmR
    sxp := a.sxp + b.sxp
    sxm := a.sxm + b.sxm
    syp := a.syp + b.syp
    sym := a.sym + b.sym }

def scaleBlobAccFast (lo dHi : ℕ) (e : BlobEvalAcc) : BlobEvalAcc :=
  let bL := 96 * lo
  let bR := 96 * dHi
  { xpR := e.xpR <<< bL
    xmR := e.xmR <<< bL
    ypR := e.ypR <<< bL
    ymR := e.ymR <<< bL
    xrpR := e.xrpR <<< bR
    xrmR := e.xrmR <<< bR
    yrpR := e.yrpR <<< bR
    yrmR := e.yrmR <<< bR
    sxp := e.sxp
    sxm := e.sxm
    syp := e.syp
    sym := e.sym }

private lemma addBlobAcc_assoc (a b c : BlobEvalAcc) :
    addBlobAcc (addBlobAcc a b) c = addBlobAcc a (addBlobAcc b c) := by
  cases a; cases b; cases c
  dsimp [addBlobAcc]; congr 1 <;> omega

private lemma addBlobAcc_zero_left (a : BlobEvalAcc) : addBlobAcc zeroBlobAcc a = a := by
  cases a; simp [addBlobAcc, zeroBlobAcc]

private lemma evalSosBlobAux_acc :
    ∀ (pows : List (ℕ × ℕ)) (cur : ℕ) (acc : BlobEvalAcc),
      evalSosBlobAux pows cur acc = addBlobAcc acc (evalSosBlobAux pows cur zeroBlobAcc)
  | [], _, acc => by cases acc; simp [evalSosBlobAux, addBlobAcc, zeroBlobAcc]
  | (pFwd, pRev) :: rest, cur, acc => by
      dsimp only [evalSosBlobAux]
      rcases unpackSosChunk (cur % 18446744073709551616) with ⟨xp, xm, yp, ym⟩
      dsimp only
      let step : BlobEvalAcc :=
        ⟨xp * pFwd, xm * pFwd, yp * pFwd, ym * pFwd,
         xp * pRev, xm * pRev, yp * pRev, ym * pRev, xp, xm, yp, ym⟩
      have h1 := evalSosBlobAux_acc rest (cur / 18446744073709551616) (addBlobAcc acc step)
      have h2 := evalSosBlobAux_acc rest (cur / 18446744073709551616) (addBlobAcc zeroBlobAcc step)
      change evalSosBlobAux rest (cur / 18446744073709551616) (addBlobAcc acc step) =
        addBlobAcc acc (evalSosBlobAux rest (cur / 18446744073709551616) (addBlobAcc zeroBlobAcc step))
      rw [h1, h2, addBlobAcc_zero_left, addBlobAcc_assoc]

private lemma evalSosBlobAux_mod_pow :
    ∀ (pows : List (ℕ × ℕ)) (cur : ℕ) (acc : BlobEvalAcc),
      evalSosBlobAux pows (cur % ((18446744073709551616 : ℕ) ^ pows.length)) acc =
        evalSosBlobAux pows cur acc
  | [], _, _ => rfl
  | (pFwd, pRev) :: rest, cur, acc => by
      dsimp only [List.length_cons, evalSosBlobAux]
      rw [mod_pow_succ_mod cur 18446744073709551616 rest.length,
        mod_pow_succ_div cur 18446744073709551616 rest.length,
        evalSosBlobAux_mod_pow rest]

private lemma evalSosBlobAux_append :
    ∀ (p1 p2 : List (ℕ × ℕ)) (cur : ℕ) (acc : BlobEvalAcc),
      evalSosBlobAux (p1 ++ p2) cur acc =
        evalSosBlobAux p2 (cur / ((18446744073709551616 : ℕ) ^ p1.length))
          (evalSosBlobAux p1 cur acc)
  | [], p2, cur, acc => by simp [evalSosBlobAux]
  | pf :: p1, p2, cur, acc => by
      rcases pf with ⟨pFwd, pRev⟩
      dsimp only [List.cons_append, List.length_cons, evalSosBlobAux]
      rw [evalSosBlobAux_append p1 p2]
      simp only [Nat.pow_succ, mul_comm (_ ^ p1.length) 18446744073709551616,
        ← Nat.div_div_eq_div_mul]

private lemma scaleBlobAccFast_add (lo dHi : ℕ) (a b : BlobEvalAcc) :
    scaleBlobAccFast lo dHi (addBlobAcc a b) =
      addBlobAcc (scaleBlobAccFast lo dHi a) (scaleBlobAccFast lo dHi b) := by
  cases a; cases b
  simp only [scaleBlobAccFast, addBlobAcc, shiftLeft_96_mul, Nat.add_mul]

private lemma scaleBlobAccFast_evalRel (nMax lo hi : ℕ) (hhi : hi ≤ nMax) :
    ∀ (sub : List ℕ) (w : ℕ),
      (∀ k ∈ sub, lo ≤ k ∧ k ≤ hi) →
      scaleBlobAccFast lo (nMax - hi)
          (evalSosBlobAux (sub.map (fun k ↦ (kronBase ^ (k - lo), kronBase ^ (hi - k)))) w zeroBlobAcc) =
        evalSosBlobAux (sub.map (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k)))) w zeroBlobAcc
  | [], _, _ => by simp [evalSosBlobAux, scaleBlobAccFast, zeroBlobAcc]
  | k :: rest, w, hmem => by
      obtain ⟨hk_lo, hk_hi⟩ := hmem k (List.mem_cons_self)
      have hrest : ∀ k' ∈ rest, lo ≤ k' ∧ k' ≤ hi :=
        fun k' hk' ↦ hmem k' (List.mem_cons_of_mem _ hk')
      simp only [List.map_cons, evalSosBlobAux]
      rcases unpackSosChunk (w % 18446744073709551616) with ⟨xp, xm, yp, ym⟩
      dsimp only
      conv_lhs => rw [evalSosBlobAux_acc]
      conv_rhs => rw [evalSosBlobAux_acc]
      rw [scaleBlobAccFast_add, scaleBlobAccFast_evalRel nMax lo hi hhi rest _ hrest]
      congr 1
      have hp1 : kronBase ^ (k - lo) * kronBase ^ lo = kronBase ^ k := by
        rw [← Nat.pow_add]; congr 1; omega
      have hp2 : kronBase ^ (hi - k) * kronBase ^ (nMax - hi) = kronBase ^ (nMax - k) := by
        rw [← Nat.pow_add]; congr 1; omega
      dsimp [scaleBlobAccFast, zeroBlobAcc]
      simp only [Nat.zero_add, shiftLeft_96_mul, Nat.mul_assoc, hp1, hp2]

@[inline] def stepHalfChunk (raw bFwd bRev aP aM arP arM sP sM : ℕ) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  if Nat.ble 2147483648 raw then
    let vP := raw - 2147483648
    if vP == 0 then (aP, aM, arP, arM, sP, sM)
    else (aP + (vP <<< bFwd), aM, arP + (vP <<< bRev), arM, sP + vP, sM)
  else
    let vM := 2147483648 - raw
    (aP, aM + (vM <<< bFwd), arP, arM + (vM <<< bRev), sP, sM + vM)

private lemma stepHalfChunk_eq (raw k dRev aP aM arP arM sP sM : ℕ) :
    stepHalfChunk raw (96 * k) (96 * dRev) aP aM arP arM sP sM =
      (aP + (if Nat.ble 2147483648 raw then raw - 2147483648 else 0) * (kronBase ^ k),
       aM + (if Nat.ble 2147483648 raw then 0 else 2147483648 - raw) * (kronBase ^ k),
       arP + (if Nat.ble 2147483648 raw then raw - 2147483648 else 0) * (kronBase ^ dRev),
       arM + (if Nat.ble 2147483648 raw then 0 else 2147483648 - raw) * (kronBase ^ dRev),
       sP + (if Nat.ble 2147483648 raw then raw - 2147483648 else 0),
       sM + (if Nat.ble 2147483648 raw then 0 else 2147483648 - raw)) := by
  dsimp [stepHalfChunk]
  cases h : Nat.ble 2147483648 raw
  · simp [shiftLeft_96_mul]
  · simp only [↓reduceIte]
    by_cases hz : ((raw - 2147483648 == 0) = true)
    · have h0 : raw - 2147483648 = 0 := beq_iff_eq.mp hz
      simp [h0]
    · simp [hz, shiftLeft_96_mul]

def evalSosBlobFastAux (nMax : ℕ) : List ℕ → ℕ → BlobEvalAcc → BlobEvalAcc
  | [], _, acc => acc
  | k :: rest, cur, acc =>
      let chunk := fastLowBits cur 64
      let rawRe := fastLowBits chunk 32
      let rawIm := chunk >>> 32
      let bFwd := 96 * k
      let bRev := 96 * (nMax - k)
      let (xpR', xmR', xrpR', xrmR', sxp', sxm') :=
        stepHalfChunk rawRe bFwd bRev acc.xpR acc.xmR acc.xrpR acc.xrmR acc.sxp acc.sxm
      let (ypR', ymR', yrpR', yrmR', syp', sym') :=
        stepHalfChunk rawIm bFwd bRev acc.ypR acc.ymR acc.yrpR acc.yrmR acc.syp acc.sym
      evalSosBlobFastAux nMax rest (cur >>> 64)
        ⟨xpR', xmR', ypR', ymR', xrpR', xrmR', yrpR', yrmR', sxp', sxm', syp', sym'⟩

private lemma evalSosBlobFastAux_eq (nMax : ℕ) :
    ∀ (ks : List ℕ) (cur : ℕ) (acc : BlobEvalAcc),
      evalSosBlobFastAux nMax ks cur acc =
        evalSosBlobAux (ks.map (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k)))) cur acc
  | [], _, _ => rfl
  | k :: rest, cur, acc => by
      dsimp only [evalSosBlobFastAux, List.map_cons, evalSosBlobAux, unpackSosChunk]
      rw [stepHalfChunk_eq, stepHalfChunk_eq]
      dsimp only
      rw [fastLowBits_64, fastLowBits_eq_mod, Nat.shiftRight_eq_div_pow, ← u32Base_eq_two_pow,
        Nat.shiftRight_eq_div_pow, ← chunkBase_eq_two_pow]
      exact evalSosBlobFastAux_eq nMax rest (cur / 18446744073709551616) _

def evalSosBlobRelFast (lo hi : ℕ) : List ℕ → ℕ → BlobEvalAcc → BlobEvalAcc
  | [], _, acc => acc
  | k :: rest, cur, acc =>
      let chunk := fastLowBits cur 64
      let rawRe := fastLowBits chunk 32
      let rawIm := chunk >>> 32
      let bFwd := 96 * (k - lo)
      let bRev := 96 * (hi - k)
      let (xpR', xmR', xrpR', xrmR', sxp', sxm') :=
        stepHalfChunk rawRe bFwd bRev acc.xpR acc.xmR acc.xrpR acc.xrmR acc.sxp acc.sxm
      let (ypR', ymR', yrpR', yrmR', syp', sym') :=
        stepHalfChunk rawIm bFwd bRev acc.ypR acc.ymR acc.yrpR acc.yrmR acc.syp acc.sym
      evalSosBlobRelFast lo hi rest (cur >>> 64)
        ⟨xpR', xmR', ypR', ymR', xrpR', xrmR', yrpR', yrmR', sxp', sxm', syp', sym'⟩

private lemma evalSosBlobRelFast_eq (lo hi : ℕ) :
    ∀ (sub : List ℕ) (cur : ℕ) (acc : BlobEvalAcc),
      evalSosBlobRelFast lo hi sub cur acc =
        evalSosBlobAux (sub.map (fun k ↦ (kronBase ^ (k - lo), kronBase ^ (hi - k)))) cur acc
  | [], _, _ => rfl
  | k :: rest, cur, acc => by
      dsimp only [evalSosBlobRelFast, List.map_cons, evalSosBlobAux, unpackSosChunk]
      rw [stepHalfChunk_eq, stepHalfChunk_eq]
      dsimp only
      rw [fastLowBits_64, fastLowBits_eq_mod, Nat.shiftRight_eq_div_pow, ← u32Base_eq_two_pow,
        Nat.shiftRight_eq_div_pow, ← chunkBase_eq_two_pow]
      exact evalSosBlobRelFast_eq lo hi rest (cur / 18446744073709551616) _

def buildKBlocks : Nat → ℕ → List ℕ → List (ℕ × ℕ × List ℕ)
  | _, _, [] => []
  | 0, nMax, ks => [(ks.foldl min nMax, ks.foldl max 0, ks)]
  | fuel + 1, nMax, ks =>
      let sub := ks.take 24
      (sub.foldl min nMax, sub.foldl max 0, sub) :: buildKBlocks fuel nMax (ks.drop 24)

def evalBlocksLoop (nMax : ℕ) : List (ℕ × ℕ × List ℕ) → ℕ → BlobEvalAcc → BlobEvalAcc
  | [], _, acc => acc
  | (lo, hi, sub) :: rest, cur, acc =>
      let bBits := 64 * sub.length
      let w := fastLowBits cur bBits
      let part :=
        if decide (hi ≤ nMax) && sub.all (fun k ↦ decide (lo ≤ k ∧ k ≤ hi)) then
          scaleBlobAccFast lo (nMax - hi) (evalSosBlobRelFast lo hi sub w zeroBlobAcc)
        else
          evalSosBlobFastAux nMax sub w zeroBlobAcc
      evalBlocksLoop nMax rest (cur >>> bBits) (addBlobAcc acc part)

private lemma evalBlocksLoop_eq (nMax : ℕ) :
    ∀ (blocks : List (ℕ × ℕ × List ℕ)) (cur : ℕ) (acc : BlobEvalAcc),
      evalBlocksLoop nMax blocks cur acc =
        evalSosBlobAux
          (((blocks.map (fun (_, _, sub) ↦ sub)).flatten).map
            (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k))))
          cur acc
  | [], _, acc => by simp [evalBlocksLoop, evalSosBlobAux]
  | (lo, hi, sub) :: rest, cur, acc => by
      dsimp only [evalBlocksLoop]
      simp only [List.map_cons, List.flatten_cons, List.map_append]
      rw [evalSosBlobAux_append]
      have hlen : (sub.map (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k)))).length = sub.length :=
        List.length_map _
      have hb : 2 ^ (64 * sub.length) = (18446744073709551616 : ℕ) ^ sub.length := by
        rw [chunkBase_eq_two_pow, ← Nat.pow_mul]
      have hpart :
          (if decide (hi ≤ nMax) && sub.all (fun k ↦ decide (lo ≤ k ∧ k ≤ hi)) then
            scaleBlobAccFast lo (nMax - hi)
              (evalSosBlobRelFast lo hi sub (fastLowBits cur (64 * sub.length)) zeroBlobAcc)
          else
            evalSosBlobFastAux nMax sub (fastLowBits cur (64 * sub.length)) zeroBlobAcc) =
          evalSosBlobAux (sub.map (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k))))
            cur zeroBlobAcc := by
        have hmod := evalSosBlobAux_mod_pow
          (sub.map (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k)))) cur zeroBlobAcc
        rw [hlen] at hmod
        by_cases hcond : (decide (hi ≤ nMax) && sub.all (fun k ↦ decide (lo ≤ k ∧ k ≤ hi))) = true
        · simp only [hcond, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
          rw [evalSosBlobRelFast_eq, scaleBlobAccFast_evalRel nMax lo hi hcond.1 sub _ hcond.2,
            fastLowBits_eq_mod, hb, hmod]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          rw [evalSosBlobFastAux_eq, fastLowBits_eq_mod, hb, hmod]
      rw [hpart, Nat.shiftRight_eq_div_pow, hb, hlen,
        ← evalSosBlobAux_acc (sub.map _) cur acc,
        evalBlocksLoop_eq nMax rest]

private lemma buildKBlocks_flatten :
    ∀ (fuel : Nat) (nMax : ℕ) (ks : List ℕ),
      ((buildKBlocks fuel nMax ks).map (fun (_, _, sub) ↦ sub)).flatten = ks
  | fuel, _, [] => by cases fuel <;> rfl
  | 0, _, k :: ks => by simp [buildKBlocks]
  | fuel + 1, nMax, k :: ks => by
      dsimp only [buildKBlocks]
      simp only [List.map_cons, List.flatten_cons]
      rw [buildKBlocks_flatten fuel nMax ((k :: ks).drop 24), List.take_append_drop]

def evalAllSosBlobsBlockedLoop (nMax : ℕ) (blocks : List (ℕ × ℕ × List ℕ)) :
    List ℕ → SosStreamAcc → SosStreamAcc
  | [], acc => acc
  | b :: bs, acc =>
      let e := evalBlocksLoop nMax blocks b zeroBlobAcc
      evalAllSosBlobsBlockedLoop nMax blocks bs
        { rePosR := acc.rePosR + (e.xpR * e.xrpR + e.xmR * e.xrmR + e.ypR * e.yrpR + e.ymR * e.yrmR)
          reNegR := acc.reNegR + (e.xpR * e.xrmR + e.xmR * e.xrpR + e.ypR * e.yrmR + e.ymR * e.yrpR)
          imPosR := acc.imPosR + (e.xpR * e.yrpR + e.xmR * e.yrmR + e.ypR * e.xrmR + e.ymR * e.xrpR)
          imNegR := acc.imNegR + (e.xpR * e.yrmR + e.xmR * e.yrpR + e.ypR * e.xrpR + e.ymR * e.xrmR)
          rePos1 := acc.rePos1 + (e.sxp * e.sxp + e.sxm * e.sxm + e.syp * e.syp + e.sym * e.sym)
          reNeg1 := acc.reNeg1 + (2 * e.sxp * e.sxm + 2 * e.syp * e.sym)
          imPos1 := acc.imPos1 + (e.sxp * e.syp + e.sxm * e.sym + e.syp * e.sxm + e.sym * e.sxp)
          imNeg1 := acc.imNeg1 + (e.sxp * e.sym + e.sxm * e.syp + e.syp * e.sxp + e.sym * e.sxm) }

def evalAllSosBlobsFast (nMax : ℕ) (ks : List ℕ) (blobs : List ℕ) (acc : SosStreamAcc) :
    SosStreamAcc :=
  evalAllSosBlobsBlockedLoop nMax (buildKBlocks 256 nMax ks) blobs acc

private lemma evalAllSosBlobsBlockedLoop_eq (nMax : ℕ) (blocks : List (ℕ × ℕ × List ℕ)) :
    ∀ (blobs : List ℕ) (acc : SosStreamAcc),
      evalAllSosBlobsBlockedLoop nMax blocks blobs acc =
        evalAllSosBlobs
          (((blocks.map (fun (_, _, sub) ↦ sub)).flatten).map
            (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k))))
          blobs acc
  | [], _ => rfl
  | b :: bs, acc => by
      dsimp only [evalAllSosBlobsBlockedLoop, evalAllSosBlobs]
      rw [evalBlocksLoop_eq]
      exact evalAllSosBlobsBlockedLoop_eq nMax blocks bs _

private lemma evalAllSosBlobsFast_eq (nMax : ℕ) (ks : List ℕ) (blobs : List ℕ)
    (acc : SosStreamAcc) :
    evalAllSosBlobsFast nMax ks blobs acc =
      evalAllSosBlobs (ks.map (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k)))) blobs acc := by
  dsimp [evalAllSosBlobsFast]
  rw [evalAllSosBlobsBlockedLoop_eq, buildKBlocks_flatten]

def evalTargStreamFast (D₂ D₃ nMax : ℕ) : List Trig3Term → TargStreamAcc → TargStreamAcc
  | [], acc => acc
  | (da, db, dc, ac, bs) :: rest, acc =>
      if !acc.ok then acc
      else if !(Nat.ble db.natAbs D₂ && Nat.ble dc.natAbs D₃) then
        { acc with ok := false }
      else
        let slotI : ℤ := encodeSlot D₂ D₃ da db dc
        if decide (slotI ≤ 0) then
          { acc with ok := false }
        else
          let s : ℕ := slotI.toNat
          if !(Nat.ble s nMax) then
            { acc with ok := false }
          else
            let acP : ℕ := if decide (0 ≤ ac) then ac.toNat else 0
            let acN : ℕ := if decide (0 ≤ ac) then 0 else (-ac).toNat
            let bsP : ℕ := if decide (0 ≤ bs) then bs.toNat else 0
            let bsN : ℕ := if decide (0 ≤ bs) then 0 else (-bs).toNat
            let b : ℕ := 96 * s
            evalTargStreamFast D₂ D₃ nMax rest
              { ok := true
                trePR := acc.trePR + (acP <<< b)
                treNR := acc.treNR + (acN <<< b)
                timPR := acc.timPR + (bsP <<< b)
                timNR := acc.timNR + (bsN <<< b)
                treP1 := acc.treP1 + acP
                treN1 := acc.treN1 + acN
                timP1 := acc.timP1 + bsP
                timN1 := acc.timN1 + bsN }

private lemma evalTargStreamFast_eq (D₂ D₃ nMax : ℕ) :
    ∀ (poly : List Trig3Term) (acc : TargStreamAcc),
      evalTargStreamFast D₂ D₃ nMax poly acc = evalTargStream D₂ D₃ nMax poly acc
  | [], _ => rfl
  | (da, db, dc, ac, bs) :: rest, acc => by
      dsimp only [evalTargStreamFast, evalTargStream]
      simp only [shiftLeft_96_mul]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · exact evalTargStreamFast_eq D₂ D₃ nMax rest _

/-- Pure-bitshift divide-and-conquer `O(nMax log nMax)` tail `ℓ¹` scanner matching `scanKronTailL1`. -/
def scanKronTailTree : Nat → Nat → ℕ → ℕ → ℕ → ℕ → ℕ
  | _, 0, _, _, _, _ => 0
  | _, 1, reA, reB, imA, imB =>
      let ra := fastLowBits reA 96
      let rb := fastLowBits reB 96
      let ia := fastLowBits imA 96
      let ib := fastLowBits imB 96
      let dRe := if Nat.ble rb ra then ra - rb else rb - ra
      let dIm := if Nat.ble ib ia then ia - ib else ib - ia
      dRe + dIm
  | 0, cnt, reA, reB, imA, imB =>
      scanKronTailL1 cnt reA reB imA imB 0
  | depth + 1, cnt, reA, reB, imA, imB =>
      let h := cnt / 2
      let b := 96 * h
      scanKronTailTree depth h (fastLowBits reA b) (fastLowBits reB b)
        (fastLowBits imA b) (fastLowBits imB b) +
        scanKronTailTree depth (cnt - h) (reA >>> b) (reB >>> b) (imA >>> b) (imB >>> b)

private lemma scanKronTailL1_acc :
    ∀ (cnt : Nat) (reA reB imA imB acc : ℕ),
      scanKronTailL1 cnt reA reB imA imB acc = acc + scanKronTailL1 cnt reA reB imA imB 0
  | 0, _, _, _, _, acc => by simp [scanKronTailL1]
  | cnt + 1, reA, reB, imA, imB, acc => by
      dsimp only [scanKronTailL1]
      rw [scanKronTailL1_acc cnt _ _ _ _ (acc + _ + _),
        scanKronTailL1_acc cnt _ _ _ _ (0 + _ + _)]
      omega

private lemma scanKronTailL1_mod_pow :
    ∀ (h : Nat) (reA reB imA imB acc : ℕ),
      scanKronTailL1 h (reA % (kronBase ^ h)) (reB % (kronBase ^ h))
        (imA % (kronBase ^ h)) (imB % (kronBase ^ h)) acc =
      scanKronTailL1 h reA reB imA imB acc
  | 0, _, _, _, _, _ => rfl
  | h + 1, reA, reB, imA, imB, acc => by
      dsimp only [scanKronTailL1]
      simp only [mod_pow_succ_mod, mod_pow_succ_div]
      exact scanKronTailL1_mod_pow h (reA / kronBase) (reB / kronBase)
        (imA / kronBase) (imB / kronBase) _

private lemma scanKronTailL1_add :
    ∀ (h m : Nat) (reA reB imA imB acc : ℕ),
      scanKronTailL1 (h + m) reA reB imA imB acc =
        scanKronTailL1 m (reA / (kronBase ^ h)) (reB / (kronBase ^ h))
          (imA / (kronBase ^ h)) (imB / (kronBase ^ h))
          (scanKronTailL1 h reA reB imA imB acc)
  | 0, m, reA, reB, imA, imB, acc => by simp [scanKronTailL1]
  | h + 1, m, reA, reB, imA, imB, acc => by
      rw [Nat.succ_add]
      dsimp only [scanKronTailL1]
      rw [scanKronTailL1_add h m]
      simp only [Nat.pow_succ, mul_comm (kronBase ^ h) kronBase, ← Nat.div_div_eq_div_mul]

private lemma scanKronTailTree_one (depth : Nat) (reA reB imA imB : ℕ) :
    scanKronTailTree depth 1 reA reB imA imB = scanKronTailL1 1 reA reB imA imB 0 := by
  cases depth <;>
  · change (let ra := fastLowBits reA 96; let rb := fastLowBits reB 96;
      let ia := fastLowBits imA 96; let ib := fastLowBits imB 96;
      (if Nat.ble rb ra then ra - rb else rb - ra) +
        (if Nat.ble ib ia then ia - ib else ib - ia)) =
      0 + (if Nat.ble (reB % kronBase) (reA % kronBase) then
            reA % kronBase - reB % kronBase else reB % kronBase - reA % kronBase) +
        (if Nat.ble (imB % kronBase) (imA % kronBase) then
            imA % kronBase - imB % kronBase else imB % kronBase - imA % kronBase)
    simp only [fastLowBits_96, Nat.zero_add]

private lemma scanKronTailTree_eq :
    ∀ (depth cnt : Nat) (reA reB imA imB : ℕ),
      scanKronTailTree depth cnt reA reB imA imB = scanKronTailL1 cnt reA reB imA imB 0 := by
  intro depth
  induction depth with
  | zero =>
      intro cnt reA reB imA imB
      cases cnt with
      | zero => rfl
      | succ c =>
          cases c with
          | zero => exact scanKronTailTree_one 0 reA reB imA imB
          | succ c' => rfl
  | succ depth ih =>
      intro cnt reA reB imA imB
      cases cnt with
      | zero => rfl
      | succ c =>
          cases c with
          | zero => exact scanKronTailTree_one (depth + 1) reA reB imA imB
          | succ c' =>
              change (let n := c' + 2; let h := n / 2; let b := 96 * h;
                scanKronTailTree depth h (fastLowBits reA b) (fastLowBits reB b)
                  (fastLowBits imA b) (fastLowBits imB b) +
                  scanKronTailTree depth (n - h) (reA >>> b) (reB >>> b) (imA >>> b) (imB >>> b)) =
                scanKronTailL1 (c' + 2) reA reB imA imB 0
              dsimp only
              set n := c' + 2
              set h := n / 2
              simp only [fastLowBits_96_mul, shiftRight_96_mul]
              rw [ih h, ih (n - h), scanKronTailL1_mod_pow]
              have hsplit : n = h + (n - h) := by omega
              conv_rhs =>
                rw [hsplit, scanKronTailL1_add h (n - h),
                  scanKronTailL1_acc (n - h) _ _ _ _ (scanKronTailL1 h reA reB imA imB 0)]

def checkTrig3KronFast (D₁ D₂ D₃ : ℕ) (r0 : ℤ) (poly : List Trig3Term) (blobs : List ℕ) : Bool :=
  let M : ℕ := (D₁ + 1) * (D₂ + 1) * (D₃ + 1)
  let nMax : ℕ := (D₁ * (2 * D₂ + 1) + D₂) * (2 * D₃ + 1) + D₃
  let tAcc := evalTargStreamFast D₂ D₃ nMax poly ⟨true, 0, 0, 0, 0, 0, 0, 0, 0⟩
  if !tAcc.ok then false
  else
    let ks : List ℕ := (List.range M).map (kronGridSlot D₂ D₃)
    let sAcc := evalAllSosBlobsFast nMax ks blobs ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
    let okCarry : Bool :=
      Nat.ble (tAcc.treP1 + 2 * sAcc.reNeg1 + 1) kronBase &&
      Nat.ble (tAcc.treN1 + 2 * sAcc.rePos1 + 1) kronBase &&
      Nat.ble (tAcc.timP1 + 2 * sAcc.imNeg1 + 1) kronBase &&
      Nat.ble (tAcc.timN1 + 2 * sAcc.imPos1 + 1) kronBase
    if !okCarry then false
    else
      let bMid : ℕ := 96 * nMax
      let bShift : ℕ := 96 * (nMax + 1)
      let c0Pos : ℕ := fastLowBits (sAcc.rePosR >>> bMid) 96
      let c0Neg : ℕ := fastLowBits (sAcc.reNegR >>> bMid) 96
      let c0Sos : ℤ := (c0Pos : ℤ) - (c0Neg : ℤ)
      let streamReA : ℕ := (tAcc.trePR <<< bMid) + 2 * sAcc.reNegR
      let streamReB : ℕ := (tAcc.treNR <<< bMid) + 2 * sAcc.rePosR
      let streamImA : ℕ := (tAcc.timPR <<< bMid) + 2 * sAcc.imNegR
      let streamImB : ℕ := (tAcc.timNR <<< bMid) + 2 * sAcc.imPosR
      let tail : ℕ :=
        scanKronTailTree 16 nMax
          (streamReA >>> bShift) (streamReB >>> bShift)
          (streamImA >>> bShift) (streamImB >>> bShift)
      decide ((tail : ℤ) ≤ r0 - c0Sos)

private lemma shiftLeft_96_mul_comm (x d : ℕ) : x <<< (96 * d) = (kronBase ^ d) * x := by
  rw [shiftLeft_96_mul, mul_comm]

theorem checkTrig3KronFast_eq (D₁ D₂ D₃ : ℕ) (r0 : ℤ) (poly : List Trig3Term) (blobs : List ℕ) :
    checkTrig3KronFast D₁ D₂ D₃ r0 poly blobs = checkTrig3Kron D₁ D₂ D₃ r0 poly blobs := by
  dsimp only [checkTrig3KronFast, checkTrig3Kron]
  rw [evalTargStreamFast_eq, evalAllSosBlobsFast_eq]
  simp only [scanKronTailTree_eq, fastLowBits_96, shiftRight_96_mul, shiftLeft_96_mul_comm,
    Nat.pow_succ]

def compileFullCertFast (fc : FullCertData) : Option GroupedCertSigma :=
  if !(fc.cn_k.length == 85 && fc.gc_k.length == 52 &&
       decide (0 < fc.C2_k) && decide (0 < fc.lam_k) &&
       decide (0 ≤ fc.cloc_d) && fc.K_U % 2 == 0 && decide (2 ≤ fc.K_U) &&
       checkPTermsRange fc) then
    none
  else
    let (f0, f_poly) := buildFExactS2 fc.ca0_m fc.cb0_m fc.cn_k
    let u0_int : ℤ := (((3 * fc.K_U) / 2 : Nat) : ℤ)
    let KU_z : ℤ := (fc.K_U : ℤ)
    let T1 := trigEnvT1 KU_z
    let E1 := trigEnvE1 KU_z
    let Q2 := trigEnvQ2 KU_z
    let DC := trigEnvDC
    let W_l1_s2 : ℤ :=
      (fc.w0_s2.natAbs : ℤ) +
        (fc.w_terms.map (fun (_, _, ac, bs) ↦ (fastHypotCeil ac bs : ℤ))).sum
    let Phi0_ub_s2 : ℤ :=
      (2 * (fc.pk0_m.natAbs : ℤ) * sumIntNatAbs fc.gc_k) * 576000 +
        (4 * fc.C2_k * fc.pk0_m * fc.pk0_m) * 576
    let p_osc_l1_s2 : ℤ :=
      (fc.p_terms.map (fun (_, _, ac, bs) ↦ (fastHypotCeil ac bs : ℤ))).sum
    if !fc.is1d then
      let stA1 := fc.w_terms.foldl (fun acc (ma, ng, ac, bs) ↦
        trig3AddTerm acc ma ng 0 ac bs) (fc.w0_s2 - f0, [])
      let stA := f_poly.foldl (fun acc (da, db, dc, ac, bs) ↦
        trig3AddTerm acc da db dc (-ac) (-bs)) stA1
      if !(checkTrig3KronFast 7 3 3 stA.1 stA.2 fc.blobs_A) then none
      else
        let B1_ub_e7 : ℤ := 1000 * sumIntNatAbs fc.gc_k + 4 * fc.C2_k * (fc.pk0_m.natAbs : ℤ)
        let tail_s2 : ℤ :=
          W_l1_s2 + B1_ub_e7 * u0_int * 576000 -
            fc.C2_k * (u0_int * u0_int) * 576000000 + Phi0_ub_s2
        if !(decide (B1_ub_e7 ≤ 2 * u0_int * fc.C2_k * 1000) &&
             decide (tail_s2 ≤ fc.p0_s2 - p_osc_l1_s2)) then
          none
        else
          let hb0 : ℤ × List Trig3Term :=
            (fc.w0_s2 - 2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576, [])
          let hb1 := fc.w_terms.foldl (fun acc (ma, ng, ac, bs) ↦
            trig3AddTerm acc ma ng (ng * KU_z) ac bs) hb0
          let b1_st := trig3AddTerm (buildB1Terms2D fc.gc_k gSpecs (0, []))
            1 0 0 0 (4 * fc.C2_k * fc.pk0_m)
          let hb2 := b1_st.2.foldl (fun acc (da, db, _, ac7, bs7) ↦
            T1.foldl (fun acc2 (kp, cp_s2) ↦
              let unit := cp_s2 / 20000000
              let a1 := trig3AddTerm acc2 da db kp (-bs7 * unit) (ac7 * unit)
              trig3AddTerm a1 da db (-kp) (bs7 * unit) (-ac7 * unit)) acc) hb1
          let hb3 := E1.foldl (fun acc (kp, cp_s2) ↦
            trig3AddTerm acc 0 0 kp (B1_ub_e7 * (cp_s2 / 10000000)) 0) hb2
          let hb4 := Q2.foldl (fun acc (kp, cp_s2) ↦
            trig3AddTerm acc 0 0 kp (-fc.C2_k * (cp_s2 / 10000)) 0) hb3
          let hb5 := trig3AddTerm hb4 2 0 0 (2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576) 0
          let hb6 := addPhi0Terms2D fc.pk0_m fc.gc_k gSpecs hb5
          let hb :=
            if decide (0 < fc.cloc_d) then
              DC.foldl (fun acc (kp, cp_s2) ↦
                trig3AddTerm acc 0 0 kp (fc.cloc_d * (cp_s2 / 10)) 0) hb6
            else hb6
          let stB1 := fc.p_terms.foldl (fun acc (ma, nb, ac, bs) ↦
            trig3AddTerm acc ma nb 0 ac bs) (fc.p0_s2 - hb.1, [])
          let stB := hb.2.foldl (fun acc (d1, d2, d3, ac, bs) ↦
            trig3AddTerm acc d1 d2 d3 (-ac) (-bs)) stB1
          if !(checkTrig3KronFast 8 4 (3 * fc.K_U) stB.1 stB.2 fc.blobs_B) then none
          else
            let rhsList : List (Option ℤ) := (List.range 41).map (fun mm ↦
              let u_m_s2 : ℤ :=
                if mm == 0 then fc.p0_s2
                else
                  match modeLabel mm with
                  | none => fc.p0_s2
                  | some (pm, qm, a0m, b0m) =>
                      fc.p0_s2 + (fc.p_terms.foldl (fun s (ma, nb, ac_p, _) ↦
                        if ma * (qm : ℤ) + nb * (pm : ℤ) == 0 then
                          s + paritySgn (ma * (a0m : ℤ) + nb * (b0m : ℤ)) * ac_p
                        else s) 0)
              some (rhsD2Ceil u_m_s2 (exactN2gNumK2 mm fc.gc_k) fc.lam_k))
            buildGroupedCertSigma fc.a_i fc.b_i fc.pk0_m fc.ca0_m fc.cb0_m
              fc.C2_k fc.lam_k fc.cn_k rhsList.toArray
    else
      match modeLabel fc.mode_m with
      | none => none
      | some (p_n, q_n, a0_n, b0_n) =>
          let p : ℤ := (p_n : ℤ)
          let q : ℤ := (q_n : ℤ)
          let a0 : ℤ := (a0_n : ℤ)
          let b0 : ℤ := (b0_n : ℤ)
          let f1 := f_poly.foldl (fun acc (ma, ng, np_, ac_f, bs_f) ↦
            let sgn := paritySgn (ma * a0)
            trig3AddTerm acc (ma * q) ng np_ (ac_f * sgn) (bs_f * sgn)) (f0, [])
          let stA1 := fc.w_terms.foldl (fun acc (mt, ng, ac, bs) ↦
            trig3AddTerm acc mt ng 0 ac bs) (fc.w0_s2 - f1.1, [])
          let stA := f1.2.foldl (fun acc (da, db, dc, ac, bs) ↦
            trig3AddTerm acc da db dc (-ac) (-bs)) stA1
          if !(checkTrig3KronFast fc.mw_th 3 3 stA.1 stA.2 fc.blobs_A) then none
          else
            let b1_st := trig3AddTerm (buildB1Terms1D p q a0 b0 fc.gc_k gSpecs (0, []))
              q 0 0 0 (4 * fc.C2_k * fc.pk0_m * paritySgn a0)
            let B1_ub_e7 : ℤ :=
              (b1_st.1.natAbs : ℤ) +
                (b1_st.2.map (fun (_, _, _, ac, bs) ↦ (fastHypotCeil ac bs : ℤ))).sum
            let tail_s2 : ℤ :=
              W_l1_s2 + B1_ub_e7 * u0_int * 576000 -
                fc.C2_k * (u0_int * u0_int) * 576000000 + Phi0_ub_s2
            if !(decide (B1_ub_e7 ≤ 2 * u0_int * fc.C2_k * 1000) &&
                 decide (tail_s2 ≤ fc.p0_s2 - p_osc_l1_s2)) then
              none
            else
              let hb0 : ℤ × List Trig3Term :=
                (fc.w0_s2 - 2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576, [])
              let hb1 := fc.w_terms.foldl (fun acc (mt, ng, ac, bs) ↦
                let sgn := paritySgn (ng * b0)
                trig3AddTerm acc (mt + ng * p) 0 (ng * KU_z) (ac * sgn) (bs * sgn)) hb0
              let hb1_0 :=
                if b1_st.1 == 0 then hb1
                else
                  T1.foldl (fun acc2 (kp, cp_s2) ↦
                    let unit := cp_s2 / 20000000
                    let a1 := trig3AddTerm acc2 0 0 kp 0 (b1_st.1 * unit)
                    trig3AddTerm a1 0 0 (-kp) 0 (-b1_st.1 * unit)) hb1
              let hb2 := b1_st.2.foldl (fun acc (dt, _, _, ac7, bs7) ↦
                T1.foldl (fun acc2 (kp, cp_s2) ↦
                  let unit := cp_s2 / 20000000
                  let a1 := trig3AddTerm acc2 dt 0 kp (-bs7 * unit) (ac7 * unit)
                  trig3AddTerm a1 dt 0 (-kp) (bs7 * unit) (-ac7 * unit)) acc) hb1_0
              let hb3 := E1.foldl (fun acc (kp, cp_s2) ↦
                trig3AddTerm acc 0 0 kp (B1_ub_e7 * (cp_s2 / 10000000)) 0) hb2
              let hb4 := Q2.foldl (fun acc (kp, cp_s2) ↦
                trig3AddTerm acc 0 0 kp (-fc.C2_k * (cp_s2 / 10000)) 0) hb3
              let hb5 := trig3AddTerm hb4 (2 * q) 0 0 (2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576) 0
              let hb6 := addPhi0Terms1D p q a0 b0 (2 * fc.pk0_m * paritySgn a0) fc.gc_k gSpecs hb5
              let hb :=
                if decide (0 < fc.cloc_d) then
                  DC.foldl (fun acc (kp, cp_s2) ↦
                    trig3AddTerm acc 0 0 kp (fc.cloc_d * (cp_s2 / 10)) 0) hb6
                else hb6
              let stB1 := fc.p_terms.foldl (fun acc (mt, _, ac, bs) ↦
                trig3AddTerm acc mt 0 0 ac bs) (fc.p0_s2 - hb.1, [])
              let stB := hb.2.foldl (fun acc (d1, _, d3, ac, bs) ↦
                trig3AddTerm acc d1 0 d3 (-ac) (-bs)) stB1
              if !(checkTrig3KronFast fc.mp_th 0 (3 * fc.K_U) stB.1 stB.2 fc.blobs_B) then none
              else
                let rhsVal := rhsD2Ceil fc.p0_s2 (exactN2gNumK2 fc.mode_m fc.gc_k) fc.lam_k
                let rhsList : List (Option ℤ) :=
                  (List.range 41).map (fun mm ↦ if mm == fc.mode_m then some rhsVal else none)
                buildGroupedCertSigma fc.a_i fc.b_i fc.pk0_m fc.ca0_m fc.cb0_m
                  fc.C2_k fc.lam_k fc.cn_k rhsList.toArray

theorem compileFullCertFast_eq (fc : FullCertData) :
    compileFullCertFast fc = compileFullCert fc := by
  have hchk : checkTrig3KronFast = checkTrig3Kron := by
    funext D₁ D₂ D₃ r0 poly blobs
    exact checkTrig3KronFast_eq D₁ D₂ D₃ r0 poly blobs
  dsimp only [compileFullCertFast, compileFullCert]
  rcases buildFExactS2 fc.ca0_m fc.cb0_m fc.cn_k with ⟨f0, f_poly⟩
  rw [hchk]
  cases fc.is1d <;> congr 1

deriving instance DecidableEq for GroupedCertSigma

/-- Balanced `O(n log n)` pure-bitshift unpacker turning a base-`2^96` packed integer into `n`
96-bit K-d tree stream words, eliminating large `List ℕ` AST allocations during elaboration. -/
def unpackWords96Tree : Nat → Nat → ℕ → List ℕ
  | _, 0, _ => []
  | _, 1, cur => [fastLowBits cur 96]
  | 0, n + 1, cur => fastLowBits cur 96 :: unpackWords96Tree 0 n (cur >>> 96)
  | depth + 1, n, cur =>
      let h := n / 2
      let b := 96 * h
      unpackWords96Tree depth h (fastLowBits cur b) ++
        unpackWords96Tree depth (n - h) (cur >>> b)

def unpackWordBlobs96 : List (Nat × ℕ) → List ℕ
  | [] => []
  | (cnt, blob) :: rest => unpackWords96Tree 14 cnt blob ++ unpackWordBlobs96 rest

end TruthMines.HigherMahlerMeasure
