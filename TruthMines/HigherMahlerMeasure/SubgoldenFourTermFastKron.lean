import TruthMines.HigherMahlerMeasure.SubgoldenFourTermVerifier

/-!
# Fast Bitshift Divide-and-Conquer Kronecker SOS Evaluation (`O(M log M)` Binary Splitting)

Proves `compileFullCertFast_eq : compileFullCertFast fc = compileFullCert fc` by replacing
`Nat.pow`, `Nat.div`, and `Nat.mod` on multi-hundred-kilobit Kronecker integers with native GMP
`<<<` / `>>>` bitshifts and balanced divide-and-conquer binary splitting (`unpackChunksTree`,
`evalChunksRelTree`, and `scanKronTailTree`).
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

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

private lemma kronBase_eq_two_pow : kronBase = 2 ^ 96 := by decide

private lemma chunkBase_eq_two_pow : (18446744073709551616 : ℕ) = 2 ^ 64 := by decide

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

@[inline] def mulPowKronOpt (x d : ℕ) : ℕ :=
  if d == 0 then x else x <<< (96 * d)

private lemma mulPowKronOpt_eq (x d : ℕ) : mulPowKronOpt x d = x * (kronBase ^ d) := by
  dsimp [mulPowKronOpt]
  by_cases h : (d == 0) = true
  · have hd : d = 0 := beq_iff_eq.mp h
    subst hd; simp
  · simp [h, shiftLeft_96_mul]

def scaleBlobAccOpt (df dr : ℕ) (q : BlobEvalAcc) : BlobEvalAcc :=
  { xpR := mulPowKronOpt q.xpR df
    xmR := mulPowKronOpt q.xmR df
    ypR := mulPowKronOpt q.ypR df
    ymR := mulPowKronOpt q.ymR df
    xrpR := mulPowKronOpt q.xrpR dr
    xrmR := mulPowKronOpt q.xrmR dr
    yrpR := mulPowKronOpt q.yrpR dr
    yrmR := mulPowKronOpt q.yrmR dr
    sxp := q.sxp
    sxm := q.sxm
    syp := q.syp
    sym := q.sym }

private lemma mod_pow_succ_div (x B h : ℕ) :
    (x % (B ^ (h + 1))) / B = (x / B) % (B ^ h) := by
  rw [Nat.pow_succ, mul_comm (B ^ h) B, Nat.mod_mul_right_div_self]

private lemma mod_pow_succ_mod (x B h : ℕ) :
    (x % (B ^ (h + 1))) % B = x % B := by
  rw [Nat.pow_succ, mul_comm (B ^ h) B]
  exact Nat.mod_mul_right_mod x B (B ^ h)

def unpackChunksAux : List ℕ → ℕ → List (ℕ × (ℕ × ℕ × ℕ × ℕ))
  | [], _ => []
  | k :: ks, cur =>
      (k, unpackSosChunk (cur % 18446744073709551616)) ::
        unpackChunksAux ks (cur / 18446744073709551616)

private lemma unpackChunksAux_mod_pow :
    ∀ (ks : List ℕ) (cur : ℕ),
      unpackChunksAux ks (cur % ((18446744073709551616 : ℕ) ^ ks.length)) =
        unpackChunksAux ks cur
  | [], _ => rfl
  | k :: ks, cur => by
      dsimp only [List.length_cons, unpackChunksAux]
      rw [mod_pow_succ_mod cur 18446744073709551616 ks.length,
        mod_pow_succ_div cur 18446744073709551616 ks.length,
        unpackChunksAux_mod_pow ks]

private lemma unpackChunksAux_append :
    ∀ (ks1 ks2 : List ℕ) (cur : ℕ),
      unpackChunksAux (ks1 ++ ks2) cur =
        unpackChunksAux ks1 cur ++
          unpackChunksAux ks2 (cur / ((18446744073709551616 : ℕ) ^ ks1.length))
  | [], ks2, cur => by simp [unpackChunksAux]
  | k :: ks1, ks2, cur => by
      dsimp only [List.cons_append, List.length_cons, unpackChunksAux]
      rw [unpackChunksAux_append ks1 ks2]
      simp only [Nat.pow_succ, mul_comm (_ ^ ks1.length) 18446744073709551616,
        ← Nat.div_div_eq_div_mul]

def unpackChunksTree : Nat → List ℕ → ℕ → List (ℕ × (ℕ × ℕ × ℕ × ℕ))
  | _, [], _ => []
  | _, [k], cur => [(k, unpackSosChunk (fastLowBits cur 64))]
  | 0, ks, cur => unpackChunksAux ks cur
  | fuel + 1, k0 :: k1 :: rest, cur =>
      let ks := k0 :: k1 :: rest
      let h := ks.length / 2
      let b := 64 * h
      unpackChunksTree fuel (ks.take h) (fastLowBits cur b) ++
        unpackChunksTree fuel (ks.drop h) (cur >>> b)

private lemma unpackChunksTree_eq :
    ∀ (fuel : Nat) (ks : List ℕ) (cur : ℕ),
      unpackChunksTree fuel ks cur = unpackChunksAux ks cur := by
  intro fuel
  induction fuel with
  | zero =>
      intro ks cur
      cases ks with
      | nil => rfl
      | cons k0 tl =>
          cases tl with
          | nil => simp [unpackChunksTree, unpackChunksAux, fastLowBits_64]
          | cons k1 rest => rfl
  | succ fuel ih =>
      intro ks cur
      cases ks with
      | nil => rfl
      | cons k0 tl =>
          cases tl with
          | nil => simp [unpackChunksTree, unpackChunksAux, fastLowBits_64]
          | cons k1 rest =>
              change (let full := k0 :: k1 :: rest; let h := full.length / 2; let b := 64 * h;
                unpackChunksTree fuel (full.take h) (fastLowBits cur b) ++
                  unpackChunksTree fuel (full.drop h) (cur >>> b)) =
                unpackChunksAux (k0 :: k1 :: rest) cur
              dsimp only
              set full := k0 :: k1 :: rest
              set h := full.length / 2
              have hlen : (full.take h).length = h :=
                List.length_take_of_le (Nat.div_le_self _ _)
              have hb : 2 ^ (64 * h) = (18446744073709551616 : ℕ) ^ h := by
                rw [chunkBase_eq_two_pow, ← Nat.pow_mul]
              have hmod := unpackChunksAux_mod_pow (full.take h) cur
              rw [hlen] at hmod
              have happ := unpackChunksAux_append (full.take h) (full.drop h) cur
              rw [List.take_append_drop, hlen] at happ
              rw [ih (full.take h), ih (full.drop h), fastLowBits_eq_mod,
                Nat.shiftRight_eq_div_pow, hb, hmod, ← happ]

def evalChunksLinear (nMax : ℕ) : List (ℕ × (ℕ × ℕ × ℕ × ℕ)) → BlobEvalAcc → BlobEvalAcc
  | [], acc => acc
  | (k, (xp, xm, yp, ym)) :: rest, acc =>
      let pFwd := kronBase ^ k
      let pRev := kronBase ^ (nMax - k)
      evalChunksLinear nMax rest
        { xpR := acc.xpR + xp * pFwd
          xmR := acc.xmR + xm * pFwd
          ypR := acc.ypR + yp * pFwd
          ymR := acc.ymR + ym * pFwd
          xrpR := acc.xrpR + xp * pRev
          xrmR := acc.xrmR + xm * pRev
          yrpR := acc.yrpR + yp * pRev
          yrmR := acc.yrmR + ym * pRev
          sxp := acc.sxp + xp
          sxm := acc.sxm + xm
          syp := acc.syp + yp
          sym := acc.sym + ym }

private lemma evalSosBlobAux_eq_linear (nMax : ℕ) :
    ∀ (ks : List ℕ) (cur : ℕ) (acc : BlobEvalAcc),
      evalSosBlobAux (ks.map (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k)))) cur acc =
        evalChunksLinear nMax (unpackChunksAux ks cur) acc
  | [], _, _ => rfl
  | k :: ks, cur, acc => by
      simp only [List.map_cons, evalSosBlobAux, unpackChunksAux, evalChunksLinear]
      exact evalSosBlobAux_eq_linear nMax ks (cur / 18446744073709551616) _

private lemma addBlobAcc_assoc (a b c : BlobEvalAcc) :
    addBlobAcc (addBlobAcc a b) c = addBlobAcc a (addBlobAcc b c) := by
  cases a; cases b; cases c
  dsimp [addBlobAcc]; congr 1 <;> omega

private lemma addBlobAcc_zero_left (a : BlobEvalAcc) : addBlobAcc zeroBlobAcc a = a := by
  cases a; simp [addBlobAcc, zeroBlobAcc]

private lemma evalChunksLinear_acc (nMax : ℕ) :
    ∀ (xs : List (ℕ × (ℕ × ℕ × ℕ × ℕ))) (acc : BlobEvalAcc),
      evalChunksLinear nMax xs acc = addBlobAcc acc (evalChunksLinear nMax xs zeroBlobAcc)
  | [], acc => by cases acc; simp [evalChunksLinear, addBlobAcc, zeroBlobAcc]
  | (k, (xp, xm, yp, ym)) :: rest, acc => by
      dsimp only [evalChunksLinear]
      let step : BlobEvalAcc :=
        { xpR := xp * (kronBase ^ k), xmR := xm * (kronBase ^ k),
          ypR := yp * (kronBase ^ k), ymR := ym * (kronBase ^ k),
          xrpR := xp * (kronBase ^ (nMax - k)), xrmR := xm * (kronBase ^ (nMax - k)),
          yrpR := yp * (kronBase ^ (nMax - k)), yrmR := ym * (kronBase ^ (nMax - k)),
          sxp := xp, sxm := xm, syp := yp, sym := ym }
      have h1 : evalChunksLinear nMax rest (addBlobAcc acc step) =
          addBlobAcc (addBlobAcc acc step) (evalChunksLinear nMax rest zeroBlobAcc) :=
        evalChunksLinear_acc nMax rest (addBlobAcc acc step)
      have h2 : evalChunksLinear nMax rest (addBlobAcc zeroBlobAcc step) =
          addBlobAcc (addBlobAcc zeroBlobAcc step) (evalChunksLinear nMax rest zeroBlobAcc) :=
        evalChunksLinear_acc nMax rest (addBlobAcc zeroBlobAcc step)
      change evalChunksLinear nMax rest (addBlobAcc acc step) =
        addBlobAcc acc (evalChunksLinear nMax rest (addBlobAcc zeroBlobAcc step))
      rw [h1, h2, addBlobAcc_zero_left, addBlobAcc_assoc]

private lemma evalChunksLinear_append (nMax : ℕ) :
    ∀ (xs ys : List (ℕ × (ℕ × ℕ × ℕ × ℕ))),
      evalChunksLinear nMax (xs ++ ys) zeroBlobAcc =
        addBlobAcc (evalChunksLinear nMax xs zeroBlobAcc) (evalChunksLinear nMax ys zeroBlobAcc)
  | [], ys => by simp [evalChunksLinear, addBlobAcc_zero_left]
  | x :: xs, ys => by
      rcases x with ⟨k, ⟨xp, xm, yp, ym⟩⟩
      simp only [List.cons_append, evalChunksLinear]
      rw [evalChunksLinear_acc nMax (xs ++ ys), evalChunksLinear_acc nMax xs,
        evalChunksLinear_append nMax xs ys, addBlobAcc_assoc]

def evalChunksRelTree : Nat → List (ℕ × (ℕ × ℕ × ℕ × ℕ)) → Option (ℕ × ℕ × BlobEvalAcc)
  | _, [] => none
  | _, [(k, (xp, xm, yp, ym))] =>
      some (k, k, ⟨xp, xm, yp, ym, xp, xm, yp, ym, xp, xm, yp, ym⟩)
  | 0, _ :: _ :: _ => none
  | fuel + 1, x0 :: x1 :: rest =>
      let xs := x0 :: x1 :: rest
      let h := xs.length / 2
      match evalChunksRelTree fuel (xs.take h), evalChunksRelTree fuel (xs.drop h) with
      | some (loL, hiL, qL), some (loR, hiR, qR) =>
          let lo := min loL loR
          let hi := max hiL hiR
          some (lo, hi,
            addBlobAcc
              (scaleBlobAccOpt (loL - lo) (hi - hiL) qL)
              (scaleBlobAccOpt (loR - lo) (hi - hiR) qR))
      | _, _ => none

private lemma scaleBlobAccOpt_add (df dr : ℕ) (a b : BlobEvalAcc) :
    scaleBlobAccOpt df dr (addBlobAcc a b) =
      addBlobAcc (scaleBlobAccOpt df dr a) (scaleBlobAccOpt df dr b) := by
  cases a; cases b
  simp only [scaleBlobAccOpt, addBlobAcc, mulPowKronOpt_eq, Nat.add_mul]

private lemma scaleBlobAccOpt_comp (df1 dr1 df2 dr2 : ℕ) (q : BlobEvalAcc) :
    scaleBlobAccOpt df2 dr2 (scaleBlobAccOpt df1 dr1 q) =
      scaleBlobAccOpt (df1 + df2) (dr1 + dr2) q := by
  cases q
  simp only [scaleBlobAccOpt, mulPowKronOpt_eq, Nat.pow_add, Nat.mul_assoc]

private lemma evalChunksRelTree_spec :
    ∀ (fuel : Nat) (xs : List (ℕ × (ℕ × ℕ × ℕ × ℕ))) (lo hi : ℕ) (q : BlobEvalAcc),
      evalChunksRelTree fuel xs = some (lo, hi, q) →
      lo ≤ hi ∧
      ∀ nMax : ℕ, hi ≤ nMax →
        scaleBlobAccOpt lo (nMax - hi) q = evalChunksLinear nMax xs zeroBlobAcc := by
  intro fuel
  induction fuel with
  | zero =>
      intro xs lo hi q h
      cases xs with
      | nil => simp [evalChunksRelTree] at h
      | cons x0 tl =>
          cases tl with
          | nil =>
              rcases x0 with ⟨k, ⟨xp, xm, yp, ym⟩⟩
              dsimp [evalChunksRelTree] at h
              injection h with hp
              injection hp with hlo hp2
              injection hp2 with hhi hq
              subst hlo hhi hq
              refine ⟨le_rfl, fun nMax _ ↦ ?_⟩
              dsimp [scaleBlobAccOpt, evalChunksLinear, zeroBlobAcc]
              simp only [mulPowKronOpt_eq, Nat.zero_add]
          | cons x1 rest => simp [evalChunksRelTree] at h
  | succ fuel ih =>
      intro xs lo hi q h
      cases xs with
      | nil => simp [evalChunksRelTree] at h
      | cons x0 tl =>
          cases tl with
          | nil =>
              rcases x0 with ⟨k, ⟨xp, xm, yp, ym⟩⟩
              dsimp [evalChunksRelTree] at h
              injection h with hp
              injection hp with hlo hp2
              injection hp2 with hhi hq
              subst hlo hhi hq
              refine ⟨le_rfl, fun nMax _ ↦ ?_⟩
              dsimp [scaleBlobAccOpt, evalChunksLinear, zeroBlobAcc]
              simp only [mulPowKronOpt_eq, Nat.zero_add]
          | cons x1 rest =>
              dsimp only [evalChunksRelTree] at h
              set full := x0 :: x1 :: rest
              set half := full.length / 2
              cases hL : evalChunksRelTree fuel (full.take half) with
              | none => rw [hL] at h; cases h
              | some tL =>
                  rcases tL with ⟨loL, hiL, qL⟩
                  rw [hL] at h
                  cases hR : evalChunksRelTree fuel (full.drop half) with
                  | none => rw [hR] at h; cases h
                  | some tR =>
                      rcases tR with ⟨loR, hiR, qR⟩
                      rw [hR] at h; dsimp only at h
                      injection h with hp
                      injection hp with hlo hp2
                      injection hp2 with hhi hq
                      subst hlo hhi hq
                      obtain ⟨hleL, hspL⟩ := ih (full.take half) loL hiL qL hL
                      obtain ⟨hleR, hspR⟩ := ih (full.drop half) loR hiR qR hR
                      refine ⟨by omega, fun nMax hhi_le ↦ ?_⟩
                      have hhiL_le : hiL ≤ nMax := le_trans (Nat.le_max_left _ _) hhi_le
                      have hhiR_le : hiR ≤ nMax := le_trans (Nat.le_max_right _ _) hhi_le
                      rw [scaleBlobAccOpt_add, scaleBlobAccOpt_comp, scaleBlobAccOpt_comp]
                      have hfL : loL - min loL loR + min loL loR = loL := by omega
                      have hfR : loR - min loL loR + min loL loR = loR := by omega
                      have hrL : max hiL hiR - hiL + (nMax - max hiL hiR) = nMax - hiL := by omega
                      have hrR : max hiL hiR - hiR + (nMax - max hiL hiR) = nMax - hiR := by omega
                      rw [hfL, hfR, hrL, hrR, hspL nMax hhiL_le, hspR nMax hhiR_le,
                        ← evalChunksLinear_append, List.take_append_drop]

def evalBlobFast (nMax : ℕ) (ks : List ℕ) (cur : ℕ) : BlobEvalAcc :=
  let xs := unpackChunksTree 16 ks cur
  match evalChunksRelTree 16 xs with
  | some (lo, hi, q) =>
      if decide (hi ≤ nMax) then
        scaleBlobAccOpt lo (nMax - hi) q
      else
        evalChunksLinear nMax xs zeroBlobAcc
  | none =>
      evalChunksLinear nMax xs zeroBlobAcc

private lemma evalBlobFast_eq (nMax : ℕ) (ks : List ℕ) (cur : ℕ) :
    evalBlobFast nMax ks cur =
      evalSosBlobAux (ks.map (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k)))) cur zeroBlobAcc := by
  rw [evalSosBlobAux_eq_linear]
  dsimp [evalBlobFast]
  rw [unpackChunksTree_eq]
  cases h : evalChunksRelTree 16 (unpackChunksAux ks cur) with
  | none => rfl
  | some t =>
      rcases t with ⟨lo, hi, q⟩
      dsimp only
      by_cases hle : hi ≤ nMax
      · simp only [decide_eq_true hle, ↓reduceIte]
        exact (evalChunksRelTree_spec 16 _ lo hi q h).2 nMax hle
      · simp [decide_eq_false hle]

def evalAllSosBlobsFast (nMax : ℕ) (ks : List ℕ) : List ℕ → SosStreamAcc → SosStreamAcc
  | [], acc => acc
  | b :: bs, acc =>
      let e := evalBlobFast nMax ks b
      evalAllSosBlobsFast nMax ks bs
        { rePosR := acc.rePosR + (e.xpR * e.xrpR + e.xmR * e.xrmR + e.ypR * e.yrpR + e.ymR * e.yrmR)
          reNegR := acc.reNegR + (e.xpR * e.xrmR + e.xmR * e.xrpR + e.ypR * e.yrmR + e.ymR * e.yrpR)
          imPosR := acc.imPosR + (e.xpR * e.yrpR + e.xmR * e.yrmR + e.ypR * e.xrmR + e.ymR * e.xrpR)
          imNegR := acc.imNegR + (e.xpR * e.yrmR + e.xmR * e.yrpR + e.ypR * e.xrpR + e.ymR * e.xrmR)
          rePos1 := acc.rePos1 + (e.sxp * e.sxp + e.sxm * e.sxm + e.syp * e.syp + e.sym * e.sym)
          reNeg1 := acc.reNeg1 + (2 * e.sxp * e.sxm + 2 * e.syp * e.sym)
          imPos1 := acc.imPos1 + (e.sxp * e.syp + e.sxm * e.sym + e.syp * e.sxm + e.sym * e.sxp)
          imNeg1 := acc.imNeg1 + (e.sxp * e.sym + e.sxm * e.syp + e.syp * e.sxp + e.sym * e.sxm) }

private lemma evalAllSosBlobsFast_eq (nMax : ℕ) (ks : List ℕ) :
    ∀ (blobs : List ℕ) (acc : SosStreamAcc),
      evalAllSosBlobsFast nMax ks blobs acc =
        evalAllSosBlobs (ks.map (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k)))) blobs acc
  | [], _ => rfl
  | b :: bs, acc => by
      dsimp only [evalAllSosBlobsFast, evalAllSosBlobs]
      rw [evalBlobFast_eq nMax ks b]
      exact evalAllSosBlobsFast_eq nMax ks bs _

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

end TruthMines.HigherMahlerMeasure
