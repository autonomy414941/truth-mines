import TruthMines.RealGrothendieckConstant.OuterHermiteFourierStepSoundness

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1600000

open scoped BigOperators Real
open ProbabilityTheory

namespace TruthMines.RealGrothendieckConstant

open Lean Meta Elab Tactic in
private partial def exprHasBitwiseOrBigOp (e : Expr) : Bool :=
  let fn := e.getAppFn
  let hit :=
    fn.isConstOf ``HPow.hPow || fn.isConstOf ``Nat.pow ||
    fn.isConstOf ``HShiftLeft.hShiftLeft || fn.isConstOf ``Nat.shiftLeft ||
    fn.isConstOf ``HShiftRight.hShiftRight || fn.isConstOf ``Nat.shiftRight ||
    fn.isConstOf ``HAnd.hAnd || fn.isConstOf ``Nat.land ||
    fn.isConstOf ``repLimbMaskStrict || fn.isConstOf ``repLimbMask ||
    fn.isConstOf ``swarSumAbsCPS || fn.isConstOf ``dotRow80ToScaled721CPS
  if hit then true
  else match e with
  | .app f a => exprHasBitwiseOrBigOp f || exprHasBitwiseOrBigOp a
  | .lam _ t b _ => exprHasBitwiseOrBigOp t || exprHasBitwiseOrBigOp b
  | .forallE _ t b _ => exprHasBitwiseOrBigOp t || exprHasBitwiseOrBigOp b
  | .letE _ t v b _ => exprHasBitwiseOrBigOp t || exprHasBitwiseOrBigOp v || exprHasBitwiseOrBigOp b
  | .mdata _ b => exprHasBitwiseOrBigOp b
  | .proj _ _ b => exprHasBitwiseOrBigOp b
  | _ => false

open Lean Meta Elab Tactic in
local elab (priority := high) "omega_safe" : tactic => withMainContext do
  let mut goal ← getMainGoal
  let mdeclInit ← goal.getDecl
  for ldeclOpt in mdeclInit.lctx.decls.toList.reverse do
    if let some ldecl := ldeclOpt then
      if !ldecl.isImplementationDetail && ldecl.isLet then
        if let some v := ldecl.value? then
          if exprHasBitwiseOrBigOp v then
            let gBefore := goal
            goal ← goal.tryClear ldecl.fvarId
            if goal == gBefore then
              try
                goal ← goal.clearValue ldecl.fvarId
              catch _ => pure ()
  let mdeclCur ← goal.getDecl
  for ldeclOpt in mdeclCur.lctx.decls.toList.reverse do
    if let some ldecl := ldeclOpt then
      if !ldecl.isImplementationDetail && !ldecl.isLet then
        if exprHasBitwiseOrBigOp ldecl.type then
          goal ← goal.tryClear ldecl.fvarId
  replaceMainGoal [goal]
  evalTactic (← `(tactic| omega))

noncomputable section

private lemma strictNat_congr {α : Type} (a : ℕ) {f g : ℕ → α} (h : ∀ x, f x = g x) :
    withStrictNat a f = (let x := a; g x) := by
  rw [withStrictNat_eq]; exact h a

private lemma step_strictNat {α : Type} {a v : ℕ} {f : ℕ → α} {res : α}
    (h : withStrictNat a f = res) (hv : a = v) : f v = res := by
  rwa [withStrictNat_eq, hv] at h

private lemma step_strictBool {α : Type} {b v : Bool} {f : Bool → α} {res : α}
    (h : withStrictBool b f = res) (hv : b = v) : f v = res := by
  rwa [withStrictBool_eq, hv] at h

private lemma step_strictState {α : Type} {s v : OuterRecState}
    {f : OuterRecState → α} {res : α}
    (h : withStrictOuterRecState s f = res) (hv : s = v) : f v = res := by
  rwa [withStrictOuterRecState_eq, hv] at h

private lemma step_swarCPS {α : Type} {spec : SwarSumSpec} {u : ℕ} {ok : Bool} {s : ℕ}
    {f : Bool → ℕ → α} {res : α}
    (h : swarSumAbsCPS spec u f = res)
    (hok : swarSumAbsCPS spec u (fun g _ => g) = ok)
    (hs : swarSumAbsCPS spec u (fun _ s => s) = s) :
    f ok s = res := by
  rw [swarSumAbsCPS_eta, hok, hs] at h; exact h

private lemma step_dotOuterCPS {α : Type}
    {modM maskM rA rB : ℕ} {exp : List (ℕ × ℕ × ℕ)} {uR : ℕ} {vR : List ℕ}
    {gOk : Bool} {gSc : ℕ} {f : Bool → ℕ → α} {res : α}
    (h : dotRow80ToScaled721CPS modM maskM rA rB exp uR vR f = res)
    (hp : dotRow80ToScaled721CPS modM maskM rA rB exp uR vR (fun g r => (g, r)) = (gOk, gSc)) :
    f gOk gSc = res := by
  rw [dotRowOuterCPS_eta, hp] at h; exact h

private lemma step_prod2 {α β γ : Type} {p : α × β} {a : α} {b : β}
    {f : α → β → γ} {res : γ}
    (h : (match p with | (x, y) => f x y) = res)
    (ha : p.1 = a) (hb : p.2 = b) : f a b = res := by
  rcases p with ⟨x, y⟩; dsimp only at ha hb; subst ha; subst hb; exact h

private lemma step_prod5 {α : Type} {p : ℕ × ℕ × ℕ × ℕ × ℕ}
    {a b c d e : ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℕ → α} {res : α}
    (h : (match p with | (x1, x2, x3, x4, x5) => f x1 x2 x3 x4 x5) = res)
    (h1 : p.1 = a) (h2 : p.2.1 = b) (h3 : p.2.2.1 = c)
    (h4 : p.2.2.2.1 = d) (h5 : p.2.2.2.2 = e) : f a b c d e = res := by
  rcases p with ⟨x1, x2, x3, x4, x5⟩
  dsimp only at h1 h2 h3 h4 h5
  subst h1; subst h2; subst h3; subst h4; subst h5; exact h

private lemma step_ite_true {α : Type} {c : Prop} [Decidable c] {t e res : α}
    (h : (if c then t else e) = res) (hc : c) : t = res := by
  rwa [if_pos hc] at h

private lemma step_ite_false {α : Type} {c : Prop} [Decidable c] {t e res : α}
    (h : (if c then t else e) = res) (hc : ¬ c) : e = res := by
  rwa [if_neg hc] at h

private lemma c0Abs_cond_eq (c0U : ℕ) :
    (if c0U < 1 <<< 254 then (1 <<< 254) - c0U else c0U - (1 <<< 254)) =
    (if decide (c0U < 1 <<< 254) = true then (1 <<< 254) - c0U else c0U - (1 <<< 254)) := by
  simp only [decide_eq_true_eq]

private lemma scaledPos_even_eq (k c0U c0Abs scLo posTwos mod721 mask721 : ℕ)
    (hp : (k % 2 == 0) = true) :
    ((posTwos * (2 * scLo) +
      (if c0U < 1 <<< 254 then c0Abs * scLo else mod721 - ((c0Abs * scLo) &&& mask721))) &&& mask721) =
    (if k % 2 == 0 then
      let adj0 := if decide (c0U < 1 <<< 254) then c0Abs * scLo else mod721 - ((c0Abs * scLo) &&& mask721)
      ((posTwos * (2 * scLo)) + adj0) &&& mask721
    else
      let negSc := (mod721 - ((posTwos * (2 * scLo)) &&& mask721)) &&& mask721
      let adj0 := if decide (c0U < 1 <<< 254) then mod721 - ((2 * c0Abs * scLo) &&& mask721) else 2 * c0Abs * scLo
      (negSc + adj0) &&& mask721) := by
  simp only [hp, ↓reduceIte, decide_eq_true_eq]

private lemma scaledPos_odd_eq (k c0U c0Abs scLo posTwos mod721 mask721 : ℕ)
    (hp : ¬ ((k % 2 == 0) = true)) :
    ((((mod721 - ((posTwos * (2 * scLo)) &&& mask721)) &&& mask721) +
      (if c0U < 1 <<< 254 then mod721 - ((2 * c0Abs * scLo) &&& mask721) else 2 * c0Abs * scLo)) &&& mask721) =
    (if k % 2 == 0 then
      let adj0 := if decide (c0U < 1 <<< 254) then c0Abs * scLo else mod721 - ((c0Abs * scLo) &&& mask721)
      ((posTwos * (2 * scLo)) + adj0) &&& mask721
    else
      let negSc := (mod721 - ((posTwos * (2 * scLo)) &&& mask721)) &&& mask721
      let adj0 := if decide (c0U < 1 <<< 254) then mod721 - ((2 * c0Abs * scLo) &&& mask721) else 2 * c0Abs * scLo
      (negSc + adj0) &&& mask721) := by
  have hpf : (k % 2 == 0) = false := Bool.eq_false_iff.mpr hp
  simp only [hpf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]

private lemma gDotRes_even_eq (ctx : OuterRecContext) (k : ℕ) (ueR uoR : List ℕ)
    (hp : (k % 2 == 0) = true) :
    dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
      ctx.exp80To256 (uoR.headD 0) ctx.voRows80 (fun g r => (g, r)) =
    dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
      ctx.exp80To256 (if k % 2 == 0 then uoR.headD 0 else ueR.headD 0)
      (if k % 2 == 0 then ctx.voRows80 else ctx.veRows80) (fun g r => (g, r)) := by
  simp only [hp, ↓reduceIte]

private lemma gDotRes_odd_eq (ctx : OuterRecContext) (k : ℕ) (ueR uoR : List ℕ)
    (hp : ¬ ((k % 2 == 0) = true)) :
    dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
      ctx.exp80To256 (ueR.headD 0) ctx.veRows80 (fun g r => (g, r)) =
    dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
      ctx.exp80To256 (if k % 2 == 0 then uoR.headD 0 else ueR.headD 0)
      (if k % 2 == 0 then ctx.voRows80 else ctx.veRows80) (fun g r => (g, r)) := by
  have hpf : (k % 2 == 0) = false := Bool.eq_false_iff.mpr hp
  simp only [hpf, Bool.false_eq_true, ↓reduceIte]

private lemma dNext_bTuran_pair_eq (k dCurr dPrev bTuran rk aux1 aux2 : ℕ) :
    (if k + 1 ≤ 36 then
      let dn := ((6 * dCurr + ((aux1 * dPrev) >>> 20) + rk) * aux2 + (1 <<< 20) - 1) >>> 20
      let bt := if k + 1 == 36 then 7 * dn + 6 * dCurr else bTuran
      (dn, bt)
    else
      let bPlus := bTuran + 3 * rk
      let dn := (aux1 * bPlus + (1 <<< 20) - 1) >>> 20
      let bt := ((k + 2) * bPlus + k) / (k + 1)
      (dn, bt)) =
    (let dn :=
       if k + 1 ≤ 36 then
         ((6 * dCurr + ((aux1 * dPrev) >>> 20) + rk) * aux2 + (1 <<< 20) - 1) >>> 20
       else
         (aux1 * (bTuran + 3 * rk) + (1 <<< 20) - 1) >>> 20
     let bt :=
       if k + 1 ≤ 36 then
         if k + 1 == 36 then 7 * dn + 6 * dCurr else bTuran
       else
         ((k + 2) * (bTuran + 3 * rk) + k) / (k + 1)
     (dn, bt)) := by
  by_cases h : k + 1 ≤ 36 <;> simp only [h, ↓reduceIte]

private def stdSymCtx : OuterSymCtx :=
  let biasVal := 1 <<< 254
  let dU65 := packIntListPow2 256 biasVal buildOuterDUSpec.1
  let mask65 := (1 <<< (65 * 256)) - 1
  let bias65 := repLimbMaskStrict 65 256 biasVal
  let uDU65 := (dU65 + bias65) &&& mask65
  let modL := 1 <<< (1441 * 256)
  let maskL := modL - 1
  let biasL := repLimbMaskStrict 1441 256 biasVal
  let low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1)
  let twoBiasL := repLimbMaskStrict 1441 256 (1 <<< 255)
  let rHalfL := repLimbMaskStrict 1441 256 (1 <<< 111)
  let kShiftL := repLimbMaskStrict 1441 256 ((1 <<< 144) - 1)
  let bAfterL := repLimbMaskStrict 1441 256 (1 <<< 142)
  let modP := 1 <<< (1505 * 256)
  let maskP := modP - 1
  let biasP := repLimbMaskStrict 1505 256 biasVal
  let dUP := (uDU65 + modP - bias65) &&& maskP
  let negDUP := (modP - dUP) &&& maskP
  let spec721 := mkSwarSumSpecStrict 721 256 254 10
  let revSteps := mkRev2048Steps256
  { modL := modL, maskL := maskL, biasL := biasL, low255L := low255L, twoBiasL := twoBiasL,
    rHalfL := rHalfL, kShiftL := kShiftL, bAfterL := bAfterL,
    modP := modP, maskP := maskP, biasP := biasP,
    dUP := dUP, negDUP := negDUP, spec721 := spec721, revSteps := revSteps }

private lemma mkOuterSymCtxCPS_eq {α : Type} (f : OuterSymCtx → α) :
    mkOuterSymCtxCPS f = f stdSymCtx := by
  unfold mkOuterSymCtxCPS stdSymCtx
  generalize buildOuterDUSpec = pdu
  rcases pdu with ⟨dUList, _⟩
  simp only [withStrictNat_eq]

private lemma stdSymCtx_fields {ctx : OuterRecContext} (hctx : IsStdOuterRecContext ctx) :
    stdSymCtx.modL = ctx.modL ∧
    stdSymCtx.maskL = ctx.maskL ∧
    stdSymCtx.biasL = ctx.biasL ∧
    stdSymCtx.low255L = repLimbMaskStrict 1441 256 ((1 <<< 255) - 1) ∧
    stdSymCtx.twoBiasL = repLimbMaskStrict 1441 256 (1 <<< 255) ∧
    stdSymCtx.rHalfL = ctx.rHalfL ∧
    stdSymCtx.kShiftL = ctx.kShiftL ∧
    stdSymCtx.bAfterL = ctx.bAfterL ∧
    stdSymCtx.modP = ctx.modP ∧
    stdSymCtx.maskP = ctx.maskP ∧
    stdSymCtx.biasP = ctx.biasP ∧
    stdSymCtx.dUP = ctx.dUP ∧
    stdSymCtx.negDUP = ctx.negDUP ∧
    stdSymCtx.spec721 = ctx.spec721 ∧
    stdSymCtx.revSteps = mkRev2048Steps256 := by
  unfold stdSymCtx
  dsimp only
  refine ⟨hctx.modL.symm, hctx.maskL.symm, hctx.biasL.symm, rfl, rfl,
    hctx.rHalfL.symm, hctx.kShiftL.symm, hctx.bAfterL.symm,
    hctx.modP.symm, hctx.maskP.symm, hctx.biasP.symm, hctx.dUP.symm, ?_, hctx.spec721.symm, rfl⟩
  rw [hctx.negDUP, ← hctx.dUP]

attribute [local irreducible]
  mkOuterRecContext outerRecStepWitnesses outerScaleBrackets64 stdSymCtx mkOuterSymCtxCPS
  voPackedRows36 vePackedRows36 voPackedCols36 vePackedCols36
  uePackedRows36 uoPackedRows36 buildPackedVRowsBiased80 buildOuterDUSpec mkRev2048Steps256

theorem isStdOuterRecContext_mk : IsStdOuterRecContext mkOuterRecContext :=
  ⟨mkOuterRecContext_modL, mkOuterRecContext_maskL, mkOuterRecContext_biasL,
   mkOuterRecContext_rHalfL, mkOuterRecContext_kShiftL, mkOuterRecContext_bAfterL,
   mkOuterRecContext_modP, mkOuterRecContext_maskP, mkOuterRecContext_biasP,
   mkOuterRecContext_dU65, mkOuterRecContext_w1DU, mkOuterRecContext_uQErr,
   mkOuterRecContext_dUP, mkOuterRecContext_negDUP,
   mkOuterRecContext_mod721, mkOuterRecContext_mask721, mkOuterRecContext_bias721,
   mkOuterRecContext_rep633_80_1, mkOuterRecContext_rep633_256_190,
   mkOuterRecContext_exp80To256, mkOuterRecContext_mask32,
   mkOuterRecContext_spec721, mkOuterRecContext_spec32,
   mkOuterRecContext_veRows80, mkOuterRecContext_voRows80⟩


lemma dotRowToScaledOuter_coeff_ctx {ctx : OuterRecContext} (hctx : IsStdOuterRecContext ctx)
    (uRow36 : ℕ) (rows cols : List ℕ)
    (hrows : checkRows36MatchCols rows cols = true)
    (res : Bool × ℕ)
    (hres : dotRow80ToScaled721CPS ctx.mod721 ctx.mask721
      ctx.rep633_80_1 ctx.rep633_256_190
      ctx.exp80To256 uRow36 (buildPackedVRowsBiased80 rows)
      (fun g r => (g, r)) = res)
    (hg : res.1 = true) :
    ∀ n < 721,
      biasedLimbOuter ((res.2 + ctx.bias721) &&& ctx.mask721) n =
        if n < 633 then
          (∑ q ∈ Finset.range 104,
            packed36Coeff uRow36 q * packed36Coeff (cols.getD n 0) q) * (2 ^ 112 : ℤ)
        else 0 := by
  have hres' : dotRow80ToScaled721CPS mkOuterRecContext.mod721 mkOuterRecContext.mask721
      mkOuterRecContext.rep633_80_1 mkOuterRecContext.rep633_256_190
      mkOuterRecContext.exp80To256 uRow36 (buildPackedVRowsBiased80 rows)
      (fun g r => (g, r)) = res := by
    rw [mkOuterRecContext_mod721, mkOuterRecContext_mask721, mkOuterRecContext_rep633_80_1,
        mkOuterRecContext_rep633_256_190, mkOuterRecContext_exp80To256]
    rw [hctx.mod721, hctx.mask721, hctx.rep633_80_1, hctx.rep633_256_190, hctx.exp80To256] at hres
    exact hres
  have hd := dotRowToScaledOuter_coeff uRow36 rows cols hrows res hres' hg
  intro n hn
  have hdn := hd n hn
  rw [mkOuterRecContext_bias721, mkOuterRecContext_mask721] at hdn
  rwa [hctx.bias721, hctx.mask721]



private lemma step_strictNat_ex {α : Type} {a : ℕ} {f : ℕ → α} {res : α}
    (h : withStrictNat a f = res) : ∃ x, f x = res := by
  rw [withStrictNat_eq] at h; exact ⟨a, h⟩

private lemma step_swarCPS_ex {α : Type} {sp : SwarSumSpec} {u : ℕ} {f : Bool → ℕ → α} {res : α}
    (h : swarSumAbsCPS sp u f = res) : ∃ g s, f g s = res := by
  rw [swarSumAbsCPS_eta] at h; exact ⟨_, _, h⟩

private lemma step_dotOuterCPS_ex {α : Type} {m1 m2 r1 r2 : ℕ} {e : List (ℕ × ℕ × ℕ)}
    {u : ℕ} {v : List ℕ} {f : Bool → ℕ → α} {res : α}
    (h : dotRow80ToScaled721CPS m1 m2 r1 r2 e u v f = res) : ∃ g r, f g r = res := by
  rw [dotRowOuterCPS_eta] at h; exact ⟨_, _, h⟩

private lemma runOuterRecSteps_guardOk_mono_eq (ctx : OuterRecContext) :
    ∀ (rem k' : ℕ) (scL : List (Nat × Nat)) (wL : List (Nat × Nat × Nat × Nat × Nat))
      (ueL uoL : List Nat) (st0 res : OuterRecState),
      runOuterRecSteps ctx rem k' scL wL ueL uoL st0 = res →
      res.guardOk = true → st0.guardOk = true := by
  intro rem
  induction rem with
  | zero =>
      intro _ _ _ _ _ st0 res hres hg
      simp only [runOuterRecSteps] at hres
      rw [hres]; exact hg
  | succ rem ih_m =>
      intro k' scL wL ueL uoL st0 res h hg
      unfold runOuterRecSteps at h
      obtain ⟨uAll, h⟩ := step_strictNat_ex h
      obtain ⟨uPos, h⟩ := step_strictNat_ex h
      obtain ⟨gOkPos, rawPosSum, h⟩ := step_swarCPS_ex h
      obtain ⟨c0U, h⟩ := step_strictNat_ex h
      obtain ⟨c0Abs, h⟩ := step_strictNat_ex h
      obtain ⟨w1C, h⟩ := step_strictNat_ex h
      obtain ⟨posTwos, h⟩ := step_strictNat_ex h
      rcases hsc_p : scL.headD (0, 0) with ⟨scLo0, scHi0⟩
      rw [hsc_p] at h
      obtain ⟨scLo, h⟩ := step_strictNat_ex h
      obtain ⟨scHi, h⟩ := step_strictNat_ex h
      by_cases hp : (k' % 2 == 0) = true <;>
      · first | have h := step_ite_true h hp | have h := step_ite_false h hp
        obtain ⟨sp, h⟩ := step_strictNat_ex h
        obtain ⟨gOkD, gs, h⟩ := step_dotOuterCPS_ex h
        obtain ⟨diffTwos, h⟩ := step_strictNat_ex h
        obtain ⟨uDiff, h⟩ := step_strictNat_ex h
        obtain ⟨gOkDiff, svdTail176, h⟩ := step_swarCPS_ex h
        obtain ⟨errJ64, h⟩ := step_strictNat_ex h
        obtain ⟨sumSq', h⟩ := step_strictNat_ex h
        by_cases hk' : (k' == 2942) = true
        · have h := step_ite_true h hk'
          rw [withStrictOuterRecState_eq] at h
          dsimp only [id] at h
          have hg' := (congrArg OuterRecState.guardOk h).trans hg
          dsimp only at hg'
          simp only [Bool.and_eq_true] at hg'
          exact hg'.1.1.1
        · have h := step_ite_false h hk'
          rcases hw_p : wL.headD (0, 0, 0, 0, 0) with ⟨invK, cP, sqK, aX, bX⟩
          rw [hw_p] at h
          obtain ⟨currP, h⟩ := step_strictNat_ex h
          obtain ⟨rawP, h⟩ := step_strictNat_ex h
          obtain ⟨uP, h⟩ := step_strictNat_ex h
          obtain ⟨uTailLo, h⟩ := step_strictNat_ex h
          obtain ⟨uTailHi, h⟩ := step_strictNat_ex h
          obtain ⟨gTL, sTL, h⟩ := step_swarCPS_ex h
          obtain ⟨gTH, sTH, h⟩ := step_swarCPS_ex h
          obtain ⟨tailErrSf, h⟩ := step_strictNat_ex h
          obtain ⟨centralU, h⟩ := step_strictNat_ex h
          obtain ⟨uphiSh, h⟩ := step_strictNat_ex h
          obtain ⟨uphiL, h⟩ := step_strictNat_ex h
          obtain ⟨combMod, h⟩ := step_strictNat_ex h
          obtain ⟨uComb, h⟩ := step_strictNat_ex h
          obtain ⟨nxtSh, h⟩ := step_strictNat_ex h
          obtain ⟨nxtL, h⟩ := step_strictNat_ex h
          dsimp only at h
          by_cases hk_le : k' + 1 ≤ 36
          · rw [if_pos hk_le] at h
            dsimp only at h
            rw [withStrictOuterRecState_eq] at h
            have hprev := ih_m (k' + 1) _ _ _ _ _ _ h hg
            simp only [Bool.and_eq_true] at hprev
            exact hprev.1.1.1.1
          · rw [if_neg hk_le] at h
            dsimp only at h
            rw [withStrictOuterRecState_eq] at h
            have hprev := ih_m (k' + 1) _ _ _ _ _ _ h hg
            simp only [Bool.and_eq_true] at hprev
            exact hprev.1.1.1.1

private lemma runOuterRecSteps_guardOk_mono (ctx : OuterRecContext)
    (rem k' : ℕ) (scL : List (Nat × Nat)) (wL : List (Nat × Nat × Nat × Nat × Nat))
    (ueL uoL : List Nat) (st0 : OuterRecState)
    (h : (runOuterRecSteps ctx rem k' scL wL ueL uoL st0).guardOk = true) :
    st0.guardOk = true :=
  runOuterRecSteps_guardOk_mono_eq ctx rem k' scL wL ueL uoL st0 _ rfl h

private lemma mk_hst'_def (ctx : OuterRecContext) (k : ℕ) (st : OuterRecState)
    (sumSq' : ℕ) (gOkPos gDotOk gOkDiff : Bool)
    (w : ℕ × ℕ × ℕ × ℕ × ℕ) (invKp1 cPrev sqrtKp1Hi aux1 aux2 : ℕ)
    (hw : w = (invKp1, cPrev, sqrtKp1Hi, aux1, aux2))
    (st' : OuterRecState)
    (hst' :
      let sf := 1 <<< 112
      let uAll := (st.currL + ctx.biasL) &&& ctx.maskL
      let uPos := uAll >>> (720 * 256)
      let rawPosSum := swarSumAbsCPS ctx.spec721 uPos (fun _ s => s)
      let c0U := uPos &&& ((1 <<< 256) - 1)
      let c0Abs := if decide (c0U < 1 <<< 254) then (1 <<< 254) - c0U else c0U - (1 <<< 254)
      let w1C := 2 * rawPosSum - c0Abs
      let currP := (uAll + ctx.modP - ctx.biasL) &&& ctx.maskP
      let multU := if k % 2 == 1 then ctx.negDUP else ctx.dUP
      let rawP := (multU * currP) &&& ctx.maskP
      let uP := (rawP + ctx.biasP) &&& ctx.maskP
      let uTailLo := uP &&& ctx.mask32
      let uTailHi := uP >>> ((32 + 1441) * 256)
      let gTL := swarSumAbsCPS ctx.spec32 uTailLo (fun g _ => g)
      let sTL := swarSumAbsCPS ctx.spec32 uTailLo (fun _ s => s)
      let gTH := swarSumAbsCPS ctx.spec32 uTailHi (fun g _ => g)
      let sTH := swarSumAbsCPS ctx.spec32 uTailHi (fun _ s => s)
      let tailErrSf := (sTL + sTH + sf - 1) >>> 112
      let centralU := (uP >>> (32 * 256)) &&& ctx.maskL
      let uphiSh := ((centralU + ctx.rHalfL) >>> 112) &&& ctx.kShiftL
      let uphiL := (uphiSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL
      let eMul := tailErrSf + 721
      let combMod := (uphiL * invKp1 + (ctx.modL - ((st.prevL * cPrev) &&& ctx.maskL))) &&& ctx.maskL
      let uComb := (combMod + ctx.biasL) &&& ctx.maskL
      let nxtSh := ((uComb + ctx.rHalfL) >>> 112) &&& ctx.kShiftL
      let nxtL := (nxtSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL
      let w1Uphi := ((ctx.w1DU * w1C + sf - 1) >>> 112) + eMul
      let eStepPhi := ((ctx.uQErr * w1C + sf - 1) >>> 112) + eMul +
        ((w1Uphi + st.w1Prev + sf - 1) >>> 112) + 721
      let rk := (sqrtKp1Hi * eStepPhi + (1 <<< 20) - 1) >>> 20
      let dNext :=
        if k + 1 ≤ 36 then
          ((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk) * aux2 + (1 <<< 20) - 1) >>> 20
        else
          (aux1 * (st.bTuran + 3 * rk) + (1 <<< 20) - 1) >>> 20
      let bTuran' :=
        if k + 1 ≤ 36 then
          if k + 1 == 36 then 7 * dNext + 6 * st.dCurr else st.bTuran
        else
          ((k + 2) * (st.bTuran + 3 * rk) + k) / (k + 1)
      st' = {
        currL   := nxtL
        prevL   := st.currL
        w1Prev  := w1C
        dCurr   := dNext
        dPrev   := st.dCurr
        bTuran  := bTuran'
        sumSq64 := sumSq'
        guardOk := st.guardOk && gOkPos && gDotOk && gOkDiff && (gTL && gTH)
      }) :
    (let sf := 1 <<< 112
     let uAll := (st.currL + ctx.biasL) &&& ctx.maskL
     let uPos := uAll >>> (720 * 256)
     let rawPosSum := swarSumAbsCPS ctx.spec721 uPos (fun _ s => s)
     let c0U := uPos &&& ((1 <<< 256) - 1)
     let c0Abs := if decide (c0U < 1 <<< 254) then (1 <<< 254) - c0U else c0U - (1 <<< 254)
     let w1C := 2 * rawPosSum - c0Abs
     let wit := w
     let invKp1 := wit.1
     let cPrev := wit.2.1
     let sqrtKp1Hi := wit.2.2.1
     let aux1 := wit.2.2.2.1
     let aux2 := wit.2.2.2.2
     let currP := (uAll + ctx.modP - ctx.biasL) &&& ctx.maskP
     let multU := if k % 2 == 1 then ctx.negDUP else ctx.dUP
     let rawP := (multU * currP) &&& ctx.maskP
     let uP := (rawP + ctx.biasP) &&& ctx.maskP
     let uTailLo := uP &&& ctx.mask32
     let uTailHi := uP >>> ((32 + 1441) * 256)
     let gTL := swarSumAbsCPS ctx.spec32 uTailLo (fun g _ => g)
     let sTL := swarSumAbsCPS ctx.spec32 uTailLo (fun _ s => s)
     let gTH := swarSumAbsCPS ctx.spec32 uTailHi (fun g _ => g)
     let sTH := swarSumAbsCPS ctx.spec32 uTailHi (fun _ s => s)
     let tailErrSf := (sTL + sTH + sf - 1) >>> 112
     let centralU := (uP >>> (32 * 256)) &&& ctx.maskL
     let uphiSh := ((centralU + ctx.rHalfL) >>> 112) &&& ctx.kShiftL
     let uphiL := (uphiSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL
     let eMul := tailErrSf + 721
     let combMod := (uphiL * invKp1 + (ctx.modL - ((st.prevL * cPrev) &&& ctx.maskL))) &&& ctx.maskL
     let uComb := (combMod + ctx.biasL) &&& ctx.maskL
     let nxtSh := ((uComb + ctx.rHalfL) >>> 112) &&& ctx.kShiftL
     let nxtL := (nxtSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL
     let w1Uphi := ((ctx.w1DU * w1C + sf - 1) >>> 112) + eMul
     let eStepPhi := ((ctx.uQErr * w1C + sf - 1) >>> 112) + eMul +
       ((w1Uphi + st.w1Prev + sf - 1) >>> 112) + 721
     let rk := (sqrtKp1Hi * eStepPhi + (1 <<< 20) - 1) >>> 20
     let dNext :=
       if k + 1 ≤ 36 then
         ((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk) * aux2 + (1 <<< 20) - 1) >>> 20
       else
         (aux1 * (st.bTuran + 3 * rk) + (1 <<< 20) - 1) >>> 20
     let bTuran' :=
       if k + 1 ≤ 36 then
         if k + 1 == 36 then 7 * dNext + 6 * st.dCurr else st.bTuran
       else
         ((k + 2) * (st.bTuran + 3 * rk) + k) / (k + 1)
     st' = {
       currL   := nxtL
       prevL   := st.currL
       w1Prev  := w1C
       dCurr   := dNext
       dPrev   := st.dCurr
       bTuran  := bTuran'
       sumSq64 := sumSq'
       guardOk := st.guardOk && gOkPos && gDotOk && gOkDiff && (gTL && gTH)
     }) := by
  subst hw
  exact hst'

lemma runOuterRecSteps_sound_ctx {ctx : OuterRecContext} (hctx : IsStdOuterRecContext ctx)
    {stEnd : OuterRecState} (steps k : ℕ) (hk_end : k + steps ≤ 2943)
    (st : OuterRecState) (hinv : outerRecInvariant k st)
    (hsym : runSymSlice steps k st = true)
    (hres : runOuterRecSteps ctx steps k
      (outerScaleBrackets64.drop (k + 1)) (outerRecStepWitnesses.drop k)
      (uePackedRows36.drop ((k + 2) / 2)) (uoPackedRows36.drop ((k + 1) / 2)) st = stEnd)
    (hguard_end : stEnd.guardOk = true) :
    ∃ errSlice : ℕ → ℝ,
      (∀ i < steps, 0 ≤ errSlice i) ∧
      (∀ i < steps, ∀ s : ℝ,
        |condHermiteProfile (k + i + 1) (outerPeriodicShift s) -
          outerApproxProfile (k + i + 1) s| ≤ errSlice i) ∧
      ((st.sumSq64 : ℝ) + ∑ i ∈ Finset.range steps, (errSlice i * (2 : ℝ) ^ 64) ^ 2 ≤
        (stEnd.sumSq64 : ℝ)) ∧
      (k + steps = 2943 ∨ outerRecInvariant (k + steps) stEnd) := by
  obtain ⟨hSF_modL, hSF_maskL, hSF_biasL, hSF_low255L, hSF_twoBiasL,
    hSF_rHalfL, hSF_kShiftL, hSF_bAfterL, hSF_modP, hSF_maskP, hSF_biasP,
    hSF_dUP, hSF_negDUP, hSF_spec721, hSF_revSteps⟩ := stdSymCtx_fields hctx
  induction steps generalizing k st with
  | zero =>
      simp only [runOuterRecSteps] at hres
      subst hres
      refine ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _), by simp, Or.inr (by simpa using hinv)⟩
  | succ steps ih =>
      -- Unpack 1 step of `runOuterRecSteps` and `runSymSlice`
      set sf : ℕ := 1 <<< 112
      set uAll := (st.currL + ctx.biasL) &&& ctx.maskL
      set uPos := uAll >>> (720 * 256)
      set gOkPos := swarSumAbsCPS ctx.spec721 uPos (fun g _ => g)
      set rawPosSum := swarSumAbsCPS ctx.spec721 uPos (fun _ s => s)
      set c0U := uPos &&& ((1 <<< 256) - 1)
      set s0Neg : Bool := decide (c0U < 1 <<< 254)
      set c0Abs := if s0Neg then (1 <<< 254) - c0U else c0U - (1 <<< 254)
      set w1C := 2 * rawPosSum - c0Abs
      set posTwos := (uPos + ctx.mod721 - ctx.bias721) &&& ctx.mask721
      have hsc_b := outerScaleBrackets_bounds (j := k + 1) (by omega_safe)
      rcases hsc_eta : (outerScaleBrackets64.drop (k + 1)).headD (0, 0) with ⟨scLo, scHi⟩
      rw [hsc_eta] at hsc_b
      have hsym_ok :
          (uAll &&& repLimbMaskStrict 1441 256 ((1 <<< 255) - 1) == uAll) = true ∧
          (swarSumAbsCPS ctx.spec721 uPos (fun g _ => g)) = true ∧
          (rawPosSum < 1 <<< 120) ∧
          (if k % 2 == 0 then applyRevSteps256 mkRev2048Steps256 uAll == uAll
           else (uAll + applyRevSteps256 mkRev2048Steps256 uAll) ==
             repLimbMaskStrict 1441 256 (1 <<< 255)) = true := by
        have hs := hsym
        unfold runSymSlice at hs
        rw [mkOuterSymCtxCPS_eq] at hs
        unfold checkOuterSymChunk at hs
        have hs := step_strictNat hs (v := uAll) (by rw [hSF_biasL, hSF_maskL])
        set okLow : Bool := (uAll &&& repLimbMaskStrict 1441 256 ((1 <<< 255) - 1)) == uAll
        have hs := step_strictBool hs (v := okLow) (by rw [hSF_low255L])
        have hs := step_strictNat hs (v := uPos) rfl
        have hs := step_swarCPS hs (ok := gOkPos) (s := rawPosSum)
          (by rw [hSF_spec721]) (by rw [hSF_spec721])
        set uRev0 := applyRevSteps256 mkRev2048Steps256 uAll
        have hs := step_strictNat hs (v := uRev0) (by rw [hSF_revSteps])
        set symOk0 : Bool :=
          if k % 2 == 0 then uRev0 == uAll
          else (uAll + uRev0) == repLimbMaskStrict 1441 256 (1 <<< 255)
        have hsym0_eq :
            (if k % 2 == 0 then uRev0 == uAll else (uAll + uRev0) == stdSymCtx.twoBiasL) = symOk0 := by
          rw [hSF_twoBiasL]
        set bCond : Bool := okLow && gOkPos && decide (rawPosSum < 1 <<< 120) && symOk0
        have hb : bCond = true := by
          cases hb' : bCond
          · have hcond_neg : ((!(okLow && gOkPos && decide (rawPosSum < 1 <<< 120) &&
                (if k % 2 == 0 then uRev0 == uAll else (uAll + uRev0) == stdSymCtx.twoBiasL))) = true) := by
              rw [hsym0_eq]; change (!bCond) = true; rw [hb']; rfl
            have hf := step_ite_true hs hcond_neg
            exact absurd hf Bool.false_ne_true
          · rfl
        dsimp only [bCond] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact ⟨hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩
      -- Bound `‖evalLaurentOuterC 720 uAll s‖ ≤ w1C / 2^112` and `errJ64` for `j = k + 1`
      have hnorm_uAll : ∀ s : ℝ, ‖evalLaurentOuterC 720 uAll s‖ ≤ (w1C : ℝ) / (2 : ℝ) ^ 112 := by
        intro s
        obtain ⟨_, hsum_pos⟩ := swarSumAbsCPS_ctx721_sound hctx uPos hsym_ok.2.1
        have huAll_lt : uAll < 2 ^ (1441 * 256) := by
          dsimp (config := { proj := false }) only [uAll]
          rw [hctx.maskL, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
          exact Nat.mod_lt _ (pow_pos (by decide : 0 < 2) _)
        have hc0_eq : (c0Abs : ℝ) = |(biasedLimbOuter uAll 720 : ℝ)| := by
          have h720 : natLimb 256 uAll 720 = c0U := by
            dsimp only [c0U, uPos, natLimb]
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
          dsimp only [c0Abs, s0Neg, biasedLimbOuter]
          rw [h720]
          split_ifs with hlt
          · simp only [decide_eq_true_eq] at hlt
            rw [Nat.shiftLeft_eq, one_mul] at hlt
            have hlt_r : (c0U : ℝ) < (2 : ℝ) ^ 254 := by exact_mod_cast hlt
            rw [Nat.shiftLeft_eq, one_mul, Nat.cast_sub (le_of_lt hlt)]
            push_cast
            rw [abs_of_nonpos (by linarith)]
            ring
          · simp only [decide_eq_true_eq, not_lt] at hlt
            rw [Nat.shiftLeft_eq, one_mul] at hlt
            have hlt_r : (2 : ℝ) ^ 254 ≤ (c0U : ℝ) := by exact_mod_cast hlt
            rw [Nat.shiftLeft_eq, one_mul, Nat.cast_sub hlt]
            push_cast
            rw [abs_of_nonneg (by linarith)]
        have hpos_limb : ∀ j < 721, biasedLimbOuter uPos j = biasedLimbOuter uAll (720 + j) := by
          intro j _
          dsimp only [biasedLimbOuter, uPos, natLimb]
          rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, show 720 * 256 + j * 256 = (720 + j) * 256 by ring]
        -- By symmetry, `|evalLaurentOuterC 720 uAll s| ≤ w1C / 2^112`
        have hsym_c := hsym_ok.2.2.2
        have hsum_split : (rawPosSum : ℝ) =
            (c0Abs : ℝ) + ∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uPos n).natAbs : ℝ) := by
          have hraw_eq : rawPosSum = ∑ i ∈ Finset.range 721, (biasedLimbOuter uPos i).natAbs := hsum_pos
          rw [hraw_eq, Finset.sum_range_succ', Nat.cast_add, Nat.cast_sum, add_comm]
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [hc0_eq, hpos_limb 0 (by decide), Nat.add_zero, ← Int.cast_abs,
                Int.abs_eq_natAbs, Int.cast_natCast]
          · refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
            · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega_safe
            · intro a _ b _ h; omega_safe
            · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega_safe), by omega_safe⟩
            · intro n _; rfl
        have hw1C_eq : (w1C : ℝ) =
            (c0Abs : ℝ) + 2 * ∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uPos n).natAbs : ℝ) := by
          have hc0_le : c0Abs ≤ rawPosSum := by
            have : (c0Abs : ℝ) ≤ (rawPosSum : ℝ) := by
              rw [hsum_split]
              have hnn : (0 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uPos n).natAbs : ℝ) :=
                Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
              linarith
            exact_mod_cast this
          dsimp only [w1C]
          rw [Nat.cast_sub (by omega_safe : c0Abs ≤ 2 * rawPosSum), Nat.cast_mul, Nat.cast_ofNat]
          linarith
        rcases Nat.mod_two_eq_zero_or_one k with hk_par | hk_par
        · simp only [hk_par, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsym_c
          have hev := symOk_even_evalLaurentOuterC (u := uAll)
            (low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
            rfl huAll_lt (beq_iff_eq.mp hsym_ok.1) hsym_c s
          rw [hev, Complex.norm_real, Real.norm_eq_abs]
          refine (abs_add_le _ _).trans ?_
          have h0 : |((biasedLimbOuter uAll 720 : ℝ) / (2 : ℝ) ^ 112)| =
              (c0Abs : ℝ) / (2 : ℝ) ^ 112 := by
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 112), hc0_eq]
          have htail : |∑ n ∈ Finset.Icc 1 720,
              (2 * (biasedLimbOuter uAll (720 + n) : ℝ) / (2 : ℝ) ^ 112) *
                Real.cos ((n : ℝ) * (s / 4))| ≤
              ∑ n ∈ Finset.Icc 1 720,
                2 * ((biasedLimbOuter uPos n).natAbs : ℝ) / (2 : ℝ) ^ 112 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
            rw [Finset.mem_Icc] at hn
            rw [abs_mul, abs_div, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 112),
              abs_of_pos (by norm_num : (0 : ℝ) < 2),
              ← hpos_limb n (by omega_safe), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
          rw [h0]
          have hpull : (∑ n ∈ Finset.Icc 1 720,
              2 * ((biasedLimbOuter uPos n).natAbs : ℝ) / (2 : ℝ) ^ 112) =
              (2 * ∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uPos n).natAbs : ℝ)) / (2 : ℝ) ^ 112 := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
          rw [hpull] at htail
          have hcomb : (c0Abs : ℝ) / (2 : ℝ) ^ 112 +
              (2 * ∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uPos n).natAbs : ℝ)) / (2 : ℝ) ^ 112 =
              (w1C : ℝ) / (2 : ℝ) ^ 112 := by
            rw [← add_div, hw1C_eq]
          linarith
        · simp only [hk_par, one_ne_zero, Bool.false_eq_true, show (1 == 0) = false from rfl, ↓reduceIte, beq_iff_eq] at hsym_c
          have hod := symOk_odd_evalLaurentOuterC (u := uAll)
            (low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
            (twoBiasL := repLimbMaskStrict 1441 256 (1 <<< 255))
            rfl rfl huAll_lt (beq_iff_eq.mp hsym_ok.1) hsym_c s
          rw [hod, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have htail : |∑ n ∈ Finset.Icc 1 720,
              (2 * (biasedLimbOuter uAll (720 + n) : ℝ) / (2 : ℝ) ^ 112) *
                Real.sin ((n : ℝ) * (s / 4))| ≤
              ∑ n ∈ Finset.Icc 1 720,
                2 * ((biasedLimbOuter uPos n).natAbs : ℝ) / (2 : ℝ) ^ 112 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
            rw [Finset.mem_Icc] at hn
            rw [abs_mul, abs_div, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 112),
              abs_of_pos (by norm_num : (0 : ℝ) < 2),
              ← hpos_limb n (by omega_safe), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
          have hsum_le : (2 * ∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uPos n).natAbs : ℝ)) ≤
              (w1C : ℝ) := by
            have : (0 : ℝ) ≤ (c0Abs : ℝ) := Nat.cast_nonneg _
            linarith
          calc _ ≤ _ := htail
            _ = (2 * ∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uPos n).natAbs : ℝ)) / (2 : ℝ) ^ 112 := by
                rw [← Finset.sum_div, ← Finset.mul_sum]
            _ ≤ (w1C : ℝ) / (2 : ℝ) ^ 112 := by gcongr
      -- Bound `errJ64` for `condHermiteProfile (k + 1) (outerPeriodicShift s) - outerApproxProfile (k + 1) s`
      set scaledPos :=
        if k % 2 == 0 then
          let adj0 := if s0Neg then c0Abs * scLo else ctx.mod721 - ((c0Abs * scLo) &&& ctx.mask721)
          ((posTwos * (2 * scLo)) + adj0) &&& ctx.mask721
        else
          let negSc := (ctx.mod721 - ((posTwos * (2 * scLo)) &&& ctx.mask721)) &&& ctx.mask721
          let adj0 := if s0Neg then ctx.mod721 - ((2 * c0Abs * scLo) &&& ctx.mask721) else 2 * c0Abs * scLo
          (negSc + adj0) &&& ctx.mask721
      set uRow36 := if k % 2 == 0 then (uoPackedRows36.drop ((k + 1) / 2)).headD 0
                    else (uePackedRows36.drop ((k + 2) / 2)).headD 0
      set vRows80 := if k % 2 == 0 then ctx.voRows80 else ctx.veRows80
      rcases hgDot_eq : dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
        ctx.exp80To256 uRow36 vRows80 (fun g r => (g, r)) with ⟨gDotOk, gScaled⟩
      set diffTwos := (scaledPos + (ctx.mod721 - gScaled)) &&& ctx.mask721
      set uDiff := (diffTwos + ctx.bias721) &&& ctx.mask721
      set gOkDiff := swarSumAbsCPS ctx.spec721 uDiff (fun g _ => g)
      set svdTail176 := swarSumAbsCPS ctx.spec721 uDiff (fun _ s => s)
      set errJ64 := (st.dCurr * scHi + w1C * (scHi - scLo) + svdTail176 + sf - 1) >>> 112
      set sumSq' := st.sumSq64 + errJ64 * errJ64
      have h1_branch :
          (if k == 2942 then
            withStrictOuterRecState
              { st with sumSq64 := sumSq', guardOk := st.guardOk && gOkPos && gDotOk && gOkDiff } id
          else
            let (invKp1, cPrev, sqrtKp1Hi, aux1, aux2) := (outerRecStepWitnesses.drop k).headD (0, 0, 0, 0, 0)
            withStrictNat ((uAll + ctx.modP - ctx.biasL) &&& ctx.maskP) fun currP =>
            let multU := if k % 2 == 1 then ctx.negDUP else ctx.dUP
            withStrictNat ((multU * currP) &&& ctx.maskP) fun rawP =>
            withStrictNat ((rawP + ctx.biasP) &&& ctx.maskP) fun uP =>
            withStrictNat (uP &&& ctx.mask32) fun uTailLo =>
            withStrictNat (uP >>> ((32 + 1441) * 256)) fun uTailHi =>
            swarSumAbsCPS ctx.spec32 uTailLo fun gTL sTL =>
            swarSumAbsCPS ctx.spec32 uTailHi fun gTH sTH =>
            let gOkTail := gTL && gTH
            withStrictNat ((sTL + sTH + sf - 1) >>> 112) fun tailErrSf =>
            withStrictNat ((uP >>> (32 * 256)) &&& ctx.maskL) fun centralU =>
            withStrictNat (((centralU + ctx.rHalfL) >>> 112) &&& ctx.kShiftL) fun uphiSh =>
            withStrictNat ((uphiSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL) fun uphiL =>
            let eMul := tailErrSf + 721
            withStrictNat ((uphiL * invKp1 + (ctx.modL - ((st.prevL * cPrev) &&& ctx.maskL))) &&& ctx.maskL) fun combMod =>
            withStrictNat ((combMod + ctx.biasL) &&& ctx.maskL) fun uComb =>
            withStrictNat (((uComb + ctx.rHalfL) >>> 112) &&& ctx.kShiftL) fun nxtSh =>
            withStrictNat ((nxtSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL) fun nxtL =>
            let w1Uphi := ((ctx.w1DU * w1C + sf - 1) >>> 112) + eMul
            let eStepPhi := ((ctx.uQErr * w1C + sf - 1) >>> 112) + eMul +
              ((w1Uphi + st.w1Prev + sf - 1) >>> 112) + 721
            let rk := (sqrtKp1Hi * eStepPhi + (1 <<< 20) - 1) >>> 20
            let (dNext, bTuran') :=
              if k + 1 <= 36 then
                let dn := ((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk) * aux2 +
                  (1 <<< 20) - 1) >>> 20
                let bt := if k + 1 == 36 then 7 * dn + 6 * st.dCurr else st.bTuran
                (dn, bt)
              else
                let bPlus := st.bTuran + 3 * rk
                let dn := (aux1 * bPlus + (1 <<< 20) - 1) >>> 20
                let bt := ((k + 2) * bPlus + k) / (k + 1)
                (dn, bt)
            let st' : OuterRecState := {
              currL   := nxtL
              prevL   := st.currL
              w1Prev  := w1C
              dCurr   := dNext
              dPrev   := st.dCurr
              bTuran  := bTuran'
              sumSq64 := sumSq'
              guardOk := st.guardOk && gOkPos && gDotOk && gOkDiff && gOkTail
            }
            withStrictOuterRecState st' fun stS =>
              runOuterRecSteps ctx steps (k + 1)
                ((outerScaleBrackets64.drop (k + 1)).drop 1)
                ((outerRecStepWitnesses.drop k).drop 1)
                (if k % 2 == 0 then uePackedRows36.drop ((k + 2) / 2)
                 else (uePackedRows36.drop ((k + 2) / 2)).drop 1)
                (if k % 2 == 0 then (uoPackedRows36.drop ((k + 1) / 2)).drop 1
                 else uoPackedRows36.drop ((k + 1) / 2)) stS) = stEnd := by
        have h1 := hres
        unfold runOuterRecSteps at h1
        have h1 := step_strictNat h1 (v := uAll) rfl
        have h1 := step_strictNat h1 (v := uPos) rfl
        have h1 := step_swarCPS h1 (ok := gOkPos) (s := rawPosSum) rfl rfl
        have h1 := step_strictNat h1 (v := c0U) rfl
        have h1 := step_strictNat h1 (v := c0Abs) (c0Abs_cond_eq c0U)
        have h1 := step_strictNat h1 (v := w1C) rfl
        have h1 := step_strictNat h1 (v := posTwos) rfl
        rw [hsc_eta] at h1
        have h1 := step_strictNat h1 (v := scLo) rfl
        have h1 := step_strictNat h1 (v := scHi) rfl
        have hcont :
            (withStrictNat ((scaledPos + (ctx.mod721 - gScaled)) &&& ctx.mask721) fun diffTwos' =>
             withStrictNat ((diffTwos' + ctx.bias721) &&& ctx.mask721) fun uDiff' =>
             swarSumAbsCPS ctx.spec721 uDiff' fun gOkDiff' svdTail176' =>
             withStrictNat ((st.dCurr * scHi + w1C * (scHi - scLo) + svdTail176' + sf - 1) >>> 112) fun errJ64' =>
             withStrictNat (st.sumSq64 + errJ64' * errJ64') fun sumSq'' =>
             if k == 2942 then
               withStrictOuterRecState
                 { st with sumSq64 := sumSq'', guardOk := st.guardOk && gOkPos && gDotOk && gOkDiff' } id
             else
               let (invKp1, cPrev, sqrtKp1Hi, aux1, aux2) := (outerRecStepWitnesses.drop k).headD (0, 0, 0, 0, 0)
               withStrictNat ((uAll + ctx.modP - ctx.biasL) &&& ctx.maskP) fun currP =>
               let multU := if k % 2 == 1 then ctx.negDUP else ctx.dUP
               withStrictNat ((multU * currP) &&& ctx.maskP) fun rawP =>
               withStrictNat ((rawP + ctx.biasP) &&& ctx.maskP) fun uP =>
               withStrictNat (uP &&& ctx.mask32) fun uTailLo =>
               withStrictNat (uP >>> ((32 + 1441) * 256)) fun uTailHi =>
               swarSumAbsCPS ctx.spec32 uTailLo fun gTL sTL =>
               swarSumAbsCPS ctx.spec32 uTailHi fun gTH sTH =>
               let gOkTail := gTL && gTH
               withStrictNat ((sTL + sTH + sf - 1) >>> 112) fun tailErrSf =>
               withStrictNat ((uP >>> (32 * 256)) &&& ctx.maskL) fun centralU =>
               withStrictNat (((centralU + ctx.rHalfL) >>> 112) &&& ctx.kShiftL) fun uphiSh =>
               withStrictNat ((uphiSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL) fun uphiL =>
               let eMul := tailErrSf + 721
               withStrictNat ((uphiL * invKp1 + (ctx.modL - ((st.prevL * cPrev) &&& ctx.maskL))) &&& ctx.maskL) fun combMod =>
               withStrictNat ((combMod + ctx.biasL) &&& ctx.maskL) fun uComb =>
               withStrictNat (((uComb + ctx.rHalfL) >>> 112) &&& ctx.kShiftL) fun nxtSh =>
               withStrictNat ((nxtSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL) fun nxtL =>
               let w1Uphi := ((ctx.w1DU * w1C + sf - 1) >>> 112) + eMul
               let eStepPhi := ((ctx.uQErr * w1C + sf - 1) >>> 112) + eMul +
                 ((w1Uphi + st.w1Prev + sf - 1) >>> 112) + 721
               let rk := (sqrtKp1Hi * eStepPhi + (1 <<< 20) - 1) >>> 20
               let (dNext, bTuran') :=
                 if k + 1 <= 36 then
                   let dn := ((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk) * aux2 +
                     (1 <<< 20) - 1) >>> 20
                   let bt := if k + 1 == 36 then 7 * dn + 6 * st.dCurr else st.bTuran
                   (dn, bt)
                 else
                   let bPlus := st.bTuran + 3 * rk
                   let dn := (aux1 * bPlus + (1 <<< 20) - 1) >>> 20
                   let bt := ((k + 2) * bPlus + k) / (k + 1)
                   (dn, bt)
               let st' : OuterRecState := {
                 currL   := nxtL
                 prevL   := st.currL
                 w1Prev  := w1C
                 dCurr   := dNext
                 dPrev   := st.dCurr
                 bTuran  := bTuran'
                 sumSq64 := sumSq''
                 guardOk := st.guardOk && gOkPos && gDotOk && gOkDiff' && gOkTail
               }
               withStrictOuterRecState st' fun stS =>
                 runOuterRecSteps ctx steps (k + 1)
                   ((outerScaleBrackets64.drop (k + 1)).drop 1)
                   ((outerRecStepWitnesses.drop k).drop 1)
                   (if k % 2 == 0 then uePackedRows36.drop ((k + 2) / 2)
                    else (uePackedRows36.drop ((k + 2) / 2)).drop 1)
                   (if k % 2 == 0 then (uoPackedRows36.drop ((k + 1) / 2)).drop 1
                    else uoPackedRows36.drop ((k + 1) / 2)) stS) = stEnd := by
          by_cases hp : (k % 2 == 0) = true
          · have h1 := step_ite_true h1 hp
            have h1 := step_strictNat h1 (v := scaledPos)
              (scaledPos_even_eq k c0U c0Abs scLo posTwos ctx.mod721 ctx.mask721 hp)
            have h1 := step_dotOuterCPS h1 ((gDotRes_even_eq ctx k _ _ hp).trans hgDot_eq)
            dsimp only [sf]
            simpa only [hp, ↓reduceIte] using h1
          · have h1 := step_ite_false h1 hp
            have hpf : (k % 2 == 0) = false := Bool.eq_false_iff.mpr hp
            have h1 := step_strictNat h1 (v := scaledPos)
              (scaledPos_odd_eq k c0U c0Abs scLo posTwos ctx.mod721 ctx.mask721 hp)
            have h1 := step_dotOuterCPS h1 ((gDotRes_odd_eq ctx k _ _ hp).trans hgDot_eq)
            dsimp only [sf]
            simpa only [hpf, Bool.false_eq_true, ↓reduceIte] using h1
        have hcont := step_strictNat hcont (v := diffTwos) rfl
        have hcont := step_strictNat hcont (v := uDiff) rfl
        have hcont := step_swarCPS hcont (ok := gOkDiff) (s := svdTail176) rfl rfl
        have hcont := step_strictNat hcont (v := errJ64) rfl
        have hcont := step_strictNat hcont (v := sumSq') rfl
        exact hcont
      have herrJ_bound (hg_step : gDotOk = true ∧ gOkDiff = true) : ∀ s : ℝ,
          |condHermiteProfile (k + 1) (outerPeriodicShift s) - outerApproxProfile (k + 1) s| ≤
            (errJ64 : ℝ) / (2 : ℝ) ^ 64 := by
        intro s
        have hcond_eq : condHermiteProfile (k + 1) (outerPeriodicShift s) =
            (-1 : ℝ) ^ k * √(2 / (π * ((k + 1 : ℕ) : ℝ))) *
              (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) * normHermite k (outerPeriodicShift s)) := by
          rw [condHermiteProfile_succ_eq_hermiteWave]
          unfold hermiteWave gaussianPDFReal
          simp only [NNReal.coe_one, mul_one, sub_zero]
          have hsq : 2 / √((k + 1 : ℕ) : ℝ) * (√(2 * π))⁻¹ = √(2 / (π * ((k + 1 : ℕ) : ℝ))) := by
            have h2pos : (0 : ℝ) < 2 := by norm_num
            have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have hs2_ne : √(2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2pos)
            have hspi_ne : √π ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
            have hsk_ne : √((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hkp1_pos)
            rw [Real.sqrt_div h2pos.le, Real.sqrt_mul h2pos.le, Real.sqrt_mul Real.pi_pos.le]
            field_simp [hs2_ne, hspi_ne, hsk_ne]
            ring_nf
            rw [Real.sq_sqrt h2pos.le]
          calc (2 * (-1 : ℝ) ^ k / √((k + 1 : ℕ) : ℝ)) *
                ((√(2 * π))⁻¹ * Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
                  normHermite k (outerPeriodicShift s))
              = (-1 : ℝ) ^ k * (2 / √((k + 1 : ℕ) : ℝ) * (√(2 * π))⁻¹) *
                (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) * normHermite k (outerPeriodicShift s)) := by ring
            _ = (-1 : ℝ) ^ k * √(2 / (π * ((k + 1 : ℕ) : ℝ))) *
                (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) * normHermite k (outerPeriodicShift s)) := by rw [hsq]
        -- Apply `dotRowToScaledOuter_coeff` and `swarSumAbs_sound` + `symOk_even/odd`
        have huAll_lt : uAll < 2 ^ (1441 * 256) := by
          dsimp (config := { proj := false }) only [uAll]
          rw [hctx.maskL, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
          exact Nat.mod_lt _ (pow_pos (by decide : 0 < 2) _)
        have hpos_limb : ∀ j < 721, biasedLimbOuter uPos j = biasedLimbOuter uAll (720 + j) := by
          intro j _
          dsimp only [biasedLimbOuter, uPos, natLimb]
          rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, show 720 * 256 + j * 256 = (720 + j) * 256 by ring]
        have hsc_diff : |√(2 / (π * ((k + 1 : ℕ) : ℝ))) - (scLo : ℝ) / (2 : ℝ) ^ 64| ≤
            ((scHi - scLo : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
          have h1 := hsc_b.1
          have h2 := hsc_b.2.1
          have h3 := hsc_b.2.2
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h2 h3
          rw [Nat.cast_sub (le_of_lt h1), abs_of_nonneg (by linarith)]
          linarith
        have hsc_hi : √(2 / (π * ((k + 1 : ℕ) : ℝ))) ≤ (scHi : ℝ) / (2 : ℝ) ^ 64 := by
          have h3 := hsc_b.2.2
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h3
          exact h3
        -- Bound `|(scLo / 2^64) * realWave - outerApproxProfile (k + 1) s| ≤ svdTail176 / 2^176`
        have htranspose : checkRows36MatchCols (if k % 2 == 0 then voPackedRows36 else vePackedRows36)
            (if k % 2 == 0 then voPackedCols36 else vePackedCols36) = true := by
          rcases Nat.mod_two_eq_zero_or_one k with hp | hp
          · have hp_b : (k % 2 == 0) = true := by simp [hp]
            rw [hp_b, if_pos rfl, if_pos rfl]; exact outerTransposeVo_ok
          · have hp_b : (k % 2 == 0) = false := by simp [hp]
            simp only [hp_b, Bool.false_eq_true, ↓reduceIte]; exact outerTransposeVe_ok
        obtain ⟨_, hsvd_sum⟩ := swarSumAbsCPS_ctx721_sound hctx uDiff hg_step.2
        -- Assemble `|(condHermiteProfile (k + 1) u - outerApproxProfile (k + 1) s)| ≤ errJ64 / 2^64`
        have hwave_err : |outerSignedErr k st.currL s| ≤ (st.dCurr : ℝ) / (2 : ℝ) ^ 112 :=
          (hinv.2.2.2.2 s).1
        have huAll_def : unbiasTwosOuter 720 st.currL = uAll := by
          dsimp only [uAll, unbiasTwosOuter]; rw [hctx.biasL, hctx.maskL]
        have hcurr_err_le : |(-1 : ℝ) ^ k *
            (if k % 2 = 0 then (evalLaurentOuterC 720 uAll s).re else (evalLaurentOuterC 720 uAll s).im) -
            (-1 : ℝ) ^ k * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) * normHermite k (outerPeriodicShift s))| ≤
            (st.dCurr : ℝ) / (2 : ℝ) ^ 112 := by
          rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          dsimp only [outerSignedErr, outerWaveVal, projWave] at hwave_err
          rw [huAll_def] at hwave_err
          exact hwave_err
        have hreal_norm : |(-1 : ℝ) ^ k *
            (if k % 2 = 0 then (evalLaurentOuterC 720 uAll s).re else (evalLaurentOuterC 720 uAll s).im)| ≤
            (w1C : ℝ) / (2 : ℝ) ^ 112 := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          split_ifs
          · exact (Complex.abs_re_le_norm _).trans (hnorm_uAll s)
          · exact (Complex.abs_im_le_norm _).trans (hnorm_uAll s)
        have hsvd_bound : |(scLo : ℝ) / (2 : ℝ) ^ 64 * ((-1 : ℝ) ^ k *
            (if k % 2 = 0 then (evalLaurentOuterC 720 uAll s).re else (evalLaurentOuterC 720 uAll s).im)) -
            outerApproxProfile (k + 1) s| ≤ (svdTail176 : ℝ) / (2 : ℝ) ^ 176 := by
          obtain ⟨_, hsum_pos⟩ := swarSumAbsCPS_ctx721_sound hctx uPos hsym_ok.2.1
          have huPos_lt : uPos < 2 ^ (721 * 256) := by
            dsimp only [uPos]
            rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 2) _), ← pow_add,
                show 721 * 256 + 720 * 256 = 1441 * 256 by decide]
            exact huAll_lt
          have hmod721_eq : ctx.mod721 = 2 ^ (721 * 256) := by
            simp_std_ctx hctx; rw [Nat.shiftLeft_eq, one_mul]
          have hmask721_eq : ctx.mask721 = 2 ^ (721 * 256) - 1 := by
            simp_std_ctx hctx; rw [Nat.shiftLeft_eq, one_mul]
          have hbias721_eq : ctx.bias721 = ∑ n ∈ Finset.range 721, (2 ^ 254) * (2 ^ 256) ^ n := by
            simp_std_ctx hctx
            rw [repLimbMaskStrict_eq, show (1 <<< 254 : ℕ) = 2 ^ 254 by decide]
            exact repLimbMask_eq_sum 721 256 (2 ^ 254) (by decide) (by decide)
          have hbias721_lt : ctx.bias721 < 2 ^ (721 * 256) := by
            rw [hbias721_eq]
            exact sum_lt_pow_mul 256 721 _ (fun _ _ => by decide)
          have hposTwos_mod : ((posTwos : ℤ)) ≡
              ∑ n ∈ Finset.range 721, biasedLimbOuter uPos n * ((2 ^ 256 : ℕ) : ℤ) ^ n
              [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
            have hsub : posTwos = (uPos + 2 ^ (721 * 256) - ctx.bias721) % 2 ^ (721 * 256) := by
              dsimp only [posTwos]; rw [hmod721_eq, hmask721_eq, nat_and_two_pow_sub_one]
            rw [hsub, Int.natCast_emod]
            refine Int.ModEq.trans (Int.mod_modEq _ _) ?_
            have h1 : ((uPos + 2 ^ (721 * 256) - ctx.bias721 : ℕ) : ℤ) =
                ((uPos : ℤ) - (ctx.bias721 : ℤ)) + ((2 ^ (721 * 256) : ℕ) : ℤ) := by
              rw [Nat.cast_sub (le_trans (le_of_lt hbias721_lt) (Nat.le_add_left _ _)), Nat.cast_add]
              generalize ((2 ^ (721 * 256) : ℕ) : ℤ) = M721; ring
            rw [h1]
            have h2 : (uPos : ℤ) - (ctx.bias721 : ℤ) =
                ∑ n ∈ Finset.range 721, biasedLimbOuter uPos n * ((2 ^ 256 : ℕ) : ℤ) ^ n := by
              have hu_eq : (uPos : ℤ) =
                  ∑ n ∈ Finset.range 721, (natLimb 256 uPos n : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ n := by
                exact_mod_cast nat_eq_sum_natLimb 256 721 uPos huPos_lt
              have h254_cast : ((2 ^ 254 : ℕ) : ℤ) = (2 ^ 254 : ℤ) := by norm_num
              rw [hu_eq, hbias721_eq, Nat.cast_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun n _ => ?_
              dsimp only [biasedLimbOuter]
              rw [Nat.cast_mul, Nat.cast_pow (2 ^ 256) n, h254_cast, ← sub_mul]
            rw [h2]
            generalize (∑ n ∈ Finset.range 721, biasedLimbOuter uPos n * ((2 ^ 256 : ℕ) : ℤ) ^ n) = S
            generalize ((2 ^ (721 * 256) : ℕ) : ℤ) = M
            exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
          have hc0_signed : biasedLimbOuter uPos 0 = if s0Neg then -(c0Abs : ℤ) else (c0Abs : ℤ) := by
            have h0 : natLimb 256 uPos 0 = c0U := by
              dsimp only [c0U, natLimb]
              rw [zero_mul, pow_zero, Nat.div_one, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
            dsimp only [biasedLimbOuter, c0Abs, s0Neg]; rw [h0]
            split_ifs with hlt
            · simp only [decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at hlt ⊢
              rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; ring
            · simp only [decide_eq_true_eq, not_lt, Nat.shiftLeft_eq, one_mul] at hlt ⊢
              rw [Nat.cast_sub hlt]; push_cast; ring
          have hscLo_lt : scLo < 2 ^ 65 := by
            have h2 := hsc_b.2.1
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h2
            have hle1 : √(2 / (π * ((k + 1 : ℕ) : ℝ))) ≤ 1 := by
              rw [← Real.sqrt_one]
              refine Real.sqrt_le_sqrt ?_
              have hpi : (3 : ℝ) ≤ π := le_of_lt Real.pi_gt_three
              have hkp1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
              rw [div_le_one (by positivity)]
              have hm : (3 : ℝ) * 1 ≤ π * ((k + 1 : ℕ) : ℝ) :=
                mul_le_mul hpi hkp1 (by norm_num) (by positivity)
              linarith only [hm]
            have hlt_r : (scLo : ℝ) < (2 : ℝ) ^ 65 := by
              have : (scLo : ℝ) ≤ (2 : ℝ) ^ 64 := by
                rw [div_le_iff₀ (by positivity)] at h2; linarith
              linarith [show (2 : ℝ) ^ 64 < (2 : ℝ) ^ 65 by norm_num]
            exact_mod_cast hlt_r
          set cols := if k % 2 == 0 then voPackedCols36 else vePackedCols36
          set gCoeff : ℕ → ℤ := fun n =>
            if n < 633 then (∑ q ∈ Finset.range 104,
              packed36Coeff uRow36 q * packed36Coeff (cols.getD n 0) q) * (2 ^ 112 : ℤ)
            else 0
          set sLimb : ℕ → ℤ := fun n =>
            if k % 2 == 0 then
              if n = 0 then (scLo : ℤ) * biasedLimbOuter uPos 0
              else 2 * (scLo : ℤ) * biasedLimbOuter uPos n
            else
              if n = 0 then 0 else -(2 * (scLo : ℤ) * biasedLimbOuter uPos n)
          set dLimb : ℕ → ℤ := fun n => sLimb n - gCoeff n
          have hscaledPos_mod : ((scaledPos : ℤ)) ≡
              ∑ n ∈ Finset.range 721, sLimb n * ((2 ^ 256 : ℕ) : ℤ) ^ n
              [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
            rcases Nat.mod_two_eq_zero_or_one k with hp | hp
            · have hp_b : (k % 2 == 0) = true := by simp [hp]
              dsimp only [scaledPos]; rw [hp_b, if_pos rfl, hmask721_eq, nat_and_two_pow_sub_one, Int.natCast_emod]
              refine Int.ModEq.trans (Int.mod_modEq _ _) ?_
              simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
              have hadj : ((if s0Neg = true then c0Abs * scLo
                  else ctx.mod721 - ((c0Abs * scLo) &&& (2 ^ (721 * 256) - 1)) : ℕ) : ℤ) ≡
                  -((scLo : ℤ) * biasedLimbOuter uPos 0) [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
                rw [hc0_signed]
                cases hs0 : s0Neg
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hmod721_eq, nat_and_two_pow_sub_one]
                  have hlt : (c0Abs * scLo) % 2 ^ (721 * 256) < 2 ^ (721 * 256) :=
                    Nat.mod_lt _ (pow_pos (by decide : 0 < 2) _)
                  rw [Nat.cast_sub hlt.le, Int.natCast_emod]
                  refine Int.ModEq.trans (Int.ModEq.sub (Int.modEq_zero_iff_dvd.mpr dvd_rfl)
                    (Int.mod_modEq _ _)) ?_
                  simp only [Nat.cast_mul]; exact int_modEq_of_eq (by ring)
                · simp only [↓reduceIte, Nat.cast_mul]; exact int_modEq_of_eq (by ring)
              have hmul : (posTwos : ℤ) * (2 * (scLo : ℤ)) ≡
                  (∑ n ∈ Finset.range 721, biasedLimbOuter uPos n * ((2 ^ 256 : ℕ) : ℤ) ^ n) *
                    (2 * (scLo : ℤ)) [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] :=
                Int.ModEq.mul_right _ hposTwos_mod
              refine (hmul.add hadj).trans (int_modEq_of_eq ?_)
              rw [Finset.sum_range_succ' _ 720, Finset.sum_range_succ' _ 720]
              simp only [sLimb, hp_b, ↓reduceIte, Nat.succ_ne_zero, pow_zero, mul_one]
              rw [add_mul, Finset.sum_mul]
              have htail_eq :
                  (∑ x ∈ Finset.range 720,
                    biasedLimbOuter uPos (x + 1) * ((2 ^ 256 : ℕ) : ℤ) ^ (x + 1) * (2 * (scLo : ℤ))) =
                  (∑ x ∈ Finset.range 720,
                    2 * (scLo : ℤ) * biasedLimbOuter uPos (x + 1) * ((2 ^ 256 : ℕ) : ℤ) ^ (x + 1)) :=
                Finset.sum_congr rfl fun x _ => by generalize ((2 ^ 256 : ℕ) : ℤ) = B; ring
              rw [htail_eq]
              generalize (∑ x ∈ Finset.range 720,
                2 * (scLo : ℤ) * biasedLimbOuter uPos (x + 1) * ((2 ^ 256 : ℕ) : ℤ) ^ (x + 1)) = T
              ring
            · have hp_b : (k % 2 == 0) = false := by simp [hp]
              dsimp only [scaledPos]; rw [hp_b]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hmask721_eq, nat_and_two_pow_sub_one, Int.natCast_emod]
              refine Int.ModEq.trans (Int.mod_modEq _ _) ?_
              rw [Nat.cast_add]
              have hnegSc : (((ctx.mod721 - ((posTwos * (2 * scLo)) &&& (2 ^ (721 * 256) - 1))) &&&
                  ((2 ^ (721 * 256) : ℕ) - 1) : ℕ) : ℤ) ≡
                  -((∑ n ∈ Finset.range 721, biasedLimbOuter uPos n * ((2 ^ 256 : ℕ) : ℤ) ^ n) *
                    (2 * (scLo : ℤ))) [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
                rw [nat_and_two_pow_sub_one, hmod721_eq, nat_and_two_pow_sub_one, Int.natCast_emod]
                refine Int.ModEq.trans (Int.mod_modEq _ _) ?_
                have hlt : (posTwos * (2 * scLo)) % 2 ^ (721 * 256) < 2 ^ (721 * 256) :=
                  Nat.mod_lt _ (pow_pos (by decide : 0 < 2) _)
                rw [Nat.cast_sub hlt.le, Int.natCast_emod]
                refine Int.ModEq.trans (Int.ModEq.sub (Int.modEq_zero_iff_dvd.mpr dvd_rfl)
                  (Int.mod_modEq _ _)) ?_
                simp only [Nat.cast_mul, Nat.cast_ofNat]
                simpa only [zero_sub] using (Int.ModEq.mul_right (2 * (scLo : ℤ)) hposTwos_mod).neg
              have hadj : ((if s0Neg = true then ctx.mod721 - ((2 * c0Abs * scLo) &&& (2 ^ (721 * 256) - 1))
                  else 2 * c0Abs * scLo : ℕ) : ℤ) ≡
                  2 * (scLo : ℤ) * biasedLimbOuter uPos 0 [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
                rw [hc0_signed]
                cases hs0 : s0Neg
                · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
                  exact int_modEq_of_eq (by ring)
                · simp only [↓reduceIte]
                  rw [hmod721_eq, nat_and_two_pow_sub_one]
                  have hlt : (2 * c0Abs * scLo) % 2 ^ (721 * 256) < 2 ^ (721 * 256) :=
                    Nat.mod_lt _ (pow_pos (by decide : 0 < 2) _)
                  rw [Nat.cast_sub hlt.le, Int.natCast_emod]
                  refine Int.ModEq.trans (Int.ModEq.sub (Int.modEq_zero_iff_dvd.mpr dvd_rfl)
                    (Int.mod_modEq _ _)) ?_
                  simp only [Nat.cast_mul, Nat.cast_ofNat]; exact int_modEq_of_eq (by ring)
              refine (hnegSc.add hadj).trans (int_modEq_of_eq ?_)
              rw [Finset.sum_range_succ' _ 720, Finset.sum_range_succ' _ 720]
              simp only [sLimb, hp_b, Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero, pow_zero, mul_one]
              rw [add_mul, Finset.sum_mul, neg_add, ← Finset.sum_neg_distrib]
              have htail_eq :
                  (∑ x ∈ Finset.range 720,
                    -(biasedLimbOuter uPos (x + 1) * ((2 ^ 256 : ℕ) : ℤ) ^ (x + 1) * (2 * (scLo : ℤ)))) =
                  (∑ x ∈ Finset.range 720,
                    -(2 * (scLo : ℤ) * biasedLimbOuter uPos (x + 1)) * ((2 ^ 256 : ℕ) : ℤ) ^ (x + 1)) :=
                Finset.sum_congr rfl fun x _ => by generalize ((2 ^ 256 : ℕ) : ℤ) = B; ring
              rw [htail_eq]
              generalize (∑ x ∈ Finset.range 720,
                -(2 * (scLo : ℤ) * biasedLimbOuter uPos (x + 1)) * ((2 ^ 256 : ℕ) : ℤ) ^ (x + 1)) = T
              ring
          have hg_mod : ((gScaled : ℤ)) ≡
              ∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n
              [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
            have hvRows_eq : vRows80 =
                buildPackedVRowsBiased80 (if k % 2 == 0 then voPackedRows36 else vePackedRows36) := by
              dsimp (config := { proj := false }) only [vRows80]; rw [hctx.voRows80, hctx.veRows80]; split_ifs <;> rfl
            have hdot' : ∀ n < 721,
                biasedLimbOuter ((gScaled + ctx.bias721) &&& ctx.mask721) n = gCoeff n := by
              intro n hn
              have hd := dotRowToScaledOuter_coeff_ctx hctx uRow36
                (if k % 2 == 0 then voPackedRows36 else vePackedRows36) cols
                htranspose (gDotOk, gScaled) (by rw [← hvRows_eq]; exact hgDot_eq) hg_step.1 n hn
              exact hd
            have hlt : (gScaled + ctx.bias721) &&& ctx.mask721 < 2 ^ (721 * 256) := by
              rw [hmask721_eq, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (pow_pos (by decide : 0 < 2) _)
            have h1 : (((gScaled + ctx.bias721) &&& ctx.mask721 : ℕ) : ℤ) - (ctx.bias721 : ℤ) =
                ∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n := by
              have hsum : (((gScaled + ctx.bias721) &&& ctx.mask721 : ℕ) : ℤ) =
                  ∑ n ∈ Finset.range 721,
                    (natLimb 256 ((gScaled + ctx.bias721) &&& ctx.mask721) n : ℤ) *
                      ((2 ^ 256 : ℕ) : ℤ) ^ n := by
                exact_mod_cast nat_eq_sum_natLimb 256 721 _ hlt
              have h254_cast : ((2 ^ 254 : ℕ) : ℤ) = (2 ^ 254 : ℤ) := by norm_num
              have hbias_z : (ctx.bias721 : ℤ) =
                  ∑ n ∈ Finset.range 721, (2 ^ 254 : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ n := by
                rw [hbias721_eq, Nat.cast_sum]
                refine Finset.sum_congr rfl fun n _ => ?_
                rw [Nat.cast_mul, Nat.cast_pow (2 ^ 256) n, h254_cast]
              rw [hbias_z, hsum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [Finset.mem_range] at hn
              have hc := hdot' n hn
              dsimp only [biasedLimbOuter] at hc
              rw [← sub_mul, hc]
            rw [← h1]
            have h2 : (((gScaled + ctx.bias721) &&& ctx.mask721 : ℕ) : ℤ) ≡
                (gScaled : ℤ) + (ctx.bias721 : ℤ) [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
              rw [hmask721_eq, nat_and_two_pow_sub_one, Int.natCast_emod]
              simpa only [Nat.cast_add] using Int.mod_modEq ((gScaled + ctx.bias721 : ℕ) : ℤ)
                ((2 ^ (721 * 256) : ℕ) : ℤ)
            simpa only [add_sub_cancel_right] using (h2.sub_right (ctx.bias721 : ℤ)).symm
          have hd_bound : ∀ n < 721, |dLimb n| < (2 ^ 254 : ℤ) := by
            intro n hn
            have hc_le : |biasedLimbOuter uPos n| ≤ (rawPosSum : ℤ) := by
              rw [show rawPosSum = _ from hsum_pos, Nat.cast_sum]
              have h1 : (biasedLimbOuter uPos n).natAbs ≤
                  ∑ j ∈ Finset.range 721, (biasedLimbOuter uPos j).natAbs :=
                Finset.single_le_sum (f := fun j => (biasedLimbOuter uPos j).natAbs)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
              rw [Int.abs_eq_natAbs]; exact_mod_cast h1
            have hs_le : |sLimb n| ≤ 2 * (2 ^ 65 : ℤ) * (2 ^ 120 : ℤ) := by
              have hraw_lt : (rawPosSum : ℤ) < 2 ^ 120 := by
                have := hsym_ok.2.2.1; rw [Nat.shiftLeft_eq, one_mul] at this; exact_mod_cast this
              have hsc_z : (scLo : ℤ) ≤ 2 ^ 65 := le_of_lt (by exact_mod_cast hscLo_lt)
              have hc_lt2 : |biasedLimbOuter uPos n| ≤ 2 ^ 120 := le_trans hc_le (le_of_lt hraw_lt)
              have hprod_le : (scLo : ℤ) * |biasedLimbOuter uPos n| ≤ (2 ^ 65 : ℤ) * (2 ^ 120 : ℤ) :=
                mul_le_mul hsc_z hc_lt2 (abs_nonneg _) (by norm_num)
              dsimp only [sLimb]
              split_ifs with hpar hn0 <;> simp only [abs_zero, abs_neg, abs_mul]
              · subst hn0
                rw [abs_of_nonneg (Nat.cast_nonneg scLo)]
                linarith only [hprod_le]
              · rw [abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), abs_of_nonneg (Nat.cast_nonneg scLo)]
                linarith only [hprod_le]
              · positivity
              · rw [abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), abs_of_nonneg (Nat.cast_nonneg scLo)]
                linarith only [hprod_le]
            have hg_le : |gCoeff n| ≤ 104 * (2 ^ 35 * 2 ^ 35) * 2 ^ 112 := by
              dsimp only [gCoeff]
              split_ifs
              · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2 ^ 112)]
                exact mul_le_mul_of_nonneg_right
                  (abs_dot104_packed36Coeff_le uRow36 (cols.getD n 0))
                  (by norm_num)
              · norm_num
            have h2 := abs_sub (sLimb n) (gCoeff n)
            dsimp only [dLimb]
            have h_sum_lt_254 : (2 * (2 ^ 65 : ℤ) * 2 ^ 120 + 104 * (2 ^ 35 * 2 ^ 35) * 2 ^ 112 : ℤ) <
                2 ^ 254 := by norm_num
            linarith
          have huDiff_limbs : ∀ n < 721, biasedLimbOuter uDiff n = dLimb n := by
            have huDiff_lt : uDiff < 2 ^ (721 * 256) := by
              dsimp only [uDiff]; rw [hmask721_eq, nat_and_two_pow_sub_one]
              exact Nat.mod_lt _ (pow_pos (by decide : 0 < 2) _)
            have hg_lt : gScaled ≤ ctx.mod721 := by
              have hlt_cps := dotRowToScaledOuterCPS_lt_ctx hctx uRow36 vRows80
              rw [hgDot_eq] at hlt_cps
              rw [hmod721_eq]; exact le_of_lt hlt_cps
            have huDiff_mod : ((uDiff : ℤ)) ≡
                (∑ n ∈ Finset.range 721, dLimb n * ((2 ^ 256 : ℕ) : ℤ) ^ n) + (ctx.bias721 : ℤ)
                [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
              have hu_eq : (uDiff : ℤ) ≡
                  ((scaledPos : ℤ) + (ctx.mod721 : ℤ) - (gScaled : ℤ) + (ctx.bias721 : ℤ))
                  [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
                have h1 : uDiff = ((scaledPos + (ctx.mod721 - gScaled)) % 2 ^ (721 * 256) + ctx.bias721) %
                    2 ^ (721 * 256) := by
                  dsimp only [uDiff, diffTwos]; rw [hmask721_eq, nat_and_two_pow_sub_one, nat_and_two_pow_sub_one]
                rw [h1, Int.natCast_emod, Nat.cast_add, Int.natCast_emod, Nat.cast_add, Nat.cast_sub hg_lt]
                exact Int.ModEq.trans (Int.mod_modEq _ _)
                  ((Int.ModEq.add_right _ (Int.mod_modEq _ _)).trans (int_modEq_of_eq (by ring)))
              have hmod_zero : ((ctx.mod721 : ℤ)) ≡ 0 [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
                rw [hmod721_eq]; exact Int.modEq_zero_iff_dvd.mpr dvd_rfl
              have h0 : (scaledPos : ℤ) + (ctx.mod721 : ℤ) - (gScaled : ℤ) + (ctx.bias721 : ℤ) ≡
                  (∑ n ∈ Finset.range 721, sLimb n * ((2 ^ 256 : ℕ) : ℤ) ^ n) -
                  (∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n) + (ctx.bias721 : ℤ)
                  [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
                have htmp := ((hscaledPos_mod.add hmod_zero).sub hg_mod).add_right (ctx.bias721 : ℤ)
                rwa [add_zero] at htmp
              refine hu_eq.trans (h0.trans ?_)
              rw [← Finset.sum_sub_distrib]
              have hsum_sub :
                  ∑ n ∈ Finset.range 721, (sLimb n * ((2 ^ 256 : ℕ) : ℤ) ^ n -
                    gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n) + (ctx.bias721 : ℤ) =
                  ∑ n ∈ Finset.range 721, dLimb n * ((2 ^ 256 : ℕ) : ℤ) ^ n + (ctx.bias721 : ℤ) := by
                refine congrArg (· + (ctx.bias721 : ℤ)) ?_
                refine Finset.sum_congr rfl fun n _ => ?_
                dsimp only [dLimb]
                rw [sub_mul]
              exact int_modEq_of_eq hsum_sub
            exact limbs_of_zmod_sum dLimb hbias721_eq huDiff_lt hd_bound huDiff_mod
          -- Now evaluate `(scLo / 2^64) * ((-1)^k * wave) - outerApproxProfile (k + 1) s` by parity of `k`
          have hsym_c := hsym_ok.2.2.2
          rcases Nat.mod_two_eq_zero_or_one k with hp | hp
          · have hp_b : (k % 2 == 0) = true := by simp [hp]
            have hkp1_mod : (k + 1) % 2 = 1 := by omega_safe
            have hpow_even : (-1 : ℝ) ^ k = 1 := by
              obtain ⟨m, rfl⟩ : 2 ∣ k := Nat.dvd_of_mod_eq_zero hp
              rw [pow_mul]; norm_num
            simp only [hp, hp_b, ↓reduceIte, beq_iff_eq] at hsym_c ⊢
            rw [hpow_even, one_mul]
            have hev := symOk_even_evalLaurentOuterC (u := uAll)
              (low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
              rfl huAll_lt (beq_iff_eq.mp hsym_ok.1) hsym_c s
            have hre : (evalLaurentOuterC 720 uAll s).re =
                (biasedLimbOuter uPos 0 : ℝ) / (2 : ℝ) ^ 112 +
                ∑ n ∈ Finset.Icc 1 720,
                  (2 * (biasedLimbOuter uPos n : ℝ) / (2 : ℝ) ^ 112) *
                    Real.cos ((n : ℝ) * (s / 4)) := by
              rw [hev, Complex.ofReal_re, ← hpos_limb 0 (by decide)]
              refine congrArg ((biasedLimbOuter uPos 0 : ℝ) / (2 : ℝ) ^ 112 + ·) ?_
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [Finset.mem_Icc] at hn; rw [hpos_limb n (by omega_safe)]
            have houter_eq : outerApproxProfile (k + 1) s =
                outerOddMatrix ((k + 1) / 2) 0 +
                ∑ n ∈ Finset.Icc 1 632,
                  outerOddMatrix ((k + 1) / 2) n * Real.cos ((n : ℝ) * (s / 4)) := by
              unfold outerApproxProfile evalCos8Pi
              simp [hkp1_mod]
            have hgCoeff_eq : ∀ n < 633,
                (gCoeff n : ℝ) / (2 : ℝ) ^ 176 = outerOddMatrix ((k + 1) / 2) n := by
              intro n hn
              dsimp only [gCoeff, outerOddMatrix, outerUoCoeff, outerVoCoeff, uRow36, cols]
              rw [hp_b, if_pos rfl, if_pos rfl, if_pos hn, list_drop_headD_eq_getD]
              push_cast; rw [Finset.sum_mul, Finset.sum_div]
              refine Finset.sum_congr rfl fun q _ => ?_
              have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 112 := by norm_num
              rw [h176]; ring
            have hdiff_eq : (scLo : ℝ) / (2 : ℝ) ^ 64 * (evalLaurentOuterC 720 uAll s).re -
                outerApproxProfile (k + 1) s =
                (dLimb 0 : ℝ) / (2 : ℝ) ^ 176 +
                ∑ n ∈ Finset.Icc 1 720,
                  ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.cos ((n : ℝ) * (s / 4)) := by
              rw [hre, houter_eq, mul_add, Finset.mul_sum]
              have hsplit : Finset.Icc 1 720 = Finset.Icc 1 632 ∪ Finset.Icc 633 720 := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega_safe
              have hdisj : Disjoint (Finset.Icc 1 632) (Finset.Icc 633 720) := by
                rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Icc] at h1 h2; omega_safe
              rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj]
              have h0 : (scLo : ℝ) / (2 : ℝ) ^ 64 * ((biasedLimbOuter uPos 0 : ℝ) / (2 : ℝ) ^ 112) -
                  outerOddMatrix ((k + 1) / 2) 0 = (dLimb 0 : ℝ) / (2 : ℝ) ^ 176 := by
                rw [← hgCoeff_eq 0 (by decide)]
                dsimp only [dLimb, sLimb]; rw [hp_b, if_pos rfl, if_pos rfl]; push_cast
                have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
                rw [h176]; ring
              have h1 : (∑ n ∈ Finset.Icc 1 632,
                  (scLo : ℝ) / (2 : ℝ) ^ 64 *
                    (2 * (biasedLimbOuter uPos n : ℝ) / (2 : ℝ) ^ 112 *
                      Real.cos ((n : ℝ) * (s / 4)))) -
                  ∑ n ∈ Finset.Icc 1 632,
                    outerOddMatrix ((k + 1) / 2) n * Real.cos ((n : ℝ) * (s / 4)) =
                  ∑ n ∈ Finset.Icc 1 632,
                    ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.cos ((n : ℝ) * (s / 4)) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun n hn => ?_
                rw [Finset.mem_Icc] at hn
                rw [← hgCoeff_eq n (by omega_safe)]
                dsimp only [dLimb, sLimb]; rw [hp_b, if_pos rfl, if_neg (by omega_safe)]; push_cast
                have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
                rw [h176]; ring
              have h2 : ∑ n ∈ Finset.Icc 633 720,
                  (scLo : ℝ) / (2 : ℝ) ^ 64 *
                    (2 * (biasedLimbOuter uPos n : ℝ) / (2 : ℝ) ^ 112 *
                      Real.cos ((n : ℝ) * (s / 4))) =
                  ∑ n ∈ Finset.Icc 633 720,
                    ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.cos ((n : ℝ) * (s / 4)) := by
                refine Finset.sum_congr rfl fun n hn => ?_
                rw [Finset.mem_Icc] at hn
                dsimp only [dLimb, sLimb, gCoeff]
                rw [hp_b, if_pos rfl, if_neg (by omega_safe), if_neg (by omega_safe)]; push_cast
                have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
                rw [h176]; ring
              linarith
            rw [hdiff_eq]
            refine (abs_add_le _ _).trans ?_
            have h0_abs : |(dLimb 0 : ℝ) / (2 : ℝ) ^ 176| =
                ((biasedLimbOuter uDiff 0).natAbs : ℝ) / (2 : ℝ) ^ 176 := by
              rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 176),
                ← huDiff_limbs 0 (by decide), ← Int.cast_abs, Int.abs_eq_natAbs]
              rfl
            have htail_abs : |∑ n ∈ Finset.Icc 1 720,
                ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.cos ((n : ℝ) * (s / 4))| ≤
                ∑ n ∈ Finset.Icc 1 720,
                  ((biasedLimbOuter uDiff n).natAbs : ℝ) / (2 : ℝ) ^ 176 := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
              rw [Finset.mem_Icc] at hn
              rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 176),
                ← huDiff_limbs n (by omega_safe), ← Int.cast_abs, Int.abs_eq_natAbs]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
            have htot_eq : (svdTail176 : ℝ) =
                ((biasedLimbOuter uDiff 0).natAbs : ℝ) +
                ∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uDiff n).natAbs : ℝ) := by
              rw [show svdTail176 = _ from hsvd_sum, Finset.sum_range_succ', Nat.cast_add, Nat.cast_sum, add_comm]
              refine congrArg (((biasedLimbOuter uDiff 0).natAbs : ℝ) + ·) ?_
              refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
              · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega_safe
              · intro a _ b _ h; omega_safe
              · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega_safe), by omega_safe⟩
              · intro n _; rfl
            rw [h0_abs]
            calc ((biasedLimbOuter uDiff 0).natAbs : ℝ) / (2 : ℝ) ^ 176 +
                  |∑ n ∈ Finset.Icc 1 720,
                    ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.cos ((n : ℝ) * (s / 4))|
                ≤ ((biasedLimbOuter uDiff 0).natAbs : ℝ) / (2 : ℝ) ^ 176 +
                  ∑ n ∈ Finset.Icc 1 720,
                    ((biasedLimbOuter uDiff n).natAbs : ℝ) / (2 : ℝ) ^ 176 := by gcongr
              _ = (svdTail176 : ℝ) / (2 : ℝ) ^ 176 := by
                  rw [← Finset.sum_div, ← add_div, htot_eq]
          · have hp_b : (k % 2 == 0) = false := by simp [hp]
            have hkp1_mod : (k + 1) % 2 = 0 := by omega_safe
            have hpow_odd : (-1 : ℝ) ^ k = -1 := by
              have hk_eq : k = 2 * (k / 2) + 1 := by omega_safe
              rw [hk_eq, pow_add, pow_mul]; norm_num
            simp only [hp, hp_b, one_ne_zero, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hsym_c ⊢
            rw [hpow_odd]
            have hod := symOk_odd_evalLaurentOuterC (u := uAll)
              (low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
              (twoBiasL := repLimbMaskStrict 1441 256 (1 <<< 255))
              rfl rfl huAll_lt (beq_iff_eq.mp hsym_ok.1) hsym_c s
            have him : (evalLaurentOuterC 720 uAll s).im =
                ∑ n ∈ Finset.Icc 1 720,
                  (2 * (biasedLimbOuter uPos n : ℝ) / (2 : ℝ) ^ 112) *
                    Real.sin ((n : ℝ) * (s / 4)) := by
              rw [hod, Complex.I_mul_im, Complex.ofReal_re]
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [Finset.mem_Icc] at hn; rw [hpos_limb n (by omega_safe)]
            have houter_eq : outerApproxProfile (k + 1) s =
                ∑ n ∈ Finset.Icc 1 632,
                  outerEvenMatrix ((k + 1) / 2) n * Real.sin ((n : ℝ) * (s / 4)) := by
              unfold outerApproxProfile evalSin8Pi
              simp [hkp1_mod]
            have hgCoeff_eq : ∀ n < 633,
                (gCoeff n : ℝ) / (2 : ℝ) ^ 176 = outerEvenMatrix ((k + 1) / 2) n := by
              intro n hn
              have hdiv_eq : (k + 2) / 2 = (k + 1) / 2 := by omega_safe
              dsimp only [gCoeff, outerEvenMatrix, outerUeCoeff, outerVeCoeff, uRow36, cols]
              rw [hp_b]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [if_pos hn, list_drop_headD_eq_getD, hdiv_eq]
              push_cast; rw [Finset.sum_mul, Finset.sum_div]
              refine Finset.sum_congr rfl fun q _ => ?_
              have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 112 := by norm_num
              rw [h176]; ring
            have hdiff_eq : (scLo : ℝ) / (2 : ℝ) ^ 64 * (-1 * (evalLaurentOuterC 720 uAll s).im) -
                outerApproxProfile (k + 1) s =
                ∑ n ∈ Finset.Icc 1 720,
                  ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) := by
              rw [him, houter_eq]; simp only [neg_one_mul, mul_neg, Finset.mul_sum]
              have hsplit : Finset.Icc 1 720 = Finset.Icc 1 632 ∪ Finset.Icc 633 720 := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega_safe
              have hdisj : Disjoint (Finset.Icc 1 632) (Finset.Icc 633 720) := by
                rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Icc] at h1 h2; omega_safe
              rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj]
              have h1 : -(∑ n ∈ Finset.Icc 1 632,
                  (scLo : ℝ) / (2 : ℝ) ^ 64 *
                    (2 * (biasedLimbOuter uPos n : ℝ) / (2 : ℝ) ^ 112 *
                      Real.sin ((n : ℝ) * (s / 4)))) -
                  ∑ n ∈ Finset.Icc 1 632,
                    outerEvenMatrix ((k + 1) / 2) n * Real.sin ((n : ℝ) * (s / 4)) =
                  ∑ n ∈ Finset.Icc 1 632,
                    ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) := by
                rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun n hn => ?_
                rw [Finset.mem_Icc] at hn
                rw [← hgCoeff_eq n (by omega_safe)]
                dsimp only [dLimb, sLimb]; rw [hp_b]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [if_neg (by omega_safe)]; push_cast
                have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
                rw [h176]; ring
              have h2 : -(∑ n ∈ Finset.Icc 633 720,
                  (scLo : ℝ) / (2 : ℝ) ^ 64 *
                    (2 * (biasedLimbOuter uPos n : ℝ) / (2 : ℝ) ^ 112 *
                      Real.sin ((n : ℝ) * (s / 4)))) =
                  ∑ n ∈ Finset.Icc 633 720,
                    ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun n hn => ?_
                rw [Finset.mem_Icc] at hn
                dsimp only [dLimb, sLimb, gCoeff]; rw [hp_b]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [if_neg (by omega_safe), if_neg (by omega_safe)]; push_cast
                have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
                rw [h176]; ring
              rw [← Finset.sum_neg_distrib] at h1 h2
              linarith only [h1, h2]
            rw [hdiff_eq]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hterm : ∀ n ∈ Finset.Icc 1 720,
                |((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4))| ≤
                  ((biasedLimbOuter uDiff n).natAbs : ℝ) / (2 : ℝ) ^ 176 := by
              intro n hn; rw [Finset.mem_Icc] at hn
              rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 176),
                ← huDiff_limbs n (by omega_safe), ← Int.cast_abs, Int.abs_eq_natAbs]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
            refine (Finset.sum_le_sum hterm).trans ?_
            rw [← Finset.sum_div]
            have hsub : Finset.Icc 1 720 ⊆ Finset.range 721 := by
              intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega_safe
            have hsum_le : (∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uDiff n).natAbs : ℝ)) ≤
                (svdTail176 : ℝ) := by
              rw [show svdTail176 = _ from hsvd_sum, Nat.cast_sum]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            gcongr
        have herrJ_div : ((st.dCurr * scHi + w1C * (scHi - scLo) + svdTail176 : ℕ) : ℝ) / (2 : ℝ) ^ 176 ≤
            (errJ64 : ℝ) / (2 : ℝ) ^ 64 := by
          dsimp only [errJ64, sf]
          exact nat_div_176_le_shr112 (st.dCurr * scHi + w1C * (scHi - scLo) + svdTail176)
        rw [hcond_eq]
        set wave := (-1 : ℝ) ^ k *
          (if k % 2 = 0 then (evalLaurentOuterC 720 uAll s).re else (evalLaurentOuterC 720 uAll s).im)
        set target := Real.exp (-(outerPeriodicShift s) ^ 2 / 2) * normHermite k (outerPeriodicShift s)
        have hdecomp : (-1 : ℝ) ^ k * √(2 / (π * ((k + 1 : ℕ) : ℝ))) * target -
            outerApproxProfile (k + 1) s =
            √(2 / (π * ((k + 1 : ℕ) : ℝ))) * ((-1 : ℝ) ^ k * target - wave) +
            (√(2 / (π * ((k + 1 : ℕ) : ℝ))) - (scLo : ℝ) / (2 : ℝ) ^ 64) * wave +
            ((scLo : ℝ) / (2 : ℝ) ^ 64 * wave - outerApproxProfile (k + 1) s) := by ring
        have htri : |(-1 : ℝ) ^ k * √(2 / (π * ((k + 1 : ℕ) : ℝ))) * target -
            outerApproxProfile (k + 1) s| ≤
            √(2 / (π * ((k + 1 : ℕ) : ℝ))) * ((st.dCurr : ℝ) / (2 : ℝ) ^ 112) +
            (((scHi - scLo : ℕ) : ℝ) / (2 : ℝ) ^ 64) * ((w1C : ℝ) / (2 : ℝ) ^ 112) +
            (svdTail176 : ℝ) / (2 : ℝ) ^ 176 := by
          rw [hdecomp]
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by simpa only [wave] using hsvd_bound))
          · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm]
            exact mul_le_mul_of_nonneg_left (by simpa only [wave, target] using hcurr_err_le) (Real.sqrt_nonneg _)
          · rw [abs_mul]
            exact mul_le_mul hsc_diff (by simpa only [wave] using hreal_norm) (abs_nonneg _) (by positivity)
        have h1 : √(2 / (π * ((k + 1 : ℕ) : ℝ))) * ((st.dCurr : ℝ) / (2 : ℝ) ^ 112) ≤
            ((scHi : ℝ) / (2 : ℝ) ^ 64) * ((st.dCurr : ℝ) / (2 : ℝ) ^ 112) :=
          mul_le_mul_of_nonneg_right hsc_hi (by positivity)
        calc |(-1 : ℝ) ^ k * √(2 / (π * ((k + 1 : ℕ) : ℝ))) * target -
              outerApproxProfile (k + 1) s|
            ≤ ((scHi : ℝ) / (2 : ℝ) ^ 64) * ((st.dCurr : ℝ) / (2 : ℝ) ^ 112) +
                (((scHi - scLo : ℕ) : ℝ) / (2 : ℝ) ^ 64) * ((w1C : ℝ) / (2 : ℝ) ^ 112) +
                (svdTail176 : ℝ) / (2 : ℝ) ^ 176 := by linarith
          _ = ((st.dCurr * scHi + w1C * (scHi - scLo) + svdTail176 : ℕ) : ℝ) / (2 : ℝ) ^ 176 :=
              nat_linear_div_176_eq st.dCurr scHi w1C (scHi - scLo) svdTail176
          _ ≤ (errJ64 : ℝ) / (2 : ℝ) ^ 64 := herrJ_div
      by_cases hk2942 : k = 2942
      · subst hk2942
        have hsteps0 : steps = 0 := by omega_safe
        subst hsteps0
        have h2_end : { st with sumSq64 := sumSq', guardOk := st.guardOk && gOkPos && gDotOk && gOkDiff } = stEnd := by
          have h2 := step_ite_true h1_branch (by decide : (2942 == 2942) = true)
          rwa [withStrictOuterRecState_eq] at h2
        have hsumSq_end : stEnd.sumSq64 = st.sumSq64 + errJ64 * errJ64 :=
          (congrArg OuterRecState.sumSq64 h2_end).symm
        have hg_end_step : gDotOk = true ∧ gOkDiff = true := by
          have hg' : (st.guardOk && gOkPos && gDotOk && gOkDiff) = true :=
            (congrArg OuterRecState.guardOk h2_end).trans hguard_end
          simp only [Bool.and_eq_true] at hg'
          exact ⟨hg'.1.2, hg'.2⟩
        refine ⟨fun _ => (errJ64 : ℝ) / (2 : ℝ) ^ 64, fun _ _ => by positivity,
          ?_, ?_, Or.inl rfl⟩
        · intro i hi s
          have hi0 : i = 0 := by omega_safe
          subst hi0; simpa using herrJ_bound hg_end_step s
        · rw [Finset.range_one, Finset.sum_singleton, hsumSq_end, Nat.cast_add, Nat.cast_mul]
          have hsq : (((errJ64 : ℝ) / (2 : ℝ) ^ 64) * (2 : ℝ) ^ 64) ^ 2 = (errJ64 : ℝ) * (errJ64 : ℝ) := by
            field_simp
          linarith
      · -- Recursive step `k < 2942`
        have hk_lt : k < 2942 := by omega_safe
        rcases hwit_eta : (outerRecStepWitnesses.drop k).headD (0, 0, 0, 0, 0) with
          ⟨invKp1, cPrev, sqrtKp1Hi, aux1, aux2⟩
        set currP := (uAll + ctx.modP - ctx.biasL) &&& ctx.maskP
        set multU := if k % 2 == 1 then ctx.negDUP else ctx.dUP
        set rawP := (multU * currP) &&& ctx.maskP
        set uP := (rawP + ctx.biasP) &&& ctx.maskP
        set uTailLo := uP &&& ctx.mask32
        set uTailHi := uP >>> ((32 + 1441) * 256)
        set gTL := swarSumAbsCPS ctx.spec32 uTailLo (fun g _ => g)
        set sTL := swarSumAbsCPS ctx.spec32 uTailLo (fun _ s => s)
        set gTH := swarSumAbsCPS ctx.spec32 uTailHi (fun g _ => g)
        set sTH := swarSumAbsCPS ctx.spec32 uTailHi (fun _ s => s)
        set tailErrSf := (sTL + sTH + sf - 1) >>> 112
        set centralU := (uP >>> (32 * 256)) &&& ctx.maskL
        set uphiSh := ((centralU + ctx.rHalfL) >>> 112) &&& ctx.kShiftL
        set uphiL := (uphiSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL
        set eMul := tailErrSf + 721
        set combMod := (uphiL * invKp1 + (ctx.modL - ((st.prevL * cPrev) &&& ctx.maskL))) &&& ctx.maskL
        set uComb := (combMod + ctx.biasL) &&& ctx.maskL
        set nxtSh := ((uComb + ctx.rHalfL) >>> 112) &&& ctx.kShiftL
        set nxtL := (nxtSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL
        set w1Uphi := ((ctx.w1DU * w1C + sf - 1) >>> 112) + eMul
        set eStepPhi := ((ctx.uQErr * w1C + sf - 1) >>> 112) + eMul +
          ((w1Uphi + st.w1Prev + sf - 1) >>> 112) + 721
        set rk := (sqrtKp1Hi * eStepPhi + (1 <<< 20) - 1) >>> 20
        set dNext :=
          if k + 1 ≤ 36 then
            ((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk) * aux2 + (1 <<< 20) - 1) >>> 20
          else
            (aux1 * (st.bTuran + 3 * rk) + (1 <<< 20) - 1) >>> 20
        set bTuran' :=
          if k + 1 ≤ 36 then
            if k + 1 == 36 then 7 * dNext + 6 * st.dCurr else st.bTuran
          else
            ((k + 2) * (st.bTuran + 3 * rk) + k) / (k + 1)
        set st' : OuterRecState := {
          currL   := nxtL
          prevL   := st.currL
          w1Prev  := w1C
          dCurr   := dNext
          dPrev   := st.dCurr
          bTuran  := bTuran'
          sumSq64 := sumSq'
          guardOk := st.guardOk && gOkPos && gDotOk && gOkDiff && (gTL && gTH)
        }
        have hres_next :
            runOuterRecSteps ctx steps (k + 1)
              (outerScaleBrackets64.drop (k + 2)) (outerRecStepWitnesses.drop (k + 1))
              (uePackedRows36.drop ((k + 3) / 2)) (uoPackedRows36.drop ((k + 2) / 2)) st' = stEnd := by
          have hk_not : ¬ ((k == 2942) = true) := by
            rw [beq_false_of_ne hk2942]; decide
          have h2 := step_ite_false h1_branch hk_not
          rw [hwit_eta] at h2
          have h2 := step_strictNat h2 (v := currP) rfl
          have h2 := step_strictNat h2 (v := rawP) rfl
          have h2 := step_strictNat h2 (v := uP) rfl
          have h2 := step_strictNat h2 (v := uTailLo) rfl
          have h2 := step_strictNat h2 (v := uTailHi) rfl
          have h2 := step_swarCPS h2 (ok := gTL) (s := sTL) rfl rfl
          have h2 := step_swarCPS h2 (ok := gTH) (s := sTH) rfl rfl
          have h2 := step_strictNat h2 (v := tailErrSf) rfl
          have h2 := step_strictNat h2 (v := centralU) rfl
          have h2 := step_strictNat h2 (v := uphiSh) rfl
          have h2 := step_strictNat h2 (v := uphiL) rfl
          have h2 := step_strictNat h2 (v := combMod) rfl
          have h2 := step_strictNat h2 (v := uComb) rfl
          have h2 := step_strictNat h2 (v := nxtSh) rfl
          have h2 := step_strictNat h2 (v := nxtL) rfl
          change (match
              (if k + 1 ≤ 36 then
                let dn := ((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk) * aux2 +
                  (1 <<< 20) - 1) >>> 20
                let bt := if k + 1 == 36 then 7 * dn + 6 * st.dCurr else st.bTuran
                (dn, bt)
              else
                let bPlus := st.bTuran + 3 * rk
                let dn := (aux1 * bPlus + (1 <<< 20) - 1) >>> 20
                let bt := ((k + 2) * bPlus + k) / (k + 1)
                (dn, bt)) with
            | (dNext', bTuran'') =>
              withStrictOuterRecState
                { currL := nxtL, prevL := st.currL, w1Prev := w1C, dCurr := dNext',
                  dPrev := st.dCurr, bTuran := bTuran'', sumSq64 := sumSq',
                  guardOk := st.guardOk && gOkPos && gDotOk && gOkDiff && (gTL && gTH) }
                fun stS =>
                  runOuterRecSteps ctx steps (k + 1)
                    ((outerScaleBrackets64.drop (k + 1)).drop 1)
                    ((outerRecStepWitnesses.drop k).drop 1)
                    (if k % 2 == 0 then uePackedRows36.drop ((k + 2) / 2)
                     else (uePackedRows36.drop ((k + 2) / 2)).drop 1)
                    (if k % 2 == 0 then (uoPackedRows36.drop ((k + 1) / 2)).drop 1
                     else uoPackedRows36.drop ((k + 1) / 2)) stS) = stEnd at h2
          rw [show (if k + 1 ≤ 36 then
                let dn := ((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk) * aux2 +
                  (1 <<< 20) - 1) >>> 20
                let bt := if k + 1 == 36 then 7 * dn + 6 * st.dCurr else st.bTuran
                (dn, bt)
              else
                let bPlus := st.bTuran + 3 * rk
                let dn := (aux1 * bPlus + (1 <<< 20) - 1) >>> 20
                let bt := ((k + 2) * bPlus + k) / (k + 1)
                (dn, bt)) = (dNext, bTuran') from
              dNext_bTuran_pair_eq k st.dCurr st.dPrev st.bTuran rk aux1 aux2] at h2
          have h2 := step_strictState h2 (v := st') rfl
          have hsc_d : (outerScaleBrackets64.drop (k + 1)).drop 1 =
              outerScaleBrackets64.drop (k + 2) := by
            rw [List.drop_drop]
          have hwit_d : (outerRecStepWitnesses.drop k).drop 1 =
              outerRecStepWitnesses.drop (k + 1) := by
            rw [List.drop_drop]
          have hue_d :
              (if k % 2 == 0 then uePackedRows36.drop ((k + 2) / 2)
               else (uePackedRows36.drop ((k + 2) / 2)).drop 1) =
              uePackedRows36.drop ((k + 3) / 2) := by
            rcases Nat.mod_two_eq_zero_or_one k with hp | hp
            · have hp_b : (k % 2 == 0) = true := by simp [hp]
              rw [if_pos hp_b]; try exact congrArg (List.drop · uePackedRows36) (by omega_safe)
            · have hp_b : (k % 2 == 0) = false := by simp [hp]
              simp only [hp_b, Bool.false_eq_true, ↓reduceIte, List.drop_drop]
              try exact congrArg (List.drop · uePackedRows36) (by omega_safe)
          have huo_d :
              (if k % 2 == 0 then (uoPackedRows36.drop ((k + 1) / 2)).drop 1
               else uoPackedRows36.drop ((k + 1) / 2)) =
              uoPackedRows36.drop ((k + 2) / 2) := by
            rcases Nat.mod_two_eq_zero_or_one k with hp | hp
            · have hp_b : (k % 2 == 0) = true := by simp [hp]
              rw [if_pos hp_b, List.drop_drop]
              try exact congrArg (List.drop · uoPackedRows36) (by omega_safe)
            · have hp_b : (k % 2 == 0) = false := by simp [hp]
              simp only [hp_b, Bool.false_eq_true, ↓reduceIte]
              try exact congrArg (List.drop · uoPackedRows36) (by omega_safe)
          rwa [hsc_d, hwit_d, hue_d, huo_d] at h2
        have hst'_guard : st'.guardOk = true :=
          runOuterRecSteps_guardOk_mono_eq ctx steps (k + 1) _ _ _ _ st' stEnd hres_next hguard_end
        have hg_rec_step : gDotOk = true ∧ gOkDiff = true := by
          have hg' : (st.guardOk && gOkPos && gDotOk && gOkDiff && (gTL && gTH)) = true := hst'_guard
          simp only [Bool.and_eq_true] at hg'
          exact ⟨hg'.1.1.2, hg'.1.2⟩
        have hsym_next : runSymSlice steps (k + 1) st' = true := by
          have hs := hsym
          unfold runSymSlice at hs ⊢
          rw [mkOuterSymCtxCPS_eq] at hs ⊢
          conv at hs =>
            unfold checkOuterSymChunk
          have hs := step_strictNat hs (v := uAll) (by rw [hSF_biasL, hSF_maskL])
          have hs := step_strictBool hs (v := true) (by rw [hSF_low255L]; exact hsym_ok.1)
          have hs := step_strictNat hs (v := uPos) rfl
          have hs := step_swarCPS hs (ok := true) (s := rawPosSum)
            (by rw [hSF_spec721]; exact hsym_ok.2.1) (by rw [hSF_spec721])
          set uRev := applyRevSteps256 mkRev2048Steps256 uAll
          have hs := step_strictNat hs (v := uRev) (by rw [hSF_revSteps])
          have hnot_cond :
              ¬ ((!(true && true && decide (rawPosSum < 1 <<< 120) &&
                (if k % 2 == 0 then uRev == uAll
                 else (uAll + uRev) == stdSymCtx.twoBiasL))) = true) := by
            have hlt_b : decide (rawPosSum < 1 <<< 120) = true :=
              decide_eq_true hsym_ok.2.2.1
            have hsym_b : (if k % 2 == 0 then uRev == uAll
                else (uAll + uRev) == stdSymCtx.twoBiasL) = true := by
              rw [hSF_twoBiasL]; exact hsym_ok.2.2.2
            rw [hlt_b, hsym_b]; decide
          have hs := step_ite_false hs hnot_cond
          have hk_not : ¬ ((k == 2942) = true) := by
            rw [beq_false_of_ne hk2942]; decide
          have hs := step_ite_false hs hk_not
          rw [hwit_eta] at hs
          have hs := step_strictNat hs (v := currP) (by rw [hSF_modP, hSF_biasL, hSF_maskP])
          have hmult_eq : (if k % 2 == 1 then stdSymCtx.negDUP else stdSymCtx.dUP) = multU := by
            rw [hSF_negDUP, hSF_dUP]
          have hs := step_strictNat hs (v := rawP) (by rw [hmult_eq, hSF_maskP])
          have hs := step_strictNat hs (v := uP) (by rw [hSF_biasP, hSF_maskP])
          have hs := step_strictNat hs (v := centralU) (by rw [hSF_maskL])
          have hs := step_strictNat hs (v := uphiSh) (by rw [hSF_rHalfL, hSF_kShiftL])
          have hs := step_strictNat hs (v := uphiL) (by rw [hSF_modL, hSF_bAfterL, hSF_maskL])
          have hs := step_strictNat hs (v := combMod) (by rw [hSF_modL, hSF_maskL])
          have hs := step_strictNat hs (v := uComb) (by rw [hSF_biasL, hSF_maskL])
          have hs := step_strictNat hs (v := nxtSh) (by rw [hSF_rHalfL, hSF_kShiftL])
          have hs := step_strictNat hs (v := nxtL) (by rw [hSF_modL, hSF_bAfterL, hSF_maskL])
          have hwit_d : (outerRecStepWitnesses.drop k).drop 1 =
              outerRecStepWitnesses.drop (k + 1) := by
            rw [List.drop_drop]
          rw [hwit_d] at hs
          exact hs
        have hinv' : outerRecInvariant (k + 1) st' :=
          outerRecStep_invariant_ctx hctx k hk_lt st hinv hsym_ok hnorm_uAll sumSq'
            gOkPos gDotOk gOkDiff st'
            (mk_hst'_def ctx k st sumSq' gOkPos gDotOk gOkDiff _ invKp1 cPrev sqrtKp1Hi aux1 aux2 hwit_eta st' rfl)
            hst'_guard
        obtain ⟨errRest, herrRest_nn, herrRest_bd, hsumRest, hend⟩ :=
          ih (k + 1) (by omega_safe) st' hinv' hsym_next (by
            simpa only [show (k + 1) + 1 = k + 2 by omega_safe, show (k + 1) + 2 = k + 3 by omega_safe] using hres_next)
        refine ⟨fun i => if i = 0 then (errJ64 : ℝ) / (2 : ℝ) ^ 64 else errRest (i - 1),
          ?_, ?_, ?_, ?_⟩
        · intro i hi
          dsimp only
          split_ifs with hi0
          · positivity
          · exact herrRest_nn (i - 1) (by omega_safe)
        · intro i hi s
          dsimp only
          split_ifs with hi0
          · subst hi0; simpa using herrJ_bound hg_rec_step s
          · have hidx : k + i + 1 = (k + 1) + (i - 1) + 1 := by omega_safe
            rw [hidx]; exact herrRest_bd (i - 1) (by omega_safe) s
        · rw [Finset.sum_range_succ']
          simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
          have hsq0 : (((errJ64 : ℝ) / (2 : ℝ) ^ 64) * (2 : ℝ) ^ 64) ^ 2 =
              ((errJ64 * errJ64 : ℕ) : ℝ) := by
            push_cast; field_simp
          have hst'_sq : (st'.sumSq64 : ℝ) = (st.sumSq64 : ℝ) + ((errJ64 * errJ64 : ℕ) : ℝ) := by
            dsimp only [st', sumSq']; push_cast; rfl
          rw [hsq0] at *
          linarith [hsumRest, hst'_sq, hsq0]
        · simpa [show (k + 1) + steps = k + (steps + 1) by omega_safe] using hend


lemma runOuterRecSteps_sound {stEnd : OuterRecState} (steps k : ℕ) (hk_end : k + steps ≤ 2943)
    (st : OuterRecState) (hinv : outerRecInvariant k st)
    (hsym : runSymSlice steps k st = true)
    (hres : runOuterRecSteps mkOuterRecContext steps k
      (outerScaleBrackets64.drop (k + 1)) (outerRecStepWitnesses.drop k)
      (uePackedRows36.drop ((k + 2) / 2)) (uoPackedRows36.drop ((k + 1) / 2)) st = stEnd)
    (hguard_end : stEnd.guardOk = true) :
    ∃ errSlice : ℕ → ℝ,
      (∀ i < steps, 0 ≤ errSlice i) ∧
      (∀ i < steps, ∀ s : ℝ,
        |condHermiteProfile (k + i + 1) (outerPeriodicShift s) -
          outerApproxProfile (k + i + 1) s| ≤ errSlice i) ∧
      ((st.sumSq64 : ℝ) + ∑ i ∈ Finset.range steps, (errSlice i * (2 : ℝ) ^ 64) ^ 2 ≤
        (stEnd.sumSq64 : ℝ)) ∧
      (k + steps = 2943 ∨ outerRecInvariant (k + steps) stEnd) :=
  runOuterRecSteps_sound_ctx isStdOuterRecContext_mk steps k hk_end st hinv hsym hres hguard_end

private def outerPrefixBound (K : ℕ) (st : OuterRecState) : Prop :=
  ∃ err : ℕ → ℝ,
    (∀ j < K, 0 ≤ err j) ∧
    (∀ j < K, ∀ s : ℝ,
      |condHermiteProfile j (outerPeriodicShift s) - outerApproxProfile j s| ≤ err j) ∧
    (∑ j ∈ Finset.range K, (err j) ^ 2) ≤
      (st.sumSq64 : ℝ) / (2 : ℝ) ^ 128 +
        2 * ((outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64) *
          ((543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ)) +
        ((543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ)) ^ 2 ∧
    (K = 2944 ∨ outerRecInvariant (K - 1) st)

private lemma chainOuterSlice (steps k scIdx ueIdx uoIdx : ℕ)
    (hk_end : k + steps ≤ 2943)
    (hsc : k + 1 = scIdx) (hue : (k + 2) / 2 = ueIdx) (huo : (k + 1) / 2 = uoIdx)
    (st stNext : OuterRecState)
    (hpre : outerPrefixBound (k + 1) st)
    (hsym : runSymSlice steps k st = true)
    (hres : runOuterRecSteps mkOuterRecContext steps k
      (outerScaleBrackets64.drop scIdx) (outerRecStepWitnesses.drop k)
      (uePackedRows36.drop ueIdx) (uoPackedRows36.drop uoIdx) st = stNext)
    (hguard : stNext.guardOk = true) :
    outerPrefixBound (k + 1 + steps) stNext := by
  subst hsc; subst hue; subst huo
  rcases Nat.eq_zero_or_pos steps with rfl | hsteps
  · simp only [runOuterRecSteps] at hres; subst hres; simpa using hpre
  obtain ⟨err0, herr0_nn, herr0_bd, herr0_sq, hinv0⟩ := hpre
  have hinv : outerRecInvariant k st := by
    rcases hinv0 with h2944 | hinv
    · omega_safe
    · simpa [Nat.add_sub_cancel] using hinv
  obtain ⟨errS, herrS_nn, herrS_bd, herrS_sq, hend⟩ :=
    runOuterRecSteps_sound steps k hk_end st hinv hsym hres hguard
  refine ⟨fun j => if j < k + 1 then err0 j else errS (j - (k + 1)), ?_, ?_, ?_, ?_⟩
  · intro j hj
    dsimp only
    split_ifs with hlt
    · exact herr0_nn j hlt
    · exact herrS_nn (j - (k + 1)) (by omega_safe)
  · intro j hj s
    dsimp only
    split_ifs with hlt
    · exact herr0_bd j hlt s
    · have hj_eq : j = k + (j - (k + 1)) + 1 := by omega_safe
      conv_lhs => rw [hj_eq]
      exact herrS_bd (j - (k + 1)) (by omega_safe) s
  · rw [Finset.sum_range_add]
    have h1 : (∑ j ∈ Finset.range (k + 1),
        (if j < k + 1 then err0 j else errS (j - (k + 1))) ^ 2) =
        ∑ j ∈ Finset.range (k + 1), (err0 j) ^ 2 :=
      Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.mp hj)]
    have h2 : (∑ i ∈ Finset.range steps,
        (if k + 1 + i < k + 1 then err0 (k + 1 + i) else errS (k + 1 + i - (k + 1))) ^ 2) =
        (∑ i ∈ Finset.range steps, (errS i * (2 : ℝ) ^ 64) ^ 2) / (2 : ℝ) ^ 128 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_neg (by omega_safe), Nat.add_sub_cancel_left]
      have h128 : (2 : ℝ) ^ 128 = ((2 : ℝ) ^ 64) ^ 2 := by norm_num
      rw [h128]; field_simp
    rw [h1, h2]
    have hdiv : (st.sumSq64 : ℝ) / (2 : ℝ) ^ 128 +
        (∑ i ∈ Finset.range steps, (errS i * (2 : ℝ) ^ 64) ^ 2) / (2 : ℝ) ^ 128 ≤
        (stNext.sumSq64 : ℝ) / (2 : ℝ) ^ 128 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right herrS_sq (by positivity)
    linarith
  · rcases hend with h2943 | hinv_next
    · left; omega_safe
    · right; simpa [show k + 1 + steps - 1 = k + steps by omega_safe] using hinv_next

private lemma hp0_ok : outerPrefixBound 1 outerCheckpointState0 := by
  set tail := (543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ)
  set e0 := (outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64 + tail
  refine ⟨fun _ => e0, fun _ _ => by positivity, ?_, ?_, Or.inr ?_⟩
  · intro j hj s
    have hj0 : j = 0 := by omega_safe
    subst hj0
    exact (finalizeOuterSeedFromKummer_sound s).2.2
  · rw [Finset.range_one, Finset.sum_singleton]
    have hsq_le : ((outerCheckpointState0.sumSq64.sqrt : ℝ) ^ 2) ≤
        (outerCheckpointState0.sumSq64 : ℝ) := by
      have := Nat.sqrt_le outerCheckpointState0.sumSq64
      exact_mod_cast (by simpa [sq] using this)
    have hexp : e0 ^ 2 =
        ((outerCheckpointState0.sumSq64.sqrt : ℝ) ^ 2) / (2 : ℝ) ^ 128 +
          2 * ((outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64) * tail + tail ^ 2 := by
      dsimp only [e0]; have : (2 : ℝ) ^ 128 = ((2 : ℝ) ^ 64) ^ 2 := by norm_num
      rw [this]; ring
    rw [hexp]; dsimp only [tail]
    linarith [div_le_div_of_nonneg_right hsq_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 128)]
  · refine ⟨rfl, by decide, Or.inr (by decide), ?_, ?_⟩
    · have : (∑ i ∈ Finset.range 1441,
          (biasedLimbOuter (unbiasTwosOuter 720 outerCheckpointState0.prevL) i).natAbs) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hpz : outerCheckpointState0.prevL = 0 := rfl
        rw [hpz]
        have hunb : unbiasTwosOuter 720 0 =
            ∑ j ∈ Finset.range 1441, (2 ^ 254) * (2 ^ 256) ^ j := by
          dsimp only [unbiasTwosOuter]
          rw [Nat.zero_add, show 2 * 720 + 1 = 1441 from rfl]
          simp only [Nat.shiftLeft_eq, one_mul]
          rw [nat_and_two_pow_sub_one, repLimbMaskStrict_eq,
            repLimbMask_eq_sum 1441 256 (2 ^ 254) (by decide) (by decide),
            Nat.mod_eq_of_lt (sum_lt_pow_mul 256 1441 _ (fun _ _ => by decide))]
        rw [biasedLimbOuter, hunb, natLimb_sum_of_lt 256 1441 _ (fun _ _ => by decide) i hi]
        simp
      rw [this]; exact Nat.zero_le _
    · intro s
      refine ⟨?_, Or.inl rfl, Or.inl (by decide)⟩
      have h0 := (finalizeOuterSeedFromKummer_sound s).2.1
      dsimp only [outerSignedErr, outerWaveVal, projWave]
      simp only [Nat.zero_mod, ↓reduceIte]
      have hre : ((evalLaurentOuterC 720 (unbiasTwosOuter 720 outerCheckpointState0.currL) s -
          ((Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
            normHermite 0 (outerPeriodicShift s) : ℝ) : ℂ)).re) =
          (evalLaurentOuterC 720 (unbiasTwosOuter 720 outerCheckpointState0.currL) s).re -
            Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              normHermite 0 (outerPeriodicShift s) := by
        rw [Complex.sub_re, Complex.ofReal_re]
      rw [← hre, Complex.ofReal_mul]
      exact (Complex.abs_re_le_norm _).trans h0

private lemma hsqrt0_le_ok : (outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64 ≤ 1 / 10 ^ 7 := by
  have hraw0 : outerCheckpointState0.sumSq64 ≤ 10 ^ 12 * 10 ^ 12 := by decide
  have hsq0 : outerCheckpointState0.sumSq64.sqrt ≤ 10 ^ 12 := by
    have hle := Nat.sqrt_le_sqrt hraw0
    rwa [Nat.sqrt_eq] at hle
  have h1 : (outerCheckpointState0.sumSq64.sqrt : ℝ) ≤ (10 ^ 12 : ℝ) := by exact_mod_cast hsq0
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show (10 ^ 12 : ℝ) * 10 ^ 7 ≤ 1 * (2 : ℝ) ^ 64 by norm_num]

private lemma ckpt184_guard : outerCheckpointState184.guardOk = true := rfl
private lemma ckpt368_guard : outerCheckpointState368.guardOk = true := rfl
private lemma ckpt552_guard : outerCheckpointState552.guardOk = true := rfl
private lemma ckpt735_guard : outerCheckpointState735.guardOk = true := rfl
private lemma ckpt919_guard : outerCheckpointState919.guardOk = true := rfl
private lemma ckpt1103_guard : outerCheckpointState1103.guardOk = true := rfl
private lemma ckpt1287_guard : outerCheckpointState1287.guardOk = true := rfl
private lemma ckpt1471_guard : outerCheckpointState1471.guardOk = true := rfl
private lemma ckpt1655_guard : outerCheckpointState1655.guardOk = true := rfl
private lemma ckpt1839_guard : outerCheckpointState1839.guardOk = true := rfl
private lemma ckpt2023_guard : outerCheckpointState2023.guardOk = true := rfl
private lemma ckpt2207_guard : outerCheckpointState2207.guardOk = true := rfl
private lemma ckpt2391_guard : outerCheckpointState2391.guardOk = true := rfl
private lemma ckpt2575_guard : outerCheckpointState2575.guardOk = true := rfl
private lemma ckpt2759_guard : outerCheckpointState2759.guardOk = true := rfl

private lemma unwrap_strictOuterEq {f : OuterRecContext → OuterRecState} {target : OuterRecState}
    (h : withStrictOuterRecContext mkOuterRecContext (fun ctx => f ctx == target) = true) :
    f mkOuterRecContext = target := by
  rw [withStrictOuterRecContext_eq] at h
  exact beq_iff_eq.mp h

private lemma unwrap_strictOuterFinal {f : OuterRecContext → OuterRecState}
    (h : withStrictOuterRecContext mkOuterRecContext
      (fun ctx => (f ctx).guardOk && ((f ctx).sumSq64 * 10000000000000000 <= 783 * (1 <<< 128))) = true) :
    ∃ sEnd, f mkOuterRecContext = sEnd ∧
      sEnd.guardOk = true ∧
      sEnd.sumSq64 * 10000000000000000 ≤ 783 * (1 <<< 128) := by
  rw [withStrictOuterRecContext_eq] at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
  exact ⟨_, rfl, h1, decide_eq_true_eq.mp h2⟩

attribute [local irreducible]
  runOuterRecSteps runSymSlice
  outerCheckpointState0 outerCheckpointState184 outerCheckpointState368
  outerCheckpointState552 outerCheckpointState735 outerCheckpointState919
  outerCheckpointState1103 outerCheckpointState1287 outerCheckpointState1471
  outerCheckpointState1655 outerCheckpointState1839 outerCheckpointState2023
  outerCheckpointState2207 outerCheckpointState2391 outerCheckpointState2575
  outerCheckpointState2759

private lemma hp4_ok : outerPrefixBound 736 outerCheckpointState735 := by
  have hbase0 : runOuterRecSteps mkOuterRecContext 184 0 (outerScaleBrackets64.drop 1)
      (outerRecStepWitnesses.drop 0) (uePackedRows36.drop 1) (uoPackedRows36.drop 0)
      outerCheckpointState0 = outerCheckpointState184 := by
    simp only [List.drop_zero]
    exact unwrap_strictOuterEq outerFundamentalBase_ok
  have hp1 : outerPrefixBound 185 outerCheckpointState184 :=
    chainOuterSlice 184 0 1 1 0 (by decide) rfl rfl rfl _ _ hp0_ok outerSymFundamentalBase_ok
      hbase0 ckpt184_guard
  have hp2 : outerPrefixBound 369 outerCheckpointState368 :=
    chainOuterSlice 184 184 185 93 92 (by decide) rfl rfl rfl _ _ hp1 outerSymFundamentalLowerMid_ok
      (unwrap_strictOuterEq outerFundamentalLowerMid_ok) ckpt368_guard
  have hp3 : outerPrefixBound 553 outerCheckpointState552 :=
    chainOuterSlice 184 368 369 185 184 (by decide) rfl rfl rfl _ _ hp2 outerSymFundamentalUpperMid_ok
      (unwrap_strictOuterEq outerFundamentalUpperMid_ok) ckpt552_guard
  exact chainOuterSlice 183 552 553 277 276 (by decide) rfl rfl rfl _ _ hp3 outerSymFundamentalTop_ok
    (unwrap_strictOuterEq outerFundamentalTop_ok) ckpt735_guard

private lemma hp8_ok : outerPrefixBound 1472 outerCheckpointState1471 := by
  have hp5 : outerPrefixBound 920 outerCheckpointState919 :=
    chainOuterSlice 184 735 736 368 368 (by decide) rfl rfl rfl _ _ hp4_ok outerSymLowDegreeBase_ok
      (unwrap_strictOuterEq outerLowDegreeBase_ok) ckpt919_guard
  have hp6 : outerPrefixBound 1104 outerCheckpointState1103 :=
    chainOuterSlice 184 919 920 460 460 (by decide) rfl rfl rfl _ _ hp5 outerSymLowDegreeLowerMid_ok
      (unwrap_strictOuterEq outerLowDegreeLowerMid_ok) ckpt1103_guard
  have hp7 : outerPrefixBound 1288 outerCheckpointState1287 :=
    chainOuterSlice 184 1103 1104 552 552 (by decide) rfl rfl rfl _ _ hp6 outerSymLowDegreeUpperMid_ok
      (unwrap_strictOuterEq outerLowDegreeUpperMid_ok) ckpt1287_guard
  exact chainOuterSlice 184 1287 1288 644 644 (by decide) rfl rfl rfl _ _ hp7 outerSymLowDegreeTop_ok
    (unwrap_strictOuterEq outerLowDegreeTop_ok) ckpt1471_guard

private lemma hp12_ok : outerPrefixBound 2208 outerCheckpointState2207 := by
  have hp9 : outerPrefixBound 1656 outerCheckpointState1655 :=
    chainOuterSlice 184 1471 1472 736 736 (by decide) rfl rfl rfl _ _ hp8_ok outerSymTransitionBase_ok
      (unwrap_strictOuterEq outerTransitionBase_ok) ckpt1655_guard
  have hp10 : outerPrefixBound 1840 outerCheckpointState1839 :=
    chainOuterSlice 184 1655 1656 828 828 (by decide) rfl rfl rfl _ _ hp9 outerSymTransitionLowerMid_ok
      (unwrap_strictOuterEq outerTransitionLowerMid_ok) ckpt1839_guard
  have hp11 : outerPrefixBound 2024 outerCheckpointState2023 :=
    chainOuterSlice 184 1839 1840 920 920 (by decide) rfl rfl rfl _ _ hp10 outerSymTransitionUpperMid_ok
      (unwrap_strictOuterEq outerTransitionUpperMid_ok) ckpt2023_guard
  exact chainOuterSlice 184 2023 2024 1012 1012 (by decide) rfl rfl rfl _ _ hp11 outerSymTransitionTop_ok
    (unwrap_strictOuterEq outerTransitionTop_ok) ckpt2207_guard

private lemma hp15_ok : outerPrefixBound 2760 outerCheckpointState2759 := by
  have hp13 : outerPrefixBound 2392 outerCheckpointState2391 :=
    chainOuterSlice 184 2207 2208 1104 1104 (by decide) rfl rfl rfl _ _ hp12_ok outerSymHighDegreeBase_ok
      (unwrap_strictOuterEq outerHighDegreeBase_ok) ckpt2391_guard
  have hp14 : outerPrefixBound 2576 outerCheckpointState2575 :=
    chainOuterSlice 184 2391 2392 1196 1196 (by decide) rfl rfl rfl _ _ hp13 outerSymHighDegreeLowerMid_ok
      (unwrap_strictOuterEq outerHighDegreeLowerMid_ok) ckpt2575_guard
  exact chainOuterSlice 184 2575 2576 1288 1288 (by decide) rfl rfl rfl _ _ hp14 outerSymHighDegreeUpperMid_ok
    (unwrap_strictOuterEq outerHighDegreeUpperMid_ok) ckpt2759_guard

theorem exists_outerProfile_err_sq_le :
    ∃ err : ℕ → ℝ,
      (∀ j < 2944, 0 ≤ err j) ∧
      (∀ j < 2944, ∀ s : ℝ, |condHermiteProfile j (outerPeriodicShift s) - outerApproxProfile j s| ≤ err j) ∧
      (∑ j ∈ Finset.range 2944, (err j) ^ 2) ≤ (28 / 100000000 : ℝ) ^ 2 := by
  obtain ⟨sEnd, hsEnd_eq, hfin1, hfin2⟩ := unwrap_strictOuterFinal outerHighDegreeFinalTight_ok
  have hp16 : outerPrefixBound 2944 sEnd :=
    chainOuterSlice 184 2759 2760 1380 1380 (by decide) rfl rfl rfl _ sEnd hp15_ok
      outerSymHighDegreeFinal_ok hsEnd_eq hfin1
  obtain ⟨err, herr_nn, herr_bd, herr_sq, _⟩ := hp16
  refine ⟨err, herr_nn, herr_bd, herr_sq.trans ?_⟩
  have hsum_783 : (sEnd.sumSq64 : ℝ) / (2 : ℝ) ^ 128 ≤ 783 / 10000000000000000 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hfin2' : sEnd.sumSq64 * 10000000000000000 ≤ 783 * 2 ^ 128 := by
      simpa only [Nat.shiftLeft_eq, one_mul] using hfin2
    have hnat : (sEnd.sumSq64 : ℝ) * 10000000000000000 ≤ 783 * (2 : ℝ) ^ 128 := by
      exact_mod_cast hfin2'
    linarith
  have htail_le : (543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ) ≤ 1 / 10 ^ 11 := by
    have hnat : (543 : ℕ) ^ 122 * 10 ^ 11 ≤ 100 ^ 122 * oddDoubleFac 60 := by decide +kernel
    have hodf_pos : (0 : ℝ) < (oddDoubleFac 60 : ℝ) := by
      have : 0 < oddDoubleFac 60 := by decide
      exact_mod_cast this
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hnat
  have hextra :
      2 * ((outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64) *
        ((543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ)) +
      ((543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ)) ^ 2 ≤
      1 / 10000000000000000 := by
    have h1 : 2 * ((outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64) *
        ((543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ)) ≤
        2 * (1 / 10 ^ 7 : ℝ) * (1 / 10 ^ 11 : ℝ) := by
      have := mul_le_mul hsqrt0_le_ok htail_le (by positivity) (by positivity)
      linarith
    have h2 : ((543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ)) ^ 2 ≤ (1 / 10 ^ 11 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htail_le 2
    linarith [show (2 * (1 / 10 ^ 7 : ℝ) * (1 / 10 ^ 11 : ℝ) + (1 / 10 ^ 11 : ℝ) ^ 2) ≤
      1 / 10000000000000000 by norm_num]
  linarith [show (783 / 10000000000000000 : ℝ) + 1 / 10000000000000000 =
    (28 / 100000000 : ℝ) ^ 2 by norm_num]


end

end TruthMines.RealGrothendieckConstant
