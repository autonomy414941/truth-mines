import Lean
import TruthMines.RealGrothendieckConstant.HeadContractionSuperRankCore

/-!
# Primitive-Reduction Equivalence Lemmas for `HeadContractionSuperRankCore`
-/

set_option maxRecDepth 200000

namespace TruthMines.RealGrothendieckConstant

/-! ## Equivalence Proof Between `computeMiniBandSuperRank` and `computeMiniBandAll128` -/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

theorem natRec_const_lit {α : Type} (e : Nat) (k : Nat → α) :
    @Nat.rec (fun _ => α) (k 0) (fun p _ => k (Nat.succ p)) e = k e := by
  cases e <;> rfl

private theorem natCases_const_lit {α : Type} (e : Nat) (k : Nat → α) :
    @Nat.casesOn (fun _ => α) e (k 0) (fun p => k (Nat.succ p)) = k e := by
  cases e <;> rfl

theorem natRec_const_zero {α : Type} (e : Nat) (k : Nat → α) :
    @Nat.rec (fun _ => α) (k Nat.zero) (fun p _ => k (Nat.succ p)) e = k e := by
  cases e <;> rfl

theorem letPrimNat_eval {α : Type} (e : Nat) (k : Nat → α) :
    Nat.casesOn e (k Nat.zero) (fun p => k (Nat.succ p)) = k e := by
  cases e <;> rfl

theorem letStrict_eval {α : Type} (e : Nat) (k : Nat → α) :
    Nat.casesOn e (k 0) (fun p => k (Nat.succ p)) = k e := by
  cases e <;> rfl

theorem boolRec_const {α : Type} (b : Bool) (k : Bool → α) :
    @Bool.rec (fun _ => α) (k false) (k true) b = k b := by
  cases b <;> rfl

theorem letPrimBool_eval {α : Type} (b : Bool) (k : Bool → α) :
    Bool.casesOn b (k false) (k true) = k b := by
  cases b <;> rfl

open Lean Meta Elab Tactic in
private def matchStrictLetPre (e : Expr) : Option (Expr × Expr) :=
  match e with
  | Expr.letE _ _ kVal body _ =>
    let fn := body.getAppFn
    let args := body.getAppArgs
    if args.size != 4 then none
    else if fn.isConstOf ``Nat.casesOn then
      let motive := args[0]!
      let target := args[1]!
      let zBranch := args[2]!
      let sBranch := args[3]!
      if motive.hasLooseBVars || target.hasLooseBVars then none
      else match motive, zBranch, sBranch with
      | Expr.lam _ _ α _, Expr.app (Expr.bvar 0) zArg, Expr.lam _ _ (Expr.app (Expr.bvar 1) (Expr.app succFn (Expr.bvar 0))) _ =>
        if α.hasLooseBVars || !succFn.isConstOf ``Nat.succ then none
        else if zArg.isConstOf ``Nat.zero then
          some (kVal.beta #[target], mkApp3 (mkConst ``letPrimNat_eval) α target kVal)
        else if zArg.nat? == some 0 || zArg.rawNatLit? == some 0 then
          some (kVal.beta #[target], mkApp3 (mkConst ``letStrict_eval) α target kVal)
        else none
      | _, _, _ => none
    else if fn.isConstOf ``Nat.rec then
      let motive := args[0]!
      let zBranch := args[1]!
      let sBranch := args[2]!
      let target := args[3]!
      if motive.hasLooseBVars || target.hasLooseBVars then none
      else match motive, zBranch, sBranch with
      | Expr.lam _ _ α _, Expr.app (Expr.bvar 0) zArg, Expr.lam _ _ (Expr.lam _ _ (Expr.app (Expr.bvar 2) (Expr.app succFn (Expr.bvar 1))) _) _ =>
        if α.hasLooseBVars || !succFn.isConstOf ``Nat.succ then none
        else if zArg.isConstOf ``Nat.zero then
          some (kVal.beta #[target], mkApp3 (mkConst ``natRec_const_zero) α target kVal)
        else if zArg.nat? == some 0 || zArg.rawNatLit? == some 0 then
          some (kVal.beta #[target], mkApp3 (mkConst ``natRec_const_lit) α target kVal)
        else none
      | _, _, _ => none
    else if fn.isConstOf ``Bool.casesOn then
      let motive := args[0]!
      let target := args[1]!
      let fBranch := args[2]!
      let tBranch := args[3]!
      if motive.hasLooseBVars || target.hasLooseBVars then none
      else match motive, fBranch, tBranch with
      | Expr.lam _ _ α _, Expr.app (Expr.bvar 0) fArg, Expr.app (Expr.bvar 0) tArg =>
        if α.hasLooseBVars || !fArg.isConstOf ``Bool.false || !tArg.isConstOf ``Bool.true then none
        else some (kVal.beta #[target], mkApp3 (mkConst ``letPrimBool_eval) α target kVal)
      | _, _, _ => none
    else if fn.isConstOf ``Bool.rec then
      let motive := args[0]!
      let fBranch := args[1]!
      let tBranch := args[2]!
      let target := args[3]!
      if motive.hasLooseBVars || target.hasLooseBVars then none
      else match motive, fBranch, tBranch with
      | Expr.lam _ _ α _, Expr.app (Expr.bvar 0) fArg, Expr.app (Expr.bvar 0) tArg =>
        if α.hasLooseBVars || !fArg.isConstOf ``Bool.false || !tArg.isConstOf ``Bool.true then none
        else some (kVal.beta #[target], mkApp3 (mkConst ``boolRec_const) α target kVal)
      | _, _, _ => none
    else none
  | _ => none

open Lean Meta Elab Tactic in
elab "elim_nat_strict" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let ctx ← Simp.mkContext (config := { zeta := false, beta := true, zetaDelta := false, iota := false, proj := false, eta := false })
  let res ← Simp.main tgt ctx (methods := {
    pre := fun e => do
      if let some (rhs, prf) := matchStrictLetPre e then
        return .visit { expr := rhs, proof? := some prf }
      if let Expr.letE _ _ val body _ := e then
        return .visit { expr := body.instantiate1 val }
      return .continue
    post := fun e => do
      let fn := e.getAppFn
      if fn.isConstOf ``Nat.rec then
        let args := e.getAppArgs
        if args.size == 4 then
          let motive := args[0]!
          let zVal := args[1]!
          let stepFn := args[2]!
          let target := args[3]!
          if let Expr.lam _ _ body _ := motive then
            if !body.hasLooseBVars then
              let α := body
              let kFn? : Option Expr ← lambdaTelescope stepFn fun xs bodyInst => do
                if xs.size != 2 then return none
                let pFVar := xs[0]!
                let ihFVar := xs[1]!
                if bodyInst.containsFVar ihFVar.fvarId! then return none
                withLocalDeclD `xVal (mkConst ``Nat) fun xFVar => do
                  let succP := mkApp (mkConst ``Nat.succ) pFVar
                  let replaced ← kabstract bodyInst succP
                  if replaced.containsFVar pFVar.fvarId! then return none
                  let kBody := replaced.instantiate1 xFVar
                  some <$> mkLambdaFVars #[xFVar] kBody
              if let some kFn := kFn? then
                let kZero := kFn.beta #[mkNatLit 0]
                if (← isDefEq zVal kZero) then
                  let rhs := kFn.beta #[target]
                  return .visit { expr := rhs, proof? := some (mkApp3 (mkConst ``natRec_const_lit) α target kFn) }
      if fn.isConstOf ``Nat.casesOn then
        let args := e.getAppArgs
        if args.size == 4 then
          let motive := args[0]!
          let target := args[1]!
          let zVal := args[2]!
          let stepFn := args[3]!
          if let Expr.lam _ _ body _ := motive then
            if !body.hasLooseBVars then
              let α := body
              let kFn? : Option Expr ← lambdaTelescope stepFn fun xs bodyInst => do
                if xs.size != 1 then return none
                let pFVar := xs[0]!
                withLocalDeclD `xVal (mkConst ``Nat) fun xFVar => do
                  let succP := mkApp (mkConst ``Nat.succ) pFVar
                  let replaced ← kabstract bodyInst succP
                  if replaced.containsFVar pFVar.fvarId! then return none
                  let kBody := replaced.instantiate1 xFVar
                  some <$> mkLambdaFVars #[xFVar] kBody
              if let some kFn := kFn? then
                let kZero := kFn.beta #[mkNatLit 0]
                if (← isDefEq zVal kZero) then
                  let rhs := kFn.beta #[target]
                  return .visit { expr := rhs, proof? := some (mkApp3 (mkConst ``letStrict_eval) α target kFn) }
      return .continue
  })
  let finalGoal ← applySimpResultToTarget goal tgt res.1
  replaceMainGoal [finalGoal]

theorem prim_add (a b : Nat) : Nat.add a b = a + b := rfl
theorem prim_sub (a b : Nat) : Nat.sub a b = a - b := rfl
theorem prim_mul (a b : Nat) : Nat.mul a b = a * b := rfl
theorem prim_land (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem prim_lor (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem prim_shl (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
theorem prim_shr (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
theorem prim_beq (a b : Nat) : Nat.beq a b = (a == b) := rfl
theorem prim_zero : Nat.zero = 0 := rfl

private theorem repLimbPrimAux_eq (fuel n stepW cur : Nat) :
    repLimbPrimAux fuel n stepW cur = repLimbMaskStrictAux fuel n stepW cur := by
  induction fuel generalizing n stepW cur with
  | zero => rfl
  | succ fuel ih =>
      unfold repLimbPrimAux repLimbMaskStrictAux
      elim_nat_strict
      simp only [withStrictNat_eq, prim_beq, prim_land, prim_lor, prim_shl, prim_shr,
                 prim_mul, prim_zero, ih]
      cases (n == 0)
      · dsimp only [Bool.casesOn]
        cases ((n &&& 1) == 1) <;> rfl
      · rfl

theorem repLimbPrim_eq (count w val : Nat) :
    repLimbPrim count w val = repLimbMaskStrict count w val :=
  repLimbPrimAux_eq 16 count w val

private theorem mkExpandStepsPrim_go_eq (depth wLo wHi rem : Nat) :
    mkExpandStepsPrim.go depth wLo wHi rem = mkExpandStrideSteps.go depth wLo wHi rem := by
  induction rem with
  | zero => rfl
  | succ rem ih =>
      unfold mkExpandStepsPrim.go mkExpandStrideSteps.go
      elim_nat_strict
      simp only [withStrictNat_eq, repLimbPrim_eq, prim_add, prim_sub, prim_mul, prim_shl,
                 prim_zero, ih]

theorem mkExpandStepsPrim_eq (depth wLo wHi : Nat) :
    mkExpandStepsPrim depth wLo wHi = mkExpandStrideSteps depth wLo wHi :=
  mkExpandStepsPrim_go_eq depth wLo wHi depth

theorem applyStepsPrim_eq (steps : List (Nat × Nat × Nat)) (u : Nat) :
    applyStepsPrim steps u = applyStrideSteps steps u := by
  induction steps generalizing u with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨comb, rShift, lShift⟩
      unfold applyStepsPrim applyStrideSteps
      elim_nat_strict
      simp only [withStrictNat_eq, prim_add, prim_land, prim_shl, prim_shr, prim_zero]
      exact ih _

theorem mkCtxPrimCPS_eq {α : Type} (k : MiniBandCtx128 → α) :
    mkCtxPrimCPS k = mkMiniBandCtx128CPS k :=
  rfl

private theorem unpackOctetPrimCPS_eq {α : Type} (maskSlot uIn : Nat) (k : Weight8 → Nat → α) :
    unpackOctetPrimCPS maskSlot uIn k = unpackWeight8CPS maskSlot uIn k := by
  delta unpackOctetPrimCPS unpackWeight8CPS
  elim_nat_strict
  simp only [prim_add, prim_sub, prim_land, prim_shl, prim_shr, prim_zero]

theorem unpackFullPrimCPS_eq {α : Type} (packed : Nat) (k : Weight104 → α) :
    unpackFullPrimCPS packed k = unpackWeight104CPS packed k := by
  unfold unpackFullPrimCPS unpackWeight104CPS
  dsimp only
  simp only [prim_sub, prim_shl, unpackOctetPrimCPS_eq]

private theorem letPrimNat_congr {α : Type} (e1 e2 : Nat) (k1 k2 : Nat → α)
    (he : e1 = e2) (hk : ∀ x, k1 x = k2 x) :
    @Nat.casesOn (fun _ => α) e1 (k1 Nat.zero) (fun p => k1 (Nat.succ p)) =
      @Nat.casesOn (fun _ => α) e2 (k2 0) (fun p => k2 (Nat.succ p)) := by
  cases e1
  · subst he; exact hk 0
  · subst he; exact hk _

open Lean Meta Elab Tactic in
private partial def stepNoZeta (e : Expr) : MetaM Expr :=
  withConfig (fun cfg => { cfg with zeta := false, zetaDelta := false }) do
    let e := e.headBeta
    if e.isLet then return e
    let fn := e.getAppFn
    if let Expr.const nm us := fn then
      let isMatchAux := match nm with | .str _ s => s.startsWith "match_" | _ => false
      if isMatchAux then
        if let some ci := (← getEnv).find? nm then
          if ci.hasValue then
            let val := ci.instantiateValueLevelParams! us
            return ← stepNoZeta (val.beta e.getAppArgs)
    let e' ← whnfCore e
    if e' != e then stepNoZeta e' else return e'

open Lean Meta Elab Tactic in
private partial def buildWeightCongr (lhs rhs : Expr) : MetaM Expr := do
  let lhs ← stepNoZeta lhs
  let rhs ← stepNoZeta rhs
  match lhs, rhs with
  | Expr.letE _ _ v1 b1 _, Expr.letE _ _ v2 b2 _ =>
    let fn1 := b1.getAppFn
    let args1 := b1.getAppArgs
    let fn2 := b2.getAppFn
    let args2 := b2.getAppArgs
    if fn1.isConstOf ``Nat.casesOn && args1.size == 4 && fn2.isConstOf ``Nat.casesOn && args2.size == 4 then
      let α ← match args1[0]! with | Expr.lam _ _ dom _ => pure dom | _ => throwError "bad motive"
      let e1 := args1[1]!
      let e2 := args2[1]!
      let k1 := v1
      let k2 := v2
      let he ← mkEqRefl e1
      let hk ← withLocalDeclD `x (mkConst ``Nat) fun x => do
        let sub ← buildWeightCongr (k1.beta #[x]) (k2.beta #[x])
        mkLambdaFVars #[x] sub
      return mkApp7 (mkConst ``letPrimNat_congr) α e1 e2 k1 k2 he hk
    else
      buildWeightCongr (b1.instantiate1 v1) (b2.instantiate1 v2)
  | _, _ =>
    mkEqRefl lhs

open Lean Meta Elab Tactic in
elab "prove_prim104_eq" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := tgt.eq? | throwError "not eq"
  let prf ← buildWeightCongr lhs rhs
  goal.assign prf

theorem shrVecPrim_eq (mK bK keepK addK : Nat) (v : Vec104) :
    shrVecPrim mK bK keepK addK v = shr32Vec128 mK bK keepK addK v := by
  rcases v with ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
  delta shrVecPrim shr32Vec128
  prove_prim104_eq

private theorem maskVecPrim_eq (mKeep : Nat) (v : Vec104) :
    maskVecPrim mKeep v = maskVec128 mKeep v := by
  rcases v with ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
  delta maskVecPrim maskVec128
  prove_prim104_eq

theorem dotWeightPrim_eq (u v : Weight104) :
    dotWeightPrim u v = dotWeight104Shr10 u v := by
  rcases u with ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
  rcases v with ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
  delta dotWeightPrim dotWeight104Shr10
  prove_prim104_eq

theorem strictRevRowsPrim_eq {β : Type} (xs acc : List RowResult128) (k : List RowResult128 → β) :
    strictRevRowsPrim xs acc k = strictRevRowRes128 xs acc k := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (x :: acc)

theorem maskRowsPrim_eq {β : Type} (mKeep : Nat) (rs acc : List RowResult128)
    (k : List RowResult128 → β) :
    maskRowsPrim mKeep rs acc k = maskRowResults128 mKeep rs acc k := by
  induction rs generalizing acc with
  | nil => exact strictRevRowsPrim_eq acc [] k
  | cons r rs ih =>
      rcases r with ⟨veW, voW, tE, tO⟩
      unfold maskRowsPrim maskRowResults128
      rw [maskVecPrim_eq, maskVecPrim_eq]
      cases maskVec128 mKeep tE
      cases maskVec128 mKeep tO
      exact ih _

theorem bitSliceQuadPrim_eq (ms : List (Nat × Nat × Nat × Nat)) (hVal acc : Nat) :
    bitSliceQuadPrim ms hVal acc = bitSlice4Strict ms hVal acc := by
  induction ms generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨mHi, mUp, mLo, mBase⟩
      unfold bitSliceQuadPrim bitSlice4Strict
      elim_nat_strict
      simp only [prim_add, prim_land, prim_shl, prim_zero]
      rw [← Nat.add_assoc]
      exact ih _

private theorem extractMasksPrimCPS_go_eq {α : Type} (mkP mkS : Nat → Nat)
    (hm : ∀ b, mkP b = mkS b) (j : Nat)
    (acc : List (Nat × Nat × Nat × Nat)) (kf : List (Nat × Nat × Nat × Nat) → α) :
    extractMasksPrimCPS.go mkP j acc kf =
      extractBitMasks128CPS.go mkS j acc kf := by
  induction j generalizing acc with
  | zero => rfl
  | succ j ih =>
      unfold extractMasksPrimCPS.go extractBitMasks128CPS.go
      elim_nat_strict
      simp only [prim_sub, prim_mul, prim_add, prim_zero, hm]
      exact ih _

theorem extractMasksPrimCPS_eq {α : Type} (oneLimb limbMask uVal : Nat)
    (k : Nat → Nat → List (Nat × Nat × Nat × Nat) → α) :
    extractMasksPrimCPS oneLimb limbMask uVal k =
      extractBitMasks128CPS oneLimb limbMask uVal k := by
  unfold extractMasksPrimCPS extractBitMasks128CPS
  elim_nat_strict
  simp only [prim_mul, prim_land, prim_shr, prim_zero]
  exact extractMasksPrimCPS_go_eq _ _ (fun _ => rfl) 8 [] _

/-! ### Monus Signed-Slot Arithmetic & Octet Decomposition -/

def mkSlotSign (bHalf mSlot u sh : Nat) : Bool :=
  Nat.ble ((Nat.land (Nat.shiftRight u sh) mSlot) + 1) bHalf

def mkSlotMag (bHalf mSlot u sh : Nat) : Nat :=
  let v := Nat.land (Nat.shiftRight u sh) mSlot
  Bool.casesOn (Nat.ble (v + 1) bHalf) (v - bHalf) (bHalf - v)

def mkOctetAtShift (u base : Nat) : Weight8 :=
  let bHalf := 1 <<< 35
  let mSlot := (1 <<< 36) - 1
  .mk (mkSlotSign bHalf mSlot u base) (mkSlotMag bHalf mSlot u base)
      (mkSlotSign bHalf mSlot u (base + 36)) (mkSlotMag bHalf mSlot u (base + 36))
      (mkSlotSign bHalf mSlot u (base + 72)) (mkSlotMag bHalf mSlot u (base + 72))
      (mkSlotSign bHalf mSlot u (base + 108)) (mkSlotMag bHalf mSlot u (base + 108))
      (mkSlotSign bHalf mSlot u (base + 144)) (mkSlotMag bHalf mSlot u (base + 144))
      (mkSlotSign bHalf mSlot u (base + 180)) (mkSlotMag bHalf mSlot u (base + 180))
      (mkSlotSign bHalf mSlot u (base + 216)) (mkSlotMag bHalf mSlot u (base + 216))
      (mkSlotSign bHalf mSlot u (base + 252)) (mkSlotMag bHalf mSlot u (base + 252))

private theorem shiftRight_step (u a b : Nat) :
    (u >>> a) >>> b = u >>> (a + b) :=
  (Nat.shiftRight_add u a b).symm

private theorem unpackOctet_at_shift {α : Type} (u base : Nat) (k : Weight8 → Nat → α) :
    unpackWeight8CPS ((1 <<< 36) - 1) (u >>> base) k =
      k (mkOctetAtShift u base) (u >>> (base + 288)) := by
  unfold unpackWeight8CPS mkOctetAtShift mkSlotSign mkSlotMag
  elim_nat_strict
  simp only [prim_land, prim_shr]
  have hB : ((u >>> base) >>> 36) = u >>> (base + 36) := shiftRight_step u base 36
  have hC : ((u >>> (base + 36)) >>> 36) = u >>> (base + 72) := by
    rw [shiftRight_step, Nat.add_assoc]
  have hD : ((u >>> (base + 72)) >>> 36) = u >>> (base + 108) := by
    rw [shiftRight_step, Nat.add_assoc]
  have hE : ((u >>> (base + 108)) >>> 36) = u >>> (base + 144) := by
    rw [shiftRight_step, Nat.add_assoc]
  have hF : ((u >>> (base + 144)) >>> 36) = u >>> (base + 180) := by
    rw [shiftRight_step, Nat.add_assoc]
  have hG : ((u >>> (base + 180)) >>> 36) = u >>> (base + 216) := by
    rw [shiftRight_step, Nat.add_assoc]
  have hH : ((u >>> (base + 216)) >>> 36) = u >>> (base + 252) := by
    rw [shiftRight_step, Nat.add_assoc]
  have hN : ((u >>> (base + 252)) >>> 36) = u >>> (base + 288) := by
    rw [shiftRight_step, Nat.add_assoc]
  rw [hB, hC, hD, hE, hF, hG, hH, hN]

def mkWeightAtShifts (u : Nat) : Weight104 :=
  .mk (mkOctetAtShift u 0) (mkOctetAtShift u 288) (mkOctetAtShift u 576)
      (mkOctetAtShift u 864) (mkOctetAtShift u 1152) (mkOctetAtShift u 1440)
      (mkOctetAtShift u 1728) (mkOctetAtShift u 2016) (mkOctetAtShift u 2304)
      (mkOctetAtShift u 2592) (mkOctetAtShift u 2880) (mkOctetAtShift u 3168)
      (mkOctetAtShift u 3456)

theorem unpackFull_spec {α : Type} (packed : Nat) (k : Weight104 → α) :
    unpackWeight104CPS packed k = k (mkWeightAtShifts packed) := by
  unfold unpackWeight104CPS mkWeightAtShifts
  dsimp only
  have hZero : @unpackWeight8CPS α ((1 <<< 36) - 1) packed =
      @unpackWeight8CPS α ((1 <<< 36) - 1) (packed >>> 0) := by
    rw [Nat.shiftRight_zero]
  rw [hZero, unpackOctet_at_shift, unpackOctet_at_shift, unpackOctet_at_shift,
      unpackOctet_at_shift, unpackOctet_at_shift, unpackOctet_at_shift,
      unpackOctet_at_shift, unpackOctet_at_shift, unpackOctet_at_shift,
      unpackOctet_at_shift, unpackOctet_at_shift, unpackOctet_at_shift,
      unpackOctet_at_shift]

def stepSignedVal (s : Bool) (m x acc : Nat) : Nat :=
  Nat.casesOn m acc (fun _ => Bool.casesOn s (acc + m * x) (acc - m * x))

private theorem stepSignedVal_slot_eq (bHalf mSlot u sh x acc : Nat) :
    stepSignedVal (mkSlotSign bHalf mSlot u sh) (mkSlotMag bHalf mSlot u sh) x acc =
      (acc + (Nat.sub (Nat.land (Nat.shiftRight u sh) mSlot) bHalf) * x) -
        (Nat.sub bHalf (Nat.land (Nat.shiftRight u sh) mSlot)) * x := by
  unfold stepSignedVal mkSlotSign mkSlotMag
  dsimp only
  generalize Nat.land (Nat.shiftRight u sh) mSlot = v
  cases hble : Nat.ble (v + 1) bHalf
  · have hge : bHalf ≤ v := by
      have hnot : ¬(v + 1 ≤ bHalf) := by
        intro hle
        have ht : Nat.ble (v + 1) bHalf = true := Nat.ble_eq.mpr hle
        rw [hble] at ht; cases ht
      omega
    have hsubZero : Nat.sub bHalf v = 0 := Nat.sub_eq_zero_of_le hge
    dsimp only [Bool.casesOn]
    rw [hsubZero, Nat.zero_mul, Nat.sub_zero]
    simp only [prim_sub]
    cases hdiff : v - bHalf with
    | zero => simp
    | succ d => rfl
  · have hlt : v + 1 ≤ bHalf := Nat.ble_eq.mp hble
    have hsubZero : Nat.sub v bHalf = 0 := Nat.sub_eq_zero_of_le (by omega)
    have hpos : ∃ d, bHalf - v = Nat.succ d := ⟨bHalf - v - 1, by omega⟩
    rcases hpos with ⟨d, hd⟩
    dsimp only [Bool.casesOn]
    rw [hsubZero, Nat.zero_mul, Nat.add_zero]
    simp only [prim_sub, hd]

private theorem negSlot_mul_le (bHalf slot x cap : Nat) (hx : x ≤ cap) :
    (Nat.sub bHalf slot) * x ≤ bHalf * cap :=
  Nat.mul_le_mul (Nat.sub_le bHalf slot) hx

private theorem add_sub_chain_two (acc pA nA pB nB : Nat) (h : nA + nB ≤ acc) :
    (((acc + pA) - nA) + pB) - nB = (acc + (pA + pB)) - (nA + nB) := by
  have h1 : nA ≤ acc + pA := Nat.le_trans (Nat.le_add_right nA nB) (Nat.le_trans h (Nat.le_add_right acc pA))
  rw [← Nat.sub_add_comm h1, Nat.sub_sub, Nat.add_assoc]

private theorem add_sub_chain_four (acc pA nA pB nB pC nC pD nD : Nat)
    (h : nA + nB + nC + nD ≤ acc) :
    (((((((acc + pA) - nA) + pB) - nB) + pC) - nC) + pD) - nD =
      (acc + ((pA + pB) + (pC + pD))) - ((nA + nB) + (nC + nD)) := by
  have hAB : nA + nB ≤ acc := by omega
  have hCD : nC + nD ≤ (acc + (pA + pB)) - (nA + nB) :=
    Nat.le_trans (show nC + nD ≤ acc - (nA + nB) by omega)
      (Nat.sub_le_sub_right (Nat.le_add_right acc (pA + pB)) (nA + nB))
  rw [add_sub_chain_two acc pA nA pB nB hAB,
      add_sub_chain_two _ pC nC pD nD hCD,
      ← Nat.sub_add_comm (Nat.le_trans hAB (Nat.le_add_right acc (pA + pB))),
      Nat.sub_sub, Nat.add_assoc]

private theorem add_sub_chain_eight
    (acc pA nA pB nB pC nC pD nD pE nE pF nF pG nG pH nH : Nat)
    (h : nA + nB + nC + nD + nE + nF + nG + nH ≤ acc) :
    (((((((((((((((acc + pA) - nA) + pB) - nB) + pC) - nC) + pD) - nD)
      + pE) - nE) + pF) - nF) + pG) - nG) + pH) - nH =
      (acc + (((pA + pB) + (pC + pD)) + ((pE + pF) + (pG + pH)))) -
        (((nA + nB) + (nC + nD)) + ((nE + nF) + (nG + nH))) := by
  have h1 : nA + nB + nC + nD ≤ acc := by omega
  have h1p : (nA + nB) + (nC + nD) ≤ acc := by omega
  have h2 : nE + nF + nG + nH ≤ (acc + ((pA + pB) + (pC + pD))) - ((nA + nB) + (nC + nD)) :=
    Nat.le_trans (show nE + nF + nG + nH ≤ acc - ((nA + nB) + (nC + nD)) by omega)
      (Nat.sub_le_sub_right (Nat.le_add_right acc _) _)
  rw [add_sub_chain_four acc pA nA pB nB pC nC pD nD h1,
      add_sub_chain_four _ pE nE pF nF pG nG pH nH h2,
      ← Nat.sub_add_comm (Nat.le_trans h1p (Nat.le_add_right acc _)),
      Nat.sub_sub, Nat.add_assoc]

/-! ### Boundedness Invariants and Per-Octet CPS Helpers (`O(1)` Variables Per Proof) -/

private def BlockBounded (cap : Nat) (b : Block8) : Prop :=
  b.a0 ≤ cap ∧ b.a1 ≤ cap ∧ b.a2 ≤ cap ∧ b.a3 ≤ cap ∧
  b.a4 ≤ cap ∧ b.a5 ≤ cap ∧ b.a6 ≤ cap ∧ b.a7 ≤ cap

def VecBounded (cap : Nat) (v : Vec104) : Prop :=
  BlockBounded cap v.b0 ∧ BlockBounded cap v.b1 ∧ BlockBounded cap v.b2 ∧
  BlockBounded cap v.b3 ∧ BlockBounded cap v.b4 ∧ BlockBounded cap v.b5 ∧
  BlockBounded cap v.b6 ∧ BlockBounded cap v.b7 ∧ BlockBounded cap v.b8 ∧
  BlockBounded cap v.b9 ∧ BlockBounded cap v.b10 ∧ BlockBounded cap v.b11 ∧
  BlockBounded cap v.b12

def RowsBounded (cap : Nat) : List RowResult128 → Prop
  | [] => True
  | r :: rs => VecBounded cap r.tEM54 ∧ VecBounded cap r.tOM54 ∧ RowsBounded cap rs

private def shrBlockCPS {α : Type} (mK bK kpK adK : Nat) (b : Block8) (k : Block8 → α) : α :=
  match b with
  | .mk aA aB aC aD aE aF aG aH =>
  letStrict rA := (((((((aA &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
  letStrict rB := (((((((aB &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
  letStrict rC := (((((((aC &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
  letStrict rD := (((((((aD &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
  letStrict rE := (((((((aE &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
  letStrict rF := (((((((aF &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
  letStrict rG := (((((((aG &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
  letStrict rH := (((((((aH &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
  k (.mk rA rB rC rD rE rF rG rH)

private def shrBlockVal (mK bK kpK adK : Nat) (b : Block8) : Block8 :=
  .mk (((((((b.a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
      (((((((b.a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
      (((((((b.a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
      (((((((b.a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
      (((((((b.a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
      (((((((b.a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
      (((((((b.a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
      (((((((b.a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)

private theorem shrBlockCPS_eq {α : Type} (mK bK kpK adK : Nat) (b : Block8) (k : Block8 → α) :
    shrBlockCPS mK bK kpK adK b k = k (shrBlockVal mK bK kpK adK b) := by
  cases b
  unfold shrBlockCPS shrBlockVal
  elim_nat_strict
  simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval]

private theorem shrBlockVal_bounded (mK bK kpK adK : Nat) (b : Block8) :
    BlockBounded mK (shrBlockVal mK bK kpK adK b) :=
  ⟨Nat.and_le_right, Nat.and_le_right, Nat.and_le_right, Nat.and_le_right,
   Nat.and_le_right, Nat.and_le_right, Nat.and_le_right, Nat.and_le_right⟩

private theorem shrBlock_cases_elim {α : Type} (mK bK kpK adK : Nat) (b : Block8) (cont : Block8 → α) :
    Block8.casesOn (motive := fun _ => α) b (fun a0 a1 a2 a3 a4 a5 a6 a7 =>
      cont (Block8.mk
        (((((((a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
        (((((((a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
        (((((((a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
        (((((((a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
        (((((((a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
        (((((((a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
        (((((((a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
        (((((((a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK))) =
    cont (shrBlockVal mK bK kpK adK b) := by
  cases b; rfl

private theorem letStrict_peel_let {α : Type} (e1 e2 : Nat) (k1 k2 : Nat → α)
    (he : e1 = e2) (hk : ∀ x, k1 x = k2 x) :
    @Nat.casesOn (fun _ => α) e1 (k1 0) (fun p => k1 (Nat.succ p)) = k2 e2 := by
  cases e1
  · subst he; exact hk 0
  · subst he; exact hk _

open Lean Meta Elab Tactic in
private partial def buildLetPeel104 (lhs rhs : Expr) : MetaM Expr := do
  let lhs ← stepNoZeta lhs
  let rhs ← stepNoZeta rhs
  match lhs, rhs with
  | Expr.letE _ _ v1 b1 _, Expr.letE nm ty v2 b2 _ =>
    let fn1 := b1.getAppFn
    let args1 := b1.getAppArgs
    if fn1.isConstOf ``Nat.casesOn && args1.size == 4 then
      let α ← match args1[0]! with | Expr.lam _ _ dom _ => pure dom | _ => throwError "bad motive"
      let e1 := args1[1]!
      let e2 := v2
      let he ← mkEqRefl e1
      let k1 := v1
      let k2 := Expr.lam nm ty b2 .default
      let hk ← withLocalDeclD `x (mkConst ``Nat) fun x => do
        let sub ← buildLetPeel104 (k1.beta #[x]) (k2.beta #[x])
        mkLambdaFVars #[x] sub
      return mkApp7 (mkConst ``letStrict_peel_let) α e1 e2 k1 k2 he hk
    else
      buildLetPeel104 (b1.instantiate1 v1) (b2.instantiate1 v2)
  | _, _ =>
    mkEqRefl lhs

open Lean Meta Elab Tactic in
elab "prove_let_peel104" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := tgt.eq? | throwError "not eq"
  let prf ← buildLetPeel104 lhs rhs
  goal.assign prf

private def shrVecSeq (mK bK kpK adK : Nat) (v : Vec104) : Vec104 :=
  let r_0_0 := (((((((v.b0.a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_0_1 := (((((((v.b0.a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_0_2 := (((((((v.b0.a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_0_3 := (((((((v.b0.a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_0_4 := (((((((v.b0.a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_0_5 := (((((((v.b0.a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_0_6 := (((((((v.b0.a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_0_7 := (((((((v.b0.a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let nb0 := Block8.mk r_0_0 r_0_1 r_0_2 r_0_3 r_0_4 r_0_5 r_0_6 r_0_7
  let r_1_0 := (((((((v.b1.a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_1_1 := (((((((v.b1.a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_1_2 := (((((((v.b1.a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_1_3 := (((((((v.b1.a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_1_4 := (((((((v.b1.a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_1_5 := (((((((v.b1.a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_1_6 := (((((((v.b1.a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_1_7 := (((((((v.b1.a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let nb1 := Block8.mk r_1_0 r_1_1 r_1_2 r_1_3 r_1_4 r_1_5 r_1_6 r_1_7
  let r_2_0 := (((((((v.b2.a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_2_1 := (((((((v.b2.a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_2_2 := (((((((v.b2.a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_2_3 := (((((((v.b2.a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_2_4 := (((((((v.b2.a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_2_5 := (((((((v.b2.a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_2_6 := (((((((v.b2.a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_2_7 := (((((((v.b2.a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let nb2 := Block8.mk r_2_0 r_2_1 r_2_2 r_2_3 r_2_4 r_2_5 r_2_6 r_2_7
  let r_3_0 := (((((((v.b3.a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_3_1 := (((((((v.b3.a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_3_2 := (((((((v.b3.a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_3_3 := (((((((v.b3.a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_3_4 := (((((((v.b3.a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_3_5 := (((((((v.b3.a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_3_6 := (((((((v.b3.a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_3_7 := (((((((v.b3.a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let nb3 := Block8.mk r_3_0 r_3_1 r_3_2 r_3_3 r_3_4 r_3_5 r_3_6 r_3_7
  let r_4_0 := (((((((v.b4.a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_4_1 := (((((((v.b4.a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_4_2 := (((((((v.b4.a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_4_3 := (((((((v.b4.a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_4_4 := (((((((v.b4.a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_4_5 := (((((((v.b4.a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_4_6 := (((((((v.b4.a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_4_7 := (((((((v.b4.a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let nb4 := Block8.mk r_4_0 r_4_1 r_4_2 r_4_3 r_4_4 r_4_5 r_4_6 r_4_7
  let r_5_0 := (((((((v.b5.a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_5_1 := (((((((v.b5.a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_5_2 := (((((((v.b5.a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_5_3 := (((((((v.b5.a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_5_4 := (((((((v.b5.a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_5_5 := (((((((v.b5.a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_5_6 := (((((((v.b5.a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_5_7 := (((((((v.b5.a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let nb5 := Block8.mk r_5_0 r_5_1 r_5_2 r_5_3 r_5_4 r_5_5 r_5_6 r_5_7
  let r_6_0 := (((((((v.b6.a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_6_1 := (((((((v.b6.a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_6_2 := (((((((v.b6.a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_6_3 := (((((((v.b6.a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_6_4 := (((((((v.b6.a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_6_5 := (((((((v.b6.a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_6_6 := (((((((v.b6.a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_6_7 := (((((((v.b6.a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let nb6 := Block8.mk r_6_0 r_6_1 r_6_2 r_6_3 r_6_4 r_6_5 r_6_6 r_6_7
  let r_7_0 := (((((((v.b7.a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_7_1 := (((((((v.b7.a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_7_2 := (((((((v.b7.a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_7_3 := (((((((v.b7.a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_7_4 := (((((((v.b7.a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_7_5 := (((((((v.b7.a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_7_6 := (((((((v.b7.a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_7_7 := (((((((v.b7.a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let nb7 := Block8.mk r_7_0 r_7_1 r_7_2 r_7_3 r_7_4 r_7_5 r_7_6 r_7_7
  let r_8_0 := (((((((v.b8.a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_8_1 := (((((((v.b8.a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_8_2 := (((((((v.b8.a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_8_3 := (((((((v.b8.a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_8_4 := (((((((v.b8.a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_8_5 := (((((((v.b8.a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_8_6 := (((((((v.b8.a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_8_7 := (((((((v.b8.a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let nb8 := Block8.mk r_8_0 r_8_1 r_8_2 r_8_3 r_8_4 r_8_5 r_8_6 r_8_7
  let r_9_0 := (((((((v.b9.a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_9_1 := (((((((v.b9.a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_9_2 := (((((((v.b9.a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_9_3 := (((((((v.b9.a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_9_4 := (((((((v.b9.a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_9_5 := (((((((v.b9.a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_9_6 := (((((((v.b9.a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_9_7 := (((((((v.b9.a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let nb9 := Block8.mk r_9_0 r_9_1 r_9_2 r_9_3 r_9_4 r_9_5 r_9_6 r_9_7
  let r_10_0 := (((((((v.b10.a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_10_1 := (((((((v.b10.a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_10_2 := (((((((v.b10.a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_10_3 := (((((((v.b10.a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_10_4 := (((((((v.b10.a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_10_5 := (((((((v.b10.a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_10_6 := (((((((v.b10.a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_10_7 := (((((((v.b10.a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let nb10 := Block8.mk r_10_0 r_10_1 r_10_2 r_10_3 r_10_4 r_10_5 r_10_6 r_10_7
  let r_11_0 := (((((((v.b11.a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_11_1 := (((((((v.b11.a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_11_2 := (((((((v.b11.a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_11_3 := (((((((v.b11.a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_11_4 := (((((((v.b11.a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_11_5 := (((((((v.b11.a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_11_6 := (((((((v.b11.a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_11_7 := (((((((v.b11.a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let nb11 := Block8.mk r_11_0 r_11_1 r_11_2 r_11_3 r_11_4 r_11_5 r_11_6 r_11_7
  let r_12_0 := (((((((v.b12.a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_12_1 := (((((((v.b12.a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_12_2 := (((((((v.b12.a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_12_3 := (((((((v.b12.a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_12_4 := (((((((v.b12.a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_12_5 := (((((((v.b12.a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_12_6 := (((((((v.b12.a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let r_12_7 := (((((((v.b12.a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
  let nb12 := Block8.mk r_12_0 r_12_1 r_12_2 r_12_3 r_12_4 r_12_5 r_12_6 r_12_7
  Vec104.mk nb0 nb1 nb2 nb3 nb4 nb5 nb6 nb7 nb8 nb9 nb10 nb11 nb12

private def maskVecSeq (mKeep : Nat) (v : Vec104) : Vec104 :=
  let r_0_0 := v.b0.a0 &&& mKeep
  let r_0_1 := v.b0.a1 &&& mKeep
  let r_0_2 := v.b0.a2 &&& mKeep
  let r_0_3 := v.b0.a3 &&& mKeep
  let r_0_4 := v.b0.a4 &&& mKeep
  let r_0_5 := v.b0.a5 &&& mKeep
  let r_0_6 := v.b0.a6 &&& mKeep
  let r_0_7 := v.b0.a7 &&& mKeep
  let nb0 := Block8.mk r_0_0 r_0_1 r_0_2 r_0_3 r_0_4 r_0_5 r_0_6 r_0_7
  let r_1_0 := v.b1.a0 &&& mKeep
  let r_1_1 := v.b1.a1 &&& mKeep
  let r_1_2 := v.b1.a2 &&& mKeep
  let r_1_3 := v.b1.a3 &&& mKeep
  let r_1_4 := v.b1.a4 &&& mKeep
  let r_1_5 := v.b1.a5 &&& mKeep
  let r_1_6 := v.b1.a6 &&& mKeep
  let r_1_7 := v.b1.a7 &&& mKeep
  let nb1 := Block8.mk r_1_0 r_1_1 r_1_2 r_1_3 r_1_4 r_1_5 r_1_6 r_1_7
  let r_2_0 := v.b2.a0 &&& mKeep
  let r_2_1 := v.b2.a1 &&& mKeep
  let r_2_2 := v.b2.a2 &&& mKeep
  let r_2_3 := v.b2.a3 &&& mKeep
  let r_2_4 := v.b2.a4 &&& mKeep
  let r_2_5 := v.b2.a5 &&& mKeep
  let r_2_6 := v.b2.a6 &&& mKeep
  let r_2_7 := v.b2.a7 &&& mKeep
  let nb2 := Block8.mk r_2_0 r_2_1 r_2_2 r_2_3 r_2_4 r_2_5 r_2_6 r_2_7
  let r_3_0 := v.b3.a0 &&& mKeep
  let r_3_1 := v.b3.a1 &&& mKeep
  let r_3_2 := v.b3.a2 &&& mKeep
  let r_3_3 := v.b3.a3 &&& mKeep
  let r_3_4 := v.b3.a4 &&& mKeep
  let r_3_5 := v.b3.a5 &&& mKeep
  let r_3_6 := v.b3.a6 &&& mKeep
  let r_3_7 := v.b3.a7 &&& mKeep
  let nb3 := Block8.mk r_3_0 r_3_1 r_3_2 r_3_3 r_3_4 r_3_5 r_3_6 r_3_7
  let r_4_0 := v.b4.a0 &&& mKeep
  let r_4_1 := v.b4.a1 &&& mKeep
  let r_4_2 := v.b4.a2 &&& mKeep
  let r_4_3 := v.b4.a3 &&& mKeep
  let r_4_4 := v.b4.a4 &&& mKeep
  let r_4_5 := v.b4.a5 &&& mKeep
  let r_4_6 := v.b4.a6 &&& mKeep
  let r_4_7 := v.b4.a7 &&& mKeep
  let nb4 := Block8.mk r_4_0 r_4_1 r_4_2 r_4_3 r_4_4 r_4_5 r_4_6 r_4_7
  let r_5_0 := v.b5.a0 &&& mKeep
  let r_5_1 := v.b5.a1 &&& mKeep
  let r_5_2 := v.b5.a2 &&& mKeep
  let r_5_3 := v.b5.a3 &&& mKeep
  let r_5_4 := v.b5.a4 &&& mKeep
  let r_5_5 := v.b5.a5 &&& mKeep
  let r_5_6 := v.b5.a6 &&& mKeep
  let r_5_7 := v.b5.a7 &&& mKeep
  let nb5 := Block8.mk r_5_0 r_5_1 r_5_2 r_5_3 r_5_4 r_5_5 r_5_6 r_5_7
  let r_6_0 := v.b6.a0 &&& mKeep
  let r_6_1 := v.b6.a1 &&& mKeep
  let r_6_2 := v.b6.a2 &&& mKeep
  let r_6_3 := v.b6.a3 &&& mKeep
  let r_6_4 := v.b6.a4 &&& mKeep
  let r_6_5 := v.b6.a5 &&& mKeep
  let r_6_6 := v.b6.a6 &&& mKeep
  let r_6_7 := v.b6.a7 &&& mKeep
  let nb6 := Block8.mk r_6_0 r_6_1 r_6_2 r_6_3 r_6_4 r_6_5 r_6_6 r_6_7
  let r_7_0 := v.b7.a0 &&& mKeep
  let r_7_1 := v.b7.a1 &&& mKeep
  let r_7_2 := v.b7.a2 &&& mKeep
  let r_7_3 := v.b7.a3 &&& mKeep
  let r_7_4 := v.b7.a4 &&& mKeep
  let r_7_5 := v.b7.a5 &&& mKeep
  let r_7_6 := v.b7.a6 &&& mKeep
  let r_7_7 := v.b7.a7 &&& mKeep
  let nb7 := Block8.mk r_7_0 r_7_1 r_7_2 r_7_3 r_7_4 r_7_5 r_7_6 r_7_7
  let r_8_0 := v.b8.a0 &&& mKeep
  let r_8_1 := v.b8.a1 &&& mKeep
  let r_8_2 := v.b8.a2 &&& mKeep
  let r_8_3 := v.b8.a3 &&& mKeep
  let r_8_4 := v.b8.a4 &&& mKeep
  let r_8_5 := v.b8.a5 &&& mKeep
  let r_8_6 := v.b8.a6 &&& mKeep
  let r_8_7 := v.b8.a7 &&& mKeep
  let nb8 := Block8.mk r_8_0 r_8_1 r_8_2 r_8_3 r_8_4 r_8_5 r_8_6 r_8_7
  let r_9_0 := v.b9.a0 &&& mKeep
  let r_9_1 := v.b9.a1 &&& mKeep
  let r_9_2 := v.b9.a2 &&& mKeep
  let r_9_3 := v.b9.a3 &&& mKeep
  let r_9_4 := v.b9.a4 &&& mKeep
  let r_9_5 := v.b9.a5 &&& mKeep
  let r_9_6 := v.b9.a6 &&& mKeep
  let r_9_7 := v.b9.a7 &&& mKeep
  let nb9 := Block8.mk r_9_0 r_9_1 r_9_2 r_9_3 r_9_4 r_9_5 r_9_6 r_9_7
  let r_10_0 := v.b10.a0 &&& mKeep
  let r_10_1 := v.b10.a1 &&& mKeep
  let r_10_2 := v.b10.a2 &&& mKeep
  let r_10_3 := v.b10.a3 &&& mKeep
  let r_10_4 := v.b10.a4 &&& mKeep
  let r_10_5 := v.b10.a5 &&& mKeep
  let r_10_6 := v.b10.a6 &&& mKeep
  let r_10_7 := v.b10.a7 &&& mKeep
  let nb10 := Block8.mk r_10_0 r_10_1 r_10_2 r_10_3 r_10_4 r_10_5 r_10_6 r_10_7
  let r_11_0 := v.b11.a0 &&& mKeep
  let r_11_1 := v.b11.a1 &&& mKeep
  let r_11_2 := v.b11.a2 &&& mKeep
  let r_11_3 := v.b11.a3 &&& mKeep
  let r_11_4 := v.b11.a4 &&& mKeep
  let r_11_5 := v.b11.a5 &&& mKeep
  let r_11_6 := v.b11.a6 &&& mKeep
  let r_11_7 := v.b11.a7 &&& mKeep
  let nb11 := Block8.mk r_11_0 r_11_1 r_11_2 r_11_3 r_11_4 r_11_5 r_11_6 r_11_7
  let r_12_0 := v.b12.a0 &&& mKeep
  let r_12_1 := v.b12.a1 &&& mKeep
  let r_12_2 := v.b12.a2 &&& mKeep
  let r_12_3 := v.b12.a3 &&& mKeep
  let r_12_4 := v.b12.a4 &&& mKeep
  let r_12_5 := v.b12.a5 &&& mKeep
  let r_12_6 := v.b12.a6 &&& mKeep
  let r_12_7 := v.b12.a7 &&& mKeep
  let nb12 := Block8.mk r_12_0 r_12_1 r_12_2 r_12_3 r_12_4 r_12_5 r_12_6 r_12_7
  Vec104.mk nb0 nb1 nb2 nb3 nb4 nb5 nb6 nb7 nb8 nb9 nb10 nb11 nb12


theorem shrVec_bounded (mK bK kpK adK : Nat) (v : Vec104) :
    VecBounded mK (shr32Vec128 mK bK kpK adK v) := by
  have h1 : shr32Vec128 mK bK kpK adK v = shrVecSeq mK bK kpK adK v := by
    rcases v with ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
    delta shr32Vec128 shrVecSeq
    prove_let_peel104
  have h2 : shrVecSeq mK bK kpK adK v =
      Vec104.mk (shrBlockVal mK bK kpK adK v.b0) (shrBlockVal mK bK kpK adK v.b1)
                (shrBlockVal mK bK kpK adK v.b2) (shrBlockVal mK bK kpK adK v.b3)
                (shrBlockVal mK bK kpK adK v.b4) (shrBlockVal mK bK kpK adK v.b5)
                (shrBlockVal mK bK kpK adK v.b6) (shrBlockVal mK bK kpK adK v.b7)
                (shrBlockVal mK bK kpK adK v.b8) (shrBlockVal mK bK kpK adK v.b9)
                (shrBlockVal mK bK kpK adK v.b10) (shrBlockVal mK bK kpK adK v.b11)
                (shrBlockVal mK bK kpK adK v.b12) := rfl
  rw [h1, h2]
  exact ⟨shrBlockVal_bounded _ _ _ _ _, shrBlockVal_bounded _ _ _ _ _,
         shrBlockVal_bounded _ _ _ _ _, shrBlockVal_bounded _ _ _ _ _,
         shrBlockVal_bounded _ _ _ _ _, shrBlockVal_bounded _ _ _ _ _,
         shrBlockVal_bounded _ _ _ _ _, shrBlockVal_bounded _ _ _ _ _,
         shrBlockVal_bounded _ _ _ _ _, shrBlockVal_bounded _ _ _ _ _,
         shrBlockVal_bounded _ _ _ _ _, shrBlockVal_bounded _ _ _ _ _,
         shrBlockVal_bounded _ _ _ _ _⟩

private def maskBlockVal (mKeep : Nat) (b : Block8) : Block8 :=
  .mk (b.a0 &&& mKeep) (b.a1 &&& mKeep) (b.a2 &&& mKeep) (b.a3 &&& mKeep)
      (b.a4 &&& mKeep) (b.a5 &&& mKeep) (b.a6 &&& mKeep) (b.a7 &&& mKeep)

private theorem maskBlock_bounded {cap : Nat} (mKeep : Nat) {b : Block8} (hb : BlockBounded cap b) :
    BlockBounded cap (maskBlockVal mKeep b) := by
  rcases hb with ⟨hA, hB, hC, hD, hE, hF, hG, hH⟩
  exact ⟨Nat.le_trans Nat.and_le_left hA, Nat.le_trans Nat.and_le_left hB,
         Nat.le_trans Nat.and_le_left hC, Nat.le_trans Nat.and_le_left hD,
         Nat.le_trans Nat.and_le_left hE, Nat.le_trans Nat.and_le_left hF,
         Nat.le_trans Nat.and_le_left hG, Nat.le_trans Nat.and_le_left hH⟩

private theorem maskVec_bounded {cap : Nat} (mKeep : Nat) {v : Vec104} (hv : VecBounded cap v) :
    VecBounded cap (maskVec128 mKeep v) := by
  have h1 : maskVec128 mKeep v = maskVecSeq mKeep v := by
    rcases v with ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
    delta maskVec128 maskVecSeq
    prove_let_peel104
  have h2 : maskVecSeq mKeep v =
      Vec104.mk (maskBlockVal mKeep v.b0) (maskBlockVal mKeep v.b1)
                (maskBlockVal mKeep v.b2) (maskBlockVal mKeep v.b3)
                (maskBlockVal mKeep v.b4) (maskBlockVal mKeep v.b5)
                (maskBlockVal mKeep v.b6) (maskBlockVal mKeep v.b7)
                (maskBlockVal mKeep v.b8) (maskBlockVal mKeep v.b9)
                (maskBlockVal mKeep v.b10) (maskBlockVal mKeep v.b11)
                (maskBlockVal mKeep v.b12) := rfl
  rw [h1, h2]
  rcases hv with ⟨hZero, hOne, hTwo, hThree, hFour, hFive, hSix, hSeven, hEight, hNine, hTen, hEleven, hTwelve⟩
  exact ⟨maskBlock_bounded mKeep hZero, maskBlock_bounded mKeep hOne,
         maskBlock_bounded mKeep hTwo, maskBlock_bounded mKeep hThree,
         maskBlock_bounded mKeep hFour, maskBlock_bounded mKeep hFive,
         maskBlock_bounded mKeep hSix, maskBlock_bounded mKeep hSeven,
         maskBlock_bounded mKeep hEight, maskBlock_bounded mKeep hNine,
         maskBlock_bounded mKeep hTen, maskBlock_bounded mKeep hEleven,
         maskBlock_bounded mKeep hTwelve⟩

theorem strictRevRows_bounded {cap : Nat} (xs acc : List RowResult128)
    (hxs : RowsBounded cap xs) (hacc : RowsBounded cap acc) :
    RowsBounded cap (strictRevRowRes128 xs acc id) := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
      rcases hxs with ⟨hxE, hxO, hxs'⟩
      exact ih (x :: acc) hxs' ⟨hxE, hxO, hacc⟩

theorem strictRevRowRes_continuation {β : Type} (xs acc : List RowResult128)
    (k : List RowResult128 → β) :
    strictRevRowRes128 xs acc k = k (strictRevRowRes128 xs acc id) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (x :: acc)

theorem maskRowResults_continuation {β : Type} (mKeep : Nat)
    (rs acc : List RowResult128) (k : List RowResult128 → β) :
    maskRowResults128 mKeep rs acc k = k (maskRowResults128 mKeep rs acc id) := by
  induction rs generalizing acc with
  | nil => exact strictRevRowRes_continuation acc [] k
  | cons r rs ih =>
      rcases r with ⟨veW, voW, tE, tO⟩
      unfold maskRowResults128
      cases maskVec128 mKeep tE
      cases maskVec128 mKeep tO
      exact ih _

theorem maskRowResults_bounded {cap : Nat} (mKeep : Nat)
    (rs acc : List RowResult128) (hrs : RowsBounded cap rs) (hacc : RowsBounded cap acc) :
    RowsBounded cap (maskRowResults128 mKeep rs acc id) := by
  induction rs generalizing acc with
  | nil => exact strictRevRows_bounded acc [] hacc True.intro
  | cons r rs ih =>
      rcases r with ⟨veW, voW, tE, tO⟩
      rcases hrs with ⟨hE, hO, hrs'⟩
      unfold maskRowResults128
      have hmE : VecBounded cap (maskVec128 mKeep tE) := maskVec_bounded mKeep hE
      have hmO : VecBounded cap (maskVec128 mKeep tO) := maskVec_bounded mKeep hO
      revert hmE hmO
      cases maskVec128 mKeep tE
      cases maskVec128 mKeep tO
      intro hmE hmO
      exact ih _ hrs' ⟨hmE, hmO, hacc⟩

/-! ### Stage-Three `dotPolyTreePrim` Equivalence Proof (`O(1)` Variables, Zero `Nat.sub` in `omega`) -/

private def dotOctetSeq (w : Weight8) (b : Block8) (acc : Nat) : Nat :=
  let acc := stepSignedVal w.s0 w.v0 b.a0 acc
  let acc := stepSignedVal w.s1 w.v1 b.a1 acc
  let acc := stepSignedVal w.s2 w.v2 b.a2 acc
  let acc := stepSignedVal w.s3 w.v3 b.a3 acc
  let acc := stepSignedVal w.s4 w.v4 b.a4 acc
  let acc := stepSignedVal w.s5 w.v5 b.a5 acc
  let acc := stepSignedVal w.s6 w.v6 b.a6 acc
  stepSignedVal w.s7 w.v7 b.a7 acc

private def dotOctetStrictCPS {α : Type} (w : Weight8) (b : Block8) (acc : Nat) (k : Nat → α) : α :=
  match w, b with
  | .mk sA vA sB vB sC vC sD vD sE vE sF vF sG vG sH vH,
    .mk aA aB aC aD aE aF aG aH =>
  letStrict acc := Nat.casesOn vA acc (fun _ => Bool.casesOn sA (acc + vA * aA) (acc - vA * aA)) ;
  letStrict acc := Nat.casesOn vB acc (fun _ => Bool.casesOn sB (acc + vB * aB) (acc - vB * aB)) ;
  letStrict acc := Nat.casesOn vC acc (fun _ => Bool.casesOn sC (acc + vC * aC) (acc - vC * aC)) ;
  letStrict acc := Nat.casesOn vD acc (fun _ => Bool.casesOn sD (acc + vD * aD) (acc - vD * aD)) ;
  letStrict acc := Nat.casesOn vE acc (fun _ => Bool.casesOn sE (acc + vE * aE) (acc - vE * aE)) ;
  letStrict acc := Nat.casesOn vF acc (fun _ => Bool.casesOn sF (acc + vF * aF) (acc - vF * aF)) ;
  letStrict acc := Nat.casesOn vG acc (fun _ => Bool.casesOn sG (acc + vG * aG) (acc - vG * aG)) ;
  letStrict acc := Nat.casesOn vH acc (fun _ => Bool.casesOn sH (acc + vH * aH) (acc - vH * aH)) ;
  k acc

private theorem dotOctetStrictCPS_eq {α : Type} (w : Weight8) (b : Block8) (acc : Nat) (k : Nat → α) :
    dotOctetStrictCPS w b acc k = k (dotOctetSeq w b acc) := by
  cases w; cases b
  delta dotOctetStrictCPS dotOctetSeq stepSignedVal
  elim_nat_strict
  simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval]

private def octetPosVal (u base : Nat) (b : Block8) : Nat :=
  let bHalf := 1 <<< 35
  let mSlot := (1 <<< 36) - 1
  (((Nat.sub (Nat.land (Nat.shiftRight u base) mSlot) bHalf) * b.a0 +
    (Nat.sub (Nat.land (Nat.shiftRight u (base + 36)) mSlot) bHalf) * b.a1) +
   ((Nat.sub (Nat.land (Nat.shiftRight u (base + 72)) mSlot) bHalf) * b.a2 +
    (Nat.sub (Nat.land (Nat.shiftRight u (base + 108)) mSlot) bHalf) * b.a3)) +
  (((Nat.sub (Nat.land (Nat.shiftRight u (base + 144)) mSlot) bHalf) * b.a4 +
    (Nat.sub (Nat.land (Nat.shiftRight u (base + 180)) mSlot) bHalf) * b.a5) +
   ((Nat.sub (Nat.land (Nat.shiftRight u (base + 216)) mSlot) bHalf) * b.a6 +
    (Nat.sub (Nat.land (Nat.shiftRight u (base + 252)) mSlot) bHalf) * b.a7))

private def octetNegVal (u base : Nat) (b : Block8) : Nat :=
  let bHalf := 1 <<< 35
  let mSlot := (1 <<< 36) - 1
  (((Nat.sub bHalf (Nat.land (Nat.shiftRight u base) mSlot)) * b.a0 +
    (Nat.sub bHalf (Nat.land (Nat.shiftRight u (base + 36)) mSlot)) * b.a1) +
   ((Nat.sub bHalf (Nat.land (Nat.shiftRight u (base + 72)) mSlot)) * b.a2 +
    (Nat.sub bHalf (Nat.land (Nat.shiftRight u (base + 108)) mSlot)) * b.a3)) +
  (((Nat.sub bHalf (Nat.land (Nat.shiftRight u (base + 144)) mSlot)) * b.a4 +
    (Nat.sub bHalf (Nat.land (Nat.shiftRight u (base + 180)) mSlot)) * b.a5) +
   ((Nat.sub bHalf (Nat.land (Nat.shiftRight u (base + 216)) mSlot)) * b.a6 +
    (Nat.sub bHalf (Nat.land (Nat.shiftRight u (base + 252)) mSlot)) * b.a7))

private theorem sum_eight_le {k aA aB aC aD aE aF aG aH : Nat}
    (hA : aA ≤ k) (hB : aB ≤ k) (hC : aC ≤ k) (hD : aD ≤ k)
    (hE : aE ≤ k) (hF : aF ≤ k) (hG : aG ≤ k) (hH : aH ≤ k) :
    ((aA + aB) + (aC + aD)) + ((aE + aF) + (aG + aH)) ≤ 8 * k := by
  omega

private theorem sum_eight_flat_le {k aA aB aC aD aE aF aG aH : Nat}
    (hA : aA ≤ k) (hB : aB ≤ k) (hC : aC ≤ k) (hD : aD ≤ k)
    (hE : aE ≤ k) (hF : aF ≤ k) (hG : aG ≤ k) (hH : aH ≤ k) :
    aA + aB + aC + aD + aE + aF + aG + aH ≤ 8 * k := by
  omega

private theorem sum_four_le {k aA aB aC aD : Nat}
    (hA : aA ≤ k) (hB : aB ≤ k) (hC : aC ≤ k) (hD : aD ≤ k) :
    (aA + aB) + (aC + aD) ≤ 4 * k := by
  omega

private theorem sum_four_flat_le {k aA aB aC aD : Nat}
    (hA : aA ≤ k) (hB : aB ≤ k) (hC : aC ≤ k) (hD : aD ≤ k) :
    aA + aB + aC + aD ≤ 4 * k := by
  omega

private theorem octetNegVal_le {cap : Nat} (u base : Nat) {b : Block8} (hb : BlockBounded cap b) :
    octetNegVal u base b ≤ 8 * ((1 <<< 35) * cap) := by
  rcases hb with ⟨hA, hB, hC, hD, hE, hF, hG, hH⟩
  exact sum_eight_le
    (negSlot_mul_le (1 <<< 35) _ b.a0 cap hA)
    (negSlot_mul_le (1 <<< 35) _ b.a1 cap hB)
    (negSlot_mul_le (1 <<< 35) _ b.a2 cap hC)
    (negSlot_mul_le (1 <<< 35) _ b.a3 cap hD)
    (negSlot_mul_le (1 <<< 35) _ b.a4 cap hE)
    (negSlot_mul_le (1 <<< 35) _ b.a5 cap hF)
    (negSlot_mul_le (1 <<< 35) _ b.a6 cap hG)
    (negSlot_mul_le (1 <<< 35) _ b.a7 cap hH)

private theorem dotOctetSeq_eq {cap : Nat} (u base : Nat) {b : Block8} (hb : BlockBounded cap b)
    (acc : Nat) (hacc : 8 * ((1 <<< 35) * cap) ≤ acc) :
    dotOctetSeq (mkOctetAtShift u base) b acc =
      (acc + octetPosVal u base b) - octetNegVal u base b := by
  rcases hb with ⟨hA, hB, hC, hD, hE, hF, hG, hH⟩
  unfold dotOctetSeq mkOctetAtShift octetPosVal octetNegVal
  dsimp only
  rw [stepSignedVal_slot_eq, stepSignedVal_slot_eq, stepSignedVal_slot_eq, stepSignedVal_slot_eq,
      stepSignedVal_slot_eq, stepSignedVal_slot_eq, stepSignedVal_slot_eq, stepSignedVal_slot_eq]
  refine add_sub_chain_eight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.le_trans ?_ hacc)
  exact sum_eight_flat_le
    (negSlot_mul_le (1 <<< 35) _ b.a0 cap hA)
    (negSlot_mul_le (1 <<< 35) _ b.a1 cap hB)
    (negSlot_mul_le (1 <<< 35) _ b.a2 cap hC)
    (negSlot_mul_le (1 <<< 35) _ b.a3 cap hD)
    (negSlot_mul_le (1 <<< 35) _ b.a4 cap hE)
    (negSlot_mul_le (1 <<< 35) _ b.a5 cap hF)
    (negSlot_mul_le (1 <<< 35) _ b.a6 cap hG)
    (negSlot_mul_le (1 <<< 35) _ b.a7 cap hH)

@[irreducible] private def stepSV (s : Bool) (m x acc : Nat) : Nat :=
  stepSignedVal s m x acc

private theorem stepSV_def (s : Bool) (m x acc : Nat) :
    Nat.casesOn m acc (fun _ => Bool.casesOn s (acc + m * x) (acc - m * x)) = stepSV s m x acc := by
  unfold stepSV stepSignedVal; rfl

private theorem letStrict_peel_sv {α : Type} (e1 e2 : Nat) (k1 k2 : Nat → α)
    (he : e1 = e2) (hk : ∀ x, k1 x = k2 x) :
    @Nat.casesOn (fun _ => α) e1 (k1 0) (fun p => k1 (Nat.succ p)) = k2 e2 := by
  cases e1
  · subst he; exact hk 0
  · subst he; exact hk _

private def dotOctetSeqSV (w : Weight8) (b : Block8) (acc : Nat) : Nat :=
  let acc := stepSV w.s0 w.v0 b.a0 acc
  let acc := stepSV w.s1 w.v1 b.a1 acc
  let acc := stepSV w.s2 w.v2 b.a2 acc
  let acc := stepSV w.s3 w.v3 b.a3 acc
  let acc := stepSV w.s4 w.v4 b.a4 acc
  let acc := stepSV w.s5 w.v5 b.a5 acc
  let acc := stepSV w.s6 w.v6 b.a6 acc
  stepSV w.s7 w.v7 b.a7 acc

private theorem dotOctetSeqSV_eq (w : Weight8) (b : Block8) (acc : Nat) :
    dotOctetSeqSV w b acc = dotOctetSeq w b acc := by
  unfold dotOctetSeqSV dotOctetSeq stepSV; rfl

private def dotPolyVecSeq104 (initSlack maskKeep : Nat) (w : Weight104) (v : Vec104) : Nat :=
  let acc := initSlack
  let acc := stepSV w.w0.s0 w.w0.v0 v.b0.a0 acc
  let acc := stepSV w.w0.s1 w.w0.v1 v.b0.a1 acc
  let acc := stepSV w.w0.s2 w.w0.v2 v.b0.a2 acc
  let acc := stepSV w.w0.s3 w.w0.v3 v.b0.a3 acc
  let acc := stepSV w.w0.s4 w.w0.v4 v.b0.a4 acc
  let acc := stepSV w.w0.s5 w.w0.v5 v.b0.a5 acc
  let acc := stepSV w.w0.s6 w.w0.v6 v.b0.a6 acc
  let acc := stepSV w.w0.s7 w.w0.v7 v.b0.a7 acc
  let acc := stepSV w.w1.s0 w.w1.v0 v.b1.a0 acc
  let acc := stepSV w.w1.s1 w.w1.v1 v.b1.a1 acc
  let acc := stepSV w.w1.s2 w.w1.v2 v.b1.a2 acc
  let acc := stepSV w.w1.s3 w.w1.v3 v.b1.a3 acc
  let acc := stepSV w.w1.s4 w.w1.v4 v.b1.a4 acc
  let acc := stepSV w.w1.s5 w.w1.v5 v.b1.a5 acc
  let acc := stepSV w.w1.s6 w.w1.v6 v.b1.a6 acc
  let acc := stepSV w.w1.s7 w.w1.v7 v.b1.a7 acc
  let acc := stepSV w.w2.s0 w.w2.v0 v.b2.a0 acc
  let acc := stepSV w.w2.s1 w.w2.v1 v.b2.a1 acc
  let acc := stepSV w.w2.s2 w.w2.v2 v.b2.a2 acc
  let acc := stepSV w.w2.s3 w.w2.v3 v.b2.a3 acc
  let acc := stepSV w.w2.s4 w.w2.v4 v.b2.a4 acc
  let acc := stepSV w.w2.s5 w.w2.v5 v.b2.a5 acc
  let acc := stepSV w.w2.s6 w.w2.v6 v.b2.a6 acc
  let acc := stepSV w.w2.s7 w.w2.v7 v.b2.a7 acc
  let acc := stepSV w.w3.s0 w.w3.v0 v.b3.a0 acc
  let acc := stepSV w.w3.s1 w.w3.v1 v.b3.a1 acc
  let acc := stepSV w.w3.s2 w.w3.v2 v.b3.a2 acc
  let acc := stepSV w.w3.s3 w.w3.v3 v.b3.a3 acc
  let acc := stepSV w.w3.s4 w.w3.v4 v.b3.a4 acc
  let acc := stepSV w.w3.s5 w.w3.v5 v.b3.a5 acc
  let acc := stepSV w.w3.s6 w.w3.v6 v.b3.a6 acc
  let acc := stepSV w.w3.s7 w.w3.v7 v.b3.a7 acc
  let acc := stepSV w.w4.s0 w.w4.v0 v.b4.a0 acc
  let acc := stepSV w.w4.s1 w.w4.v1 v.b4.a1 acc
  let acc := stepSV w.w4.s2 w.w4.v2 v.b4.a2 acc
  let acc := stepSV w.w4.s3 w.w4.v3 v.b4.a3 acc
  let acc := stepSV w.w4.s4 w.w4.v4 v.b4.a4 acc
  let acc := stepSV w.w4.s5 w.w4.v5 v.b4.a5 acc
  let acc := stepSV w.w4.s6 w.w4.v6 v.b4.a6 acc
  let acc := stepSV w.w4.s7 w.w4.v7 v.b4.a7 acc
  let acc := stepSV w.w5.s0 w.w5.v0 v.b5.a0 acc
  let acc := stepSV w.w5.s1 w.w5.v1 v.b5.a1 acc
  let acc := stepSV w.w5.s2 w.w5.v2 v.b5.a2 acc
  let acc := stepSV w.w5.s3 w.w5.v3 v.b5.a3 acc
  let acc := stepSV w.w5.s4 w.w5.v4 v.b5.a4 acc
  let acc := stepSV w.w5.s5 w.w5.v5 v.b5.a5 acc
  let acc := stepSV w.w5.s6 w.w5.v6 v.b5.a6 acc
  let acc := stepSV w.w5.s7 w.w5.v7 v.b5.a7 acc
  let acc := stepSV w.w6.s0 w.w6.v0 v.b6.a0 acc
  let acc := stepSV w.w6.s1 w.w6.v1 v.b6.a1 acc
  let acc := stepSV w.w6.s2 w.w6.v2 v.b6.a2 acc
  let acc := stepSV w.w6.s3 w.w6.v3 v.b6.a3 acc
  let acc := stepSV w.w6.s4 w.w6.v4 v.b6.a4 acc
  let acc := stepSV w.w6.s5 w.w6.v5 v.b6.a5 acc
  let acc := stepSV w.w6.s6 w.w6.v6 v.b6.a6 acc
  let acc := stepSV w.w6.s7 w.w6.v7 v.b6.a7 acc
  let acc := stepSV w.w7.s0 w.w7.v0 v.b7.a0 acc
  let acc := stepSV w.w7.s1 w.w7.v1 v.b7.a1 acc
  let acc := stepSV w.w7.s2 w.w7.v2 v.b7.a2 acc
  let acc := stepSV w.w7.s3 w.w7.v3 v.b7.a3 acc
  let acc := stepSV w.w7.s4 w.w7.v4 v.b7.a4 acc
  let acc := stepSV w.w7.s5 w.w7.v5 v.b7.a5 acc
  let acc := stepSV w.w7.s6 w.w7.v6 v.b7.a6 acc
  let acc := stepSV w.w7.s7 w.w7.v7 v.b7.a7 acc
  let acc := stepSV w.w8.s0 w.w8.v0 v.b8.a0 acc
  let acc := stepSV w.w8.s1 w.w8.v1 v.b8.a1 acc
  let acc := stepSV w.w8.s2 w.w8.v2 v.b8.a2 acc
  let acc := stepSV w.w8.s3 w.w8.v3 v.b8.a3 acc
  let acc := stepSV w.w8.s4 w.w8.v4 v.b8.a4 acc
  let acc := stepSV w.w8.s5 w.w8.v5 v.b8.a5 acc
  let acc := stepSV w.w8.s6 w.w8.v6 v.b8.a6 acc
  let acc := stepSV w.w8.s7 w.w8.v7 v.b8.a7 acc
  let acc := stepSV w.w9.s0 w.w9.v0 v.b9.a0 acc
  let acc := stepSV w.w9.s1 w.w9.v1 v.b9.a1 acc
  let acc := stepSV w.w9.s2 w.w9.v2 v.b9.a2 acc
  let acc := stepSV w.w9.s3 w.w9.v3 v.b9.a3 acc
  let acc := stepSV w.w9.s4 w.w9.v4 v.b9.a4 acc
  let acc := stepSV w.w9.s5 w.w9.v5 v.b9.a5 acc
  let acc := stepSV w.w9.s6 w.w9.v6 v.b9.a6 acc
  let acc := stepSV w.w9.s7 w.w9.v7 v.b9.a7 acc
  let acc := stepSV w.w10.s0 w.w10.v0 v.b10.a0 acc
  let acc := stepSV w.w10.s1 w.w10.v1 v.b10.a1 acc
  let acc := stepSV w.w10.s2 w.w10.v2 v.b10.a2 acc
  let acc := stepSV w.w10.s3 w.w10.v3 v.b10.a3 acc
  let acc := stepSV w.w10.s4 w.w10.v4 v.b10.a4 acc
  let acc := stepSV w.w10.s5 w.w10.v5 v.b10.a5 acc
  let acc := stepSV w.w10.s6 w.w10.v6 v.b10.a6 acc
  let acc := stepSV w.w10.s7 w.w10.v7 v.b10.a7 acc
  let acc := stepSV w.w11.s0 w.w11.v0 v.b11.a0 acc
  let acc := stepSV w.w11.s1 w.w11.v1 v.b11.a1 acc
  let acc := stepSV w.w11.s2 w.w11.v2 v.b11.a2 acc
  let acc := stepSV w.w11.s3 w.w11.v3 v.b11.a3 acc
  let acc := stepSV w.w11.s4 w.w11.v4 v.b11.a4 acc
  let acc := stepSV w.w11.s5 w.w11.v5 v.b11.a5 acc
  let acc := stepSV w.w11.s6 w.w11.v6 v.b11.a6 acc
  let acc := stepSV w.w11.s7 w.w11.v7 v.b11.a7 acc
  let acc := stepSV w.w12.s0 w.w12.v0 v.b12.a0 acc
  let acc := stepSV w.w12.s1 w.w12.v1 v.b12.a1 acc
  let acc := stepSV w.w12.s2 w.w12.v2 v.b12.a2 acc
  let acc := stepSV w.w12.s3 w.w12.v3 v.b12.a3 acc
  let acc := stepSV w.w12.s4 w.w12.v4 v.b12.a4 acc
  let acc := stepSV w.w12.s5 w.w12.v5 v.b12.a5 acc
  let acc := stepSV w.w12.s6 w.w12.v6 v.b12.a6 acc
  let acc := stepSV w.w12.s7 w.w12.v7 v.b12.a7 acc
  acc &&& maskKeep

open Lean Meta Elab Tactic in
private partial def buildPolyPeelSV (lhs rhs : Expr) : MetaM Expr := do
  let lhs ← stepNoZeta lhs
  let rhs ← stepNoZeta rhs
  match lhs, rhs with
  | Expr.letE _ _ v1 b1 _, Expr.letE nm ty v2 b2 _ =>
    let fn1 := b1.getAppFn
    let args1 := b1.getAppArgs
    if fn1.isConstOf ``Nat.casesOn && args1.size == 4 then
      let α ← match args1[0]! with | Expr.lam _ _ dom _ => pure dom | _ => throwError "bad motive"
      let e1 := args1[1]!
      let e2 := v2
      let svArgs := e2.getAppArgs
      let he := mkApp4 (mkConst ``stepSV_def) svArgs[0]! svArgs[1]! svArgs[2]! svArgs[3]!
      let k1 := v1
      let k2 := Expr.lam nm ty b2 .default
      let hk ← withLocalDeclD `x (mkConst ``Nat) fun x => do
        let sub ← buildPolyPeelSV (k1.beta #[x]) (k2.beta #[x])
        mkLambdaFVars #[x] sub
      return mkApp7 (mkConst ``letStrict_peel_sv) α e1 e2 k1 k2 he hk
    else
      buildPolyPeelSV (b1.instantiate1 v1) (b2.instantiate1 v2)
  | _, _ =>
    mkEqRefl lhs

open Lean Meta Elab Tactic in
elab "prove_dotPolyVec_peel_sv" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := tgt.eq? | throwError "not eq"
  let prf ← buildPolyPeelSV lhs rhs
  goal.assign prf

private theorem dotPolyVec_as_octets (initSlack maskKeep : Nat) (w : Weight104) (v : Vec104) :
    dotPolyVec104 initSlack maskKeep w v =
      (dotOctetSeq w.w12 v.b12
        (dotOctetSeq w.w11 v.b11
          (dotOctetSeq w.w10 v.b10
            (dotOctetSeq w.w9 v.b9
              (dotOctetSeq w.w8 v.b8
                (dotOctetSeq w.w7 v.b7
                  (dotOctetSeq w.w6 v.b6
                    (dotOctetSeq w.w5 v.b5
                      (dotOctetSeq w.w4 v.b4
                        (dotOctetSeq w.w3 v.b3
                          (dotOctetSeq w.w2 v.b2
                            (dotOctetSeq w.w1 v.b1
                              (dotOctetSeq w.w0 v.b0 initSlack))))))))))))) &&& maskKeep := by
  have h1 : dotPolyVec104 initSlack maskKeep w v = dotPolyVecSeq104 initSlack maskKeep w v := by
    rcases w with ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
    rcases v with ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
    delta dotPolyVec104 dotPolyVecSeq104
    prove_dotPolyVec_peel_sv
  have h2 : dotPolyVecSeq104 initSlack maskKeep w v =
      (dotOctetSeqSV w.w12 v.b12
        (dotOctetSeqSV w.w11 v.b11
          (dotOctetSeqSV w.w10 v.b10
            (dotOctetSeqSV w.w9 v.b9
              (dotOctetSeqSV w.w8 v.b8
                (dotOctetSeqSV w.w7 v.b7
                  (dotOctetSeqSV w.w6 v.b6
                    (dotOctetSeqSV w.w5 v.b5
                      (dotOctetSeqSV w.w4 v.b4
                        (dotOctetSeqSV w.w3 v.b3
                          (dotOctetSeqSV w.w2 v.b2
                            (dotOctetSeqSV w.w1 v.b1
                              (dotOctetSeqSV w.w0 v.b0 initSlack))))))))))))) &&& maskKeep := rfl
  rw [h1, h2]
  simp only [dotOctetSeqSV_eq]

private def treeOctetZeroCPS {α : Type} (ueP : Nat) (b : Block8) (k : Nat → Nat → α) : α :=
  let bHalf := Nat.shiftLeft 1 35
  let mSlot := Nat.sub (Nat.shiftLeft 1 36) 1
  match b with
  | .mk vA vB vC vD vE vF vG vH =>
  k (((Nat.sub (Nat.land ueP mSlot) bHalf) * vA +
      (Nat.sub (Nat.land (Nat.shiftRight ueP 36) mSlot) bHalf) * vB) +
     ((Nat.sub (Nat.land (Nat.shiftRight ueP 72) mSlot) bHalf) * vC +
      (Nat.sub (Nat.land (Nat.shiftRight ueP 108) mSlot) bHalf) * vD) +
     (((Nat.sub (Nat.land (Nat.shiftRight ueP 144) mSlot) bHalf) * vE +
       (Nat.sub (Nat.land (Nat.shiftRight ueP 180) mSlot) bHalf) * vF) +
      ((Nat.sub (Nat.land (Nat.shiftRight ueP 216) mSlot) bHalf) * vG +
       (Nat.sub (Nat.land (Nat.shiftRight ueP 252) mSlot) bHalf) * vH)))
    (((Nat.sub bHalf (Nat.land ueP mSlot)) * vA +
      (Nat.sub bHalf (Nat.land (Nat.shiftRight ueP 36) mSlot)) * vB) +
     ((Nat.sub bHalf (Nat.land (Nat.shiftRight ueP 72) mSlot)) * vC +
      (Nat.sub bHalf (Nat.land (Nat.shiftRight ueP 108) mSlot)) * vD) +
     (((Nat.sub bHalf (Nat.land (Nat.shiftRight ueP 144) mSlot)) * vE +
       (Nat.sub bHalf (Nat.land (Nat.shiftRight ueP 180) mSlot)) * vF) +
      ((Nat.sub bHalf (Nat.land (Nat.shiftRight ueP 216) mSlot)) * vG +
       (Nat.sub bHalf (Nat.land (Nat.shiftRight ueP 252) mSlot)) * vH)))

private theorem treeOctetZeroCPS_eq {α : Type} (ueP : Nat) (b : Block8) (k : Nat → Nat → α) :
    treeOctetZeroCPS ueP b k = k (octetPosVal ueP 0 b) (octetNegVal ueP 0 b) := by
  cases b
  unfold treeOctetZeroCPS octetPosVal octetNegVal
  have hsh : Nat.shiftRight ueP 0 = ueP := Nat.shiftRight_zero
  simp only [Nat.zero_add, hsh]

private def treeOctetShiftCPS {α : Type} (ueP : Nat)
    (sA sB sC sD sE sF sG sH : Nat) (b : Block8) (k : Nat → Nat → α) : α :=
  let bHalf := Nat.shiftLeft 1 35
  let mSlot := Nat.sub (Nat.shiftLeft 1 36) 1
  match b with
  | .mk vA vB vC vD vE vF vG vH =>
  k (((Nat.sub (Nat.land (Nat.shiftRight ueP sA) mSlot) bHalf) * vA +
      (Nat.sub (Nat.land (Nat.shiftRight ueP sB) mSlot) bHalf) * vB) +
     ((Nat.sub (Nat.land (Nat.shiftRight ueP sC) mSlot) bHalf) * vC +
      (Nat.sub (Nat.land (Nat.shiftRight ueP sD) mSlot) bHalf) * vD) +
     (((Nat.sub (Nat.land (Nat.shiftRight ueP sE) mSlot) bHalf) * vE +
       (Nat.sub (Nat.land (Nat.shiftRight ueP sF) mSlot) bHalf) * vF) +
      ((Nat.sub (Nat.land (Nat.shiftRight ueP sG) mSlot) bHalf) * vG +
       (Nat.sub (Nat.land (Nat.shiftRight ueP sH) mSlot) bHalf) * vH)))
    (((Nat.sub bHalf (Nat.land (Nat.shiftRight ueP sA) mSlot)) * vA +
      (Nat.sub bHalf (Nat.land (Nat.shiftRight ueP sB) mSlot)) * vB) +
     ((Nat.sub bHalf (Nat.land (Nat.shiftRight ueP sC) mSlot)) * vC +
      (Nat.sub bHalf (Nat.land (Nat.shiftRight ueP sD) mSlot)) * vD) +
     (((Nat.sub bHalf (Nat.land (Nat.shiftRight ueP sE) mSlot)) * vE +
       (Nat.sub bHalf (Nat.land (Nat.shiftRight ueP sF) mSlot)) * vF) +
      ((Nat.sub bHalf (Nat.land (Nat.shiftRight ueP sG) mSlot)) * vG +
       (Nat.sub bHalf (Nat.land (Nat.shiftRight ueP sH) mSlot)) * vH)))

private theorem treeOctetShiftCPS_eq {α : Type} (ueP base : Nat) (b : Block8) (k : Nat → Nat → α) :
    treeOctetShiftCPS ueP base (base + 36) (base + 72) (base + 108)
      (base + 144) (base + 180) (base + 216) (base + 252) b k =
    k (octetPosVal ueP base b) (octetNegVal ueP base b) := by
  cases b
  rfl

private theorem dotPolyTreePrim_as_octets (initSlack maskKeep ueP : Nat) (v : Vec104) :
    dotPolyTreePrim initSlack maskKeep ueP v =
      ((initSlack +
        ((((((((((((octetPosVal ueP 0 v.b0 + octetPosVal ueP 288 v.b1) +
          octetPosVal ueP 576 v.b2) + octetPosVal ueP 864 v.b3) +
          octetPosVal ueP 1152 v.b4) + octetPosVal ueP 1440 v.b5) +
          octetPosVal ueP 1728 v.b6) + octetPosVal ueP 2016 v.b7) +
          octetPosVal ueP 2304 v.b8) + octetPosVal ueP 2592 v.b9) +
          octetPosVal ueP 2880 v.b10) + octetPosVal ueP 3168 v.b11) +
          octetPosVal ueP 3456 v.b12)) -
        ((((((((((((octetNegVal ueP 0 v.b0 + octetNegVal ueP 288 v.b1) +
          octetNegVal ueP 576 v.b2) + octetNegVal ueP 864 v.b3) +
          octetNegVal ueP 1152 v.b4) + octetNegVal ueP 1440 v.b5) +
          octetNegVal ueP 1728 v.b6) + octetNegVal ueP 2016 v.b7) +
          octetNegVal ueP 2304 v.b8) + octetNegVal ueP 2592 v.b9) +
          octetNegVal ueP 2880 v.b10) + octetNegVal ueP 3168 v.b11) +
          octetNegVal ueP 3456 v.b12)) &&& maskKeep := by
  have hPos : ∀ (base : Nat) (b : Block8),
      octetPosPrim (Nat.shiftLeft 1 35) (Nat.sub (Nat.shiftLeft 1 36) 1) ueP base b =
        octetPosVal ueP base b := by
    intro base b; cases b
    unfold octetPosPrim octetPosVal
    simp only [prim_add, prim_sub, prim_mul, prim_land, prim_shl, prim_shr]
  have hNeg : ∀ (base : Nat) (b : Block8),
      octetNegPrim (Nat.shiftLeft 1 35) (Nat.sub (Nat.shiftLeft 1 36) 1) ueP base b =
        octetNegVal ueP base b := by
    intro base b; cases b
    unfold octetNegPrim octetNegVal
    simp only [prim_add, prim_sub, prim_mul, prim_land, prim_shl, prim_shr]
  unfold dotPolyTreePrim
  dsimp only
  simp only [hPos, hNeg]
  simp only [prim_add, prim_sub, prim_land]

theorem dotPolyTreePrim_eq {cap : Nat} (initSlack maskKeep ueP : Nat) {v : Vec104}
    (hv : VecBounded cap v) (hslack : 104 * ((1 <<< 35) * cap) ≤ initSlack) :
    dotPolyTreePrim initSlack maskKeep ueP v =
      dotPolyVec104 initSlack maskKeep (mkWeightAtShifts ueP) v := by
  rw [dotPolyVec_as_octets, dotPolyTreePrim_as_octets]
  unfold mkWeightAtShifts
  dsimp only
  rcases hv with ⟨hZero, hOne, hTwo, hThree, hFour, hFive, hSix, hSeven, hEight, hNine, hTen, hEleven, hTwelve⟩
  have nZero := octetNegVal_le ueP 0 hZero
  have nOne := octetNegVal_le ueP 288 hOne
  have nTwo := octetNegVal_le ueP 576 hTwo
  have nThree := octetNegVal_le ueP 864 hThree
  have nFour := octetNegVal_le ueP 1152 hFour
  have nFive := octetNegVal_le ueP 1440 hFive
  have nSix := octetNegVal_le ueP 1728 hSix
  have nSeven := octetNegVal_le ueP 2016 hSeven
  have nEight := octetNegVal_le ueP 2304 hEight
  have nNine := octetNegVal_le ueP 2592 hNine
  have nTen := octetNegVal_le ueP 2880 hTen
  have nEleven := octetNegVal_le ueP 3168 hEleven
  have nTwelve := octetNegVal_le ueP 3456 hTwelve
  rw [dotOctetSeq_eq ueP 0 hZero initSlack (by omega)]
  rw [dotOctetSeq_eq ueP 288 hOne _ (by omega), add_sub_chain_two _ _ _ _ _ (by omega)]
  rw [dotOctetSeq_eq ueP 576 hTwo _ (by omega), add_sub_chain_two _ _ _ _ _ (by omega)]
  rw [dotOctetSeq_eq ueP 864 hThree _ (by omega), add_sub_chain_two _ _ _ _ _ (by omega)]
  rw [dotOctetSeq_eq ueP 1152 hFour _ (by omega), add_sub_chain_two _ _ _ _ _ (by omega)]
  rw [dotOctetSeq_eq ueP 1440 hFive _ (by omega), add_sub_chain_two _ _ _ _ _ (by omega)]
  rw [dotOctetSeq_eq ueP 1728 hSix _ (by omega), add_sub_chain_two _ _ _ _ _ (by omega)]
  rw [dotOctetSeq_eq ueP 2016 hSeven _ (by omega), add_sub_chain_two _ _ _ _ _ (by omega)]
  rw [dotOctetSeq_eq ueP 2304 hEight _ (by omega), add_sub_chain_two _ _ _ _ _ (by omega)]
  rw [dotOctetSeq_eq ueP 2592 hNine _ (by omega), add_sub_chain_two _ _ _ _ _ (by omega)]
  rw [dotOctetSeq_eq ueP 2880 hTen _ (by omega), add_sub_chain_two _ _ _ _ _ (by omega)]
  rw [dotOctetSeq_eq ueP 3168 hEleven _ (by omega), add_sub_chain_two _ _ _ _ _ (by omega)]
  rw [dotOctetSeq_eq ueP 3456 hTwelve _ (by omega), add_sub_chain_two _ _ _ _ _ (by omega)]

/-! ### Stage-Two Chunked Pair Accumulation Equivalence Proof (Opaque Quad Sums, Zero `Nat.sub` in `omega`) -/

def PairsBounded (cap : Nat) : List StagePairRecord → Prop
  | [] => True
  | p :: ps => p.evVal ≤ cap ∧ p.odVal ≤ cap ∧ PairsBounded cap ps

private theorem withinPairCap_imp :
    ∀ (k : Nat) (ps : List StagePairRecord),
      withinPairCap k ps = true → ps.length ≤ k
  | _, [], _ => Nat.zero_le _
  | 0, _ :: _, h => by cases h
  | k + 1, _ :: rest, h => Nat.succ_le_succ (withinPairCap_imp k rest h)

private def quadPosEv (qShift : Nat) (pA pB pC pD : StagePairRecord) : Nat :=
  let bHalf := 1 <<< 35
  let mSlot := (1 <<< 36) - 1
  ((Nat.sub (Nat.land (Nat.shiftRight pA.veRaw qShift) mSlot) bHalf) * pA.evVal +
   (Nat.sub (Nat.land (Nat.shiftRight pB.veRaw qShift) mSlot) bHalf) * pB.evVal) +
  ((Nat.sub (Nat.land (Nat.shiftRight pC.veRaw qShift) mSlot) bHalf) * pC.evVal +
   (Nat.sub (Nat.land (Nat.shiftRight pD.veRaw qShift) mSlot) bHalf) * pD.evVal)

private def quadNegEv (qShift : Nat) (pA pB pC pD : StagePairRecord) : Nat :=
  let bHalf := 1 <<< 35
  let mSlot := (1 <<< 36) - 1
  ((Nat.sub bHalf (Nat.land (Nat.shiftRight pA.veRaw qShift) mSlot)) * pA.evVal +
   (Nat.sub bHalf (Nat.land (Nat.shiftRight pB.veRaw qShift) mSlot)) * pB.evVal) +
  ((Nat.sub bHalf (Nat.land (Nat.shiftRight pC.veRaw qShift) mSlot)) * pC.evVal +
   (Nat.sub bHalf (Nat.land (Nat.shiftRight pD.veRaw qShift) mSlot)) * pD.evVal)

private def quadPosOd (qShift : Nat) (pA pB pC pD : StagePairRecord) : Nat :=
  let bHalf := 1 <<< 35
  let mSlot := (1 <<< 36) - 1
  ((Nat.sub (Nat.land (Nat.shiftRight pA.voRaw qShift) mSlot) bHalf) * pA.odVal +
   (Nat.sub (Nat.land (Nat.shiftRight pB.voRaw qShift) mSlot) bHalf) * pB.odVal) +
  ((Nat.sub (Nat.land (Nat.shiftRight pC.voRaw qShift) mSlot) bHalf) * pC.odVal +
   (Nat.sub (Nat.land (Nat.shiftRight pD.voRaw qShift) mSlot) bHalf) * pD.odVal)

private def quadNegOd (qShift : Nat) (pA pB pC pD : StagePairRecord) : Nat :=
  let bHalf := 1 <<< 35
  let mSlot := (1 <<< 36) - 1
  ((Nat.sub bHalf (Nat.land (Nat.shiftRight pA.voRaw qShift) mSlot)) * pA.odVal +
   (Nat.sub bHalf (Nat.land (Nat.shiftRight pB.voRaw qShift) mSlot)) * pB.odVal) +
  ((Nat.sub bHalf (Nat.land (Nat.shiftRight pC.voRaw qShift) mSlot)) * pC.odVal +
   (Nat.sub bHalf (Nat.land (Nat.shiftRight pD.voRaw qShift) mSlot)) * pD.odVal)

private theorem quadEv_eq {cap : Nat} (qShift : Nat)
    (pA pB pC pD : StagePairRecord) (rest : List StagePairRecord) (acc : Nat)
    (hA : pA.evVal ≤ cap) (hB : pB.evVal ≤ cap) (hC : pC.evVal ≤ cap) (hD : pD.evVal ≤ cap)
    (hacc : 4 * ((1 <<< 35) * cap) ≤ acc) :
    foldCoordEvOne (1 <<< 35) ((1 <<< 36) - 1) qShift (pA :: pB :: pC :: pD :: rest) acc =
      foldCoordEvOne (1 <<< 35) ((1 <<< 36) - 1) qShift rest
        ((acc + quadPosEv qShift pA pB pC pD) - quadNegEv qShift pA pB pC pD) := by
  conv_lhs => unfold foldCoordEvOne; unfold foldCoordEvOne; unfold foldCoordEvOne; unfold foldCoordEvOne
  elim_nat_strict
  simp only [ natRec_const_zero, letPrimNat_eval, prim_add, prim_sub, prim_mul, prim_zero]
  change foldCoordEvOne (1 <<< 35) ((1 <<< 36) - 1) qShift rest
    (stepSignedVal (mkSlotSign (1 <<< 35) ((1 <<< 36) - 1) pD.veRaw qShift)
      (mkSlotMag (1 <<< 35) ((1 <<< 36) - 1) pD.veRaw qShift) pD.evVal
      (stepSignedVal (mkSlotSign (1 <<< 35) ((1 <<< 36) - 1) pC.veRaw qShift)
        (mkSlotMag (1 <<< 35) ((1 <<< 36) - 1) pC.veRaw qShift) pC.evVal
        (stepSignedVal (mkSlotSign (1 <<< 35) ((1 <<< 36) - 1) pB.veRaw qShift)
          (mkSlotMag (1 <<< 35) ((1 <<< 36) - 1) pB.veRaw qShift) pB.evVal
          (stepSignedVal (mkSlotSign (1 <<< 35) ((1 <<< 36) - 1) pA.veRaw qShift)
            (mkSlotMag (1 <<< 35) ((1 <<< 36) - 1) pA.veRaw qShift) pA.evVal acc)))) = _
  rw [stepSignedVal_slot_eq, stepSignedVal_slot_eq, stepSignedVal_slot_eq, stepSignedVal_slot_eq]
  apply congrArg (foldCoordEvOne (1 <<< 35) ((1 <<< 36) - 1) qShift rest)
  unfold quadPosEv quadNegEv
  refine add_sub_chain_four _ _ _ _ _ _ _ _ _ (Nat.le_trans ?_ hacc)
  exact sum_four_flat_le
    (negSlot_mul_le (1 <<< 35) _ pA.evVal cap hA)
    (negSlot_mul_le (1 <<< 35) _ pB.evVal cap hB)
    (negSlot_mul_le (1 <<< 35) _ pC.evVal cap hC)
    (negSlot_mul_le (1 <<< 35) _ pD.evVal cap hD)

private theorem quadOd_eq {cap : Nat} (qShift : Nat)
    (pA pB pC pD : StagePairRecord) (rest : List StagePairRecord) (acc : Nat)
    (hA : pA.odVal ≤ cap) (hB : pB.odVal ≤ cap) (hC : pC.odVal ≤ cap) (hD : pD.odVal ≤ cap)
    (hacc : 4 * ((1 <<< 35) * cap) ≤ acc) :
    foldCoordOdOne (1 <<< 35) ((1 <<< 36) - 1) qShift (pA :: pB :: pC :: pD :: rest) acc =
      foldCoordOdOne (1 <<< 35) ((1 <<< 36) - 1) qShift rest
        ((acc + quadPosOd qShift pA pB pC pD) - quadNegOd qShift pA pB pC pD) := by
  conv_lhs => unfold foldCoordOdOne; unfold foldCoordOdOne; unfold foldCoordOdOne; unfold foldCoordOdOne
  elim_nat_strict
  simp only [ natRec_const_zero, letPrimNat_eval, prim_add, prim_sub, prim_mul, prim_zero]
  change foldCoordOdOne (1 <<< 35) ((1 <<< 36) - 1) qShift rest
    (stepSignedVal (mkSlotSign (1 <<< 35) ((1 <<< 36) - 1) pD.voRaw qShift)
      (mkSlotMag (1 <<< 35) ((1 <<< 36) - 1) pD.voRaw qShift) pD.odVal
      (stepSignedVal (mkSlotSign (1 <<< 35) ((1 <<< 36) - 1) pC.voRaw qShift)
        (mkSlotMag (1 <<< 35) ((1 <<< 36) - 1) pC.voRaw qShift) pC.odVal
        (stepSignedVal (mkSlotSign (1 <<< 35) ((1 <<< 36) - 1) pB.voRaw qShift)
          (mkSlotMag (1 <<< 35) ((1 <<< 36) - 1) pB.voRaw qShift) pB.odVal
          (stepSignedVal (mkSlotSign (1 <<< 35) ((1 <<< 36) - 1) pA.voRaw qShift)
            (mkSlotMag (1 <<< 35) ((1 <<< 36) - 1) pA.voRaw qShift) pA.odVal acc)))) = _
  rw [stepSignedVal_slot_eq, stepSignedVal_slot_eq, stepSignedVal_slot_eq, stepSignedVal_slot_eq]
  apply congrArg (foldCoordOdOne (1 <<< 35) ((1 <<< 36) - 1) qShift rest)
  unfold quadPosOd quadNegOd
  refine add_sub_chain_four _ _ _ _ _ _ _ _ _ (Nat.le_trans ?_ hacc)
  exact sum_four_flat_le
    (negSlot_mul_le (1 <<< 35) _ pA.odVal cap hA)
    (negSlot_mul_le (1 <<< 35) _ pB.odVal cap hB)
    (negSlot_mul_le (1 <<< 35) _ pC.odVal cap hC)
    (negSlot_mul_le (1 <<< 35) _ pD.odVal cap hD)

private theorem quadNegEv_le {cap : Nat} (qShift : Nat)
    (pA pB pC pD : StagePairRecord)
    (hA : pA.evVal ≤ cap) (hB : pB.evVal ≤ cap) (hC : pC.evVal ≤ cap) (hD : pD.evVal ≤ cap) :
    quadNegEv qShift pA pB pC pD ≤ 4 * ((1 <<< 35) * cap) :=
  sum_four_le
    (negSlot_mul_le (1 <<< 35) _ pA.evVal cap hA)
    (negSlot_mul_le (1 <<< 35) _ pB.evVal cap hB)
    (negSlot_mul_le (1 <<< 35) _ pC.evVal cap hC)
    (negSlot_mul_le (1 <<< 35) _ pD.evVal cap hD)

private theorem quadNegOd_le {cap : Nat} (qShift : Nat)
    (pA pB pC pD : StagePairRecord)
    (hA : pA.odVal ≤ cap) (hB : pB.odVal ≤ cap) (hC : pC.odVal ≤ cap) (hD : pD.odVal ≤ cap) :
    quadNegOd qShift pA pB pC pD ≤ 4 * ((1 <<< 35) * cap) :=
  sum_four_le
    (negSlot_mul_le (1 <<< 35) _ pA.odVal cap hA)
    (negSlot_mul_le (1 <<< 35) _ pB.odVal cap hB)
    (negSlot_mul_le (1 <<< 35) _ pC.odVal cap hC)
    (negSlot_mul_le (1 <<< 35) _ pD.odVal cap hD)

private theorem foldCoordEvChunked_step (fuel qShift : Nat)
    (pAA pAB pAC pAD pBA pBB pBC pBD pCA pCB pCC pCD pDA pDB pDC pDD : StagePairRecord)
    (rest : List StagePairRecord) (acc : Nat) :
    foldCoordEvChunked (fuel + 1) (1 <<< 35) ((1 <<< 36) - 1) qShift
      (pAA :: pAB :: pAC :: pAD :: pBA :: pBB :: pBC :: pBD ::
       pCA :: pCB :: pCC :: pCD :: pDA :: pDB :: pDC :: pDD :: rest) acc =
    foldCoordEvChunked fuel (1 <<< 35) ((1 <<< 36) - 1) qShift rest
      ((acc +
        (((quadPosEv qShift pAA pAB pAC pAD + quadPosEv qShift pBA pBB pBC pBD) +
          quadPosEv qShift pCA pCB pCC pCD) + quadPosEv qShift pDA pDB pDC pDD)) -
       (((quadNegEv qShift pAA pAB pAC pAD + quadNegEv qShift pBA pBB pBC pBD) +
          quadNegEv qShift pCA pCB pCC pCD) + quadNegEv qShift pDA pDB pDC pDD)) := by
  change foldCoordEvChunkedMatch (1 <<< 35) ((1 <<< 36) - 1) qShift
    (foldCoordEvChunked fuel (1 <<< 35) ((1 <<< 36) - 1) qShift)
    (foldCoordEvOne (1 <<< 35) ((1 <<< 36) - 1) qShift)
    (pAA :: pAB :: pAC :: pAD :: pBA :: pBB :: pBC :: pBD ::
     pCA :: pCB :: pCC :: pCD :: pDA :: pDB :: pDC :: pDD :: rest) acc = _
  conv_lhs => delta foldCoordEvChunkedMatch withQuadStagePairs; dsimp only []
  elim_nat_strict
  apply congrArg (foldCoordEvChunked fuel (1 <<< 35) ((1 <<< 36) - 1) qShift rest)
  unfold quadPosEv quadNegEv
  simp only [prim_add, prim_sub, prim_mul, prim_land, prim_shl, prim_shr]

private theorem foldCoordOdChunked_step (fuel qShift : Nat)
    (pAA pAB pAC pAD pBA pBB pBC pBD pCA pCB pCC pCD pDA pDB pDC pDD : StagePairRecord)
    (rest : List StagePairRecord) (acc : Nat) :
    foldCoordOdChunked (fuel + 1) (1 <<< 35) ((1 <<< 36) - 1) qShift
      (pAA :: pAB :: pAC :: pAD :: pBA :: pBB :: pBC :: pBD ::
       pCA :: pCB :: pCC :: pCD :: pDA :: pDB :: pDC :: pDD :: rest) acc =
    foldCoordOdChunked fuel (1 <<< 35) ((1 <<< 36) - 1) qShift rest
      ((acc +
        (((quadPosOd qShift pAA pAB pAC pAD + quadPosOd qShift pBA pBB pBC pBD) +
          quadPosOd qShift pCA pCB pCC pCD) + quadPosOd qShift pDA pDB pDC pDD)) -
       (((quadNegOd qShift pAA pAB pAC pAD + quadNegOd qShift pBA pBB pBC pBD) +
          quadNegOd qShift pCA pCB pCC pCD) + quadNegOd qShift pDA pDB pDC pDD)) := by
  change foldCoordOdChunkedMatch (1 <<< 35) ((1 <<< 36) - 1) qShift
    (foldCoordOdChunked fuel (1 <<< 35) ((1 <<< 36) - 1) qShift)
    (foldCoordOdOne (1 <<< 35) ((1 <<< 36) - 1) qShift)
    (pAA :: pAB :: pAC :: pAD :: pBA :: pBB :: pBC :: pBD ::
     pCA :: pCB :: pCC :: pCD :: pDA :: pDB :: pDC :: pDD :: rest) acc = _
  conv_lhs => delta foldCoordOdChunkedMatch withQuadStagePairs; dsimp only []
  elim_nat_strict
  apply congrArg (foldCoordOdChunked fuel (1 <<< 35) ((1 <<< 36) - 1) qShift rest)
  unfold quadPosOd quadNegOd
  simp only [prim_add, prim_sub, prim_mul, prim_land, prim_shl, prim_shr]

private theorem foldCoordEvChunkedMatch_short (bHalf mSlot qShift : Nat)
    (onChunk onShort : List StagePairRecord → Nat → Nat)
    (xs : List StagePairRecord) (acc : Nat) (hlen : xs.length < 16) :
    foldCoordEvChunkedMatch bHalf mSlot qShift onChunk onShort xs acc = onShort xs acc := by
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with
  | nil => rfl
  | cons _ xs =>
      simp only [List.length_cons] at hlen
      omega

private theorem foldCoordOdChunkedMatch_short (bHalf mSlot qShift : Nat)
    (onChunk onShort : List StagePairRecord → Nat → Nat)
    (xs : List StagePairRecord) (acc : Nat) (hlen : xs.length < 16) :
    foldCoordOdChunkedMatch bHalf mSlot qShift onChunk onShort xs acc = onShort xs acc := by
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with | nil => rfl | cons _ xs =>
  cases xs with
  | nil => rfl
  | cons _ xs =>
      simp only [List.length_cons] at hlen
      omega

private theorem pop16_or_lt (xs : List StagePairRecord) :
    xs.length < 16 ∨
    ∃ pAA pAB pAC pAD pBA pBB pBC pBD pCA pCB pCC pCD pDA pDB pDC pDD rest,
      xs = pAA :: pAB :: pAC :: pAD :: pBA :: pBB :: pBC :: pBD ::
           pCA :: pCB :: pCC :: pCD :: pDA :: pDB :: pDC :: pDD :: rest := by
  cases xs with | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega) | cons a1 xs =>
  cases xs with | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega) | cons a2 xs =>
  cases xs with | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega) | cons a3 xs =>
  cases xs with | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega) | cons a4 xs =>
  cases xs with | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega) | cons a5 xs =>
  cases xs with | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega) | cons a6 xs =>
  cases xs with | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega) | cons a7 xs =>
  cases xs with | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega) | cons a8 xs =>
  cases xs with | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega) | cons a9 xs =>
  cases xs with | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega) | cons a10 xs =>
  cases xs with | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega) | cons a11 xs =>
  cases xs with | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega) | cons a12 xs =>
  cases xs with | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega) | cons a13 xs =>
  cases xs with | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega) | cons a14 xs =>
  cases xs with | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega) | cons a15 xs =>
  cases xs with
  | nil => exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega)
  | cons a16 rest =>
      exact Or.inr ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, rest, rfl⟩

private theorem foldCoordEvChunked_eq {cap : Nat} (qShift : Nat) :
    ∀ (fuel : Nat) (ps : List StagePairRecord) (acc : Nat),
      PairsBounded cap ps →
      ps.length * ((1 <<< 35) * cap) ≤ acc →
      foldCoordEvChunked fuel (1 <<< 35) ((1 <<< 36) - 1) qShift ps acc =
        foldCoordEvOne (1 <<< 35) ((1 <<< 36) - 1) qShift ps acc := by
  intro fuel
  induction fuel with
  | zero =>
      intro ps acc _ _
      rfl
  | succ fuel ih =>
      intro ps acc hbd hacc
      rcases pop16_or_lt ps with hlt | ⟨pAA, pAB, pAC, pAD, pBA, pBB, pBC, pBD, pCA, pCB, pCC, pCD, pDA, pDB, pDC, pDD, rest, rfl⟩
      · exact foldCoordEvChunkedMatch_short (1 <<< 35) ((1 <<< 36) - 1) qShift
          (foldCoordEvChunked fuel (1 <<< 35) ((1 <<< 36) - 1) qShift)
          (foldCoordEvOne (1 <<< 35) ((1 <<< 36) - 1) qShift) ps acc hlt
      · rcases hbd with ⟨hAA, _, hbd⟩; rcases hbd with ⟨hAB, _, hbd⟩
        rcases hbd with ⟨hAC, _, hbd⟩; rcases hbd with ⟨hAD, _, hbd⟩
        rcases hbd with ⟨hBA, _, hbd⟩; rcases hbd with ⟨hBB, _, hbd⟩
        rcases hbd with ⟨hBC, _, hbd⟩; rcases hbd with ⟨hBD, _, hbd⟩
        rcases hbd with ⟨hCA, _, hbd⟩; rcases hbd with ⟨hCB, _, hbd⟩
        rcases hbd with ⟨hCC, _, hbd⟩; rcases hbd with ⟨hCD, _, hbd⟩
        rcases hbd with ⟨hDA, _, hbd⟩; rcases hbd with ⟨hDB, _, hbd⟩
        rcases hbd with ⟨hDC, _, hbd⟩; rcases hbd with ⟨hDD, _, hrest⟩
        have hmulChunk : rest.length * ((1 <<< 35) * cap) + 16 * ((1 <<< 35) * cap) ≤ acc := by
          rw [← Nat.add_mul]; simpa [List.length_cons] using hacc
        have nQZero := quadNegEv_le qShift pAA pAB pAC pAD hAA hAB hAC hAD
        have nQOne := quadNegEv_le qShift pBA pBB pBC pBD hBA hBB hBC hBD
        have nQTwo := quadNegEv_le qShift pCA pCB pCC pCD hCA hCB hCC hCD
        have nQThree := quadNegEv_le qShift pDA pDB pDC pDD hDA hDB hDC hDD
        rw [foldCoordEvChunked_step]
        rw [quadEv_eq qShift pAA pAB pAC pAD _ acc hAA hAB hAC hAD (by omega)]
        rw [quadEv_eq qShift pBA pBB pBC pBD _ _ hBA hBB hBC hBD (by omega),
            add_sub_chain_two _ _ _ _ _ (by omega)]
        rw [quadEv_eq qShift pCA pCB pCC pCD _ _ hCA hCB hCC hCD (by omega),
            add_sub_chain_two _ _ _ _ _ (by omega)]
        rw [quadEv_eq qShift pDA pDB pDC pDD rest _ hDA hDB hDC hDD (by omega),
            add_sub_chain_two _ _ _ _ _ (by omega)]
        exact ih rest _ hrest (by omega)

private theorem foldCoordOdChunked_eq {cap : Nat} (qShift : Nat) :
    ∀ (fuel : Nat) (ps : List StagePairRecord) (acc : Nat),
      PairsBounded cap ps →
      ps.length * ((1 <<< 35) * cap) ≤ acc →
      foldCoordOdChunked fuel (1 <<< 35) ((1 <<< 36) - 1) qShift ps acc =
        foldCoordOdOne (1 <<< 35) ((1 <<< 36) - 1) qShift ps acc := by
  intro fuel
  induction fuel with
  | zero =>
      intro ps acc _ _
      rfl
  | succ fuel ih =>
      intro ps acc hbd hacc
      rcases pop16_or_lt ps with hlt | ⟨pAA, pAB, pAC, pAD, pBA, pBB, pBC, pBD, pCA, pCB, pCC, pCD, pDA, pDB, pDC, pDD, rest, rfl⟩
      · exact foldCoordOdChunkedMatch_short (1 <<< 35) ((1 <<< 36) - 1) qShift
          (foldCoordOdChunked fuel (1 <<< 35) ((1 <<< 36) - 1) qShift)
          (foldCoordOdOne (1 <<< 35) ((1 <<< 36) - 1) qShift) ps acc hlt
      · rcases hbd with ⟨_, hAA, hbd⟩; rcases hbd with ⟨_, hAB, hbd⟩
        rcases hbd with ⟨_, hAC, hbd⟩; rcases hbd with ⟨_, hAD, hbd⟩
        rcases hbd with ⟨_, hBA, hbd⟩; rcases hbd with ⟨_, hBB, hbd⟩
        rcases hbd with ⟨_, hBC, hbd⟩; rcases hbd with ⟨_, hBD, hbd⟩
        rcases hbd with ⟨_, hCA, hbd⟩; rcases hbd with ⟨_, hCB, hbd⟩
        rcases hbd with ⟨_, hCC, hbd⟩; rcases hbd with ⟨_, hCD, hbd⟩
        rcases hbd with ⟨_, hDA, hbd⟩; rcases hbd with ⟨_, hDB, hbd⟩
        rcases hbd with ⟨_, hDC, hbd⟩; rcases hbd with ⟨_, hDD, hrest⟩
        have hmulChunk : rest.length * ((1 <<< 35) * cap) + 16 * ((1 <<< 35) * cap) ≤ acc := by
          rw [← Nat.add_mul]; simpa [List.length_cons] using hacc
        have nQZero := quadNegOd_le qShift pAA pAB pAC pAD hAA hAB hAC hAD
        have nQOne := quadNegOd_le qShift pBA pBB pBC pBD hBA hBB hBC hBD
        have nQTwo := quadNegOd_le qShift pCA pCB pCC pCD hCA hCB hCC hCD
        have nQThree := quadNegOd_le qShift pDA pDB pDC pDD hDA hDB hDC hDD
        rw [foldCoordOdChunked_step]
        rw [quadOd_eq qShift pAA pAB pAC pAD _ acc hAA hAB hAC hAD (by omega)]
        rw [quadOd_eq qShift pBA pBB pBC pBD _ _ hBA hBB hBC hBD (by omega),
            add_sub_chain_two _ _ _ _ _ (by omega)]
        rw [quadOd_eq qShift pCA pCB pCC pCD _ _ hCA hCB hCC hCD (by omega),
            add_sub_chain_two _ _ _ _ _ (by omega)]
        rw [quadOd_eq qShift pDA pDB pDC pDD rest _ hDA hDB hDC hDD (by omega),
            add_sub_chain_two _ _ _ _ _ (by omega)]
        exact ih rest _ hrest (by omega)

theorem foldCoordEvChecked_eq {cap : Nat} (qShift initSlack : Nat)
    (ps : List StagePairRecord) (hbd : PairsBounded cap ps)
    (hslack : 1024 * ((1 <<< 35) * cap) ≤ initSlack) :
    foldCoordEvChecked (withinPairCap 1024 ps) (1 <<< 35) ((1 <<< 36) - 1) qShift ps initSlack =
      foldCoordEvOne (1 <<< 35) ((1 <<< 36) - 1) qShift ps initSlack := by
  delta foldCoordEvChecked
  cases hcap : withinPairCap 1024 ps
  · rfl
  · have hlen : ps.length ≤ 1024 := withinPairCap_imp 1024 ps hcap
    have hmul : ps.length * ((1 <<< 35) * cap) ≤ initSlack :=
      Nat.le_trans (Nat.mul_le_mul_right ((1 <<< 35) * cap) hlen) hslack
    exact foldCoordEvChunked_eq qShift 64 ps initSlack hbd hmul

theorem foldCoordOdChecked_eq {cap : Nat} (qShift initSlack : Nat)
    (ps : List StagePairRecord) (hbd : PairsBounded cap ps)
    (hslack : 1024 * ((1 <<< 35) * cap) ≤ initSlack) :
    foldCoordOdChecked (withinPairCap 1024 ps) (1 <<< 35) ((1 <<< 36) - 1) qShift ps initSlack =
      foldCoordOdOne (1 <<< 35) ((1 <<< 36) - 1) qShift ps initSlack := by
  delta foldCoordOdChecked
  cases hcap : withinPairCap 1024 ps
  · rfl
  · have hlen : ps.length ≤ 1024 := withinPairCap_imp 1024 ps hcap
    have hmul : ps.length * ((1 <<< 35) * cap) ≤ initSlack :=
      Nat.le_trans (Nat.mul_le_mul_right ((1 <<< 35) * cap) hlen) hslack
    exact foldCoordOdChunked_eq qShift 64 ps initSlack hbd hmul

end TruthMines.RealGrothendieckConstant
