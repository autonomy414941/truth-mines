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
  let ctx ← Simp.mkContext (config := { zeta := true, beta := true, zetaDelta := false, iota := false, proj := false, eta := false })
  let res ← Simp.main tgt ctx (methods := {
    pre := fun e => do
      if let some (rhs, prf) := matchStrictLetPre e then
        return .visit { expr := rhs, proof? := some prf }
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
  unfold unpackOctetPrimCPS unpackWeight8CPS
  elim_nat_strict
  simp only [prim_add, prim_sub, prim_land, prim_shl, prim_shr, prim_zero]

theorem unpackFullPrimCPS_eq {α : Type} (packed : Nat) (k : Weight104 → α) :
    unpackFullPrimCPS packed k = unpackWeight104CPS packed k := by
  unfold unpackFullPrimCPS unpackWeight104CPS
  dsimp only
  simp only [prim_sub, prim_shl, unpackOctetPrimCPS_eq]

theorem shrVecPrim_eq (mK bK keepK addK : Nat) (v : Vec104) :
    shrVecPrim mK bK keepK addK v = shr32Vec128 mK bK keepK addK v := by
  unfold shrVecPrim shr32Vec128
  elim_nat_strict
  simp only [prim_add, prim_land, prim_shr, prim_zero]

private theorem maskVecPrim_eq (mKeep : Nat) (v : Vec104) :
    maskVecPrim mKeep v = maskVec128 mKeep v := by
  unfold maskVecPrim maskVec128
  elim_nat_strict
  simp only [prim_land, prim_zero]

theorem dotWeightPrim_eq (u v : Weight104) :
    dotWeightPrim u v = dotWeight104Shr10 u v := by
  unfold dotWeightPrim dotWeight104Shr10
  elim_nat_strict
  simp only [prim_add, prim_sub, prim_mul, prim_shl, prim_shr, prim_zero]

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
  have hZero : unpackWeight8CPS ((1 <<< 36) - 1) packed =
      unpackWeight8CPS ((1 <<< 36) - 1) (packed >>> 0) := by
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
    cases hdiff : v - bHalf with
    | zero => simp
    | succ d => rfl
  · have hlt : v + 1 ≤ bHalf := Nat.ble_eq.mp hble
    have hsubZero : Nat.sub v bHalf = 0 := Nat.sub_eq_zero_of_le (by omega)
    have hpos : ∃ d, bHalf - v = Nat.succ d := ⟨bHalf - v - 1, by omega⟩
    rcases hpos with ⟨d, hd⟩
    dsimp only [Bool.casesOn]
    rw [hsubZero, Nat.zero_mul, Nat.add_zero, hd]
    rfl

private theorem negSlot_mul_le (bHalf slot x cap : Nat) (hx : x ≤ cap) :
    (Nat.sub bHalf slot) * x ≤ bHalf * cap :=
  Nat.mul_le_mul (Nat.sub_le bHalf slot) hx

private theorem add_sub_chain_two (acc pA nA pB nB : Nat) (h : nA + nB ≤ acc) :
    (((acc + pA) - nA) + pB) - nB = (acc + (pA + pB)) - (nA + nB) := by
  omega

private theorem add_sub_chain_four (acc pA nA pB nB pC nC pD nD : Nat)
    (h : nA + nB + nC + nD ≤ acc) :
    (((((((acc + pA) - nA) + pB) - nB) + pC) - nC) + pD) - nD =
      (acc + ((pA + pB) + (pC + pD))) - ((nA + nB) + (nC + nD)) := by
  omega

private theorem add_sub_chain_eight
    (acc pA nA pB nB pC nC pD nD pE nE pF nF pG nG pH nH : Nat)
    (h : nA + nB + nC + nD + nE + nF + nG + nH ≤ acc) :
    (((((((((((((((acc + pA) - nA) + pB) - nB) + pC) - nC) + pD) - nD)
      + pE) - nE) + pF) - nF) + pG) - nG) + pH) - nH =
      (acc + (((pA + pB) + (pC + pD)) + ((pE + pF) + (pG + pH)))) -
        (((nA + nB) + (nC + nD)) + ((nE + nF) + (nG + nH))) := by
  omega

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

theorem shrVec_bounded (mK bK kpK adK : Nat) (v : Vec104) :
    VecBounded mK (shr32Vec128 mK bK kpK adK v) := by
  have hdef : shr32Vec128 mK bK kpK adK v =
      Vec104.mk (shrBlockVal mK bK kpK adK v.b0) (shrBlockVal mK bK kpK adK v.b1)
                (shrBlockVal mK bK kpK adK v.b2) (shrBlockVal mK bK kpK adK v.b3)
                (shrBlockVal mK bK kpK adK v.b4) (shrBlockVal mK bK kpK adK v.b5)
                (shrBlockVal mK bK kpK adK v.b6) (shrBlockVal mK bK kpK adK v.b7)
                (shrBlockVal mK bK kpK adK v.b8) (shrBlockVal mK bK kpK adK v.b9)
                (shrBlockVal mK bK kpK adK v.b10) (shrBlockVal mK bK kpK adK v.b11)
                (shrBlockVal mK bK kpK adK v.b12) := by
    unfold shr32Vec128
    elim_nat_strict
    iterate 13 rw [shrBlock_cases_elim]
  rw [hdef]
  exact ⟨shrBlockVal_bounded _ _ _ _ _, shrBlockVal_bounded _ _ _ _ _,
         shrBlockVal_bounded _ _ _ _ _, shrBlockVal_bounded _ _ _ _ _,
         shrBlockVal_bounded _ _ _ _ _, shrBlockVal_bounded _ _ _ _ _,
         shrBlockVal_bounded _ _ _ _ _, shrBlockVal_bounded _ _ _ _ _,
         shrBlockVal_bounded _ _ _ _ _, shrBlockVal_bounded _ _ _ _ _,
         shrBlockVal_bounded _ _ _ _ _, shrBlockVal_bounded _ _ _ _ _,
         shrBlockVal_bounded _ _ _ _ _⟩

private def maskBlockCPS {α : Type} (mKeep : Nat) (b : Block8) (k : Block8 → α) : α :=
  match b with
  | .mk aA aB aC aD aE aF aG aH =>
  letStrict rA := aA &&& mKeep ;
  letStrict rB := aB &&& mKeep ;
  letStrict rC := aC &&& mKeep ;
  letStrict rD := aD &&& mKeep ;
  letStrict rE := aE &&& mKeep ;
  letStrict rF := aF &&& mKeep ;
  letStrict rG := aG &&& mKeep ;
  letStrict rH := aH &&& mKeep ;
  k (.mk rA rB rC rD rE rF rG rH)

private def maskBlockVal (mKeep : Nat) (b : Block8) : Block8 :=
  .mk (b.a0 &&& mKeep) (b.a1 &&& mKeep) (b.a2 &&& mKeep) (b.a3 &&& mKeep)
      (b.a4 &&& mKeep) (b.a5 &&& mKeep) (b.a6 &&& mKeep) (b.a7 &&& mKeep)

private theorem maskBlockCPS_eq {α : Type} (mKeep : Nat) (b : Block8) (k : Block8 → α) :
    maskBlockCPS mKeep b k = k (maskBlockVal mKeep b) := by
  cases b
  unfold maskBlockCPS maskBlockVal
  elim_nat_strict
  simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval]

private theorem maskBlock_bounded {cap : Nat} (mKeep : Nat) {b : Block8} (hb : BlockBounded cap b) :
    BlockBounded cap (maskBlockVal mKeep b) := by
  rcases hb with ⟨hA, hB, hC, hD, hE, hF, hG, hH⟩
  exact ⟨Nat.le_trans Nat.and_le_left hA, Nat.le_trans Nat.and_le_left hB,
         Nat.le_trans Nat.and_le_left hC, Nat.le_trans Nat.and_le_left hD,
         Nat.le_trans Nat.and_le_left hE, Nat.le_trans Nat.and_le_left hF,
         Nat.le_trans Nat.and_le_left hG, Nat.le_trans Nat.and_le_left hH⟩

private theorem maskBlock_cases_elim {α : Type} (mKeep : Nat) (b : Block8) (cont : Block8 → α) :
    Block8.casesOn (motive := fun _ => α) b (fun a0 a1 a2 a3 a4 a5 a6 a7 =>
      cont (Block8.mk (a0 &&& mKeep) (a1 &&& mKeep) (a2 &&& mKeep) (a3 &&& mKeep)
                      (a4 &&& mKeep) (a5 &&& mKeep) (a6 &&& mKeep) (a7 &&& mKeep))) =
    cont (maskBlockVal mKeep b) := by
  cases b; rfl

private theorem maskVec_bounded {cap : Nat} (mKeep : Nat) {v : Vec104} (hv : VecBounded cap v) :
    VecBounded cap (maskVec128 mKeep v) := by
  have hdef : maskVec128 mKeep v =
      Vec104.mk (maskBlockVal mKeep v.b0) (maskBlockVal mKeep v.b1)
                (maskBlockVal mKeep v.b2) (maskBlockVal mKeep v.b3)
                (maskBlockVal mKeep v.b4) (maskBlockVal mKeep v.b5)
                (maskBlockVal mKeep v.b6) (maskBlockVal mKeep v.b7)
                (maskBlockVal mKeep v.b8) (maskBlockVal mKeep v.b9)
                (maskBlockVal mKeep v.b10) (maskBlockVal mKeep v.b11)
                (maskBlockVal mKeep v.b12) := by
    unfold maskVec128
    elim_nat_strict
    iterate 13 rw [maskBlock_cases_elim]
  rw [hdef]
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
  unfold dotOctetStrictCPS dotOctetSeq stepSignedVal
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
  have hStep : ∀ {α : Type} (wb : Weight8) (b : Block8) (acc : Nat) (cont : Nat → α),
      (match wb, b with
       | .mk sA vA sB vB sC vC sD vD sE vE sF vF sG vG sH vH,
         .mk aA aB aC aD aE aF aG aH =>
         let acc := Nat.casesOn vA acc (fun _ => Bool.casesOn sA (acc + vA * aA) (acc - vA * aA))
         let acc := Nat.casesOn vB acc (fun _ => Bool.casesOn sB (acc + vB * aB) (acc - vB * aB))
         let acc := Nat.casesOn vC acc (fun _ => Bool.casesOn sC (acc + vC * aC) (acc - vC * aC))
         let acc := Nat.casesOn vD acc (fun _ => Bool.casesOn sD (acc + vD * aD) (acc - vD * aD))
         let acc := Nat.casesOn vE acc (fun _ => Bool.casesOn sE (acc + vE * aE) (acc - vE * aE))
         let acc := Nat.casesOn vF acc (fun _ => Bool.casesOn sF (acc + vF * aF) (acc - vF * aF))
         let acc := Nat.casesOn vG acc (fun _ => Bool.casesOn sG (acc + vG * aG) (acc - vG * aG))
         let acc := Nat.casesOn vH acc (fun _ => Bool.casesOn sH (acc + vH * aH) (acc - vH * aH))
         cont acc) = cont (dotOctetSeq wb b acc) := by
    intro α wb b acc cont; cases wb; cases b; rfl
  unfold dotPolyVec104
  elim_nat_strict
  iterate 13 rw [hStep]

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
  rfl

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
  unfold foldCoordEvOne; unfold foldCoordEvOne; unfold foldCoordEvOne; unfold foldCoordEvOne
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
  congr 1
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
  unfold foldCoordOdOne; unfold foldCoordOdOne; unfold foldCoordOdOne; unfold foldCoordOdOne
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
  congr 1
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
  conv_lhs => delta foldCoordEvChunked foldCoordEvChunkedMatch withQuadStagePairs; dsimp only []
  elim_nat_strict
  congr 1
  unfold quadPosEv quadNegEv
  simp only [prim_add, prim_sub, prim_mul]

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
  conv_lhs => delta foldCoordOdChunked foldCoordOdChunkedMatch withQuadStagePairs; dsimp only []
  elim_nat_strict
  congr 1
  unfold quadPosOd quadNegOd
  simp only [prim_add, prim_sub, prim_mul]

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
