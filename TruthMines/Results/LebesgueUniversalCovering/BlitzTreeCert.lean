module

public import TruthMines.Results.LebesgueUniversalCovering.TurboTreeCert

/-!
# Run-Length Compressed & Direct-Projection Kernel Evaluator (`BlitzTreeCert`)

Accelerates both Lean 4 elaboration and C++ kernel WHNF reduction for large positive-knot stages:
1. Run-length side certificate encoding (`BlitzSideCert.repFullZero` and `BlitzSideCert.repSameY`),
   compressing 30-side lists by ~8x in `.lean` source size, elaboration work, and `.olean` footprint.
2. Direct primitive structure projections (`Expr::proj`) in `conePoolGetB`, `epsGetB`, and
   `sideGetB`, avoiding multi-field `casesOn` beta-substitutions in the inner support loop.
3. Unwrapped positive-denominator integer floor/ceiling division (`fdivPosZ`, `cdivPosZ`, `cdivS`),
   6-node rotation-support closure `evalRotSupB`, `sh = 0` fast-path `evalExcessZeroB`, and
   tail-recursive Boolean side verification `verifyBlitzSidesBool` whenever the following cell does
   not reuse `PrevSide`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

/-! ## Run-Length Compressed Certificate AST (`BlitzNode`) -/

inductive BlitzSideCert where
  | full (ch sh wx wy : Nat)
  | sameY (wy : Nat)
  | repFullZero (cnt wx wy : Nat)
  | repFull (cnt ch sh wx wy : Nat)
  | repSameY (cnt wy : Nat)

def expandRepFullZero : Nat → Nat → Nat → List FastSideCert → List FastSideCert
  | 0, _, _, acc => acc
  | .succ k, wx, wy, acc => .full (nat_lit 0) (nat_lit 0) wx wy :: expandRepFullZero k wx wy acc

def expandRepFull : Nat → Nat → Nat → Nat → Nat → List FastSideCert → List FastSideCert
  | 0, _, _, _, _, acc => acc
  | .succ k, ch, sh, wx, wy, acc => .full ch sh wx wy :: expandRepFull k ch sh wx wy acc

def expandRepSameY : Nat → Nat → List FastSideCert → List FastSideCert
  | 0, _, acc => acc
  | .succ k, wy, acc => .sameY wy :: expandRepSameY k wy acc

def expandBlitzSides : List BlitzSideCert → List FastSideCert
  | [] => []
  | .full ch sh wx wy :: rest => .full ch sh wx wy :: expandBlitzSides rest
  | .sameY wy :: rest => .sameY wy :: expandBlitzSides rest
  | .repFullZero cnt wx wy :: rest => expandRepFullZero cnt wx wy (expandBlitzSides rest)
  | .repFull cnt ch sh wx wy :: rest => expandRepFull cnt ch sh wx wy (expandBlitzSides rest)
  | .repSameY cnt wy :: rest => expandRepSameY cnt wy (expandBlitzSides rest)

inductive BlitzCell where
  | noRoot (y : ℤ) (wA wB wC wD wE wF : Nat)
  | placed (y : ℤ) (wA wB wC wD wE wF : Nat) (mode : Nat) (bscs : List BlitzSideCert)

def BlitzCell.toFastCell : BlitzCell → FastCell
  | .noRoot y w0 w1 w2 w3 w4 w5 => .noRoot y w0 w1 w2 w3 w4 w5
  | .placed y w0 w1 w2 w3 w4 w5 mode bscs => .placed y w0 w1 w2 w3 w4 w5 mode (expandBlitzSides bscs)

inductive BlitzLeaf where
  | fixed (srcs : List FastPlaneSrc) (cones : List (Nat × Nat)) (mode : Nat) (wits : List Nat)
  | bracket (srcs : List FastPlaneSrc) (cones : List (Nat × Nat)) (ts : ℤ) (sp : Bool)
      (wA wB wC wD wE wF : Nat) (cells : List BlitzCell)

def BlitzLeaf.toFastLeaf : BlitzLeaf → FastLeaf
  | .fixed srcs cones mode wits => .fixed srcs cones mode wits
  | .bracket srcs cones ts sp w0 w1 w2 w3 w4 w5 cells =>
    .bracket srcs cones ts sp w0 w1 w2 w3 w4 w5 (cells.map BlitzCell.toFastCell)

inductive BlitzNode where
  | empty (steps : List FastRule)
  | leaf (steps : List FastRule) (cert : BlitzLeaf)
  | splitVar (steps : List FastRule) (j : Nat) (left right : BlitzNode)
  | splitPlane (steps : List FastRule) (ux uy N M : ℤ) (left right : BlitzNode)

def BlitzNode.toFastNode : BlitzNode → FastNode
  | .empty steps => .empty steps
  | .leaf steps cert => .leaf steps cert.toFastLeaf
  | .splitVar steps j l r => .splitVar steps j l.toFastNode r.toFastNode
  | .splitPlane steps ux uy N M l r => .splitPlane steps ux uy N M l.toFastNode r.toFastNode

/-! ## Direct Positive-Denominator Division & `O(1)` Primitive Projections -/

def fdivPosZ (a b : ℤ) : ℤ :=
  match b with
  | .ofNat (.succ d) =>
    match a with
    | .ofNat m => .ofNat (Nat.div m (Nat.succ d))
    | .negSucc m => .negSucc (Nat.div m (Nat.succ d))
  | _ => fdivU a b

private theorem fdivPosZ_eq (a b : ℤ) : fdivPosZ a b = fdivU a b := by
  cases b with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ d => cases a <;> rfl
  | negSucc _ => rfl

def cdivPosZ (a b : ℤ) : ℤ :=
  match b with
  | .ofNat (.succ d) =>
    match a with
    | .ofNat 0 => uz0
    | .ofNat (.succ k) => .ofNat (Nat.succ (Nat.div k (Nat.succ d)))
    | .negSucc k => negOfNatU (Nat.div (Nat.succ k) (Nat.succ d))
  | _ => cdivU a b

private theorem cdivPosZ_eq (a b : ℤ) : cdivPosZ a b = cdivU a b := by
  cases b with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ d =>
      cases a with
      | ofNat m =>
        cases m with
        | zero =>
          unfold cdivPosZ cdivU edivU fdivNat ineg uz0
          change Int.ofNat 0 = ineg (Int.ofNat (0 / Nat.succ d))
          rw [Nat.zero_div]; rfl
        | succ k => rfl
      | negSucc k =>
        unfold cdivPosZ cdivU edivU fdivNat ineg
        dsimp only
        cases Nat.div (Nat.succ k) (Nat.succ d) <;> rfl
  | negSucc _ => rfl

def cdivS (a : ℤ) : ℤ :=
  match a with
  | .ofNat 0 => uz0
  | .ofNat (.succ k) => .ofNat (Nat.succ (Nat.div k (nat_lit 10000000000)))
  | .negSucc k => negOfNatU (Nat.div (Nat.succ k) (nat_lit 10000000000))

private theorem cdivS_eq (a : ℤ) : cdivS a = cdivU a uzS := by
  change cdivPosZ a uzS = cdivU a uzS
  exact cdivPosZ_eq a uzS

def conePoolGetB (cp : ConePoolWide) (wId : Nat) : Option ConeVal :=
  if Nat.ble wId (nat_lit 23) then
    if Nat.ble wId (nat_lit 15) then
      if Nat.ble wId (nat_lit 11) then
        if Nat.ble wId (nat_lit 9) then (if Nat.beq wId (nat_lit 8) then cp.cA else cp.cB)
        else (if Nat.beq wId (nat_lit 10) then cp.cC else cp.cD)
      else
        if Nat.ble wId (nat_lit 13) then (if Nat.beq wId (nat_lit 12) then cp.cE else cp.cF)
        else (if Nat.beq wId (nat_lit 14) then cp.cG else cp.cH)
    else
      if Nat.ble wId (nat_lit 19) then
        if Nat.ble wId (nat_lit 17) then (if Nat.beq wId (nat_lit 16) then cp.cI else cp.cJ)
        else (if Nat.beq wId (nat_lit 18) then cp.cK else cp.cL)
      else
        if Nat.ble wId (nat_lit 21) then (if Nat.beq wId (nat_lit 20) then cp.cM else cp.cN)
        else (if Nat.beq wId (nat_lit 22) then cp.cO else cp.cP)
  else
    ptreeFindU cp.tree (Nat.sub wId (nat_lit 8))

private theorem conePoolGetB_eq (cp : ConePoolWide) (wId : Nat) :
    conePoolGetB cp wId = cp.getW wId := by
  cases cp; rfl

def epsGetB (e : EndPts8) (i : Nat) : SegEP :=
  if Nat.ble i (nat_lit 3) then
    if Nat.ble i (nat_lit 1) then (if Nat.beq i (nat_lit 0) then e.e0 else e.e1)
    else (if Nat.beq i (nat_lit 2) then e.e2 else e.e3)
  else
    if Nat.ble i (nat_lit 5) then (if Nat.beq i (nat_lit 4) then e.e4 else e.e5)
    else (if Nat.beq i (nat_lit 6) then e.e6 else e.e7)

private theorem epsGetB_eq (e : EndPts8) (i : Nat) : epsGetB e i = epsGetT e i := by
  cases e; rfl

def sideGetB (sc : SideChoices) (i : Nat) : QuerySpec :=
  if Nat.ble i (nat_lit 1) then (if Nat.beq i (nat_lit 0) then sc.ch0 else sc.ch1)
  else (if Nat.beq i (nat_lit 2) then sc.ch2 else sc.ch3)

private theorem sideGetB_eq (sc : SideChoices) (i : Nat) : sideGetB sc i = sideGetT sc i := by
  cases sc; rfl

/-! ## Small-Closure Support & Excess Evaluators -/

def evalBlitzSup (eps : EndPts8) (cp : ConePoolWide) (vx vy : ℤ) (wId : Nat) : Option ℤ :=
  if Nat.ble wId (nat_lit 7) then
    some (iadd uzS6 (cdivS (projEPH (epsGetB eps wId) vx vy)))
  else
    match conePoolGetB cp wId with
    | none => none
    | some ⟨ax, ay, ha, bx, by_, hb, dzS⟩ =>
      strictInt (isub (imul vx by_) (imul vy bx)) fun la =>
        if !(ile uz0 la) then none
        else
          strictInt (isub (imul ax vy) (imul ay vx)) fun lb =>
            if !(ile uz0 lb) then none
            else some (iadd (cdivPosZ (iadd (imul la ha) (imul lb hb)) dzS) uz6)

private theorem evalBlitzSup_eq (eps : EndPts8) (cp : ConePoolWide) (vx vy : ℤ) (wId : Nat) :
    evalBlitzSup eps cp vx vy wId = evalTurboSup eps cp vx vy wId := by
  unfold evalBlitzSup evalTurboSup
  cases Nat.ble wId (nat_lit 7)
  · simp only [Bool.false_eq_true, ↓reduceIte, conePoolGetB_eq]
    cases cp.getW wId with
    | none => rfl
    | some cv =>
      rcases cv with ⟨ax, ay, ha, bx, by_, hb, dzS⟩
      simp only [strictInt_eq, cdivPosZ_eq]
  · simp only [↓reduceIte, strictInt_eq, cdivS_eq, epsGetB_eq]

def evalRotSupB (eps : EndPts8) (cp : ConePoolWide) (rf : RotFrame) (qx19 qy19 : ℤ) (wId : Nat) : Option ℤ :=
  match rf with
  | ⟨mc, ms, mcs, mss, den⟩ =>
    strictInt (fdivPosZ (iadd (imul mc qx19) (imul mss qy19)) den) fun rx =>
    strictInt (fdivPosZ (iadd (imul ms qx19) (imul mcs qy19)) den) fun ry =>
      evalBlitzSup eps cp rx ry wId

private def mkRotVecB (rf : RotFrame) (qx19 qy19 : ℤ) : ℤ × ℤ :=
  withRotFrameH rf qx19 qy19 Prod.mk

private theorem withRotFrameH_mkB {α : Type} (rf : RotFrame) (qx19 qy19 : ℤ) (f : ℤ → ℤ → α) :
    withRotFrameH rf qx19 qy19 f = f (mkRotVecB rf qx19 qy19).1 (mkRotVecB rf qx19 qy19).2 := by
  cases rf; unfold mkRotVecB withRotFrameH; simp only [strictInt_eq]

private theorem evalRotSupB_val (eps : EndPts8) (cp : ConePoolWide) (rf : RotFrame)
    (qx19 qy19 : ℤ) (wId : Nat) :
    evalRotSupB eps cp rf qx19 qy19 wId =
    evalTurboSup eps cp (mkRotVecB rf qx19 qy19).1 (mkRotVecB rf qx19 qy19).2 wId := by
  cases rf
  unfold evalRotSupB mkRotVecB withRotFrameH
  simp only [strictInt_eq, fdivPosZ_eq, evalBlitzSup_eq]

def evalBlitzHexSup (eps : EndPts8) (cp : ConePoolWide) (rt : RotTick)
    (bx by_ : ℤ) (wId : Nat) : Option ℤ :=
  match rt with
  | ⟨ct, st, den⟩ =>
    strictInt (fdivPosZ (isub (imul ct bx) (imul st by_)) den) fun rx =>
    strictInt (fdivPosZ (iadd (imul st bx) (imul ct by_)) den) fun ry =>
      match evalBlitzSup eps cp rx ry wId with
      | none => none
      | some u => strictInt u some

private theorem evalBlitzHexSup_eq (eps : EndPts8) (cp : ConePoolWide) (rt : RotTick)
    (bx by_ : ℤ) (wId : Nat) :
    evalBlitzHexSup eps cp rt bx by_ wId = evalTurboHexSup eps cp rt bx by_ wId := by
  cases rt with
  | mk ct st den =>
    unfold evalBlitzHexSup evalTurboHexSup withPreRotVecH
    dsimp only
    simp only [strictInt_eq, fdivPosZ_eq, evalBlitzSup_eq]
    cases evalTurboSup eps cp _ _ wId <;> rfl

def evalBlitzHexRowAt (eps : EndPts8) (cp : ConePoolWide) (rt : RotTick)
    (w0 w1 w2 w3 w4 w5 : Nat) : Option HexRow :=
  match evalBlitzHexSup eps cp rt uhexBx0 uhexBy0 w0,
        evalBlitzHexSup eps cp rt uhexBx1 uhexBy1 w1,
        evalBlitzHexSup eps cp rt uhexBx2 uhexBy2 w2,
        evalBlitzHexSup eps cp rt uhexBx3 uhexBy3 w3,
        evalBlitzHexSup eps cp rt uhexBx4 uhexBy4 w4,
        evalBlitzHexSup eps cp rt uhexBx5 uhexBy5 w5 with
  | some u0, some u1, some u2, some u3, some u4, some u5 =>
    strictInt (isub uzhS u3) fun a0 => strictInt (isub u0 uzhS) fun b0 =>
    strictInt (isub uzhS u4) fun a1 => strictInt (isub u1 uzhS) fun b1 =>
    strictInt (isub uzhS u5) fun a2 => strictInt (isub u2 uzhS) fun b2 =>
    strictInt (isub uzhS u0) fun a3 => strictInt (isub u3 uzhS) fun b3 =>
    strictInt (isub uzhS u1) fun a4 => strictInt (isub u4 uzhS) fun b4 =>
    strictInt (isub uzhS u2) fun a5 => strictInt (isub u5 uzhS) fun b5 =>
      some ⟨(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5)⟩
  | _, _, _, _, _, _ => none

private theorem evalBlitzHexRowAt_eq (eps : EndPts8) (cp : ConePoolWide) (rt : RotTick)
    (w0 w1 w2 w3 w4 w5 : Nat) :
    evalBlitzHexRowAt eps cp rt w0 w1 w2 w3 w4 w5 =
    evalTurboHexRowAt eps cp rt w0 w1 w2 w3 w4 w5 := by
  unfold evalBlitzHexRowAt evalTurboHexRowAt
  simp only [evalBlitzHexSup_eq]
  rfl

def evalExcessZeroB (c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo : ℤ)
    (f0a f0b f1a f1b f2a f2b uVal : ℤ) : ℤ :=
  iadd (iadd (iadd (isub uVal offLo)
    (cdivS (maxProdSafeH c0Lo c0Hi f0a f0b)))
    (cdivS (maxProdSafeH c1Lo c1Hi f1a f1b)))
    (cdivS (maxProdSafeH c2Lo c2Hi f2a f2b))

def evalExcessShiftB (shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo : ℤ)
    (f0a f0b f1a f1b f2a f2b uVal : ℤ) : ℤ :=
  strictInt (iadd c0Lo shift) fun a0 => strictInt (iadd c0Hi shift) fun b0 =>
  strictInt (iadd c1Lo shift) fun a1 => strictInt (iadd c1Hi shift) fun b1 =>
  strictInt (iadd c2Lo shift) fun a2 => strictInt (iadd c2Hi shift) fun b2 =>
    iadd (iadd (iadd (isub uVal offLo)
      (cdivS (maxProdSafeH a0 b0 f0a f0b)))
      (cdivS (maxProdSafeH a1 b1 f1a f1b)))
      (cdivS (maxProdSafeH a2 b2 f2a f2b))

private theorem evalExcessZeroB_eq (shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo : ℤ)
    (f0a f0b f1a f1b f2a f2b uVal : ℤ) :
    evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo f0a f0b f1a f1b f2a f2b uVal =
    evalExcessHyper (nat_lit 0) shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo f0a f0b f1a f1b f2a f2b uVal := by
  unfold evalExcessZeroB evalExcessHyper
  simp only [cdivS_eq]
  rfl

private theorem evalExcessShiftB_eq (sh : Nat) (hsh : Nat.beq sh (nat_lit 0) = false)
    (shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo : ℤ)
    (f0a f0b f1a f1b f2a f2b uVal : ℤ) :
    evalExcessShiftB shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo f0a f0b f1a f1b f2a f2b uVal =
    evalExcessHyper sh shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo f0a f0b f1a f1b f2a f2b uVal := by
  unfold evalExcessShiftB evalExcessHyper
  rw [hsh]
  simp only [Bool.false_eq_true, ↓reduceIte, strictInt_eq, cdivS_eq]

/-! ## Single-Step & Primitive Structural RLE Side Evaluators (`Option` & Tail-`Bool`) -/

def stepBlitzFullZero (eps : EndPts8) (cp : ConePoolWide) (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wx wy : Nat) : Option PrevSide :=
  match sc.ch0 with
  | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
    match evalRotSupB eps cp rfX qx19 qy19 wx with
    | none => none
    | some ux =>
      if !(ilt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fx0a fx0b fx1a fx1b fx2a fx2b ux) n2t) then none
      else
        match evalRotSupB eps cp rfY qx19 qy19 wy with
        | none => none
        | some uy =>
          strictInt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) fun ey =>
            if !(ilt ey n2t) then none
            else some ⟨nat_lit 0, nat_lit 0, wy, ey⟩

def stepBlitzFull (eps : EndPts8) (cp : ConePoolWide) (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (ch sh wx wy : Nat) : Option PrevSide :=
  if Nat.beq sh (nat_lit 0) then
    if Nat.beq ch (nat_lit 0) then
      stepBlitzFullZero eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy
    else
      match sideGetB sc ch with
      | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
        match evalRotSupB eps cp rfX qx19 qy19 wx with
        | none => none
        | some ux =>
          if !(ilt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fx0a fx0b fx1a fx1b fx2a fx2b ux) n2t) then none
          else
            match evalRotSupB eps cp rfY qx19 qy19 wy with
            | none => none
            | some uy =>
              strictInt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) fun ey =>
                if !(ilt ey n2t) then none
                else some ⟨ch, nat_lit 0, wy, ey⟩
  else
    match sideGetB sc ch with
    | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
      strictInt (selectShiftRaw sh c0Lo c1Lo c2Lo) fun shift =>
        if ilt shift uzShiftLo || ilt uzShiftHi shift then none
        else
          match evalRotSupB eps cp rfX qx19 qy19 wx with
          | none => none
          | some ux =>
            if !(ilt (evalExcessShiftB shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fx0a fx0b fx1a fx1b fx2a fx2b ux) n2t) then none
            else
              match evalRotSupB eps cp rfY qx19 qy19 wy with
              | none => none
              | some uy =>
                strictInt (evalExcessShiftB shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) fun ey =>
                  if !(ilt ey n2t) then none
                  else some ⟨ch, sh, wy, ey⟩

def stepBlitzSameY (eps : EndPts8) (cp : ConePoolWide) (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wy : Nat) (psHead : PrevSide) : Option PrevSide :=
  match psHead with
  | ⟨ch, sh, _, prevEy⟩ =>
    if !(ilt prevEy n2t) then none
    else if Nat.beq sh (nat_lit 0) then
      match (if Nat.beq ch (nat_lit 0) then sc.ch0 else sideGetB sc ch) with
      | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
        match evalRotSupB eps cp rfY qx19 qy19 wy with
        | none => none
        | some uy =>
          strictInt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) fun ey =>
            if !(ilt ey n2t) then none
            else some ⟨ch, nat_lit 0, wy, ey⟩
    else
      match sideGetB sc ch with
      | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
        strictInt (selectShiftRaw sh c0Lo c1Lo c2Lo) fun shift =>
          match evalRotSupB eps cp rfY qx19 qy19 wy with
          | none => none
          | some uy =>
            strictInt (evalExcessShiftB shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) fun ey =>
              if !(ilt ey n2t) then none
              else some ⟨ch, sh, wy, ey⟩

private theorem shift_zero_in_bounds :
    (ilt uz0 uzShiftLo || ilt uzShiftHi uz0) = false := by decide +kernel

private theorem stepBlitzFull_cons_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (scs : List SideChoices)
    (ch sh wx wy : Nat) (fscs : List FastSideCert) (prev : List PrevSide) :
    (let pTail := match prev with | [] => [] | _ :: ps => ps
     match stepBlitzFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy with
     | none => none
     | some psHead =>
       match verifyTurboSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs fscs pTail with
       | none => none
       | some psRest => some (psHead :: psRest)) =
    verifyTurboSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b
      (sc :: scs) (.full ch sh wx wy :: fscs) prev := by
  dsimp only [verifyTurboSides, stepBlitzFull]
  cases sh with
  | zero =>
    have hsh0 : Nat.beq 0 (nat_lit 0) = true := rfl
    rw [hsh0]; simp only [↓reduceIte]
    cases ch with
    | zero =>
      have hch0 : Nat.beq 0 (nat_lit 0) = true := rfl
      rw [hch0]; simp only [↓reduceIte]
      unfold stepBlitzFullZero
      have hsc0 : sideGetT sc 0 = sc.ch0 := by cases sc; rfl
      rw [hsc0]
      cases sc.ch0 with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        dsimp only
        rw [strictInt_eq]
        have hsel : selectShiftRaw 0 c0Lo c1Lo c2Lo = uz0 := rfl
        rw [hsel, shift_zero_in_bounds]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [withRotFrameH_mkB rfX, evalRotSupB_val]
        cases evalTurboSup eps cp (mkRotVecB rfX qx19 qy19).1 (mkRotVecB rfX qx19 qy19).2 wx with
        | none => rfl
        | some ux =>
          dsimp only
          rw [strictInt_eq, evalExcessZeroB_eq uz0]
          cases !(ilt (evalExcessHyper (nat_lit 0) uz0 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fx0a fx0b fx1a fx1b fx2a fx2b ux) n2t)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [withRotFrameH_mkB rfY, evalRotSupB_val]
            cases evalTurboSup eps cp (mkRotVecB rfY qx19 qy19).1 (mkRotVecB rfY qx19 qy19).2 wy with
            | none => rfl
            | some uy =>
              dsimp only
              rw [strictInt_eq, strictInt_eq, evalExcessZeroB_eq uz0]
              cases !(ilt (evalExcessHyper (nat_lit 0) uz0 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) n2t) <;> rfl
          · rfl
    | succ ch' =>
      have hchS : Nat.beq (Nat.succ ch') (nat_lit 0) = false := rfl
      rw [hchS]
      simp only [Bool.false_eq_true, ↓reduceIte, sideGetB_eq]
      cases sideGetT sc (Nat.succ ch') with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        dsimp only
        rw [strictInt_eq]
        have hsel : selectShiftRaw 0 c0Lo c1Lo c2Lo = uz0 := rfl
        rw [hsel, shift_zero_in_bounds]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [withRotFrameH_mkB rfX, evalRotSupB_val]
        cases evalTurboSup eps cp (mkRotVecB rfX qx19 qy19).1 (mkRotVecB rfX qx19 qy19).2 wx with
        | none => rfl
        | some ux =>
          dsimp only
          rw [strictInt_eq, evalExcessZeroB_eq uz0]
          cases !(ilt (evalExcessHyper (nat_lit 0) uz0 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fx0a fx0b fx1a fx1b fx2a fx2b ux) n2t)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [withRotFrameH_mkB rfY, evalRotSupB_val]
            cases evalTurboSup eps cp (mkRotVecB rfY qx19 qy19).1 (mkRotVecB rfY qx19 qy19).2 wy with
            | none => rfl
            | some uy =>
              dsimp only
              rw [strictInt_eq, strictInt_eq, evalExcessZeroB_eq uz0]
              cases !(ilt (evalExcessHyper (nat_lit 0) uz0 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) n2t) <;> rfl
          · rfl
  | succ sh' =>
    have hshS : Nat.beq (Nat.succ sh') (nat_lit 0) = false := rfl
    rw [hshS]
    simp only [Bool.false_eq_true, ↓reduceIte, sideGetB_eq]
    cases sideGetT sc ch with
    | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
      dsimp only
      rw [strictInt_eq, strictInt_eq]
      cases (ilt (selectShiftRaw (Nat.succ sh') c0Lo c1Lo c2Lo) uzShiftLo || ilt uzShiftHi (selectShiftRaw (Nat.succ sh') c0Lo c1Lo c2Lo))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [withRotFrameH_mkB rfX, evalRotSupB_val]
        cases evalTurboSup eps cp (mkRotVecB rfX qx19 qy19).1 (mkRotVecB rfX qx19 qy19).2 wx with
        | none => rfl
        | some ux =>
          dsimp only
          rw [strictInt_eq, evalExcessShiftB_eq (Nat.succ sh') hshS]
          cases !(ilt (evalExcessHyper (Nat.succ sh') _ c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fx0a fx0b fx1a fx1b fx2a fx2b ux) n2t)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [withRotFrameH_mkB rfY, evalRotSupB_val]
            cases evalTurboSup eps cp (mkRotVecB rfY qx19 qy19).1 (mkRotVecB rfY qx19 qy19).2 wy with
            | none => rfl
            | some uy =>
              dsimp only
              rw [strictInt_eq, strictInt_eq, evalExcessShiftB_eq (Nat.succ sh') hshS]
              cases !(ilt (evalExcessHyper (Nat.succ sh') _ c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) n2t) <;> rfl
          · rfl
      · rfl

private theorem stepBlitzSameY_cons_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (scs : List SideChoices)
    (wy : Nat) (fscs : List FastSideCert) (psIn : PrevSide) (pTail : List PrevSide) :
    (match stepBlitzSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psIn with
     | none => none
     | some psHead =>
       match verifyTurboSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs fscs pTail with
       | none => none
       | some psRest => some (psHead :: psRest)) =
    verifyTurboSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b
      (sc :: scs) (.sameY wy :: fscs) (psIn :: pTail) := by
  rcases psIn with ⟨ch, sh, pwy, prevEy⟩
  dsimp only [verifyTurboSides, stepBlitzSameY]
  cases !(ilt prevEy n2t)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases sh with
    | zero =>
      have hsh0 : Nat.beq 0 (nat_lit 0) = true := rfl
      rw [hsh0]; simp only [↓reduceIte]
      have hchEq : (if Nat.beq ch (nat_lit 0) then sc.ch0 else sideGetB sc ch) = sideGetT sc ch := by
        cases ch <;> cases sc <;> rfl
      rw [hchEq]
      cases sideGetT sc ch with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        dsimp only
        rw [strictInt_eq, withRotFrameH_mkB rfY, evalRotSupB_val]
        cases evalTurboSup eps cp (mkRotVecB rfY qx19 qy19).1 (mkRotVecB rfY qx19 qy19).2 wy with
        | none => rfl
        | some uy =>
          dsimp only
          have hsel : selectShiftRaw 0 c0Lo c1Lo c2Lo = uz0 := rfl
          rw [strictInt_eq, strictInt_eq, hsel, evalExcessZeroB_eq uz0]
          cases !(ilt (evalExcessHyper (nat_lit 0) uz0 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) n2t) <;> rfl
    | succ sh' =>
      have hshS : Nat.beq (Nat.succ sh') (nat_lit 0) = false := rfl
      rw [hshS]
      simp only [Bool.false_eq_true, ↓reduceIte, sideGetB_eq]
      cases sideGetT sc ch with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        dsimp only
        rw [strictInt_eq, strictInt_eq, withRotFrameH_mkB rfY, evalRotSupB_val]
        cases evalTurboSup eps cp (mkRotVecB rfY qx19 qy19).1 (mkRotVecB rfY qx19 qy19).2 wy with
        | none => rfl
        | some uy =>
          dsimp only
          rw [strictInt_eq, strictInt_eq, evalExcessShiftB_eq (Nat.succ sh') hshS]
          cases !(ilt (evalExcessHyper (Nat.succ sh') _ c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) n2t) <;> rfl
  · rfl

def loopFullZero (eps : EndPts8) (cp : ConePoolWide) (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (wx wy : Nat)
    (cont : List SideChoices → List PrevSide → Option (List PrevSide)) :
    Nat → List SideChoices → List PrevSide → Option (List PrevSide)
  | 0, scs, prev => cont scs prev
  | .succ _, [], _ => none
  | .succ k, sc :: scs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    match stepBlitzFullZero eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy with
    | none => none
    | some psHead =>
      match loopFullZero eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy cont k scs pTail with
      | none => none
      | some psRest => some (psHead :: psRest)

def loopFull (eps : EndPts8) (cp : ConePoolWide) (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (ch sh wx wy : Nat)
    (cont : List SideChoices → List PrevSide → Option (List PrevSide)) :
    Nat → List SideChoices → List PrevSide → Option (List PrevSide)
  | 0, scs, prev => cont scs prev
  | .succ _, [], _ => none
  | .succ k, sc :: scs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    match stepBlitzFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy with
    | none => none
    | some psHead =>
      match loopFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy cont k scs pTail with
      | none => none
      | some psRest => some (psHead :: psRest)

def loopSameY (eps : EndPts8) (cp : ConePoolWide) (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ) (wy : Nat)
    (cont : List SideChoices → List PrevSide → Option (List PrevSide)) :
    Nat → List SideChoices → List PrevSide → Option (List PrevSide)
  | 0, scs, prev => cont scs prev
  | .succ k, sc :: scs, psIn :: pTail =>
    match stepBlitzSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psIn with
    | none => none
    | some psHead =>
      match loopSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy cont k scs pTail with
      | none => none
      | some psRest => some (psHead :: psRest)
  | .succ _, _, _ => none

def verifyBlitzSides (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ) :
    List BlitzSideCert → List SideChoices → List PrevSide → Option (List PrevSide)
  | [], [], _ => some []
  | [], _ :: _, _ => none
  | .full ch sh wx wy :: bscs, sc :: scs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    match stepBlitzFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy with
    | none => none
    | some psHead =>
      match verifyBlitzSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs pTail with
      | none => none
      | some psRest => some (psHead :: psRest)
  | .full _ _ _ _ :: _, [], _ => none
  | .sameY wy :: bscs, sc :: scs, psIn :: pTail =>
    match stepBlitzSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psIn with
    | none => none
    | some psHead =>
      match verifyBlitzSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs pTail with
      | none => none
      | some psRest => some (psHead :: psRest)
  | .sameY _ :: _, _, _ => none
  | .repFullZero cnt wx wy :: bscs, scs, prev =>
    loopFullZero eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy
      (verifyBlitzSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs)
      cnt scs prev
  | .repFull cnt ch sh wx wy :: bscs, scs, prev =>
    loopFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy
      (verifyBlitzSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs)
      cnt scs prev
  | .repSameY cnt wy :: bscs, scs, prev =>
    loopSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy
      (verifyBlitzSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs)
      cnt scs prev

private theorem loopFullZero_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (wx wy : Nat) (acc : List FastSideCert)
    (cont : List SideChoices → List PrevSide → Option (List PrevSide))
    (hcont : ∀ scs prev, cont scs prev =
      verifyTurboSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs acc prev) :
    ∀ (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide),
      loopFullZero eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy cont cnt scs prev =
      verifyTurboSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs (expandRepFullZero cnt wx wy acc) prev
  | 0, scs, prev => hcont scs prev
  | .succ _, [], _ => rfl
  | .succ k, sc :: scs, prev => by
    dsimp only [loopFullZero, expandRepFullZero]
    rw [loopFullZero_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy acc cont hcont k scs _]
    have hf0 : stepBlitzFullZero eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy =
               stepBlitzFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc (nat_lit 0) (nat_lit 0) wx wy := rfl
    rw [hf0]
    exact stepBlitzFull_cons_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b
      sc scs (nat_lit 0) (nat_lit 0) wx wy (expandRepFullZero k wx wy acc) prev

private theorem loopFull_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (ch sh wx wy : Nat) (acc : List FastSideCert)
    (cont : List SideChoices → List PrevSide → Option (List PrevSide))
    (hcont : ∀ scs prev, cont scs prev =
      verifyTurboSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs acc prev) :
    ∀ (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide),
      loopFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy cont cnt scs prev =
      verifyTurboSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs (expandRepFull cnt ch sh wx wy acc) prev
  | 0, scs, prev => hcont scs prev
  | .succ _, [], _ => rfl
  | .succ k, sc :: scs, prev => by
    dsimp only [loopFull, expandRepFull]
    rw [loopFull_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy acc cont hcont k scs _]
    exact stepBlitzFull_cons_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b
      sc scs ch sh wx wy (expandRepFull k ch sh wx wy acc) prev

private theorem loopSameY_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (wy : Nat) (acc : List FastSideCert)
    (cont : List SideChoices → List PrevSide → Option (List PrevSide))
    (hcont : ∀ scs prev, cont scs prev =
      verifyTurboSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs acc prev) :
    ∀ (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide),
      loopSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy cont cnt scs prev =
      verifyTurboSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs (expandRepSameY cnt wy acc) prev
  | 0, scs, prev => hcont scs prev
  | .succ _, [], _ => rfl
  | .succ _, _ :: _, [] => rfl
  | .succ k, sc :: scs, psIn :: pTail => by
    dsimp only [loopSameY, expandRepSameY]
    rw [loopSameY_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wy acc cont hcont k scs pTail]
    exact stepBlitzSameY_cons_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b
      sc scs wy (expandRepSameY k wy acc) psIn pTail

private theorem verifyBlitzSides_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ) :
    ∀ (bscs : List BlitzSideCert) (scs : List SideChoices) (prev : List PrevSide),
      verifyBlitzSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs prev =
      verifyTurboSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs (expandBlitzSides bscs) prev
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | .full _ _ _ _ :: _, [], _ => rfl
  | .full ch sh wx wy :: bscs, sc :: scs, prev => by
    dsimp only [verifyBlitzSides, expandBlitzSides]
    rw [verifyBlitzSides_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs _]
    exact stepBlitzFull_cons_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b
      sc scs ch sh wx wy (expandBlitzSides bscs) prev
  | .sameY _ :: _, [], _ => rfl
  | .sameY _ :: _, _ :: _, [] => rfl
  | .sameY wy :: bscs, sc :: scs, psIn :: pTail => by
    dsimp only [verifyBlitzSides, expandBlitzSides]
    rw [verifyBlitzSides_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs pTail]
    exact stepBlitzSameY_cons_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b
      sc scs wy (expandBlitzSides bscs) psIn pTail
  | .repFullZero cnt wx wy :: bscs, scs, prev => by
    dsimp only [verifyBlitzSides, expandBlitzSides]
    exact loopFullZero_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy
      (expandBlitzSides bscs) _ (verifyBlitzSides_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs)
      cnt scs prev
  | .repFull cnt ch sh wx wy :: bscs, scs, prev => by
    dsimp only [verifyBlitzSides, expandBlitzSides]
    exact loopFull_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy
      (expandBlitzSides bscs) _ (verifyBlitzSides_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs)
      cnt scs prev
  | .repSameY cnt wy :: bscs, scs, prev => by
    dsimp only [verifyBlitzSides, expandBlitzSides]
    exact loopSameY_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wy
      (expandBlitzSides bscs) _ (verifyBlitzSides_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs)
      cnt scs prev

/-! ## Tail-Recursive `Bool` Side Fast-Path (Zero `PrevSide` / `List` / `Option` Allocation) -/

def stepBlitzFullZeroBool (eps : EndPts8) (cp : ConePoolWide) (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wx wy : Nat) : Bool :=
  match sc.ch0 with
  | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
    match evalRotSupB eps cp rfX qx19 qy19 wx with
    | none => false
    | some ux =>
      ilt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fx0a fx0b fx1a fx1b fx2a fx2b ux) n2t &&
      match evalRotSupB eps cp rfY qx19 qy19 wy with
      | none => false
      | some uy =>
        ilt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) n2t

def stepBlitzFullBool (eps : EndPts8) (cp : ConePoolWide) (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (ch sh wx wy : Nat) : Bool :=
  if Nat.beq sh (nat_lit 0) then
    if Nat.beq ch (nat_lit 0) then
      stepBlitzFullZeroBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy
    else
      match sideGetB sc ch with
      | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
        match evalRotSupB eps cp rfX qx19 qy19 wx with
        | none => false
        | some ux =>
          ilt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fx0a fx0b fx1a fx1b fx2a fx2b ux) n2t &&
          match evalRotSupB eps cp rfY qx19 qy19 wy with
          | none => false
          | some uy =>
            ilt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) n2t
  else
    match sideGetB sc ch with
    | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
      strictInt (selectShiftRaw sh c0Lo c1Lo c2Lo) fun shift =>
        if ilt shift uzShiftLo || ilt uzShiftHi shift then false
        else
          match evalRotSupB eps cp rfX qx19 qy19 wx with
          | none => false
          | some ux =>
            ilt (evalExcessShiftB shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fx0a fx0b fx1a fx1b fx2a fx2b ux) n2t &&
            match evalRotSupB eps cp rfY qx19 qy19 wy with
            | none => false
            | some uy =>
              ilt (evalExcessShiftB shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) n2t

def stepBlitzSameYBool (eps : EndPts8) (cp : ConePoolWide) (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wy : Nat) (psHead : PrevSide) : Bool :=
  match psHead with
  | ⟨ch, sh, _, prevEy⟩ =>
    ilt prevEy n2t &&
    if Nat.beq sh (nat_lit 0) then
      match (if Nat.beq ch (nat_lit 0) then sc.ch0 else sideGetB sc ch) with
      | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
        match evalRotSupB eps cp rfY qx19 qy19 wy with
        | none => false
        | some uy =>
          ilt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) n2t
    else
      match sideGetB sc ch with
      | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
        strictInt (selectShiftRaw sh c0Lo c1Lo c2Lo) fun shift =>
          match evalRotSupB eps cp rfY qx19 qy19 wy with
          | none => false
          | some uy =>
            ilt (evalExcessShiftB shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) n2t

private theorem stepBlitzFullZeroBool_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wx wy : Nat) :
    stepBlitzFullZeroBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy =
    (stepBlitzFullZero eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy).isSome := by
  unfold stepBlitzFullZeroBool stepBlitzFullZero
  cases sc.ch0 with
  | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
    dsimp only
    cases evalRotSupB eps cp rfX qx19 qy19 wx with
    | none => rfl
    | some ux =>
      dsimp only
      cases ilt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fx0a fx0b fx1a fx1b fx2a fx2b ux) n2t
      · rfl
      · cases evalRotSupB eps cp rfY qx19 qy19 wy with
        | none => rfl
        | some uy =>
          dsimp only; rw [strictInt_eq]
          cases ilt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) n2t <;> rfl

private theorem stepBlitzFullBool_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (ch sh wx wy : Nat) :
    stepBlitzFullBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy =
    (stepBlitzFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy).isSome := by
  unfold stepBlitzFullBool stepBlitzFull
  cases Nat.beq sh (nat_lit 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases sideGetB sc ch with
    | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
      dsimp only; rw [strictInt_eq, strictInt_eq]
      cases (ilt (selectShiftRaw sh c0Lo c1Lo c2Lo) uzShiftLo || ilt uzShiftHi (selectShiftRaw sh c0Lo c1Lo c2Lo))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases evalRotSupB eps cp rfX qx19 qy19 wx with
        | none => rfl
        | some ux =>
          dsimp only
          cases ilt (evalExcessShiftB _ c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fx0a fx0b fx1a fx1b fx2a fx2b ux) n2t
          · rfl
          · cases evalRotSupB eps cp rfY qx19 qy19 wy with
            | none => rfl
            | some uy =>
              dsimp only; rw [strictInt_eq]
              cases ilt (evalExcessShiftB _ c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) n2t <;> rfl
      · rfl
  · simp only [↓reduceIte]
    cases Nat.beq ch (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases sideGetB sc ch with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        dsimp only
        cases evalRotSupB eps cp rfX qx19 qy19 wx with
        | none => rfl
        | some ux =>
          dsimp only
          cases ilt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fx0a fx0b fx1a fx1b fx2a fx2b ux) n2t
          · rfl
          · cases evalRotSupB eps cp rfY qx19 qy19 wy with
            | none => rfl
            | some uy =>
              dsimp only; rw [strictInt_eq]
              cases ilt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) n2t <;> rfl
    · simp only [↓reduceIte, stepBlitzFullZeroBool_eq]

private theorem stepBlitzSameYBool_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wy : Nat) (psHead : PrevSide) :
    stepBlitzSameYBool eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psHead =
    (stepBlitzSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psHead).isSome := by
  rcases psHead with ⟨ch, sh, pwy, prevEy⟩
  unfold stepBlitzSameYBool stepBlitzSameY
  dsimp only
  cases ilt prevEy n2t
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    cases Nat.beq sh (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases sideGetB sc ch with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        dsimp only; rw [strictInt_eq, strictInt_eq]
        cases evalRotSupB eps cp rfY qx19 qy19 wy with
        | none => rfl
        | some uy =>
          dsimp only; rw [strictInt_eq]
          cases ilt (evalExcessShiftB _ c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) n2t <;> rfl
    · simp only [↓reduceIte]
      cases (if Nat.beq ch (nat_lit 0) then sc.ch0 else sideGetB sc ch) with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        dsimp only
        cases evalRotSupB eps cp rfY qx19 qy19 wy with
        | none => rfl
        | some uy =>
          dsimp only; rw [strictInt_eq]
          cases ilt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) n2t <;> rfl

def loopFullZeroBool (eps : EndPts8) (cp : ConePoolWide) (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (wx wy : Nat)
    (cont : List SideChoices → List PrevSide → Bool) :
    Nat → List SideChoices → List PrevSide → Bool
  | 0, scs, prev => cont scs prev
  | .succ _, [], _ => false
  | .succ k, sc :: scs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    stepBlitzFullZeroBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy &&
    loopFullZeroBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy cont k scs pTail

def loopFullBool (eps : EndPts8) (cp : ConePoolWide) (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (ch sh wx wy : Nat)
    (cont : List SideChoices → List PrevSide → Bool) :
    Nat → List SideChoices → List PrevSide → Bool
  | 0, scs, prev => cont scs prev
  | .succ _, [], _ => false
  | .succ k, sc :: scs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    stepBlitzFullBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy &&
    loopFullBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy cont k scs pTail

def loopSameYBool (eps : EndPts8) (cp : ConePoolWide) (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ) (wy : Nat)
    (cont : List SideChoices → List PrevSide → Bool) :
    Nat → List SideChoices → List PrevSide → Bool
  | 0, scs, prev => cont scs prev
  | .succ k, sc :: scs, psIn :: pTail =>
    stepBlitzSameYBool eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psIn &&
    loopSameYBool eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy cont k scs pTail
  | .succ _, _, _ => false

def verifyBlitzSidesBool (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ) :
    List BlitzSideCert → List SideChoices → List PrevSide → Bool
  | [], [], _ => true
  | [], _ :: _, _ => false
  | .full ch sh wx wy :: bscs, sc :: scs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    stepBlitzFullBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy &&
    verifyBlitzSidesBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs pTail
  | .full _ _ _ _ :: _, [], _ => false
  | .sameY wy :: bscs, sc :: scs, psIn :: pTail =>
    stepBlitzSameYBool eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psIn &&
    verifyBlitzSidesBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs pTail
  | .sameY _ :: _, _, _ => false
  | .repFullZero cnt wx wy :: bscs, scs, prev =>
    loopFullZeroBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy
      (verifyBlitzSidesBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs)
      cnt scs prev
  | .repFull cnt ch sh wx wy :: bscs, scs, prev =>
    loopFullBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy
      (verifyBlitzSidesBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs)
      cnt scs prev
  | .repSameY cnt wy :: bscs, scs, prev =>
    loopSameYBool eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy
      (verifyBlitzSidesBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs)
      cnt scs prev

private theorem loopFullZeroBool_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (wx wy : Nat)
    (contB : List SideChoices → List PrevSide → Bool)
    (contO : List SideChoices → List PrevSide → Option (List PrevSide))
    (hcont : ∀ scs prev, contB scs prev = (contO scs prev).isSome) :
    ∀ (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide),
      loopFullZeroBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy contB cnt scs prev =
      (loopFullZero eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy contO cnt scs prev).isSome
  | 0, scs, prev => hcont scs prev
  | .succ _, [], _ => rfl
  | .succ k, sc :: scs, prev => by
    dsimp only [loopFullZeroBool, loopFullZero]
    rw [stepBlitzFullZeroBool_eq,
        loopFullZeroBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy contB contO hcont k scs _]
    cases stepBlitzFullZero eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy <;>
      cases loopFullZero eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy contO k scs _ <;> rfl

private theorem loopFullBool_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (ch sh wx wy : Nat)
    (contB : List SideChoices → List PrevSide → Bool)
    (contO : List SideChoices → List PrevSide → Option (List PrevSide))
    (hcont : ∀ scs prev, contB scs prev = (contO scs prev).isSome) :
    ∀ (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide),
      loopFullBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy contB cnt scs prev =
      (loopFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy contO cnt scs prev).isSome
  | 0, scs, prev => hcont scs prev
  | .succ _, [], _ => rfl
  | .succ k, sc :: scs, prev => by
    dsimp only [loopFullBool, loopFull]
    rw [stepBlitzFullBool_eq,
        loopFullBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy contB contO hcont k scs _]
    cases stepBlitzFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy <;>
      cases loopFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy contO k scs _ <;> rfl

private theorem loopSameYBool_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ) (wy : Nat)
    (contB : List SideChoices → List PrevSide → Bool)
    (contO : List SideChoices → List PrevSide → Option (List PrevSide))
    (hcont : ∀ scs prev, contB scs prev = (contO scs prev).isSome) :
    ∀ (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide),
      loopSameYBool eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy contB cnt scs prev =
      (loopSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy contO cnt scs prev).isSome
  | 0, scs, prev => hcont scs prev
  | .succ _, [], _ => rfl
  | .succ _, _ :: _, [] => rfl
  | .succ k, sc :: scs, psIn :: pTail => by
    dsimp only [loopSameYBool, loopSameY]
    rw [stepBlitzSameYBool_eq,
        loopSameYBool_eq eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy contB contO hcont k scs pTail]
    cases stepBlitzSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psIn <;>
      cases loopSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy contO k scs pTail <;> rfl

private theorem verifyBlitzSidesBool_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ) :
    ∀ (bscs : List BlitzSideCert) (scs : List SideChoices) (prev : List PrevSide),
      verifyBlitzSidesBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs prev =
      (verifyBlitzSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs prev).isSome
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | .full _ _ _ _ :: _, [], _ => rfl
  | .full ch sh wx wy :: bscs, sc :: scs, prev => by
    dsimp only [verifyBlitzSidesBool, verifyBlitzSides]
    rw [stepBlitzFullBool_eq,
        verifyBlitzSidesBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs _]
    cases stepBlitzFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy <;>
      cases verifyBlitzSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs _ <;> rfl
  | .sameY _ :: _, [], _ => rfl
  | .sameY _ :: _, _ :: _, [] => rfl
  | .sameY wy :: bscs, sc :: scs, psIn :: pTail => by
    dsimp only [verifyBlitzSidesBool, verifyBlitzSides]
    rw [stepBlitzSameYBool_eq,
        verifyBlitzSidesBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs pTail]
    cases stepBlitzSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psIn <;>
      cases verifyBlitzSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs pTail <;> rfl
  | .repFullZero cnt wx wy :: bscs, scs, prev =>
    loopFullZeroBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy _ _
      (verifyBlitzSidesBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs) cnt scs prev
  | .repFull cnt ch sh wx wy :: bscs, scs, prev =>
    loopFullBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy _ _
      (verifyBlitzSidesBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs) cnt scs prev
  | .repSameY cnt wy :: bscs, scs, prev =>
    loopSameYBool_eq eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy _ _
      (verifyBlitzSidesBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs) cnt scs prev

/-! ## Cell, Leaf, and Tree Evaluators (`verifyBlitzNode`) -/

def evalBlitzSidesStep (eps : EndPts8) (st : List SideChoices) (cp : ConePoolWide)
    (rtX : RotTick) (rfY : RotFrame) (n2t c2 s2 : ℤ) (fn : Bool)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (mode : Nat) (bscs : List BlitzSideCert)
    (prevState : Option (Nat × RotFrame × List PrevSide)) : Option (List PrevSide) :=
  match prevState with
  | some (pm, rfPrev, ps) =>
    if Nat.beq pm mode then
      verifyBlitzSides eps cp rfPrev rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs st ps
    else
      withMkRotFrameH rtX c2 s2 fn fun rfX =>
        verifyBlitzSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs st []
  | none =>
    withMkRotFrameH rtX c2 s2 fn fun rfX =>
      verifyBlitzSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs st []

def evalBlitzSidesStepBool (eps : EndPts8) (st : List SideChoices) (cp : ConePoolWide)
    (rtX : RotTick) (rfY : RotFrame) (n2t c2 s2 : ℤ) (fn : Bool)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (mode : Nat) (bscs : List BlitzSideCert)
    (prevState : Option (Nat × RotFrame × List PrevSide)) : Bool :=
  match prevState with
  | some (pm, rfPrev, ps) =>
    if Nat.beq pm mode then
      verifyBlitzSidesBool eps cp rfPrev rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs st ps
    else
      withMkRotFrameH rtX c2 s2 fn fun rfX =>
        verifyBlitzSidesBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs st []
  | none =>
    withMkRotFrameH rtX c2 s2 fn fun rfX =>
      verifyBlitzSidesBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs st []

private theorem evalBlitzSidesStep_eq (eps : EndPts8) (st : List SideChoices) (cp : ConePoolWide)
    (rtX : RotTick) (rfY : RotFrame) (n2t c2 s2 : ℤ) (fn : Bool)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (mode : Nat) (bscs : List BlitzSideCert)
    (prevState : Option (Nat × RotFrame × List PrevSide)) :
    evalBlitzSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode bscs prevState =
    evalTurboSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode (expandBlitzSides bscs) prevState := by
  cases prevState with
  | none =>
    unfold evalBlitzSidesStep evalTurboSidesStep
    exact congrArg (withMkRotFrameH rtX c2 s2 fn) (funext fun rfX => verifyBlitzSides_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  | some p =>
    rcases p with ⟨pm, rfPrev, ps⟩
    dsimp only [evalBlitzSidesStep, evalTurboSidesStep]
    cases Nat.beq pm mode
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg (withMkRotFrameH rtX c2 s2 fn) (funext fun rfX => verifyBlitzSides_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    · simp only [↓reduceIte, verifyBlitzSides_eq]

private theorem evalBlitzSidesStepBool_eq (eps : EndPts8) (st : List SideChoices) (cp : ConePoolWide)
    (rtX : RotTick) (rfY : RotFrame) (n2t c2 s2 : ℤ) (fn : Bool)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (mode : Nat) (bscs : List BlitzSideCert)
    (prevState : Option (Nat × RotFrame × List PrevSide)) :
    evalBlitzSidesStepBool eps st cp rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode bscs prevState =
    (evalTurboSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode (expandBlitzSides bscs) prevState).isSome := by
  rw [← evalBlitzSidesStep_eq]
  have hrf : ∀ (f : RotFrame → Bool) (g : RotFrame → Option (List PrevSide)),
      (∀ rf, f rf = (g rf).isSome) →
      withMkRotFrameH rtX c2 s2 fn f = (withMkRotFrameH rtX c2 s2 fn g).isSome := by
    intro f g hfg
    cases rtX; unfold withMkRotFrameH
    cases fn <;> simp only [strictInt_eq, ↓reduceIte, Bool.false_eq_true, hfg]
  cases prevState with
  | none =>
    unfold evalBlitzSidesStepBool evalBlitzSidesStep
    exact hrf _ _ (fun rfX => verifyBlitzSidesBool_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  | some p =>
    rcases p with ⟨pm, rfPrev, ps⟩
    dsimp only [evalBlitzSidesStepBool, evalBlitzSidesStep]
    cases Nat.beq pm mode
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hrf _ _ (fun rfX => verifyBlitzSidesBool_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    · simp only [↓reduceIte, verifyBlitzSidesBool_eq]

def nextUsesPrev (mode : Nat) : List BlitzCell → Bool
  | .placed _ _ _ _ _ _ _ nextMode _ :: _ => Nat.beq mode nextMode
  | _ => false

def verifyBlitzCells (eps : EndPts8) (st : List SideChoices) (cp : ConePoolWide)
    (startPos : Bool) (x : ℤ) (rtX : RotTick) (hrX : HexRow)
    (prevState : Option (Nat × RotFrame × List PrevSide)) : List BlitzCell → Bool
  | [] => false
  | [cell] =>
    match cell with
    | .noRoot y w0 w1 w2 w3 w4 w5 =>
      strictInt (isub y x) fun dx =>
      if ile y x then false
      else
        withRotTickH y fun rtY =>
        match evalBlitzHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let endOk := if startPos then ilt (mismHiH hrY) uz0 else ilt uz0 (mismLoH hrY)
          if !endOk then false
          else
            strictInt (cdivPosZ (imul uzS (imul dx dx)) uzT2) fun tol =>
              ilt tol (imin (mismLoH hrX) (mismLoH hrY)) ||
              ilt (imax (mismHiH hrX) (mismHiH hrY)) (ineg tol)
    | .placed y w0 w1 w2 w3 w4 w5 mode bscs =>
      strictInt (isub y x) fun dx =>
      if ile y x then false
      else
        withRotTickH y fun rtY =>
        match evalBlitzHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let endOk := if startPos then ilt (mismHiH hrY) uz0 else ilt uz0 (mismLoH hrY)
          if !endOk then false
          else
            withModeHexH mode hrX hrY fun c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b =>
            withMkRotFrameH rtY c2 s2 fn fun rfY =>
            strictInt (ineg (imul uz2 (cdivPosZ (imul uzS (imul dx dx)) uzT2))) fun n2t =>
              evalBlitzSidesStepBool eps st cp rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode bscs prevState
  | cell :: next :: rest =>
    match cell with
    | .noRoot y w0 w1 w2 w3 w4 w5 =>
      strictInt (isub y x) fun dx =>
      if ile y x then false
      else
        withRotTickH y fun rtY =>
        match evalBlitzHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let ok := strictInt (cdivPosZ (imul uzS (imul dx dx)) uzT2) fun tol =>
            ilt tol (imin (mismLoH hrX) (mismLoH hrY)) ||
            ilt (imax (mismHiH hrX) (mismHiH hrY)) (ineg tol)
          ok && verifyBlitzCells eps st cp startPos y rtY hrY none (next :: rest)
    | .placed y w0 w1 w2 w3 w4 w5 mode bscs =>
      strictInt (isub y x) fun dx =>
      if ile y x then false
      else
        withRotTickH y fun rtY =>
        match evalBlitzHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          withModeHexH mode hrX hrY fun c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b =>
          withMkRotFrameH rtY c2 s2 fn fun rfY =>
          strictInt (ineg (imul uz2 (cdivPosZ (imul uzS (imul dx dx)) uzT2))) fun n2t =>
            if nextUsesPrev mode (next :: rest) then
              match evalBlitzSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode bscs prevState with
              | none => false
              | some nextPs =>
                verifyBlitzCells eps st cp startPos y rtY hrY (some (mode, rfY, nextPs)) (next :: rest)
            else
              evalBlitzSidesStepBool eps st cp rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode bscs prevState &&
              verifyBlitzCells eps st cp startPos y rtY hrY none (next :: rest)

private theorem verifyTurboCells_unused_prev (eps : EndPts8) (st : List SideChoices) (cp : ConePoolWide)
    (startPos : Bool) (y : ℤ) (rtY : RotTick) (hrY : HexRow)
    (mode : Nat) (rfY : RotFrame) (nextPs : List PrevSide)
    (nxt : BlitzCell) (tl : List BlitzCell)
    (hUnused : nextUsesPrev mode (nxt :: tl) = false) :
    verifyTurboCells eps st cp startPos y rtY hrY (some (mode, rfY, nextPs)) ((nxt :: tl).map BlitzCell.toFastCell) =
    verifyTurboCells eps st cp startPos y rtY hrY none ((nxt :: tl).map BlitzCell.toFastCell) := by
  cases nxt with
  | noRoot ny nw0 nw1 nw2 nw3 nw4 nw5 =>
    cases tl <;> rfl
  | placed ny nw0 nw1 nw2 nw3 nw4 nw5 nextMode nbscs =>
    dsimp only [nextUsesPrev] at hUnused
    have hstep : ∀ (rfY2 : RotFrame) (n2t c2 s2 : ℤ) (fn : Bool)
        (a0 b0 a1 b1 a2 b2 c0 d0 c1 d1 c2' d2' : ℤ),
        evalTurboSidesStep eps st cp rtY rfY2 n2t c2 s2 fn a0 b0 a1 b1 a2 b2 c0 d0 c1 d1 c2' d2'
          nextMode (expandBlitzSides nbscs) (some (mode, rfY, nextPs)) =
        evalTurboSidesStep eps st cp rtY rfY2 n2t c2 s2 fn a0 b0 a1 b1 a2 b2 c0 d0 c1 d1 c2' d2'
          nextMode (expandBlitzSides nbscs) none := by
      intros
      unfold evalTurboSidesStep
      dsimp only
      rw [hUnused]
      rfl
    cases tl with
    | nil =>
      dsimp only [List.map, BlitzCell.toFastCell, verifyTurboCells]
      simp only [hstep]
    | cons c2 tl2 =>
      dsimp only [List.map, BlitzCell.toFastCell, verifyTurboCells]
      simp only [hstep]

private def mkRotTickB (t : ℤ) : RotTick := withRotTickH t id
private def mkRotFrameB (rt : RotTick) (c2 s2 : ℤ) (fn : Bool) : RotFrame := withMkRotFrameH rt c2 s2 fn id

private theorem withRotTickH_idB {β : Type} (t : ℤ) (f : RotTick → β) :
    withRotTickH t f = f (mkRotTickB t) := by
  unfold mkRotTickB withRotTickH; simp only [strictInt_eq]; rfl

private theorem withMkRotFrameH_idB {β : Type} (rt : RotTick) (c2 s2 : ℤ) (fn : Bool) (f : RotFrame → β) :
    withMkRotFrameH rt c2 s2 fn f = f (mkRotFrameB rt c2 s2 fn) := by
  cases rt; unfold mkRotFrameB withMkRotFrameH; cases fn <;> simp only [strictInt_eq, ↓reduceIte, Bool.false_eq_true, id_eq]

private theorem if_else_eqB {β : Type} {c : Bool} {t e1 e2 : β} (h : e1 = e2) :
    (if c then t else e1) = (if c then t else e2) := by
  cases c; exact h; rfl

private theorem verifyBlitzCells_eq (eps : EndPts8) (st : List SideChoices) (cp : ConePoolWide)
    (startPos : Bool) :
    ∀ (cells : List BlitzCell) (x : ℤ) (rtX : RotTick) (hrX : HexRow)
      (prevState : Option (Nat × RotFrame × List PrevSide)),
      verifyBlitzCells eps st cp startPos x rtX hrX prevState cells =
      verifyTurboCells eps st cp startPos x rtX hrX prevState (cells.map BlitzCell.toFastCell)
  | [], _, _, _, _ => rfl
  | [cell], x, rtX, hrX, prevState => by
    cases cell with
    | noRoot y w0 w1 w2 w3 w4 w5 =>
      dsimp only [List.map, BlitzCell.toFastCell, verifyBlitzCells, verifyTurboCells]
      rw [strictInt_eq, strictInt_eq]
      apply if_else_eqB
      rw [withRotTickH_idB y, withRotTickH_idB y, evalBlitzHexRowAt_eq]
      cases evalTurboHexRowAt eps cp (mkRotTickB y) w0 w1 w2 w3 w4 w5 with
      | none => rfl
      | some hrY =>
        dsimp only; simp only [strictInt_eq, cdivPosZ_eq]
    | placed y w0 w1 w2 w3 w4 w5 mode bscs =>
      dsimp only [List.map, BlitzCell.toFastCell, verifyBlitzCells, verifyTurboCells]
      rw [strictInt_eq, strictInt_eq]
      apply if_else_eqB
      rw [withRotTickH_idB y, withRotTickH_idB y, evalBlitzHexRowAt_eq]
      cases evalTurboHexRowAt eps cp (mkRotTickB y) w0 w1 w2 w3 w4 w5 with
      | none => rfl
      | some hrY =>
        dsimp only
        apply if_else_eqB
        exact congrArg (withModeHexH mode hrX hrY)
          (funext fun c2 => funext fun s2 => funext fun fn =>
           funext fun fx0a => funext fun fx0b => funext fun fx1a => funext fun fx1b =>
           funext fun fx2a => funext fun fx2b => funext fun fy0a => funext fun fy0b =>
           funext fun fy1a => funext fun fy1b => funext fun fy2a => funext fun fy2b => by
             rw [withMkRotFrameH_idB, withMkRotFrameH_idB]
             simp only [strictInt_eq, cdivPosZ_eq, evalBlitzSidesStepBool_eq])
  | cell :: next :: rest, x, rtX, hrX, prevState => by
    cases cell with
    | noRoot y w0 w1 w2 w3 w4 w5 =>
      dsimp only [List.map, BlitzCell.toFastCell, verifyBlitzCells, verifyTurboCells]
      rw [strictInt_eq, strictInt_eq]
      apply if_else_eqB
      rw [withRotTickH_idB y, withRotTickH_idB y, evalBlitzHexRowAt_eq]
      cases evalTurboHexRowAt eps cp (mkRotTickB y) w0 w1 w2 w3 w4 w5 with
      | none => rfl
      | some hrY =>
        dsimp only
        simp only [strictInt_eq, cdivPosZ_eq]
        rw [verifyBlitzCells_eq eps st cp startPos (next :: rest) y (mkRotTickB y) hrY none]
        rfl
    | placed y w0 w1 w2 w3 w4 w5 mode bscs =>
      dsimp only [List.map, BlitzCell.toFastCell, verifyBlitzCells, verifyTurboCells]
      rw [strictInt_eq, strictInt_eq]
      apply if_else_eqB
      rw [withRotTickH_idB y, withRotTickH_idB y, evalBlitzHexRowAt_eq]
      cases evalTurboHexRowAt eps cp (mkRotTickB y) w0 w1 w2 w3 w4 w5 with
      | none => rfl
      | some hrY =>
        dsimp only
        exact congrArg (withModeHexH mode hrX hrY)
          (funext fun c2 => funext fun s2 => funext fun fn =>
           funext fun fx0a => funext fun fx0b => funext fun fx1a => funext fun fx1b =>
           funext fun fx2a => funext fun fx2b => funext fun fy0a => funext fun fy0b =>
           funext fun fy1a => funext fun fy1b => funext fun fy2a => funext fun fy2b => by
             rw [withMkRotFrameH_idB, withMkRotFrameH_idB]
             simp only [strictInt_eq, cdivPosZ_eq]
             cases hUse : nextUsesPrev mode (next :: rest)
             · simp only [Bool.false_eq_true, ↓reduceIte, evalBlitzSidesStepBool_eq,
                 verifyBlitzCells_eq eps st cp startPos (next :: rest) y (mkRotTickB y) hrY none]
               cases evalTurboSidesStep eps st cp rtX (mkRotFrameB (mkRotTickB y) c2 s2 fn)
                 (ineg (imul uz2 (cdivU (imul uzS (imul (isub y x) (isub y x))) uzT2)))
                 c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b
                 mode (expandBlitzSides bscs) prevState with
               | none => rfl
               | some nextPs =>
                 dsimp only [Option.isSome, Bool.true_and]
                 exact (verifyTurboCells_unused_prev eps st cp startPos y (mkRotTickB y) hrY
                   mode (mkRotFrameB (mkRotTickB y) c2 s2 fn) nextPs next rest hUse).symm
             · simp only [↓reduceIte, evalBlitzSidesStep_eq]
               cases evalTurboSidesStep eps st cp rtX (mkRotFrameB (mkRotTickB y) c2 s2 fn)
                 (ineg (imul uz2 (cdivU (imul uzS (imul (isub y x) (isub y x))) uzT2)))
                 c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b
                 mode (expandBlitzSides bscs) prevState with
               | none => rfl
               | some nextPs =>
                 exact verifyBlitzCells_eq eps st cp startPos (next :: rest) y (mkRotTickB y) hrY
                   (some (mode, mkRotFrameB (mkRotTickB y) c2 s2 fn, nextPs)))

def verifyBlitzFixed (eps : EndPts8) (cp : ConePoolWide) (rf0 : RotFrame) :
    List SideChoices → List Nat → Bool
  | [], [] => true
  | sc :: scs, wId :: wIds =>
    match sc.ch0 with
    | ⟨qx19, qy19, _, _, _, _, _, _, offLo⟩ =>
      match evalRotSupB eps cp rf0 qx19 qy19 wId with
      | none => false
      | some uVal => ile uVal offLo && verifyBlitzFixed eps cp rf0 scs wIds
  | _, _ => false

private theorem verifyBlitzFixed_eq (eps : EndPts8) (cp : ConePoolWide) (rf0 : RotFrame) :
    ∀ (scs : List SideChoices) (wIds : List Nat),
      verifyBlitzFixed eps cp rf0 scs wIds = verifyTurboFixed eps cp rf0 scs wIds
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | ⟨⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩, _, _, _⟩ :: scs, wId :: wIds => by
    dsimp only [verifyBlitzFixed, verifyTurboFixed]
    rw [withRotFrameH_mkB rf0, evalRotSupB_val]
    cases evalTurboSup eps cp (mkRotVecB rf0 qx19 qy19).1 (mkRotVecB rf0 qx19 qy19).2 wId with
    | none => rfl
    | some uVal =>
      dsimp only
      rw [verifyBlitzFixed_eq eps cp rf0 scs wIds]

def verifyBlitzLeaf (segs : SegsTurbo) (st : List SideChoices) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (cert : BlitzLeaf) : Bool :=
  withEndPtsTurbo segs b fun eps =>
    match cert with
    | .fixed srcs cones mode wits =>
      match buildSrcTreeT eps bp act srcs (nat_lit 0) .empty with
      | none => false
      | some stTree =>
        match buildConeTreeT stTree cones (nat_lit 0) .empty with
        | none => false
        | some ct =>
          withConePoolWide ct fun cp =>
          withModeSpecH mode fun c2 s2 fn =>
          withRotTickH uz0 fun rt0 =>
          withMkRotFrameH rt0 c2 s2 fn fun rf0 =>
            verifyBlitzFixed eps cp rf0 st wits
    | .bracket srcs cones ts sp w0 w1 w2 w3 w4 w5 cells =>
      match buildSrcTreeT eps bp act srcs (nat_lit 0) .empty with
      | none => false
      | some stTree =>
        match buildConeTreeT stTree cones (nat_lit 0) .empty with
        | none => false
        | some ct =>
          withConePoolWide ct fun cp =>
          withRotTickH ts fun rtS =>
          match evalBlitzHexRowAt eps cp rtS w0 w1 w2 w3 w4 w5 with
          | none => false
          | some hrS =>
            let sOk := if sp then ilt uz0 (mismLoH hrS) else ilt (mismHiH hrS) uz0
            sOk && verifyBlitzCells eps st cp sp ts rtS hrS none cells

private theorem verifyBlitzLeaf_eq (segs : SegsTurbo) (st : List SideChoices)
    (bp act : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (cert : BlitzLeaf) :
    verifyBlitzLeaf segs st bp act b cert = verifyTurboLeaf segs st bp act b cert.toFastLeaf := by
  unfold verifyBlitzLeaf verifyTurboLeaf
  apply congrArg (withEndPtsTurbo segs b)
  funext eps
  cases cert with
  | fixed srcs cones mode wits =>
    dsimp only [BlitzLeaf.toFastLeaf]
    cases buildSrcTreeT eps bp act srcs (nat_lit 0) .empty with
    | none => rfl
    | some stTree =>
      dsimp only
      cases buildConeTreeT stTree cones (nat_lit 0) .empty with
      | none => rfl
      | some ct =>
        dsimp only
        exact congrArg (withConePoolWide ct) (funext fun cp =>
          congrArg (withModeSpecH mode) (funext fun c2 => funext fun s2 => funext fun fn =>
            congrArg (withRotTickH uz0) (funext fun rt0 =>
              congrArg (withMkRotFrameH rt0 c2 s2 fn) (funext fun rf0 =>
                verifyBlitzFixed_eq eps cp rf0 st wits))))
  | bracket srcs cones ts sp w0 w1 w2 w3 w4 w5 cells =>
    dsimp only [BlitzLeaf.toFastLeaf]
    cases buildSrcTreeT eps bp act srcs (nat_lit 0) .empty with
    | none => rfl
    | some stTree =>
      dsimp only
      cases buildConeTreeT stTree cones (nat_lit 0) .empty with
      | none => rfl
      | some ct =>
        dsimp only
        refine congrArg (withConePoolWide ct) (funext fun cp =>
          congrArg (withRotTickH ts) (funext fun rtS => ?_))
        rw [evalBlitzHexRowAt_eq]
        cases evalTurboHexRowAt eps cp rtS w0 w1 w2 w3 w4 w5 with
        | none => rfl
        | some hrS =>
          dsimp only
          rw [verifyBlitzCells_eq]

def verifyBlitzNodeCore (useSym : Bool) (segs : SegsTurbo) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat) :
    BlitzNode → Bool
  | .empty steps =>
    (evalTurboContractSym useSym segs bp act b steps).isNone
  | .leaf steps cert =>
    match evalTurboContractSym useSym segs bp act b steps with
    | none => true
    | some b' => verifyBlitzLeaf segs st bp act b' cert
  | .splitVar steps j left right =>
    match evalTurboContractSym useSym segs bp act b steps with
    | none => true
    | some b' =>
      match boxGetT b' j with
      | (lo, hi) =>
        strictInt (fdivU (iadd lo hi) uz2) fun mid =>
          ilt lo mid && ilt mid hi &&
          boxWithSetT b' j lo mid (fun bL => verifyBlitzNodeCore useSym segs st bp bL act actLen left) &&
          boxWithSetT b' j mid hi (fun bR => verifyBlitzNodeCore useSym segs st bp bR act actLen right)
  | .splitPlane steps ux uy N M left right =>
    match evalTurboContractSym useSym segs bp act b steps with
    | none => true
    | some b' =>
      strictInt (imul uzS N) fun lim =>
        Nat.ble actLen (nat_lit 4000) &&
        ile uz0 N && ile (iadd (imul ux ux) (imul uy uy)) (imul N N) &&
        ilt uz0 M && ilt M lim &&
        strictInt (isub lim M) fun mr =>
        strictNat (Nat.add actLen (nat_lit 1)) fun nextLen =>
        withPTreeInsertU act actLen (ux, uy, M) fun actL =>
        strictInt (ineg ux) fun nux =>
        strictInt (ineg uy) fun nuy =>
        withPTreeInsertU act actLen (nux, nuy, mr) fun actR =>
          verifyBlitzNodeCore useSym segs st bp b' actL nextLen left &&
          verifyBlitzNodeCore useSym segs st bp b' actR nextLen right

private theorem verifyBlitzNodeCore_eq (useSym : Bool) (segs : SegsTurbo) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) :
    ∀ (bn : BlitzNode) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat),
      verifyBlitzNodeCore useSym segs st bp b act actLen bn =
      verifyTurboNodeCore useSym segs st bp b act actLen bn.toFastNode
  | .empty _, _, _, _ => rfl
  | .leaf steps cert, b, act, _ => by
    dsimp only [BlitzNode.toFastNode, verifyBlitzNodeCore, verifyTurboNodeCore]
    cases evalTurboContractSym useSym segs bp act b steps with
    | none => rfl
    | some b' => exact verifyBlitzLeaf_eq segs st bp act b' cert
  | .splitVar steps j left right, b, act, actLen => by
    dsimp only [BlitzNode.toFastNode, verifyBlitzNodeCore, verifyTurboNodeCore]
    cases evalTurboContractSym useSym segs bp act b steps with
    | none => rfl
    | some b' =>
      dsimp only
      cases boxGetT b' j with
      | mk lo hi =>
        dsimp only
        have hws : ∀ (a c : ℤ) (k : BoxT → Bool), boxWithSetT b' j a c k = k (boxSetT b' j a c) := by
          intro a c k; unfold boxSetT boxWithSetT; simp only [strictInt_eq]; cases b'
          match j with
          | 0 | 1 | 2 | 3 | _ + 4 => rfl
        simp only [strictInt_eq, hws,
          verifyBlitzNodeCore_eq useSym segs st bp left _ act actLen,
          verifyBlitzNodeCore_eq useSym segs st bp right _ act actLen]
  | .splitPlane steps ux uy N M left right, b, act, actLen => by
    dsimp only [BlitzNode.toFastNode, verifyBlitzNodeCore, verifyTurboNodeCore]
    cases evalTurboContractSym useSym segs bp act b steps with
    | none => rfl
    | some b' =>
      dsimp only
      simp only [verifyBlitzNodeCore_eq useSym segs st bp left,
                 verifyBlitzNodeCore_eq useSym segs st bp right]

def verifyBlitzNode (useSym : Bool) (segs : SegsT) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ))
    (actLen : Nat) (bn : BlitzNode) : Bool :=
  withStrictSegsTurbo segs fun segs' =>
  withStrictList st fun st' =>
  withStrictPTreeRoot bp fun bp' =>
  withStrictBoxT b fun b' =>
    verifyBlitzNodeCore useSym segs' st' bp' b' act actLen bn

theorem verifyBlitzNode_eq (useSym : Bool) (segs : SegsT) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ))
    (actLen : Nat) (bn : BlitzNode) :
    verifyBlitzNode useSym segs st bp b act actLen bn =
    verifyTurboNode useSym segs st bp b act actLen bn.toFastNode := by
  unfold verifyBlitzNode verifyTurboNode
  exact congrArg (withStrictSegsTurbo segs) (funext fun segs' =>
    congrArg (withStrictList st) (funext fun st' =>
      congrArg (withStrictPTreeRoot bp) (funext fun bp' =>
        congrArg (withStrictBoxT b) (funext fun b' =>
          verifyBlitzNodeCore_eq useSym segs' st' bp' bn b' act actLen))))

theorem turboNode_of_blitz
    {useSym : Bool} {segs : SegsT} {st : List SideChoices}
    {bp : PTree (ℤ × ℤ × ℤ)} {b : BoxT} {act : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {bn : BlitzNode}
    (h : verifyBlitzNode useSym segs st bp b act actLen bn = true) :
    verifyTurboNode useSym segs st bp b act actLen bn.toFastNode = true := by
  rw [← verifyBlitzNode_eq]
  exact h

theorem hyperNode_of_blitz
    {useSym : Bool} {segs : SegsT} {st : List SideChoices}
    {bp : PTree (ℤ × ℤ × ℤ)} {b : BoxT} {act : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {bn : BlitzNode}
    (h : verifyBlitzNode useSym segs st bp b act actLen bn = true) :
    verifyHyperNode useSym segs st bp b act actLen bn.toFastNode = true :=
  hyperNode_of_turbo (turboNode_of_blitz h)

theorem blitzNode_splitVar_cut
    {useSym : Bool} {segs : SegsT} {st : List SideChoices} {bp act : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {b bL bR : BoxT} {steps : List FastRule} {j : Nat}
    {left right : BlitzNode}
    (hL : verifyBlitzNode useSym segs st bp bL act actLen left = true)
    (hR : verifyBlitzNode useSym segs st bp bR act actLen right = true)
    (hStep : checkTurboSplitVar useSym segs bp act b steps j bL bR = true) :
    verifyBlitzNode useSym segs st bp b act actLen (.splitVar steps j left right) = true := by
  rw [verifyBlitzNode_eq] at hL hR ⊢
  exact turboNode_splitVar_cut hL hR hStep

theorem blitzNode_splitPlane_cut
    {useSym : Bool} {segs : SegsT} {st : List SideChoices} {bp act actL actR : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {b bMid : BoxT} {steps : List FastRule} {ux uy N M : ℤ}
    {left right : BlitzNode}
    (hL : verifyBlitzNode useSym segs st bp bMid actL (actLen + 1) left = true)
    (hR : verifyBlitzNode useSym segs st bp bMid actR (actLen + 1) right = true)
    (hStep : checkTurboSplitPlane useSym segs bp act actLen b steps ux uy N M bMid actL actR = true) :
    verifyBlitzNode useSym segs st bp b act actLen (.splitPlane steps ux uy N M left right) = true := by
  rw [verifyBlitzNode_eq] at hL hR ⊢
  exact turboNode_splitPlane_cut hL hR hStep

theorem pairJobBlitz_intro
    {ym qi : (ℚ × ℚ) × (ℚ × ℚ)} {sQi sYm : SegSpec} {useSym : Bool}
    {st : List SideChoices}
    {bp : PTree (ℤ × ℤ × ℤ)} {bpList : List (ℤ × ℤ × ℤ)}
    {bn : BlitzNode}
    (hQi : checkQiSeg qi sQi = true)
    (hYm : checkYmSeg ym sYm = true)
    (hOrd : checkSideTableOrd st = true)
    (hBp : bp = ptreeOfList bpList)
    (hLen : decide (bpList.length ≤ 4095) = true)
    (hTree : verifyBlitzNode useSym (mkPairSegsT sQi sYm) st bp initBoxT .empty 0 bn = true) :
    verifyOnePairJob ym qi useSym (Array.mk bpList)
      (fun segs b act c => verifyPlacementLeaf segs st (Array.mk bpList) b act c)
      ⟨mkPairSegs sQi sYm, bn.toFastNode.toCertNode⟩ = true :=
  pairJobTurbo_intro hQi hYm hOrd hBp hLen (turboNode_of_blitz hTree)

end TruthMines.LebesgueUniversalCovering
