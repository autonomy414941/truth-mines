module

public import TruthMines.Results.LebesgueUniversalCovering.BlitzTreeCert

/-!
# Zero-`Nat.rec`, Target-Hoisted, Sign-Classified Kernel Evaluator (`WarpTreeCert`)

Evaluates `BlitzNode` certificates in Lean 4's C++ kernel with four additional WHNF optimizations
over `BlitzTreeCert`:
1. Eliminates `Nat.rec` / `Nat.casesOn` on multi-limb `mpz` literals across integer addition,
   subtraction, negation, multiplication, absolute value, and floor/ceiling division (`negOfNatW`,
   `subNNW`, `iaddW`, `isubW`, `imulW`, `fdivPosZW`, `cdivPosZW`, `cdivSW`, `fdivUW`, `cdivUW`),
   dispatching exclusively to C++ `reduce_nat` intrinsics (`Nat.add`, `Nat.sub`, `Nat.mul`,
   `Nat.div`, `Nat.ble`, `Nat.beq`).
2. Pre-classifies each cell endpoint's three hex-mismatch intervals `(f0a, f0b, f1a, f1b, f2a, f2b)`
   once per cell (`ExcessEnv.straddle`), replacing `12` `ile` comparisons per side step with direct
   `.ofNat`/`.negSucc` constructor tag dispatch (`maxProdStraddleW`).
3. Hoists `epsGetB` / `conePoolGetB` target resolution (`SupTarget`) out of `repSameY` and
   `repFullZero` loops so 25-step runs execute zero table/pool lookups inside the inner loop.
4. Compresses recursive side-loop environments into compact records (`WarpLoopY`, `WarpLoopXY`),
   shrinking per-step `Expr::App` closure spines from 15–23 arguments down to 5–6 arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

def strictNatW {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.casesOn (Nat.add n (nat_lit 1)) (f (nat_lit 0)) f

private theorem strictNatW_eq {α : Type} (n : Nat) (f : Nat → α) : strictNatW n f = f n := rfl

def strictIntW {α : Type} (x : ℤ) (f : ℤ → α) : α :=
  match x with
  | .ofNat n => strictNatW n (fun n' => f (.ofNat n'))
  | .negSucc n => strictNatW n (fun n' => f (.negSucc n'))

private theorem strictIntW_eq {α : Type} (x : ℤ) (f : ℤ → α) : strictIntW x f = f x := by
  cases x <;> rfl

/-! ## Zero-`Nat.rec` Integer Arithmetic Primitives -/

def negOfNatW (x : Nat) : ℤ :=
  if Nat.beq x (nat_lit 0) then uz0
  else .negSucc (Nat.sub x (nat_lit 1))

private theorem negOfNatW_eq (x : Nat) : negOfNatW x = negOfNatU x := by
  cases x with
  | zero => rfl
  | succ k =>
    unfold negOfNatW negOfNatU
    have h0 : Nat.beq (Nat.succ k) (nat_lit 0) = false := rfl
    have h1 : Nat.sub (Nat.succ k) (nat_lit 1) = k := Nat.succ_sub_one k
    rw [h0, h1]; rfl

def subNNW (m n : Nat) : ℤ :=
  if Nat.ble n m then .ofNat (Nat.sub m n)
  else .negSucc (Nat.sub (Nat.sub n m) (nat_lit 1))

private theorem subNNW_eq (m n : Nat) : subNNW m n = subNN m n := by
  unfold subNNW subNN
  have hsub_def : Nat.sub n m = n - m := rfl
  cases h : Nat.sub n m with
  | zero =>
    have h0 : n - m = 0 := hsub_def ▸ h
    have hle : Nat.ble n m = true := Nat.ble_eq.mpr (Nat.le_of_sub_eq_zero h0)
    rw [hle]; rfl
  | succ k =>
    have hk : n - m = k + 1 := hsub_def ▸ h
    have hgt : ¬ n ≤ m := by omega
    have hble : Nat.ble n m = false := Bool.eq_false_iff.mpr (fun ht => hgt (Nat.ble_eq.mp ht))
    rw [hble]; rfl

def inegW : ℤ → ℤ
  | .ofNat m => negOfNatW m
  | .negSucc k => .ofNat (Nat.add k (nat_lit 1))

private theorem inegW_eq (a : ℤ) : inegW a = ineg a := by
  cases a with
  | ofNat m => cases m <;> rfl
  | negSucc _ => rfl

private theorem nat_add_one_eq (x : Nat) : Nat.add x (nat_lit 1) = Nat.succ x := rfl

def iaddW : ℤ → ℤ → ℤ
  | .ofNat m, .ofNat n => .ofNat (Nat.add m n)
  | .ofNat m, .negSucc n => subNNW m (Nat.add n (nat_lit 1))
  | .negSucc m, .ofNat n => subNNW n (Nat.add m (nat_lit 1))
  | .negSucc m, .negSucc n => .negSucc (Nat.add (Nat.add m n) (nat_lit 1))

private theorem iaddW_eq (a b : ℤ) : iaddW a b = iadd a b := by
  cases a <;> cases b <;> dsimp only [iaddW, iadd] <;> simp only [nat_add_one_eq, subNNW_eq]

def isubW (a b : ℤ) : ℤ := iaddW a (inegW b)

private theorem isubW_eq (a b : ℤ) : isubW a b = isub a b := by
  unfold isubW isub
  rw [iaddW_eq, inegW_eq]

def imulW : ℤ → ℤ → ℤ
  | .ofNat m, .ofNat n => .ofNat (Nat.mul m n)
  | .ofNat m, .negSucc n => negOfNatW (Nat.mul m (Nat.add n (nat_lit 1)))
  | .negSucc m, .ofNat n => negOfNatW (Nat.mul (Nat.add m (nat_lit 1)) n)
  | .negSucc m, .negSucc n => .ofNat (Nat.mul (Nat.add m (nat_lit 1)) (Nat.add n (nat_lit 1)))

private theorem imulW_eq (a b : ℤ) : imulW a b = imul a b := by
  cases a <;> cases b <;> dsimp only [imulW, imul] <;> simp only [nat_add_one_eq, negOfNatW_eq]

def natAbsW : ℤ → Nat
  | .ofNat n => n
  | .negSucc n => Nat.add n (nat_lit 1)

def iabsW (x : ℤ) : ℤ := .ofNat (natAbsW x)

private theorem iabsW_eq (x : ℤ) : iabsW x = iabsUltra x := by
  cases x <;> rfl

def fdivPosZW (a b : ℤ) : ℤ :=
  match b with
  | .ofNat d =>
    if Nat.beq d (nat_lit 0) then uz0
    else match a with
      | .ofNat m => .ofNat (Nat.div m d)
      | .negSucc m => .negSucc (Nat.div m d)
  | .negSucc k => fdivU a (.negSucc k)

private theorem fdivPosZW_eq (a b : ℤ) : fdivPosZW a b = fdivPosZ a b := by
  cases b with
  | ofNat d =>
    cases d with
    | zero => rfl
    | succ _ => rfl
  | negSucc _ => rfl

def cdivPosZW (a b : ℤ) : ℤ :=
  match b with
  | .ofNat d =>
    if Nat.beq d (nat_lit 0) then uz0
    else match a with
      | .ofNat m =>
        if Nat.beq m (nat_lit 0) then uz0
        else .ofNat (Nat.add (Nat.div (Nat.sub m (nat_lit 1)) d) (nat_lit 1))
      | .negSucc k => negOfNatW (Nat.div (Nat.add k (nat_lit 1)) d)
  | .negSucc k => cdivU a (.negSucc k)

private theorem cdivPosZW_eq (a b : ℤ) : cdivPosZW a b = cdivPosZ a b := by
  cases b with
  | ofNat d =>
    cases d with
    | zero =>
      unfold cdivPosZW cdivPosZ cdivU edivU fdivNat ineg uz0
      cases a with
      | ofNat m => cases m <;> rfl
      | negSucc _ => rfl
    | succ d' =>
      cases a with
      | ofNat m =>
        cases m with
        | zero => rfl
        | succ k =>
          dsimp only [cdivPosZW, cdivPosZ]
          have hm1 : Nat.sub (k + 1) (nat_lit 1) = k := Nat.succ_sub_one k
          rw [hm1]; rfl
      | negSucc k =>
        dsimp only [cdivPosZW, cdivPosZ]
        rw [nat_add_one_eq]
        exact negOfNatW_eq _
  | negSucc _ => rfl

def cdivSW (a : ℤ) : ℤ :=
  match a with
  | .ofNat m =>
    if Nat.beq m (nat_lit 0) then uz0
    else .ofNat (Nat.add (Nat.div (Nat.sub m (nat_lit 1)) (nat_lit 10000000000)) (nat_lit 1))
  | .negSucc k => negOfNatW (Nat.div (Nat.add k (nat_lit 1)) (nat_lit 10000000000))

private theorem cdivSW_eq (a : ℤ) : cdivSW a = cdivS a := by
  cases a with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ k =>
      dsimp only [cdivSW, cdivS]
      have hm1 : Nat.sub (k + 1) (nat_lit 1) = k := Nat.succ_sub_one k
      rw [hm1]; rfl
  | negSucc k =>
    dsimp only [cdivSW, cdivS]
    rw [nat_add_one_eq]
    exact negOfNatW_eq _

def fdivUW (a b : ℤ) : ℤ :=
  match b with
  | .ofNat d => fdivNat a d
  | .negSucc k => fdivNat (inegW a) (Nat.add k (nat_lit 1))

private theorem fdivUW_eq (a b : ℤ) : fdivUW a b = fdivU a b := by
  cases b with
  | ofNat _ => rfl
  | negSucc _ =>
    unfold fdivUW fdivU
    rw [inegW_eq]

def edivUW (a b : ℤ) : ℤ :=
  match b with
  | .ofNat d => fdivNat a d
  | .negSucc k =>
    match a with
    | .ofNat m => negOfNatW (Nat.div m (Nat.add k (nat_lit 1)))
    | .negSucc m => .ofNat (Nat.add (Nat.div m (Nat.add k (nat_lit 1))) (nat_lit 1))

private theorem edivUW_eq (a b : ℤ) : edivUW a b = edivU a b := by
  cases b with
  | ofNat _ => rfl
  | negSucc k =>
    cases a with
    | ofNat m => dsimp only [edivUW, edivU]; rw [nat_add_one_eq]; exact negOfNatW_eq _
    | negSucc m => rfl

def cdivUW (a b : ℤ) : ℤ :=
  inegW (edivUW (inegW a) b)

private theorem cdivUW_eq (a b : ℤ) : cdivUW a b = cdivU a b := by
  unfold cdivUW cdivU
  rw [inegW_eq, edivUW_eq, inegW_eq]

/-! ## Pre-Hoisted Support Targets & Sign-Classified Excess Environments -/

def imaxStrictW (x y : ℤ) : ℤ :=
  strictIntW x fun x' => strictIntW y fun y' => if ile x' y' then y' else x'

private theorem imaxStrictW_eq (x y : ℤ) : imaxStrictW x y = imax x y := by
  unfold imaxStrictW imax
  rw [strictIntW_eq, strictIntW_eq]

def projEPW (ep : SegEP) (ux uy : ℤ) : ℤ :=
  match ep with
  | ⟨p0, p1, q0, q1⟩ =>
    strictIntW (iaddW (imulW p0 ux) (imulW p1 uy)) fun d1 =>
    strictIntW (iaddW (imulW q0 ux) (imulW q1 uy)) fun d2 =>
      iaddW (if ile d1 d2 then d2 else d1)
        (.ofNat (Nat.mul (nat_lit 3) (Nat.add (natAbsW ux) (natAbsW uy))))

private theorem projEPW_eq (ep : SegEP) (ux uy : ℤ) : projEPW ep ux uy = projEPH ep ux uy := by
  cases ep
  unfold projEPW projEPH
  have habs : (.ofNat (Nat.mul (nat_lit 3) (Nat.add (natAbsW ux) (natAbsW uy))) : ℤ) =
      imul uz3 (iadd (iabsUltra ux) (iabsUltra uy)) := by
    cases ux <;> cases uy <;> rfl
  simp only [strictIntW_eq, strictInt_eq, iaddW_eq, imulW_eq, habs]
  rfl

inductive SupTarget where
  | seg (ep : SegEP)
  | cone (cv : ConeVal)

def resolveSupTarget (eps : EndPts8) (cp : ConePoolWide) (wId : Nat) : Option SupTarget :=
  if Nat.ble wId (nat_lit 7) then
    some (.seg (epsGetB eps wId))
  else
    match conePoolGetB cp wId with
    | none => none
    | some cv => some (.cone cv)

def evalTargetSupW (tgt : SupTarget) (vx vy : ℤ) : Option ℤ :=
  match tgt with
  | .seg ep => some (iaddW uzS6 (cdivSW (projEPW ep vx vy)))
  | .cone ⟨ax, ay, ha, bx, by_, hb, dzS⟩ =>
    strictIntW (isubW (imulW vx by_) (imulW vy bx)) fun la =>
      if !(ile uz0 la) then none
      else
        strictIntW (isubW (imulW ax vy) (imulW ay vx)) fun lb =>
          if !(ile uz0 lb) then none
          else some (iaddW (cdivPosZW (iaddW (imulW la ha) (imulW lb hb)) dzS) uz6)

def evalWarpSup (eps : EndPts8) (cp : ConePoolWide) (vx vy : ℤ) (wId : Nat) : Option ℤ :=
  match resolveSupTarget eps cp wId with
  | none => none
  | some tgt => evalTargetSupW tgt vx vy

private theorem evalWarpSup_eq (eps : EndPts8) (cp : ConePoolWide) (vx vy : ℤ) (wId : Nat) :
    evalWarpSup eps cp vx vy wId = evalBlitzSup eps cp vx vy wId := by
  unfold evalWarpSup resolveSupTarget evalBlitzSup
  cases Nat.ble wId (nat_lit 7)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases conePoolGetB cp wId with
    | none => rfl
    | some cv =>
      rcases cv with ⟨ax, ay, ha, bx, by_, hb, dzS⟩
      unfold evalTargetSupW
      simp only [strictIntW_eq, strictInt_eq, isubW_eq, imulW_eq, iaddW_eq, cdivPosZW_eq]
  · simp only [↓reduceIte, evalTargetSupW, iaddW_eq, cdivSW_eq, projEPW_eq]

def evalRotTargetW (rf : RotFrame) (tgt : SupTarget) (qx19 qy19 : ℤ) : Option ℤ :=
  match rf with
  | ⟨mc, ms, mcs, mss, den⟩ =>
    strictIntW (fdivPosZW (iaddW (imulW mc qx19) (imulW mss qy19)) den) fun rx =>
    strictIntW (fdivPosZW (iaddW (imulW ms qx19) (imulW mcs qy19)) den) fun ry =>
      evalTargetSupW tgt rx ry

def evalRotSupW (eps : EndPts8) (cp : ConePoolWide) (rf : RotFrame) (qx19 qy19 : ℤ) (wId : Nat) : Option ℤ :=
  match resolveSupTarget eps cp wId with
  | none => none
  | some tgt => evalRotTargetW rf tgt qx19 qy19

private theorem evalRotSupW_eq (eps : EndPts8) (cp : ConePoolWide) (rf : RotFrame)
    (qx19 qy19 : ℤ) (wId : Nat) :
    evalRotSupW eps cp rf qx19 qy19 wId = evalRotSupB eps cp rf qx19 qy19 wId := by
  cases rf with
  | mk mc ms mcs mss den =>
    unfold evalRotSupB
    simp only [strictInt_eq]
    rw [← evalWarpSup_eq eps cp
      (fdivPosZ (iadd (imul mc qx19) (imul mss qy19)) den)
      (fdivPosZ (iadd (imul ms qx19) (imul mcs qy19)) den) wId]
    unfold evalRotSupW evalWarpSup evalRotTargetW
    cases resolveSupTarget eps cp wId with
    | none => rfl
    | some tgt =>
      simp only [strictIntW_eq, fdivPosZW_eq, iaddW_eq, imulW_eq]

private theorem evalRotSupB_none_of_target_none (eps : EndPts8) (cp : ConePoolWide)
    (rf : RotFrame) (qx19 qy19 : ℤ) (wId : Nat)
    (hNone : resolveSupTarget eps cp wId = none) :
    evalRotSupB eps cp rf qx19 qy19 wId = none := by
  rw [← evalRotSupW_eq]
  unfold evalRotSupW
  rw [hNone]

private theorem evalRotTargetW_eq_of_target_some (eps : EndPts8) (cp : ConePoolWide)
    (rf : RotFrame) (qx19 qy19 : ℤ) (wId : Nat) (tgt : SupTarget)
    (hSome : resolveSupTarget eps cp wId = some tgt) :
    evalRotTargetW rf tgt qx19 qy19 = evalRotSupB eps cp rf qx19 qy19 wId := by
  rw [← evalRotSupW_eq]
  unfold evalRotSupW
  rw [hSome]

def evalWarpHexSup (eps : EndPts8) (cp : ConePoolWide) (rt : RotTick)
    (bx by_ : ℤ) (wId : Nat) : Option ℤ :=
  match rt with
  | ⟨ct, st, den⟩ =>
    strictIntW (fdivPosZW (isubW (imulW ct bx) (imulW st by_)) den) fun rx =>
    strictIntW (fdivPosZW (iaddW (imulW st bx) (imulW ct by_)) den) fun ry =>
      match evalWarpSup eps cp rx ry wId with
      | none => none
      | some u => strictIntW u some

private theorem evalWarpHexSup_eq (eps : EndPts8) (cp : ConePoolWide) (rt : RotTick)
    (bx by_ : ℤ) (wId : Nat) :
    evalWarpHexSup eps cp rt bx by_ wId = evalBlitzHexSup eps cp rt bx by_ wId := by
  cases rt
  unfold evalWarpHexSup evalBlitzHexSup
  simp only [strictIntW_eq, strictInt_eq, fdivPosZW_eq, isubW_eq, iaddW_eq, imulW_eq, evalWarpSup_eq]
  rfl

def evalWarpHexRowAt (eps : EndPts8) (cp : ConePoolWide) (rt : RotTick)
    (w0 w1 w2 w3 w4 w5 : Nat) : Option HexRow :=
  match evalWarpHexSup eps cp rt uhexBx0 uhexBy0 w0,
        evalWarpHexSup eps cp rt uhexBx1 uhexBy1 w1,
        evalWarpHexSup eps cp rt uhexBx2 uhexBy2 w2,
        evalWarpHexSup eps cp rt uhexBx3 uhexBy3 w3,
        evalWarpHexSup eps cp rt uhexBx4 uhexBy4 w4,
        evalWarpHexSup eps cp rt uhexBx5 uhexBy5 w5 with
  | some u0, some u1, some u2, some u3, some u4, some u5 =>
    strictIntW (isubW uzhS u3) fun a0 => strictIntW (isubW u0 uzhS) fun b0 =>
    strictIntW (isubW uzhS u4) fun a1 => strictIntW (isubW u1 uzhS) fun b1 =>
    strictIntW (isubW uzhS u5) fun a2 => strictIntW (isubW u2 uzhS) fun b2 =>
    strictIntW (isubW uzhS u0) fun a3 => strictIntW (isubW u3 uzhS) fun b3 =>
    strictIntW (isubW uzhS u1) fun a4 => strictIntW (isubW u4 uzhS) fun b4 =>
    strictIntW (isubW uzhS u2) fun a5 => strictIntW (isubW u5 uzhS) fun b5 =>
      some ⟨(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5)⟩
  | _, _, _, _, _, _ => none

private theorem evalWarpHexRowAt_eq (eps : EndPts8) (cp : ConePoolWide) (rt : RotTick)
    (w0 w1 w2 w3 w4 w5 : Nat) :
    evalWarpHexRowAt eps cp rt w0 w1 w2 w3 w4 w5 =
    evalBlitzHexRowAt eps cp rt w0 w1 w2 w3 w4 w5 := by
  unfold evalWarpHexRowAt evalBlitzHexRowAt
  simp only [evalWarpHexSup_eq]
  rcases evalBlitzHexSup eps cp rt uhexBx0 uhexBy0 w0 with _ | u0; · rfl
  rcases evalBlitzHexSup eps cp rt uhexBx1 uhexBy1 w1 with _ | u1; · rfl
  rcases evalBlitzHexSup eps cp rt uhexBx2 uhexBy2 w2 with _ | u2; · rfl
  rcases evalBlitzHexSup eps cp rt uhexBx3 uhexBy3 w3 with _ | u3; · rfl
  rcases evalBlitzHexSup eps cp rt uhexBx4 uhexBy4 w4 with _ | u4; · rfl
  rcases evalBlitzHexSup eps cp rt uhexBx5 uhexBy5 w5 with _ | u5; · rfl
  simp only [strictIntW_eq, strictInt_eq, isubW_eq]

private theorem ile_trans_zeroW {lo hi : ℤ} (hlo : ile lo uz0 = true) (hhi : ile uz0 hi = true) :
    ile lo hi = true := by
  cases lo with
  | ofNat m =>
    cases m with
    | zero => exact hhi
    | succ _ => cases hlo
  | negSucc _ =>
    cases hi with
    | ofNat _ => rfl
    | negSucc _ => cases hhi

def maxProdStraddleW (a b lo hi : ℤ) : ℤ :=
  match a with
  | .ofNat _ => imulW b hi
  | .negSucc _ =>
    match b with
    | .negSucc _ => imulW a lo
    | .ofNat 0 => imulW a lo
    | .ofNat (.succ _) => imaxStrictW (imulW a lo) (imulW b hi)

private theorem maxProdStraddleW_eq (a b : ℤ) {lo hi : ℤ}
    (hlo : ile lo uz0 = true) (hhi : ile uz0 hi = true) :
    maxProdStraddleW a b lo hi = maxProdSafeH a b lo hi := by
  unfold maxProdStraddleW maxProdSafeH
  rw [ile_trans_zeroW hlo hhi]
  simp only [↓reduceIte]
  cases a with
  | ofNat m =>
    have hm : ile uz0 (.ofNat m) = true := Nat.zero_le m |> Nat.ble_eq.mpr
    rw [hm, hhi]
    simp only [↓reduceIte, imulW_eq]
  | negSucc m =>
    have hm : ile uz0 (.negSucc m) = false := rfl
    rw [hm]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases b with
    | negSucc n =>
      have hn : ile (.negSucc n) uz0 = true := rfl
      rw [hn, hlo]
      simp only [↓reduceIte, imulW_eq]
    | ofNat n =>
      cases n with
      | zero =>
        have h0 : ile (.ofNat 0) uz0 = true := rfl
        rw [h0, hlo]
        simp only [↓reduceIte, imulW_eq]
      | succ k =>
        have hk : ile (.ofNat (Nat.succ k)) uz0 = false := rfl
        rw [hk]
        simp only [Bool.false_eq_true, ↓reduceIte, imaxStrictW_eq, imulW_eq]

def maxProdGeneralW (a b lo hi : ℤ) : ℤ :=
  if ile lo hi then
    if ile uz0 a then
      if ile uz0 hi then imulW b hi else imulW a hi
    else if ile b uz0 then
      if ile lo uz0 then imulW a lo else imulW b lo
    else
      imaxStrictW (imulW a lo) (imulW b hi)
  else
    if ile uz0 a then
      if ile uz0 lo then imulW b lo else imulW a lo
    else if ile b uz0 then
      if ile hi uz0 then imulW a hi else imulW b hi
    else
      imaxStrictW (imulW a hi) (imulW b lo)

private theorem maxProdGeneralW_eq (a b lo hi : ℤ) :
    maxProdGeneralW a b lo hi = maxProdSafeH a b lo hi := by
  unfold maxProdGeneralW maxProdSafeH
  simp only [imulW_eq, imaxStrictW_eq]

structure ExcessEnv where
  straddle : Bool
  f0a : ℤ
  f0b : ℤ
  f1a : ℤ
  f1b : ℤ
  f2a : ℤ
  f2b : ℤ

def mkExcessEnv (f0a f0b f1a f1b f2a f2b : ℤ) : ExcessEnv :=
  ⟨ile f0a uz0 && (ile uz0 f0b && (ile f1a uz0 && (ile uz0 f1b && (ile f2a uz0 && ile uz0 f2b)))),
   f0a, f0b, f1a, f1b, f2a, f2b⟩

def withExcessEnv {α : Type} (f0a f0b f1a f1b f2a f2b : ℤ) (k : ExcessEnv → α) : α :=
  if ile f0a uz0 && (ile uz0 f0b && (ile f1a uz0 && (ile uz0 f1b && (ile f2a uz0 && ile uz0 f2b)))) then
    k ⟨true, f0a, f0b, f1a, f1b, f2a, f2b⟩
  else
    k ⟨false, f0a, f0b, f1a, f1b, f2a, f2b⟩

private theorem withExcessEnv_eq {α : Type} (f0a f0b f1a f1b f2a f2b : ℤ) (k : ExcessEnv → α) :
    withExcessEnv f0a f0b f1a f1b f2a f2b k = k (mkExcessEnv f0a f0b f1a f1b f2a f2b) := by
  unfold withExcessEnv mkExcessEnv
  cases (ile f0a uz0 && (ile uz0 f0b && (ile f1a uz0 && (ile uz0 f1b && (ile f2a uz0 && ile uz0 f2b))))) <;> rfl

def evalExcessZeroW (ee : ExcessEnv) (c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uVal : ℤ) : ℤ :=
  if ee.straddle then
    iaddW (iaddW (iaddW (isubW uVal offLo)
      (cdivSW (maxProdStraddleW c0Lo c0Hi ee.f0a ee.f0b)))
      (cdivSW (maxProdStraddleW c1Lo c1Hi ee.f1a ee.f1b)))
      (cdivSW (maxProdStraddleW c2Lo c2Hi ee.f2a ee.f2b))
  else
    iaddW (iaddW (iaddW (isubW uVal offLo)
      (cdivSW (maxProdGeneralW c0Lo c0Hi ee.f0a ee.f0b)))
      (cdivSW (maxProdGeneralW c1Lo c1Hi ee.f1a ee.f1b)))
      (cdivSW (maxProdGeneralW c2Lo c2Hi ee.f2a ee.f2b))

private theorem evalExcessZeroW_eq (f0a f0b f1a f1b f2a f2b : ℤ)
    (c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uVal : ℤ) :
    evalExcessZeroW (mkExcessEnv f0a f0b f1a f1b f2a f2b) c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uVal =
    evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo f0a f0b f1a f1b f2a f2b uVal := by
  unfold evalExcessZeroW mkExcessEnv evalExcessZeroB
  dsimp only
  cases hs : (ile f0a uz0 && (ile uz0 f0b && (ile f1a uz0 && (ile uz0 f1b && (ile f2a uz0 && ile uz0 f2b)))))
  · simp only [Bool.false_eq_true, ↓reduceIte, iaddW_eq, isubW_eq, cdivSW_eq, maxProdGeneralW_eq]
  · simp only [↓reduceIte, iaddW_eq, isubW_eq, cdivSW_eq]
    simp only [Bool.and_eq_true] at hs
    rcases hs with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
    rw [maxProdStraddleW_eq _ _ h0a h0b,
        maxProdStraddleW_eq _ _ h1a h1b,
        maxProdStraddleW_eq _ _ h2a h2b]

def evalExcessShiftW (ee : ExcessEnv) (shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uVal : ℤ) : ℤ :=
  strictIntW (iaddW c0Lo shift) fun a0 => strictIntW (iaddW c0Hi shift) fun b0 =>
  strictIntW (iaddW c1Lo shift) fun a1 => strictIntW (iaddW c1Hi shift) fun b1 =>
  strictIntW (iaddW c2Lo shift) fun a2 => strictIntW (iaddW c2Hi shift) fun b2 =>
    evalExcessZeroW ee a0 b0 a1 b1 a2 b2 offLo uVal

private theorem evalExcessShiftW_eq (f0a f0b f1a f1b f2a f2b : ℤ)
    (shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uVal : ℤ) :
    evalExcessShiftW (mkExcessEnv f0a f0b f1a f1b f2a f2b) shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uVal =
    evalExcessShiftB shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo f0a f0b f1a f1b f2a f2b uVal := by
  unfold evalExcessShiftW evalExcessShiftB
  simp only [strictIntW_eq, strictInt_eq, iaddW_eq, evalExcessZeroW_eq]
  rfl

/-! ## Compact 5-Argument Target-Hoisted Side Evaluators (`Option` & `Bool`) -/

structure WarpLoopY where
  rfY : RotFrame
  tgtY : SupTarget
  n2t : ℤ
  ey : ExcessEnv

structure WarpLoopXY where
  rfX : RotFrame
  rfY : RotFrame
  tgtX : SupTarget
  tgtY : SupTarget
  n2t : ℤ
  ex : ExcessEnv
  ey : ExcessEnv

structure WarpEnvY where
  eps : EndPts8
  cp : ConePoolWide
  rfY : RotFrame
  n2t : ℤ
  ey : ExcessEnv

structure WarpEnvXY where
  rfX : RotFrame
  ex : ExcessEnv
  wy : WarpEnvY

def stepWarpFullZeroTgt (lxy : WarpLoopXY) (wyId : Nat) (sc : SideChoices) : Option PrevSide :=
  match sc.ch0 with
  | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
    match evalRotTargetW lxy.rfX lxy.tgtX qx19 qy19 with
    | none => none
    | some ux =>
      if !(ilt (evalExcessZeroW lxy.ex c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo ux) lxy.n2t) then none
      else
        match evalRotTargetW lxy.rfY lxy.tgtY qx19 qy19 with
        | none => none
        | some uy =>
          strictIntW (evalExcessZeroW lxy.ey c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uy) fun eyVal =>
            if !(ilt eyVal lxy.n2t) then none
            else some ⟨nat_lit 0, nat_lit 0, wyId, eyVal⟩

def stepWarpFullTgt (lxy : WarpLoopXY) (ch sh wyId : Nat) (sc : SideChoices) : Option PrevSide :=
  if Nat.beq sh (nat_lit 0) then
    match (if Nat.beq ch (nat_lit 0) then sc.ch0 else sideGetB sc ch) with
    | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
      match evalRotTargetW lxy.rfX lxy.tgtX qx19 qy19 with
      | none => none
      | some ux =>
        if !(ilt (evalExcessZeroW lxy.ex c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo ux) lxy.n2t) then none
        else
          match evalRotTargetW lxy.rfY lxy.tgtY qx19 qy19 with
          | none => none
          | some uy =>
            strictIntW (evalExcessZeroW lxy.ey c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uy) fun eyVal =>
              if !(ilt eyVal lxy.n2t) then none
              else some ⟨ch, nat_lit 0, wyId, eyVal⟩
  else
    match sideGetB sc ch with
    | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
      strictIntW (selectShiftRaw sh c0Lo c1Lo c2Lo) fun shift =>
        if ilt shift uzShiftLo || ilt uzShiftHi shift then none
        else
          match evalRotTargetW lxy.rfX lxy.tgtX qx19 qy19 with
          | none => none
          | some ux =>
            if !(ilt (evalExcessShiftW lxy.ex shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo ux) lxy.n2t) then none
            else
              match evalRotTargetW lxy.rfY lxy.tgtY qx19 qy19 with
              | none => none
              | some uy =>
                strictIntW (evalExcessShiftW lxy.ey shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uy) fun eyVal =>
                  if !(ilt eyVal lxy.n2t) then none
                  else some ⟨ch, sh, wyId, eyVal⟩

def stepWarpFull (exy : WarpEnvXY) (sc : SideChoices) (ch sh wx wy : Nat) : Option PrevSide :=
  let wyEnv := exy.wy
  if Nat.beq sh (nat_lit 0) then
    match (if Nat.beq ch (nat_lit 0) then sc.ch0 else sideGetB sc ch) with
    | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
      match evalRotSupW wyEnv.eps wyEnv.cp exy.rfX qx19 qy19 wx with
      | none => none
      | some ux =>
        if !(ilt (evalExcessZeroW exy.ex c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo ux) wyEnv.n2t) then none
        else
          match evalRotSupW wyEnv.eps wyEnv.cp wyEnv.rfY qx19 qy19 wy with
          | none => none
          | some uy =>
            strictIntW (evalExcessZeroW wyEnv.ey c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uy) fun eyVal =>
              if !(ilt eyVal wyEnv.n2t) then none
              else some ⟨ch, nat_lit 0, wy, eyVal⟩
  else
    match sideGetB sc ch with
    | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
      strictIntW (selectShiftRaw sh c0Lo c1Lo c2Lo) fun shift =>
        if ilt shift uzShiftLo || ilt uzShiftHi shift then none
        else
          match evalRotSupW wyEnv.eps wyEnv.cp exy.rfX qx19 qy19 wx with
          | none => none
          | some ux =>
            if !(ilt (evalExcessShiftW exy.ex shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo ux) wyEnv.n2t) then none
            else
              match evalRotSupW wyEnv.eps wyEnv.cp wyEnv.rfY qx19 qy19 wy with
              | none => none
              | some uy =>
                strictIntW (evalExcessShiftW wyEnv.ey shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uy) fun eyVal =>
                  if !(ilt eyVal wyEnv.n2t) then none
                  else some ⟨ch, sh, wy, eyVal⟩

def stepWarpSameYTgt (ly : WarpLoopY) (wyId : Nat) (sc : SideChoices) (psHead : PrevSide) : Option PrevSide :=
  match psHead with
  | ⟨ch, sh, _, prevEy⟩ =>
    if !(ilt prevEy ly.n2t) then none
    else if Nat.beq sh (nat_lit 0) then
      match (if Nat.beq ch (nat_lit 0) then sc.ch0 else sideGetB sc ch) with
      | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
        match evalRotTargetW ly.rfY ly.tgtY qx19 qy19 with
        | none => none
        | some uy =>
          strictIntW (evalExcessZeroW ly.ey c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uy) fun eyVal =>
            if !(ilt eyVal ly.n2t) then none
            else some ⟨ch, nat_lit 0, wyId, eyVal⟩
    else
      match sideGetB sc ch with
      | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
        strictIntW (selectShiftRaw sh c0Lo c1Lo c2Lo) fun shift =>
          match evalRotTargetW ly.rfY ly.tgtY qx19 qy19 with
          | none => none
          | some uy =>
            strictIntW (evalExcessShiftW ly.ey shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uy) fun eyVal =>
              if !(ilt eyVal ly.n2t) then none
              else some ⟨ch, sh, wyId, eyVal⟩

def stepWarpSameY (wyEnv : WarpEnvY) (sc : SideChoices) (wy : Nat) (psHead : PrevSide) : Option PrevSide :=
  match resolveSupTarget wyEnv.eps wyEnv.cp wy with
  | none => none
  | some tgtY => stepWarpSameYTgt ⟨wyEnv.rfY, tgtY, wyEnv.n2t, wyEnv.ey⟩ wy sc psHead

private theorem stepWarpFull_eq (eps : EndPts8) (cp : ConePoolWide) (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (ch sh wx wy : Nat) :
    stepWarpFull ⟨rfX, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
      ⟨eps, cp, rfY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩ sc ch sh wx wy =
    stepBlitzFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy := by
  unfold stepWarpFull stepBlitzFull
  dsimp only
  cases Nat.beq sh (nat_lit 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases sideGetB sc ch with
    | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
      simp only [strictIntW_eq, strictInt_eq, evalRotSupW_eq, evalExcessShiftW_eq]; rfl
  · simp only [↓reduceIte]
    cases hch : Nat.beq ch (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases sideGetB sc ch with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        simp only [strictIntW_eq, strictInt_eq, evalRotSupW_eq, evalExcessZeroW_eq]; rfl
    · simp only [↓reduceIte]; unfold stepBlitzFullZero
      have hch0 : ch = 0 := Nat.eq_of_beq_eq_true hch
      subst hch0
      cases sc.ch0 with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        simp only [strictIntW_eq, strictInt_eq, evalRotSupW_eq, evalExcessZeroW_eq]; rfl

private theorem stepBlitzFullZero_none_left (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wx wy : Nat)
    (hNone : resolveSupTarget eps cp wx = none) :
    stepBlitzFullZero eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy = none := by
  unfold stepBlitzFullZero
  cases sc.ch0 with
  | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
    dsimp only
    rw [evalRotSupB_none_of_target_none eps cp rfX qx19 qy19 wx hNone]

private theorem stepBlitzFullZero_none_right (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wx wy : Nat)
    (hNone : resolveSupTarget eps cp wy = none) :
    stepBlitzFullZero eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy = none := by
  unfold stepBlitzFullZero
  cases sc.ch0 with
  | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
    dsimp only
    cases evalRotSupB eps cp rfX qx19 qy19 wx with
    | none => rfl
    | some ux =>
      dsimp only
      rw [evalRotSupB_none_of_target_none eps cp rfY qx19 qy19 wy hNone]
      cases !(ilt (evalExcessZeroB c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fx0a fx0b fx1a fx1b fx2a fx2b ux) n2t) <;> rfl

private theorem stepWarpFullZeroTgt_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wx wy : Nat) (tgtX tgtY : SupTarget)
    (hX : resolveSupTarget eps cp wx = some tgtX)
    (hY : resolveSupTarget eps cp wy = some tgtY) :
    stepWarpFullZeroTgt ⟨rfX, rfY, tgtX, tgtY, n2t,
      mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
      mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ wy sc =
    stepBlitzFullZero eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy := by
  unfold stepWarpFullZeroTgt stepBlitzFullZero
  cases sc.ch0 with
  | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
    dsimp only
    rw [evalRotTargetW_eq_of_target_some eps cp rfX qx19 qy19 wx tgtX hX,
        evalRotTargetW_eq_of_target_some eps cp rfY qx19 qy19 wy tgtY hY]
    simp only [strictIntW_eq, strictInt_eq, evalExcessZeroW_eq]; rfl

private theorem stepBlitzFull_none_left (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (ch sh wx wy : Nat)
    (hNone : resolveSupTarget eps cp wx = none) :
    stepBlitzFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy = none := by
  unfold stepBlitzFull
  cases Nat.beq sh (nat_lit 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases sideGetB sc ch with
    | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
      dsimp only; rw [strictInt_eq]
      cases (ilt (selectShiftRaw sh c0Lo c1Lo c2Lo) uzShiftLo || ilt uzShiftHi (selectShiftRaw sh c0Lo c1Lo c2Lo))
      · simp only [Bool.false_eq_true, ↓reduceIte, evalRotSupB_none_of_target_none eps cp rfX qx19 qy19 wx hNone]
      · rfl
  · simp only [↓reduceIte]
    cases Nat.beq ch (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases sideGetB sc ch with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        simp only [evalRotSupB_none_of_target_none eps cp rfX qx19 qy19 wx hNone]
    · simp only [↓reduceIte]
      exact stepBlitzFullZero_none_left eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy hNone

private theorem stepBlitzFull_none_right (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (ch sh wx wy : Nat)
    (hNone : resolveSupTarget eps cp wy = none) :
    stepBlitzFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy = none := by
  unfold stepBlitzFull
  cases Nat.beq sh (nat_lit 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases sideGetB sc ch with
    | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
      dsimp only; rw [strictInt_eq]
      cases (ilt (selectShiftRaw sh c0Lo c1Lo c2Lo) uzShiftLo || ilt uzShiftHi (selectShiftRaw sh c0Lo c1Lo c2Lo))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases evalRotSupB eps cp rfX qx19 qy19 wx with
        | none => rfl
        | some ux =>
          dsimp only; rw [evalRotSupB_none_of_target_none eps cp rfY qx19 qy19 wy hNone]
          cases !(ilt _ n2t) <;> rfl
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
          dsimp only; rw [evalRotSupB_none_of_target_none eps cp rfY qx19 qy19 wy hNone]
          cases !(ilt _ n2t) <;> rfl
    · simp only [↓reduceIte]
      exact stepBlitzFullZero_none_right eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy hNone

private theorem stepWarpFullTgt_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (ch sh wx wy : Nat) (tgtX tgtY : SupTarget)
    (hX : resolveSupTarget eps cp wx = some tgtX)
    (hY : resolveSupTarget eps cp wy = some tgtY) :
    stepWarpFullTgt ⟨rfX, rfY, tgtX, tgtY, n2t,
      mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
      mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ ch sh wy sc =
    stepBlitzFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy := by
  unfold stepWarpFullTgt stepBlitzFull
  dsimp only
  cases Nat.beq sh (nat_lit 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases sideGetB sc ch with
    | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
      dsimp only
      rw [evalRotTargetW_eq_of_target_some eps cp rfX qx19 qy19 wx tgtX hX,
          evalRotTargetW_eq_of_target_some eps cp rfY qx19 qy19 wy tgtY hY]
      simp only [strictIntW_eq, strictInt_eq, evalExcessShiftW_eq]; rfl
  · simp only [↓reduceIte]
    cases hch : Nat.beq ch (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases sideGetB sc ch with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        dsimp only
        rw [evalRotTargetW_eq_of_target_some eps cp rfX qx19 qy19 wx tgtX hX,
            evalRotTargetW_eq_of_target_some eps cp rfY qx19 qy19 wy tgtY hY]
        simp only [strictIntW_eq, strictInt_eq, evalExcessZeroW_eq]; rfl
    · simp only [↓reduceIte]; unfold stepBlitzFullZero
      have hch0 : ch = 0 := Nat.eq_of_beq_eq_true hch
      subst hch0
      cases sc.ch0 with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        dsimp only
        rw [evalRotTargetW_eq_of_target_some eps cp rfX qx19 qy19 wx tgtX hX,
            evalRotTargetW_eq_of_target_some eps cp rfY qx19 qy19 wy tgtY hY]
        simp only [strictIntW_eq, strictInt_eq, evalExcessZeroW_eq]; rfl

private theorem stepBlitzSameY_none (eps : EndPts8) (cp : ConePoolWide)
    (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wy : Nat) (psHead : PrevSide)
    (hNone : resolveSupTarget eps cp wy = none) :
    stepBlitzSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psHead = none := by
  rcases psHead with ⟨ch, sh, pwy, prevEy⟩
  unfold stepBlitzSameY
  dsimp only
  cases !(ilt prevEy n2t)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases Nat.beq sh (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases sideGetB sc ch with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        simp only [strictInt_eq, evalRotSupB_none_of_target_none eps cp rfY qx19 qy19 wy hNone]
    · simp only [↓reduceIte]
      cases (if Nat.beq ch (nat_lit 0) then sc.ch0 else sideGetB sc ch) with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        simp only [evalRotSupB_none_of_target_none eps cp rfY qx19 qy19 wy hNone]
  · rfl

private theorem stepWarpSameYTgt_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wy : Nat) (tgtY : SupTarget) (psHead : PrevSide)
    (hY : resolveSupTarget eps cp wy = some tgtY) :
    stepWarpSameYTgt ⟨rfY, tgtY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ wy sc psHead =
    stepBlitzSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psHead := by
  rcases psHead with ⟨ch, sh, pwy, prevEy⟩
  unfold stepWarpSameYTgt stepBlitzSameY
  dsimp only
  cases !(ilt prevEy n2t)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases Nat.beq sh (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases sideGetB sc ch with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        rw [evalRotTargetW_eq_of_target_some eps cp rfY qx19 qy19 wy tgtY hY]
        simp only [strictIntW_eq, strictInt_eq, evalExcessShiftW_eq]; rfl
    · simp only [↓reduceIte]
      cases (if Nat.beq ch (nat_lit 0) then sc.ch0 else sideGetB sc ch) with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        rw [evalRotTargetW_eq_of_target_some eps cp rfY qx19 qy19 wy tgtY hY]
        simp only [strictIntW_eq, strictInt_eq, evalExcessZeroW_eq]; rfl
  · rfl

private theorem stepWarpSameY_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wy : Nat) (psHead : PrevSide) :
    stepWarpSameY ⟨eps, cp, rfY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ sc wy psHead =
    stepBlitzSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psHead := by
  unfold stepWarpSameY
  dsimp only
  cases hT : resolveSupTarget eps cp wy with
  | none => exact (stepBlitzSameY_none eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psHead hT).symm
  | some tgtY => exact stepWarpSameYTgt_eq eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy tgtY psHead hT

def loopFullZeroTgtW (lxy : WarpLoopXY) (wyId : Nat)
    (cont : List SideChoices → List PrevSide → Option (List PrevSide)) :
    Nat → List SideChoices → List PrevSide → Option (List PrevSide)
  | 0, scs, prev => cont scs prev
  | .succ _, [], _ => none
  | .succ k, sc :: scs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    match stepWarpFullZeroTgt lxy wyId sc with
    | none => none
    | some psHead =>
      match loopFullZeroTgtW lxy wyId cont k scs pTail with
      | none => none
      | some psRest => some (psHead :: psRest)

def loopFullZeroW (exy : WarpEnvXY) (wx wy : Nat)
    (cont : List SideChoices → List PrevSide → Option (List PrevSide)) :
    Nat → List SideChoices → List PrevSide → Option (List PrevSide)
  | 0, scs, prev => cont scs prev
  | .succ _, [], _ => none
  | .succ k, sc :: scs, prev =>
    match resolveSupTarget exy.wy.eps exy.wy.cp wx, resolveSupTarget exy.wy.eps exy.wy.cp wy with
    | some tgtX, some tgtY =>
      loopFullZeroTgtW ⟨exy.rfX, exy.wy.rfY, tgtX, tgtY, exy.wy.n2t, exy.ex, exy.wy.ey⟩
        wy cont (.succ k) (sc :: scs) prev
    | _, _ => none

def loopFullTgtW (lxy : WarpLoopXY) (ch sh wyId : Nat)
    (cont : List SideChoices → List PrevSide → Option (List PrevSide)) :
    Nat → List SideChoices → List PrevSide → Option (List PrevSide)
  | 0, scs, prev => cont scs prev
  | .succ _, [], _ => none
  | .succ k, sc :: scs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    match stepWarpFullTgt lxy ch sh wyId sc with
    | none => none
    | some psHead =>
      match loopFullTgtW lxy ch sh wyId cont k scs pTail with
      | none => none
      | some psRest => some (psHead :: psRest)

def loopFullW (exy : WarpEnvXY) (ch sh wx wy : Nat)
    (cont : List SideChoices → List PrevSide → Option (List PrevSide)) :
    Nat → List SideChoices → List PrevSide → Option (List PrevSide)
  | 0, scs, prev => cont scs prev
  | .succ _, [], _ => none
  | .succ k, sc :: scs, prev =>
    match resolveSupTarget exy.wy.eps exy.wy.cp wx, resolveSupTarget exy.wy.eps exy.wy.cp wy with
    | some tgtX, some tgtY =>
      loopFullTgtW ⟨exy.rfX, exy.wy.rfY, tgtX, tgtY, exy.wy.n2t, exy.ex, exy.wy.ey⟩
        ch sh wy cont (.succ k) (sc :: scs) prev
    | _, _ => none

def loopSameYTgtW (ly : WarpLoopY) (wyId : Nat)
    (cont : List SideChoices → List PrevSide → Option (List PrevSide)) :
    Nat → List SideChoices → List PrevSide → Option (List PrevSide)
  | 0, scs, prev => cont scs prev
  | .succ k, sc :: scs, psIn :: pTail =>
    match stepWarpSameYTgt ly wyId sc psIn with
    | none => none
    | some psHead =>
      match loopSameYTgtW ly wyId cont k scs pTail with
      | none => none
      | some psRest => some (psHead :: psRest)
  | .succ _, _, _ => none

def loopSameYW (wyEnv : WarpEnvY) (wy : Nat)
    (cont : List SideChoices → List PrevSide → Option (List PrevSide)) :
    Nat → List SideChoices → List PrevSide → Option (List PrevSide)
  | 0, scs, prev => cont scs prev
  | .succ k, sc :: scs, psIn :: pTail =>
    match resolveSupTarget wyEnv.eps wyEnv.cp wy with
    | none => none
    | some tgtY =>
      loopSameYTgtW ⟨wyEnv.rfY, tgtY, wyEnv.n2t, wyEnv.ey⟩ wy cont (.succ k) (sc :: scs) (psIn :: pTail)
  | .succ _, _, _ => none

def verifyWarpSides (exy : WarpEnvXY) :
    List BlitzSideCert → List SideChoices → List PrevSide → Option (List PrevSide)
  | [], [], _ => some []
  | [], _ :: _, _ => none
  | .full ch sh wx wy :: bscs, sc :: scs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    match stepWarpFull exy sc ch sh wx wy with
    | none => none
    | some psHead =>
      match verifyWarpSides exy bscs scs pTail with
      | none => none
      | some psRest => some (psHead :: psRest)
  | .full _ _ _ _ :: _, [], _ => none
  | .sameY wy :: bscs, sc :: scs, psIn :: pTail =>
    match stepWarpSameY exy.wy sc wy psIn with
    | none => none
    | some psHead =>
      match verifyWarpSides exy bscs scs pTail with
      | none => none
      | some psRest => some (psHead :: psRest)
  | .sameY _ :: _, _, _ => none
  | .repFullZero cnt wx wy :: bscs, scs, prev =>
    loopFullZeroW exy wx wy (verifyWarpSides exy bscs) cnt scs prev
  | .repFull cnt ch sh wx wy :: bscs, scs, prev =>
    loopFullW exy ch sh wx wy (verifyWarpSides exy bscs) cnt scs prev
  | .repSameY cnt wy :: bscs, scs, prev =>
    loopSameYW exy.wy wy (verifyWarpSides exy bscs) cnt scs prev

private theorem loopFullZeroTgtW_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (wx wy : Nat) (tgtX tgtY : SupTarget)
    (hX : resolveSupTarget eps cp wx = some tgtX)
    (hY : resolveSupTarget eps cp wy = some tgtY)
    (contW contB : List SideChoices → List PrevSide → Option (List PrevSide))
    (hcont : ∀ scs prev, contW scs prev = contB scs prev) :
    ∀ (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide),
      loopFullZeroTgtW ⟨rfX, rfY, tgtX, tgtY, n2t,
        mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
        mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ wy contW cnt scs prev =
      loopFullZero eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy contB cnt scs prev
  | 0, scs, prev => hcont scs prev
  | .succ _, [], _ => rfl
  | .succ k, sc :: scs, prev => by
    dsimp only [loopFullZeroTgtW, loopFullZero]
    rw [stepWarpFullZeroTgt_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy tgtX tgtY hX hY,
        loopFullZeroTgtW_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy tgtX tgtY hX hY contW contB hcont k scs _]; rfl

private theorem loopFullZeroW_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (wx wy : Nat)
    (contW contB : List SideChoices → List PrevSide → Option (List PrevSide))
    (hcont : ∀ scs prev, contW scs prev = contB scs prev)
    (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide) :
    loopFullZeroW ⟨rfX, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
      ⟨eps, cp, rfY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩ wx wy contW cnt scs prev =
    loopFullZero eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy contB cnt scs prev := by
  cases cnt with
  | zero => exact hcont scs prev
  | succ k =>
    cases scs with
    | nil => rfl
    | cons sc scsTail =>
      dsimp only [loopFullZeroW]
      cases hX : resolveSupTarget eps cp wx with
      | none =>
        dsimp only [loopFullZero]
        rw [stepBlitzFullZero_none_left eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy hX]
      | some tgtX =>
        cases hY : resolveSupTarget eps cp wy with
        | none =>
          dsimp only [loopFullZero]
          rw [stepBlitzFullZero_none_right eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy hY]
        | some tgtY =>
          exact loopFullZeroTgtW_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b
            wx wy tgtX tgtY hX hY contW contB hcont (.succ k) (sc :: scsTail) prev

private theorem loopFullTgtW_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (ch sh wx wy : Nat) (tgtX tgtY : SupTarget)
    (hX : resolveSupTarget eps cp wx = some tgtX)
    (hY : resolveSupTarget eps cp wy = some tgtY)
    (contW contB : List SideChoices → List PrevSide → Option (List PrevSide))
    (hcont : ∀ scs prev, contW scs prev = contB scs prev) :
    ∀ (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide),
      loopFullTgtW ⟨rfX, rfY, tgtX, tgtY, n2t,
        mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
        mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ ch sh wy contW cnt scs prev =
      loopFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy contB cnt scs prev
  | 0, scs, prev => hcont scs prev
  | .succ _, [], _ => rfl
  | .succ k, sc :: scs, prev => by
    dsimp only [loopFullTgtW, loopFull]
    rw [stepWarpFullTgt_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy tgtX tgtY hX hY,
        loopFullTgtW_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy tgtX tgtY hX hY contW contB hcont k scs _]; rfl

private theorem loopFullW_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (ch sh wx wy : Nat)
    (contW contB : List SideChoices → List PrevSide → Option (List PrevSide))
    (hcont : ∀ scs prev, contW scs prev = contB scs prev)
    (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide) :
    loopFullW ⟨rfX, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
      ⟨eps, cp, rfY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩ ch sh wx wy contW cnt scs prev =
    loopFull eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy contB cnt scs prev := by
  cases cnt with
  | zero => exact hcont scs prev
  | succ k =>
    cases scs with
    | nil => rfl
    | cons sc scsTail =>
      dsimp only [loopFullW]
      cases hX : resolveSupTarget eps cp wx with
      | none =>
        dsimp only [loopFull]
        rw [stepBlitzFull_none_left eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy hX]
      | some tgtX =>
        cases hY : resolveSupTarget eps cp wy with
        | none =>
          dsimp only [loopFull]
          rw [stepBlitzFull_none_right eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy hY]
        | some tgtY =>
          exact loopFullTgtW_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b
            ch sh wx wy tgtX tgtY hX hY contW contB hcont (.succ k) (sc :: scsTail) prev

private theorem loopSameYTgtW_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (wy : Nat) (tgtY : SupTarget)
    (hY : resolveSupTarget eps cp wy = some tgtY)
    (contW contB : List SideChoices → List PrevSide → Option (List PrevSide))
    (hcont : ∀ scs prev, contW scs prev = contB scs prev) :
    ∀ (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide),
      loopSameYTgtW ⟨rfY, tgtY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ wy contW cnt scs prev =
      loopSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy contB cnt scs prev
  | 0, scs, prev => hcont scs prev
  | .succ _, [], _ => rfl
  | .succ _, _ :: _, [] => rfl
  | .succ k, sc :: scs, psIn :: pTail => by
    dsimp only [loopSameYTgtW, loopSameY]
    rw [stepWarpSameYTgt_eq eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy tgtY psIn hY,
        loopSameYTgtW_eq eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy tgtY hY contW contB hcont k scs pTail]; rfl

private theorem loopSameYW_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (wy : Nat)
    (contW contB : List SideChoices → List PrevSide → Option (List PrevSide))
    (hcont : ∀ scs prev, contW scs prev = contB scs prev)
    (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide) :
    loopSameYW ⟨eps, cp, rfY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ wy contW cnt scs prev =
    loopSameY eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy contB cnt scs prev := by
  cases cnt with
  | zero => exact hcont scs prev
  | succ k =>
    cases scs with
    | nil => rfl
    | cons sc scsTail =>
      cases prev with
      | nil => rfl
      | cons psIn pTail =>
        dsimp only [loopSameYW]
        cases hY : resolveSupTarget eps cp wy with
        | none =>
          dsimp only [loopSameY]
          rw [stepBlitzSameY_none eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psIn hY]
        | some tgtY =>
          exact loopSameYTgtW_eq eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b
            wy tgtY hY contW contB hcont (.succ k) (sc :: scsTail) (psIn :: pTail)

private theorem verifyWarpSides_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ) :
    ∀ (bscs : List BlitzSideCert) (scs : List SideChoices) (prev : List PrevSide),
      verifyWarpSides ⟨rfX, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
        ⟨eps, cp, rfY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩ bscs scs prev =
      verifyBlitzSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs prev
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | .full _ _ _ _ :: _, [], _ => rfl
  | .full ch sh wx wy :: bscs, sc :: scs, prev => by
    dsimp only [verifyWarpSides, verifyBlitzSides]
    rw [stepWarpFull_eq,
        verifyWarpSides_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs _]; rfl
  | .sameY _ :: _, [], _ => rfl
  | .sameY _ :: _, _ :: _, [] => rfl
  | .sameY wy :: bscs, sc :: scs, psIn :: pTail => by
    dsimp only [verifyWarpSides, verifyBlitzSides]
    rw [stepWarpSameY_eq,
        verifyWarpSides_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs pTail]; rfl
  | .repFullZero cnt wx wy :: bscs, scs, prev =>
    loopFullZeroW_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy _ _
      (verifyWarpSides_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs) cnt scs prev
  | .repFull cnt ch sh wx wy :: bscs, scs, prev =>
    loopFullW_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy _ _
      (verifyWarpSides_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs) cnt scs prev
  | .repSameY cnt wy :: bscs, scs, prev =>
    loopSameYW_eq eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy _ _
      (verifyWarpSides_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs) cnt scs prev

/-! ## Compact 5-Argument Tail-`Bool` Side Evaluators -/

def stepWarpFullZeroTgtBool (lxy : WarpLoopXY) (sc : SideChoices) : Bool :=
  match sc.ch0 with
  | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
    match evalRotTargetW lxy.rfX lxy.tgtX qx19 qy19 with
    | none => false
    | some ux =>
      ilt (evalExcessZeroW lxy.ex c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo ux) lxy.n2t &&
      match evalRotTargetW lxy.rfY lxy.tgtY qx19 qy19 with
      | none => false
      | some uy =>
        ilt (evalExcessZeroW lxy.ey c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uy) lxy.n2t

def stepWarpFullTgtBool (lxy : WarpLoopXY) (ch sh : Nat) (sc : SideChoices) : Bool :=
  if Nat.beq sh (nat_lit 0) then
    match (if Nat.beq ch (nat_lit 0) then sc.ch0 else sideGetB sc ch) with
    | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
      match evalRotTargetW lxy.rfX lxy.tgtX qx19 qy19 with
      | none => false
      | some ux =>
        ilt (evalExcessZeroW lxy.ex c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo ux) lxy.n2t &&
        match evalRotTargetW lxy.rfY lxy.tgtY qx19 qy19 with
        | none => false
        | some uy =>
          ilt (evalExcessZeroW lxy.ey c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uy) lxy.n2t
  else
    match sideGetB sc ch with
    | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
      strictIntW (selectShiftRaw sh c0Lo c1Lo c2Lo) fun shift =>
        if ilt shift uzShiftLo || ilt uzShiftHi shift then false
        else
          match evalRotTargetW lxy.rfX lxy.tgtX qx19 qy19 with
          | none => false
          | some ux =>
            ilt (evalExcessShiftW lxy.ex shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo ux) lxy.n2t &&
            match evalRotTargetW lxy.rfY lxy.tgtY qx19 qy19 with
            | none => false
            | some uy =>
              ilt (evalExcessShiftW lxy.ey shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uy) lxy.n2t

def stepWarpFullBool (exy : WarpEnvXY) (sc : SideChoices) (ch sh wx wy : Nat) : Bool :=
  let wyEnv := exy.wy
  if Nat.beq sh (nat_lit 0) then
    match (if Nat.beq ch (nat_lit 0) then sc.ch0 else sideGetB sc ch) with
    | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
      match evalRotSupW wyEnv.eps wyEnv.cp exy.rfX qx19 qy19 wx with
      | none => false
      | some ux =>
        ilt (evalExcessZeroW exy.ex c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo ux) wyEnv.n2t &&
        match evalRotSupW wyEnv.eps wyEnv.cp wyEnv.rfY qx19 qy19 wy with
        | none => false
        | some uy =>
          ilt (evalExcessZeroW wyEnv.ey c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uy) wyEnv.n2t
  else
    match sideGetB sc ch with
    | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
      strictIntW (selectShiftRaw sh c0Lo c1Lo c2Lo) fun shift =>
        if ilt shift uzShiftLo || ilt uzShiftHi shift then false
        else
          match evalRotSupW wyEnv.eps wyEnv.cp exy.rfX qx19 qy19 wx with
          | none => false
          | some ux =>
            ilt (evalExcessShiftW exy.ex shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo ux) wyEnv.n2t &&
            match evalRotSupW wyEnv.eps wyEnv.cp wyEnv.rfY qx19 qy19 wy with
            | none => false
            | some uy =>
              ilt (evalExcessShiftW wyEnv.ey shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uy) wyEnv.n2t

def stepWarpSameYTgtBool (ly : WarpLoopY) (sc : SideChoices) (psHead : PrevSide) : Bool :=
  match psHead with
  | ⟨ch, sh, _, prevEy⟩ =>
    ilt prevEy ly.n2t &&
    if Nat.beq sh (nat_lit 0) then
      match (if Nat.beq ch (nat_lit 0) then sc.ch0 else sideGetB sc ch) with
      | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
        match evalRotTargetW ly.rfY ly.tgtY qx19 qy19 with
        | none => false
        | some uy =>
          ilt (evalExcessZeroW ly.ey c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uy) ly.n2t
    else
      match sideGetB sc ch with
      | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
        strictIntW (selectShiftRaw sh c0Lo c1Lo c2Lo) fun shift =>
          match evalRotTargetW ly.rfY ly.tgtY qx19 qy19 with
          | none => false
          | some uy =>
            ilt (evalExcessShiftW ly.ey shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uy) ly.n2t

def stepWarpSameYBool (wyEnv : WarpEnvY) (sc : SideChoices) (wy : Nat) (psHead : PrevSide) : Bool :=
  match resolveSupTarget wyEnv.eps wyEnv.cp wy with
  | none => false
  | some tgtY => stepWarpSameYTgtBool ⟨wyEnv.rfY, tgtY, wyEnv.n2t, wyEnv.ey⟩ sc psHead

private theorem stepWarpFullBool_eq (eps : EndPts8) (cp : ConePoolWide) (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (ch sh wx wy : Nat) :
    stepWarpFullBool ⟨rfX, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
      ⟨eps, cp, rfY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩ sc ch sh wx wy =
    stepBlitzFullBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy := by
  unfold stepWarpFullBool stepBlitzFullBool
  dsimp only
  cases Nat.beq sh (nat_lit 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases sideGetB sc ch with
    | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
      simp only [strictIntW_eq, strictInt_eq, evalRotSupW_eq, evalExcessShiftW_eq]; rfl
  · simp only [↓reduceIte]
    cases Nat.beq ch (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases sideGetB sc ch with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        simp only [evalRotSupW_eq, evalExcessZeroW_eq]; rfl
    · simp only [↓reduceIte]; unfold stepBlitzFullZeroBool
      cases sc.ch0 with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        simp only [evalRotSupW_eq, evalExcessZeroW_eq]; rfl

private theorem stepBlitzFullZeroBool_false_left (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wx wy : Nat)
    (hNone : resolveSupTarget eps cp wx = none) :
    stepBlitzFullZeroBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy = false := by
  unfold stepBlitzFullZeroBool
  cases sc.ch0 with
  | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
    dsimp only
    rw [evalRotSupB_none_of_target_none eps cp rfX qx19 qy19 wx hNone]

private theorem stepBlitzFullZeroBool_false_right (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wx wy : Nat)
    (hNone : resolveSupTarget eps cp wy = none) :
    stepBlitzFullZeroBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy = false := by
  unfold stepBlitzFullZeroBool
  cases sc.ch0 with
  | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
    dsimp only
    cases evalRotSupB eps cp rfX qx19 qy19 wx with
    | none => rfl
    | some ux =>
      dsimp only
      rw [evalRotSupB_none_of_target_none eps cp rfY qx19 qy19 wy hNone, Bool.and_false]

private theorem stepWarpFullZeroTgtBool_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wx wy : Nat) (tgtX tgtY : SupTarget)
    (hX : resolveSupTarget eps cp wx = some tgtX)
    (hY : resolveSupTarget eps cp wy = some tgtY) :
    stepWarpFullZeroTgtBool ⟨rfX, rfY, tgtX, tgtY, n2t,
      mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
      mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ sc =
    stepBlitzFullZeroBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy := by
  unfold stepWarpFullZeroTgtBool stepBlitzFullZeroBool
  cases sc.ch0 with
  | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
    dsimp only
    rw [evalRotTargetW_eq_of_target_some eps cp rfX qx19 qy19 wx tgtX hX,
        evalRotTargetW_eq_of_target_some eps cp rfY qx19 qy19 wy tgtY hY]
    simp only [evalExcessZeroW_eq]; rfl

private theorem stepBlitzFullBool_false_left (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (ch sh wx wy : Nat)
    (hNone : resolveSupTarget eps cp wx = none) :
    stepBlitzFullBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy = false := by
  unfold stepBlitzFullBool
  cases Nat.beq sh (nat_lit 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases sideGetB sc ch with
    | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
      dsimp only; rw [strictInt_eq]
      cases (ilt (selectShiftRaw sh c0Lo c1Lo c2Lo) uzShiftLo || ilt uzShiftHi (selectShiftRaw sh c0Lo c1Lo c2Lo))
      · simp only [Bool.false_eq_true, ↓reduceIte, evalRotSupB_none_of_target_none eps cp rfX qx19 qy19 wx hNone]
      · rfl
  · simp only [↓reduceIte]
    cases Nat.beq ch (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases sideGetB sc ch with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        simp only [evalRotSupB_none_of_target_none eps cp rfX qx19 qy19 wx hNone]
    · simp only [↓reduceIte]
      exact stepBlitzFullZeroBool_false_left eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy hNone

private theorem stepBlitzFullBool_false_right (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (ch sh wx wy : Nat)
    (hNone : resolveSupTarget eps cp wy = none) :
    stepBlitzFullBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy = false := by
  unfold stepBlitzFullBool
  cases Nat.beq sh (nat_lit 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases sideGetB sc ch with
    | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
      dsimp only; rw [strictInt_eq]
      cases (ilt (selectShiftRaw sh c0Lo c1Lo c2Lo) uzShiftLo || ilt uzShiftHi (selectShiftRaw sh c0Lo c1Lo c2Lo))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases evalRotSupB eps cp rfX qx19 qy19 wx with
        | none => rfl
        | some ux =>
          dsimp only; rw [evalRotSupB_none_of_target_none eps cp rfY qx19 qy19 wy hNone, Bool.and_false]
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
          dsimp only; rw [evalRotSupB_none_of_target_none eps cp rfY qx19 qy19 wy hNone, Bool.and_false]
    · simp only [↓reduceIte]
      exact stepBlitzFullZeroBool_false_right eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy hNone

private theorem stepWarpFullTgtBool_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (ch sh wx wy : Nat) (tgtX tgtY : SupTarget)
    (hX : resolveSupTarget eps cp wx = some tgtX)
    (hY : resolveSupTarget eps cp wy = some tgtY) :
    stepWarpFullTgtBool ⟨rfX, rfY, tgtX, tgtY, n2t,
      mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
      mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ ch sh sc =
    stepBlitzFullBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy := by
  unfold stepWarpFullTgtBool stepBlitzFullBool
  dsimp only
  cases Nat.beq sh (nat_lit 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases sideGetB sc ch with
    | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
      dsimp only
      rw [evalRotTargetW_eq_of_target_some eps cp rfX qx19 qy19 wx tgtX hX,
          evalRotTargetW_eq_of_target_some eps cp rfY qx19 qy19 wy tgtY hY]
      simp only [strictIntW_eq, strictInt_eq, evalExcessShiftW_eq]; rfl
  · simp only [↓reduceIte]
    cases hch : Nat.beq ch (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases sideGetB sc ch with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        dsimp only
        rw [evalRotTargetW_eq_of_target_some eps cp rfX qx19 qy19 wx tgtX hX,
            evalRotTargetW_eq_of_target_some eps cp rfY qx19 qy19 wy tgtY hY]
        simp only [evalExcessZeroW_eq]; rfl
    · simp only [↓reduceIte]; unfold stepBlitzFullZeroBool
      have hch0 : ch = 0 := Nat.eq_of_beq_eq_true hch
      subst hch0
      cases sc.ch0 with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        dsimp only
        rw [evalRotTargetW_eq_of_target_some eps cp rfX qx19 qy19 wx tgtX hX,
            evalRotTargetW_eq_of_target_some eps cp rfY qx19 qy19 wy tgtY hY]
        simp only [evalExcessZeroW_eq]; rfl

private theorem stepBlitzSameYBool_false (eps : EndPts8) (cp : ConePoolWide)
    (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wy : Nat) (psHead : PrevSide)
    (hNone : resolveSupTarget eps cp wy = none) :
    stepBlitzSameYBool eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psHead = false := by
  rcases psHead with ⟨ch, sh, pwy, prevEy⟩
  unfold stepBlitzSameYBool
  dsimp only
  cases ilt prevEy n2t
  · rfl
  · simp only [Bool.true_and]
    cases Nat.beq sh (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases sideGetB sc ch with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        simp only [strictInt_eq, evalRotSupB_none_of_target_none eps cp rfY qx19 qy19 wy hNone]
    · simp only [↓reduceIte]
      cases (if Nat.beq ch (nat_lit 0) then sc.ch0 else sideGetB sc ch) with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        simp only [evalRotSupB_none_of_target_none eps cp rfY qx19 qy19 wy hNone]

private theorem stepWarpSameYTgtBool_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wy : Nat) (tgtY : SupTarget) (psHead : PrevSide)
    (hY : resolveSupTarget eps cp wy = some tgtY) :
    stepWarpSameYTgtBool ⟨rfY, tgtY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ sc psHead =
    stepBlitzSameYBool eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psHead := by
  rcases psHead with ⟨ch, sh, pwy, prevEy⟩
  unfold stepWarpSameYTgtBool stepBlitzSameYBool
  dsimp only
  cases ilt prevEy n2t
  · rfl
  · simp only [Bool.true_and]
    cases Nat.beq sh (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases sideGetB sc ch with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        rw [evalRotTargetW_eq_of_target_some eps cp rfY qx19 qy19 wy tgtY hY]
        simp only [strictIntW_eq, strictInt_eq, evalExcessShiftW_eq]; rfl
    · simp only [↓reduceIte]
      cases (if Nat.beq ch (nat_lit 0) then sc.ch0 else sideGetB sc ch) with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        rw [evalRotTargetW_eq_of_target_some eps cp rfY qx19 qy19 wy tgtY hY]
        simp only [evalExcessZeroW_eq]; rfl

private theorem stepWarpSameYBool_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (sc : SideChoices) (wy : Nat) (psHead : PrevSide) :
    stepWarpSameYBool ⟨eps, cp, rfY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ sc wy psHead =
    stepBlitzSameYBool eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psHead := by
  unfold stepWarpSameYBool
  dsimp only
  cases hT : resolveSupTarget eps cp wy with
  | none => exact (stepBlitzSameYBool_false eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psHead hT).symm
  | some tgtY => exact stepWarpSameYTgtBool_eq eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy tgtY psHead hT

def loopFullZeroTgtBoolW (lxy : WarpLoopXY)
    (cont : List SideChoices → List PrevSide → Bool) :
    Nat → List SideChoices → List PrevSide → Bool
  | 0, scs, prev => cont scs prev
  | .succ _, [], _ => false
  | .succ k, sc :: scs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    stepWarpFullZeroTgtBool lxy sc && loopFullZeroTgtBoolW lxy cont k scs pTail

def loopFullZeroBoolW (exy : WarpEnvXY) (wx wy : Nat)
    (cont : List SideChoices → List PrevSide → Bool) :
    Nat → List SideChoices → List PrevSide → Bool
  | 0, scs, prev => cont scs prev
  | .succ _, [], _ => false
  | .succ k, sc :: scs, prev =>
    match resolveSupTarget exy.wy.eps exy.wy.cp wx, resolveSupTarget exy.wy.eps exy.wy.cp wy with
    | some tgtX, some tgtY =>
      loopFullZeroTgtBoolW ⟨exy.rfX, exy.wy.rfY, tgtX, tgtY, exy.wy.n2t, exy.ex, exy.wy.ey⟩
        cont (.succ k) (sc :: scs) prev
    | _, _ => false

def loopFullTgtBoolW (lxy : WarpLoopXY) (ch sh : Nat)
    (cont : List SideChoices → List PrevSide → Bool) :
    Nat → List SideChoices → List PrevSide → Bool
  | 0, scs, prev => cont scs prev
  | .succ _, [], _ => false
  | .succ k, sc :: scs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    stepWarpFullTgtBool lxy ch sh sc && loopFullTgtBoolW lxy ch sh cont k scs pTail

def loopFullBoolW (exy : WarpEnvXY) (ch sh wx wy : Nat)
    (cont : List SideChoices → List PrevSide → Bool) :
    Nat → List SideChoices → List PrevSide → Bool
  | 0, scs, prev => cont scs prev
  | .succ _, [], _ => false
  | .succ k, sc :: scs, prev =>
    match resolveSupTarget exy.wy.eps exy.wy.cp wx, resolveSupTarget exy.wy.eps exy.wy.cp wy with
    | some tgtX, some tgtY =>
      loopFullTgtBoolW ⟨exy.rfX, exy.wy.rfY, tgtX, tgtY, exy.wy.n2t, exy.ex, exy.wy.ey⟩
        ch sh cont (.succ k) (sc :: scs) prev
    | _, _ => false

def loopSameYTgtBoolW (ly : WarpLoopY)
    (cont : List SideChoices → List PrevSide → Bool) :
    Nat → List SideChoices → List PrevSide → Bool
  | 0, scs, prev => cont scs prev
  | .succ k, sc :: scs, psIn :: pTail =>
    stepWarpSameYTgtBool ly sc psIn && loopSameYTgtBoolW ly cont k scs pTail
  | .succ _, _, _ => false

def loopSameYBoolW (wyEnv : WarpEnvY) (wy : Nat)
    (cont : List SideChoices → List PrevSide → Bool) :
    Nat → List SideChoices → List PrevSide → Bool
  | 0, scs, prev => cont scs prev
  | .succ k, sc :: scs, psIn :: pTail =>
    match resolveSupTarget wyEnv.eps wyEnv.cp wy with
    | none => false
    | some tgtY =>
      loopSameYTgtBoolW ⟨wyEnv.rfY, tgtY, wyEnv.n2t, wyEnv.ey⟩ cont (.succ k) (sc :: scs) (psIn :: pTail)
  | .succ _, _, _ => false

def verifyWarpSidesBool (exy : WarpEnvXY) :
    List BlitzSideCert → List SideChoices → List PrevSide → Bool
  | [], [], _ => true
  | [], _ :: _, _ => false
  | .full ch sh wx wy :: bscs, sc :: scs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    stepWarpFullBool exy sc ch sh wx wy && verifyWarpSidesBool exy bscs scs pTail
  | .full _ _ _ _ :: _, [], _ => false
  | .sameY wy :: bscs, sc :: scs, psIn :: pTail =>
    stepWarpSameYBool exy.wy sc wy psIn && verifyWarpSidesBool exy bscs scs pTail
  | .sameY _ :: _, _, _ => false
  | .repFullZero cnt wx wy :: bscs, scs, prev =>
    loopFullZeroBoolW exy wx wy (verifyWarpSidesBool exy bscs) cnt scs prev
  | .repFull cnt ch sh wx wy :: bscs, scs, prev =>
    loopFullBoolW exy ch sh wx wy (verifyWarpSidesBool exy bscs) cnt scs prev
  | .repSameY cnt wy :: bscs, scs, prev =>
    loopSameYBoolW exy.wy wy (verifyWarpSidesBool exy bscs) cnt scs prev

private theorem loopFullZeroTgtBoolW_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (wx wy : Nat) (tgtX tgtY : SupTarget)
    (hX : resolveSupTarget eps cp wx = some tgtX)
    (hY : resolveSupTarget eps cp wy = some tgtY)
    (contW contB : List SideChoices → List PrevSide → Bool)
    (hcont : ∀ scs prev, contW scs prev = contB scs prev) :
    ∀ (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide),
      loopFullZeroTgtBoolW ⟨rfX, rfY, tgtX, tgtY, n2t,
        mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
        mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ contW cnt scs prev =
      loopFullZeroBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy contB cnt scs prev
  | 0, scs, prev => hcont scs prev
  | .succ _, [], _ => rfl
  | .succ k, sc :: scs, prev => by
    dsimp only [loopFullZeroTgtBoolW, loopFullZeroBool]
    rw [stepWarpFullZeroTgtBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy tgtX tgtY hX hY,
        loopFullZeroTgtBoolW_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy tgtX tgtY hX hY contW contB hcont k scs _]; rfl

private theorem loopFullZeroBoolW_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (wx wy : Nat)
    (contW contB : List SideChoices → List PrevSide → Bool)
    (hcont : ∀ scs prev, contW scs prev = contB scs prev)
    (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide) :
    loopFullZeroBoolW ⟨rfX, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
      ⟨eps, cp, rfY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩ wx wy contW cnt scs prev =
    loopFullZeroBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy contB cnt scs prev := by
  cases cnt with
  | zero => exact hcont scs prev
  | succ k =>
    cases scs with
    | nil => rfl
    | cons sc scsTail =>
      dsimp only [loopFullZeroBoolW]
      cases hX : resolveSupTarget eps cp wx with
      | none =>
        dsimp only [loopFullZeroBool]
        rw [stepBlitzFullZeroBool_false_left eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy hX,
            Bool.false_and]
      | some tgtX =>
        cases hY : resolveSupTarget eps cp wy with
        | none =>
          dsimp only [loopFullZeroBool]
          rw [stepBlitzFullZeroBool_false_right eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc wx wy hY,
              Bool.false_and]
        | some tgtY =>
          exact loopFullZeroTgtBoolW_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b
            wx wy tgtX tgtY hX hY contW contB hcont (.succ k) (sc :: scsTail) prev

private theorem loopFullTgtBoolW_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (ch sh wx wy : Nat) (tgtX tgtY : SupTarget)
    (hX : resolveSupTarget eps cp wx = some tgtX)
    (hY : resolveSupTarget eps cp wy = some tgtY)
    (contW contB : List SideChoices → List PrevSide → Bool)
    (hcont : ∀ scs prev, contW scs prev = contB scs prev) :
    ∀ (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide),
      loopFullTgtBoolW ⟨rfX, rfY, tgtX, tgtY, n2t,
        mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
        mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ ch sh contW cnt scs prev =
      loopFullBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy contB cnt scs prev
  | 0, scs, prev => hcont scs prev
  | .succ _, [], _ => rfl
  | .succ k, sc :: scs, prev => by
    dsimp only [loopFullTgtBoolW, loopFullBool]
    rw [stepWarpFullTgtBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy tgtX tgtY hX hY,
        loopFullTgtBoolW_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy tgtX tgtY hX hY contW contB hcont k scs _]; rfl

private theorem loopFullBoolW_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (ch sh wx wy : Nat)
    (contW contB : List SideChoices → List PrevSide → Bool)
    (hcont : ∀ scs prev, contW scs prev = contB scs prev)
    (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide) :
    loopFullBoolW ⟨rfX, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
      ⟨eps, cp, rfY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩ ch sh wx wy contW cnt scs prev =
    loopFullBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy contB cnt scs prev := by
  cases cnt with
  | zero => exact hcont scs prev
  | succ k =>
    cases scs with
    | nil => rfl
    | cons sc scsTail =>
      dsimp only [loopFullBoolW]
      cases hX : resolveSupTarget eps cp wx with
      | none =>
        dsimp only [loopFullBool]
        rw [stepBlitzFullBool_false_left eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy hX,
            Bool.false_and]
      | some tgtX =>
        cases hY : resolveSupTarget eps cp wy with
        | none =>
          dsimp only [loopFullBool]
          rw [stepBlitzFullBool_false_right eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b sc ch sh wx wy hY,
              Bool.false_and]
        | some tgtY =>
          exact loopFullTgtBoolW_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b
            ch sh wx wy tgtX tgtY hX hY contW contB hcont (.succ k) (sc :: scsTail) prev

private theorem loopSameYTgtBoolW_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (wy : Nat) (tgtY : SupTarget)
    (hY : resolveSupTarget eps cp wy = some tgtY)
    (contW contB : List SideChoices → List PrevSide → Bool)
    (hcont : ∀ scs prev, contW scs prev = contB scs prev) :
    ∀ (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide),
      loopSameYTgtBoolW ⟨rfY, tgtY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ contW cnt scs prev =
      loopSameYBool eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy contB cnt scs prev
  | 0, scs, prev => hcont scs prev
  | .succ _, [], _ => rfl
  | .succ _, _ :: _, [] => rfl
  | .succ k, sc :: scs, psIn :: pTail => by
    dsimp only [loopSameYTgtBoolW, loopSameYBool]
    rw [stepWarpSameYTgtBool_eq eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy tgtY psIn hY,
        loopSameYTgtBoolW_eq eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy tgtY hY contW contB hcont k scs pTail]

private theorem loopSameYBoolW_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfY : RotFrame) (n2t : ℤ)
    (fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (wy : Nat)
    (contW contB : List SideChoices → List PrevSide → Bool)
    (hcont : ∀ scs prev, contW scs prev = contB scs prev)
    (cnt : Nat) (scs : List SideChoices) (prev : List PrevSide) :
    loopSameYBoolW ⟨eps, cp, rfY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ wy contW cnt scs prev =
    loopSameYBool eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy contB cnt scs prev := by
  cases cnt with
  | zero => exact hcont scs prev
  | succ k =>
    cases scs with
    | nil => rfl
    | cons sc scsTail =>
      cases prev with
      | nil => rfl
      | cons psIn pTail =>
        dsimp only [loopSameYBoolW]
        cases hY : resolveSupTarget eps cp wy with
        | none =>
          dsimp only [loopSameYBool]
          rw [stepBlitzSameYBool_false eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b sc wy psIn hY,
              Bool.false_and]
        | some tgtY =>
          exact loopSameYTgtBoolW_eq eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b
            wy tgtY hY contW contB hcont (.succ k) (sc :: scsTail) (psIn :: pTail)

private theorem verifyWarpSidesBool_eq (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (n2t : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ) :
    ∀ (bscs : List BlitzSideCert) (scs : List SideChoices) (prev : List PrevSide),
      verifyWarpSidesBool ⟨rfX, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
        ⟨eps, cp, rfY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩ bscs scs prev =
      verifyBlitzSidesBool eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs prev
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | .full _ _ _ _ :: _, [], _ => rfl
  | .full ch sh wx wy :: bscs, sc :: scs, prev => by
    dsimp only [verifyWarpSidesBool, verifyBlitzSidesBool]
    rw [stepWarpFullBool_eq,
        verifyWarpSidesBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs _]; rfl
  | .sameY _ :: _, [], _ => rfl
  | .sameY _ :: _, _ :: _, [] => rfl
  | .sameY wy :: bscs, sc :: scs, psIn :: pTail => by
    dsimp only [verifyWarpSidesBool, verifyBlitzSidesBool]
    rw [stepWarpSameYBool_eq,
        verifyWarpSidesBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs scs pTail]
  | .repFullZero cnt wx wy :: bscs, scs, prev =>
    loopFullZeroBoolW_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b wx wy _ _
      (verifyWarpSidesBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs) cnt scs prev
  | .repFull cnt ch sh wx wy :: bscs, scs, prev =>
    loopFullBoolW_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b ch sh wx wy _ _
      (verifyWarpSidesBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs) cnt scs prev
  | .repSameY cnt wy :: bscs, scs, prev =>
    loopSameYBoolW_eq eps cp rfY n2t fy0a fy0b fy1a fy1b fy2a fy2b wy _ _
      (verifyWarpSidesBool_eq eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b bscs) cnt scs prev

/-! ## Zero-`Nat.rec` Rotation, Contraction, Cone-Pool, Cell, Leaf & Tree Evaluators -/

def withRotTickW {α : Type} (tick : ℤ) (k : RotTick → α) : α :=
  strictIntW (imulW tick tick) fun t2 =>
  strictIntW (isubW uzT2 t2) fun ct =>
  strictIntW (imulW uz2T tick) fun st =>
  strictIntW (imulW uzDenBase (iaddW uzT2 t2)) fun den =>
    k ⟨ct, st, den⟩

private theorem withRotTickW_eq {α : Type} (tick : ℤ) (k : RotTick → α) :
    withRotTickW tick k = withRotTickH tick k := by
  unfold withRotTickW withRotTickH
  simp only [strictIntW_eq, strictInt_eq, imulW_eq, isubW_eq, iaddW_eq]

def withMkRotFrameW {α : Type} (rt : RotTick) (c2 s2 : ℤ) (flipNeg : Bool)
    (k : RotFrame → α) : α :=
  match rt with
  | ⟨ct, st, den⟩ =>
    strictIntW (isubW (imulW ct c2) (imulW st s2)) fun mc =>
    strictIntW (iaddW (imulW st c2) (imulW ct s2)) fun ms =>
      if flipNeg then
        strictIntW (inegW mc) fun nmc => k ⟨mc, ms, nmc, ms, den⟩
      else
        strictIntW (inegW ms) fun nms => k ⟨mc, ms, mc, nms, den⟩

private theorem withMkRotFrameW_eq {α : Type} (rt : RotTick) (c2 s2 : ℤ) (flipNeg : Bool)
    (k : RotFrame → α) :
    withMkRotFrameW rt c2 s2 flipNeg k = withMkRotFrameH rt c2 s2 flipNeg k := by
  cases rt
  unfold withMkRotFrameW withMkRotFrameH
  cases flipNeg <;> simp only [strictIntW_eq, strictInt_eq, isubW_eq, iaddW_eq, imulW_eq, inegW_eq]

def mismLoW (hr : HexRow) : ℤ :=
  match hr with
  | ⟨(a0, _), _, (a2, _), _, (a4, _), _⟩ => iaddW (iaddW a0 a2) a4

def mismHiW (hr : HexRow) : ℤ :=
  match hr with
  | ⟨(_, b0), _, (_, b2), _, (_, b4), _⟩ => iaddW (iaddW b0 b2) b4

private theorem mismLoW_eq (hr : HexRow) : mismLoW hr = mismLoH hr := by
  rcases hr with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩⟩
  unfold mismLoW mismLoH; simp only [iaddW_eq]

private theorem mismHiW_eq (hr : HexRow) : mismHiW hr = mismHiH hr := by
  rcases hr with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩⟩
  unfold mismHiW mismHiH; simp only [iaddW_eq]


private def mkRotTickW (t : ℤ) : RotTick := withRotTickH t id
private def mkRotFrameW (rt : RotTick) (c2 s2 : ℤ) (fn : Bool) : RotFrame := withMkRotFrameH rt c2 s2 fn id

private theorem withRotTickH_idW {β : Type} (t : ℤ) (f : RotTick → β) :
    withRotTickH t f = f (mkRotTickW t) := by
  unfold mkRotTickW withRotTickH; simp only [strictInt_eq]; rfl

private theorem withMkRotFrameH_idW {β : Type} (rt : RotTick) (c2 s2 : ℤ) (fn : Bool) (f : RotFrame → β) :
    withMkRotFrameH rt c2 s2 fn f = f (mkRotFrameW rt c2 s2 fn) := by
  cases rt; unfold mkRotFrameW withMkRotFrameH; cases fn <;> simp only [strictInt_eq, ↓reduceIte, Bool.false_eq_true, id_eq]

private theorem strictOpt_idW {α β : Type} (o : Option α) (k : Option α → β) : strictOpt o k = k o := by
  cases o <;> rfl

private theorem withConePoolWide_idW {α : Type} (ct : PTree ConeVal) (k : ConePoolWide → α) :
    withConePoolWide ct k = k (mkConePoolWide ct) := by
  unfold withConePoolWide mkConePoolWide
  simp only [strictOpt_idW]

private theorem if_else_eqW {β : Type} {c : Bool} {t e1 e2 : β} (h : e1 = e2) :
    (if c then t else e1) = (if c then t else e2) := by
  cases c; exact h; rfl

def withSegEPW {α : Type} (sm : SegSpecTurbo) (iv : ℤ × ℤ) (k : SegEP → α) : α :=
  match sm, iv with
  | ⟨_, x, y, dx, dy⟩, (lo, hi) =>
    strictIntW (iaddW x (fdivPosZW (imulW dx lo) uzS)) fun p0 =>
    strictIntW (iaddW y (fdivPosZW (imulW dy lo) uzS)) fun p1 =>
    strictIntW (iaddW x (fdivPosZW (imulW dx hi) uzS)) fun q0 =>
    strictIntW (iaddW y (fdivPosZW (imulW dy hi) uzS)) fun q1 =>
      k ⟨p0, p1, q0, q1⟩

def withEndPtsWarp {α : Type} (s : SegsTurbo) (b : BoxT) (k : EndPts8 → α) : α :=
  match s with
  | ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ =>
    withSegEPW s0 (boxGetT b s0.v) fun e0 =>
    withSegEPW s1 (boxGetT b s1.v) fun e1 =>
    withSegEPW s2 (boxGetT b s2.v) fun e2 =>
    withSegEPW s3 (boxGetT b s3.v) fun e3 =>
    withSegEPW s4 (boxGetT b s4.v) fun e4 =>
    withSegEPW s5 (boxGetT b s5.v) fun e5 =>
    withSegEPW s6 (boxGetT b s6.v) fun e6 =>
    withSegEPW s7 (boxGetT b s7.v) fun e7 =>
      k ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩

private theorem fdivPosZ_uzS_eq (a : ℤ) : fdivPosZ a uzS = fdivU a uzS := by
  cases a <;> rfl

private theorem withSegEPW_eq {α : Type} (sm : SegSpecTurbo) (iv : ℤ × ℤ) (k : SegEP → α) :
    withSegEPW sm iv k = withSegEPT sm iv k := by
  cases sm; cases iv
  unfold withSegEPW withSegEPT
  simp only [strictIntW_eq, strictInt_eq, iaddW_eq, fdivPosZW_eq, imulW_eq, fdivPosZ_uzS_eq]

private theorem withEndPtsWarp_eq {α : Type} (s : SegsTurbo) (b : BoxT) (k : EndPts8 → α) :
    withEndPtsWarp s b k = withEndPtsTurbo s b k := by
  cases s
  unfold withEndPtsWarp withEndPtsTurbo
  simp only [withSegEPW_eq]

def evalWarpSidesStep (st : List SideChoices) (rtX : RotTick) (c2 s2 : ℤ) (fn : Bool)
    (ex : ExcessEnv) (wyEnv : WarpEnvY)
    (mode : Nat) (bscs : List BlitzSideCert)
    (prevState : Option (Nat × RotFrame × List PrevSide)) : Option (List PrevSide) :=
  match prevState with
  | some (pm, rfPrev, ps) =>
    if Nat.beq pm mode then
      verifyWarpSides ⟨rfPrev, ex, wyEnv⟩ bscs st ps
    else
      withMkRotFrameW rtX c2 s2 fn fun rfX =>
        verifyWarpSides ⟨rfX, ex, wyEnv⟩ bscs st []
  | none =>
    withMkRotFrameW rtX c2 s2 fn fun rfX =>
      verifyWarpSides ⟨rfX, ex, wyEnv⟩ bscs st []

def evalWarpSidesStepBool (st : List SideChoices) (rtX : RotTick) (c2 s2 : ℤ) (fn : Bool)
    (ex : ExcessEnv) (wyEnv : WarpEnvY)
    (mode : Nat) (bscs : List BlitzSideCert)
    (prevState : Option (Nat × RotFrame × List PrevSide)) : Bool :=
  match prevState with
  | some (pm, rfPrev, ps) =>
    if Nat.beq pm mode then
      verifyWarpSidesBool ⟨rfPrev, ex, wyEnv⟩ bscs st ps
    else
      withMkRotFrameW rtX c2 s2 fn fun rfX =>
        verifyWarpSidesBool ⟨rfX, ex, wyEnv⟩ bscs st []
  | none =>
    withMkRotFrameW rtX c2 s2 fn fun rfX =>
      verifyWarpSidesBool ⟨rfX, ex, wyEnv⟩ bscs st []

private theorem evalWarpSidesStep_eq (eps : EndPts8) (st : List SideChoices) (cp : ConePoolWide)
    (rtX : RotTick) (rfY : RotFrame) (n2t c2 s2 : ℤ) (fn : Bool)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (mode : Nat) (bscs : List BlitzSideCert)
    (prevState : Option (Nat × RotFrame × List PrevSide)) :
    evalWarpSidesStep st rtX c2 s2 fn
      (mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b)
      ⟨eps, cp, rfY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩
      mode bscs prevState =
    evalBlitzSidesStep eps st cp rtX rfY n2t c2 s2 fn
      fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode bscs prevState := by
  cases prevState with
  | none =>
    unfold evalWarpSidesStep evalBlitzSidesStep
    rw [withMkRotFrameW_eq, withMkRotFrameH_idW, withMkRotFrameH_idW]
    exact verifyWarpSides_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | some p =>
    rcases p with ⟨pm, rfPrev, ps⟩
    dsimp only [evalWarpSidesStep, evalBlitzSidesStep]
    cases Nat.beq pm mode
    · rw [ite_eq_right Bool.noConfusion, ite_eq_right Bool.noConfusion]
      rw [withMkRotFrameW_eq, withMkRotFrameH_idW, withMkRotFrameH_idW]
      exact verifyWarpSides_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      exact verifyWarpSides_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem evalWarpSidesStepBool_eq (eps : EndPts8) (st : List SideChoices) (cp : ConePoolWide)
    (rtX : RotTick) (rfY : RotFrame) (n2t c2 s2 : ℤ) (fn : Bool)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (mode : Nat) (bscs : List BlitzSideCert)
    (prevState : Option (Nat × RotFrame × List PrevSide)) :
    evalWarpSidesStepBool st rtX c2 s2 fn
      (mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b)
      ⟨eps, cp, rfY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩
      mode bscs prevState =
    evalBlitzSidesStepBool eps st cp rtX rfY n2t c2 s2 fn
      fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode bscs prevState := by
  cases prevState with
  | none =>
    unfold evalWarpSidesStepBool evalBlitzSidesStepBool
    rw [withMkRotFrameW_eq, withMkRotFrameH_idW, withMkRotFrameH_idW]
    exact verifyWarpSidesBool_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | some p =>
    rcases p with ⟨pm, rfPrev, ps⟩
    dsimp only [evalWarpSidesStepBool, evalBlitzSidesStepBool]
    cases Nat.beq pm mode
    · rw [ite_eq_right Bool.noConfusion, ite_eq_right Bool.noConfusion]
      rw [withMkRotFrameW_eq, withMkRotFrameH_idW, withMkRotFrameH_idW]
      exact verifyWarpSidesBool_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      exact verifyWarpSidesBool_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

def verifyWarpCells (eps : EndPts8) (st : List SideChoices) (cp : ConePoolWide)
    (startPos : Bool) (x : ℤ) (rtX : RotTick) (hrX : HexRow)
    (prevState : Option (Nat × RotFrame × List PrevSide)) : List BlitzCell → Bool
  | [] => false
  | [cell] =>
    match cell with
    | .noRoot y w0 w1 w2 w3 w4 w5 =>
      strictIntW (isubW y x) fun dx =>
      if ile y x then false
      else
        withRotTickW y fun rtY =>
        match evalWarpHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let endOk := if startPos then ilt (mismHiW hrY) uz0 else ilt uz0 (mismLoW hrY)
          if !endOk then false
          else
            strictIntW (cdivPosZW (imulW uzS (imulW dx dx)) uzT2) fun tol =>
              ilt tol (imin (mismLoW hrX) (mismLoW hrY)) ||
              ilt (imax (mismHiW hrX) (mismHiW hrY)) (inegW tol)
    | .placed y w0 w1 w2 w3 w4 w5 mode bscs =>
      strictIntW (isubW y x) fun dx =>
      if ile y x then false
      else
        withRotTickW y fun rtY =>
        match evalWarpHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let endOk := if startPos then ilt (mismHiW hrY) uz0 else ilt uz0 (mismLoW hrY)
          if !endOk then false
          else
            withModeHexH mode hrX hrY fun c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b =>
            withMkRotFrameW rtY c2 s2 fn fun rfY =>
            strictIntW (inegW (imulW uz2 (cdivPosZW (imulW uzS (imulW dx dx)) uzT2))) fun n2t =>
            withExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b fun ex =>
            withExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b fun ey =>
              evalWarpSidesStepBool st rtX c2 s2 fn ex ⟨eps, cp, rfY, n2t, ey⟩ mode bscs prevState
  | cell :: next :: rest =>
    match cell with
    | .noRoot y w0 w1 w2 w3 w4 w5 =>
      strictIntW (isubW y x) fun dx =>
      if ile y x then false
      else
        withRotTickW y fun rtY =>
        match evalWarpHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let ok := strictIntW (cdivPosZW (imulW uzS (imulW dx dx)) uzT2) fun tol =>
            ilt tol (imin (mismLoW hrX) (mismLoW hrY)) ||
            ilt (imax (mismHiW hrX) (mismHiW hrY)) (inegW tol)
          ok && verifyWarpCells eps st cp startPos y rtY hrY none (next :: rest)
    | .placed y w0 w1 w2 w3 w4 w5 mode bscs =>
      strictIntW (isubW y x) fun dx =>
      if ile y x then false
      else
        withRotTickW y fun rtY =>
        match evalWarpHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          withModeHexH mode hrX hrY fun c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b =>
          withMkRotFrameW rtY c2 s2 fn fun rfY =>
          strictIntW (inegW (imulW uz2 (cdivPosZW (imulW uzS (imulW dx dx)) uzT2))) fun n2t =>
          withExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b fun ex =>
          withExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b fun ey =>
            let wyEnv : WarpEnvY := ⟨eps, cp, rfY, n2t, ey⟩
            if nextUsesPrev mode (next :: rest) then
              match evalWarpSidesStep st rtX c2 s2 fn ex wyEnv mode bscs prevState with
              | none => false
              | some nextPs =>
                verifyWarpCells eps st cp startPos y rtY hrY (some (mode, rfY, nextPs)) (next :: rest)
            else
              evalWarpSidesStepBool st rtX c2 s2 fn ex wyEnv mode bscs prevState &&
              verifyWarpCells eps st cp startPos y rtY hrY none (next :: rest)

private theorem verifyWarpCells_eq (eps : EndPts8) (st : List SideChoices) (cp : ConePoolWide)
    (startPos : Bool) :
    ∀ (cells : List BlitzCell) (x : ℤ) (rtX : RotTick) (hrX : HexRow)
      (prevState : Option (Nat × RotFrame × List PrevSide)),
      verifyWarpCells eps st cp startPos x rtX hrX prevState cells =
      verifyBlitzCells eps st cp startPos x rtX hrX prevState cells
  | [], _, _, _, _ => rfl
  | [cell], x, rtX, hrX, prevState => by
    cases cell with
    | noRoot y w0 w1 w2 w3 w4 w5 =>
      dsimp only [verifyWarpCells, verifyBlitzCells]
      rw [strictIntW_eq, strictInt_eq, isubW_eq]
      apply if_else_eqW
      rw [withRotTickW_eq, withRotTickH_idW y, withRotTickH_idW y, evalWarpHexRowAt_eq]
      cases evalBlitzHexRowAt eps cp (mkRotTickW y) w0 w1 w2 w3 w4 w5 with
      | none => rfl
      | some hrY =>
        dsimp only
        simp only [strictIntW_eq, strictInt_eq, mismLoW_eq, mismHiW_eq, cdivPosZW_eq, imulW_eq, inegW_eq]
    | placed y w0 w1 w2 w3 w4 w5 mode bscs =>
      dsimp only [verifyWarpCells, verifyBlitzCells]
      rw [strictIntW_eq, strictInt_eq, isubW_eq]
      apply if_else_eqW
      rw [withRotTickW_eq, withRotTickH_idW y, withRotTickH_idW y, evalWarpHexRowAt_eq]
      cases evalBlitzHexRowAt eps cp (mkRotTickW y) w0 w1 w2 w3 w4 w5 with
      | none => rfl
      | some hrY =>
        dsimp only
        rw [mismLoW_eq, mismHiW_eq]
        apply if_else_eqW
        exact congrArg (withModeHexH mode hrX hrY)
          (funext fun c2 => funext fun s2 => funext fun fn =>
           funext fun fx0a => funext fun fx0b => funext fun fx1a => funext fun fx1b =>
           funext fun fx2a => funext fun fx2b => funext fun fy0a => funext fun fy0b =>
           funext fun fy1a => funext fun fy1b => funext fun fy2a => funext fun fy2b => by
             rw [withMkRotFrameW_eq, withMkRotFrameH_idW, withMkRotFrameH_idW,
                 strictIntW_eq, strictInt_eq, inegW_eq, imulW_eq, cdivPosZW_eq,
                 imulW_eq, imulW_eq, withExcessEnv_eq, withExcessEnv_eq, evalWarpSidesStepBool_eq])
  | cell :: next :: rest, x, rtX, hrX, prevState => by
    cases cell with
    | noRoot y w0 w1 w2 w3 w4 w5 =>
      dsimp only [verifyWarpCells, verifyBlitzCells]
      rw [strictIntW_eq, strictInt_eq, isubW_eq]
      apply if_else_eqW
      rw [withRotTickW_eq, withRotTickH_idW y, withRotTickH_idW y, evalWarpHexRowAt_eq]
      cases evalBlitzHexRowAt eps cp (mkRotTickW y) w0 w1 w2 w3 w4 w5 with
      | none => rfl
      | some hrY =>
        dsimp only
        rw [strictIntW_eq, strictInt_eq, cdivPosZW_eq, imulW_eq, imulW_eq, inegW_eq,
            mismLoW_eq, mismLoW_eq, mismHiW_eq, mismHiW_eq,
            verifyWarpCells_eq eps st cp startPos (next :: rest) y (mkRotTickW y) hrY none]
    | placed y w0 w1 w2 w3 w4 w5 mode bscs =>
      dsimp only [verifyWarpCells, verifyBlitzCells]
      rw [strictIntW_eq, strictInt_eq, isubW_eq]
      apply if_else_eqW
      rw [withRotTickW_eq, withRotTickH_idW y, withRotTickH_idW y, evalWarpHexRowAt_eq]
      cases evalBlitzHexRowAt eps cp (mkRotTickW y) w0 w1 w2 w3 w4 w5 with
      | none => rfl
      | some hrY =>
        dsimp only
        exact congrArg (withModeHexH mode hrX hrY)
          (funext fun c2 => funext fun s2 => funext fun fn =>
           funext fun fx0a => funext fun fx0b => funext fun fx1a => funext fun fx1b =>
           funext fun fx2a => funext fun fx2b => funext fun fy0a => funext fun fy0b =>
           funext fun fy1a => funext fun fy1b => funext fun fy2a => funext fun fy2b => by
             rw [withMkRotFrameW_eq, withMkRotFrameH_idW, withMkRotFrameH_idW,
                 strictIntW_eq, strictInt_eq, inegW_eq, imulW_eq, cdivPosZW_eq, imulW_eq, imulW_eq, withExcessEnv_eq, withExcessEnv_eq]
             cases nextUsesPrev mode (next :: rest)
             · rw [ite_eq_right Bool.noConfusion, ite_eq_right Bool.noConfusion]
               rw [evalWarpSidesStepBool_eq,
                   verifyWarpCells_eq eps st cp startPos (next :: rest) y (mkRotTickW y) hrY none]
             · rw [ite_eq_left rfl, ite_eq_left rfl]
               rw [evalWarpSidesStep_eq]
               cases evalBlitzSidesStep eps st cp rtX (mkRotFrameW (mkRotTickW y) c2 s2 fn) _ c2 s2 fn
                 fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode bscs prevState with
               | none => rfl
               | some nextPs =>
                 exact verifyWarpCells_eq eps st cp startPos (next :: rest) y (mkRotTickW y) hrY
                   (some (mode, mkRotFrameW (mkRotTickW y) c2 s2 fn, nextPs)))

def verifyWarpFixed (eps : EndPts8) (cp : ConePoolWide) (rf0 : RotFrame) :
    List SideChoices → List Nat → Bool
  | [], [] => true
  | sc :: scs, wId :: wIds =>
    match sc.ch0 with
    | ⟨qx19, qy19, _, _, _, _, _, _, offLo⟩ =>
      match evalRotSupW eps cp rf0 qx19 qy19 wId with
      | none => false
      | some uVal => ile uVal offLo && verifyWarpFixed eps cp rf0 scs wIds
  | _, _ => false

private theorem verifyWarpFixed_eq (eps : EndPts8) (cp : ConePoolWide) (rf0 : RotFrame) :
    ∀ (scs : List SideChoices) (wIds : List Nat),
      verifyWarpFixed eps cp rf0 scs wIds = verifyBlitzFixed eps cp rf0 scs wIds
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | ⟨⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩, _, _, _⟩ :: scs, wId :: wIds => by
    dsimp only [verifyWarpFixed, verifyBlitzFixed]
    rw [evalRotSupW_eq]
    cases evalRotSupB eps cp rf0 qx19 qy19 wId with
    | none => rfl
    | some uVal =>
      dsimp only
      rw [verifyWarpFixed_eq eps cp rf0 scs wIds]

def evalWarpPlaneSrc (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) :
    FastPlaneSrc → Option (ℤ × ℤ × ℤ)
  | .disk m ux uy N =>
    if ile uz0 N && ile (iaddW (imulW ux ux) (imulW uy uy)) (imulW N N) then
      strictIntW (iaddW (imulW N uzS) (projEPW (epsGetT eps m) ux uy)) fun h =>
        some (ux, uy, h)
    else none
  | .base idx => ptreeFindU bp idx
  | .active idx => ptreeFindU act idx

private theorem evalWarpPlaneSrc_eq (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ))
    (fs : FastPlaneSrc) :
    evalWarpPlaneSrc eps bp act fs = evalTurboPlaneSrc eps bp act fs := by
  cases fs with
  | disk m ux uy N =>
    unfold evalWarpPlaneSrc evalTurboPlaneSrc
    simp only [iaddW_eq, imulW_eq, projEPW_eq, strictIntW_eq, strictInt_eq]
  | base _ => rfl
  | active _ => rfl

def buildSrcTreeW (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) :
    List FastPlaneSrc → Nat → PTree (ℤ × ℤ × ℤ) → Option (PTree (ℤ × ℤ × ℤ))
  | [], _, acc => some acc
  | fs :: rest, idx, acc =>
    if Nat.ble (nat_lit 4095) idx then none
    else match evalWarpPlaneSrc eps bp act fs with
      | none => none
      | some pl =>
        strictNatW (Nat.add idx (nat_lit 1)) fun idx' =>
        withPTreeInsertU acc idx pl fun acc' =>
          buildSrcTreeW eps bp act rest idx' acc'

private theorem buildSrcTreeW_eq (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) :
    ∀ (srcs : List FastPlaneSrc) (idx : Nat) (acc : PTree (ℤ × ℤ × ℤ)),
      buildSrcTreeW eps bp act srcs idx acc = buildSrcTreeT eps bp act srcs idx acc
  | [], _, _ => rfl
  | fs :: rest, idx, acc => by
    unfold buildSrcTreeW buildSrcTreeT
    apply if_else_eqW
    rw [evalWarpPlaneSrc_eq]
    cases evalTurboPlaneSrc eps bp act fs with
    | none => rfl
    | some pl =>
      dsimp only
      rw [strictNatW_eq]
      have hsn : ∀ (n : Nat) (k : Nat → Option (PTree (ℤ × ℤ × ℤ))), strictNat n k = k n := by
        intro n k; cases n <;> rfl
      rw [hsn]
      exact congrArg (withPTreeInsertU acc idx pl)
        (funext fun acc' => buildSrcTreeW_eq eps bp act rest (Nat.add idx (nat_lit 1)) acc')

def buildConeTreeW (srcTree : PTree (ℤ × ℤ × ℤ)) :
    List (Nat × Nat) → Nat → PTree ConeVal → Option (PTree ConeVal)
  | [], _, acc => some acc
  | (ia, ib) :: rest, idx, acc =>
    if Nat.ble (nat_lit 4095) idx then none
    else match ptreeFindU srcTree ia, ptreeFindU srcTree ib with
      | some (ax, ay, ha), some (bx, by_, hb) =>
        strictIntW (isubW (imulW ax by_) (imulW ay bx)) fun d =>
          if ilt uz0 d then
            strictIntW (imulW d uzS) fun dzS =>
            strictNatW (Nat.add idx (nat_lit 1)) fun idx' =>
            withPTreeInsertU acc idx ⟨ax, ay, ha, bx, by_, hb, dzS⟩ fun acc' =>
              buildConeTreeW srcTree rest idx' acc'
          else none
      | _, _ => none

private theorem buildConeTreeW_eq (srcTree : PTree (ℤ × ℤ × ℤ)) :
    ∀ (cones : List (Nat × Nat)) (idx : Nat) (acc : PTree ConeVal),
      buildConeTreeW srcTree cones idx acc = buildConeTreeT srcTree cones idx acc
  | [], _, _ => rfl
  | (ia, ib) :: rest, idx, acc => by
    unfold buildConeTreeW buildConeTreeT
    apply if_else_eqW
    cases ptreeFindU srcTree ia with
    | none => rfl
    | some pa =>
      rcases pa with ⟨ax, ay, ha⟩
      cases ptreeFindU srcTree ib with
      | none => rfl
      | some pb =>
        rcases pb with ⟨bx, by_, hb⟩
        dsimp only
        rw [strictIntW_eq, strictInt_eq, isubW_eq, imulW_eq, imulW_eq]
        cases ilt uz0 (isub (imul ax by_) (imul ay bx))
        · rfl
        · simp only [↓reduceIte, strictIntW_eq, strictInt_eq, imulW_eq, strictNatW_eq]
          have hsn : ∀ (n : Nat) (k : Nat → Option (PTree ConeVal)), strictNat n k = k n := by
            intro n k; cases n <;> rfl
          rw [hsn]
          exact congrArg (withPTreeInsertU acc idx _)
            (funext fun acc' => buildConeTreeW_eq srcTree rest (Nat.add idx (nat_lit 1)) acc')

def boxWithSetW {α : Type} (b : BoxT) (i : Nat) (lo hi : ℤ) (cont : BoxT → α) : α :=
  strictIntW lo fun lo' =>
  strictIntW hi fun hi' =>
    match b with
    | ⟨x0, x1, x2, x3, x4⟩ =>
      if Nat.ble i (nat_lit 1) then
        if Nat.beq i (nat_lit 0) then cont ⟨(lo', hi'), x1, x2, x3, x4⟩
        else cont ⟨x0, (lo', hi'), x2, x3, x4⟩
      else if Nat.ble i (nat_lit 3) then
        if Nat.beq i (nat_lit 2) then cont ⟨x0, x1, (lo', hi'), x3, x4⟩
        else cont ⟨x0, x1, x2, (lo', hi'), x4⟩
      else cont ⟨x0, x1, x2, x3, (lo', hi')⟩

private theorem boxWithSetW_eq {α : Type} (b : BoxT) (i : Nat) (lo hi : ℤ) (cont : BoxT → α) :
    boxWithSetW b i lo hi cont = boxWithSetT b i lo hi cont := by
  unfold boxWithSetW boxWithSetT
  simp only [strictIntW_eq, strictInt_eq]

def withStrictPairZW {α : Type} (p : ℤ × ℤ) (k : ℤ × ℤ → α) : α :=
  match p with
  | (a, b) => strictIntW a fun a' => strictIntW b fun b' => k (a', b')

def withStrictBoxW {α : Type} (b : BoxT) (k : BoxT → α) : α :=
  match b with
  | ⟨b0, b1, b2, b3, b4⟩ =>
    withStrictPairZW b0 fun b0' => withStrictPairZW b1 fun b1' =>
    withStrictPairZW b2 fun b2' => withStrictPairZW b3 fun b3' =>
    withStrictPairZW b4 fun b4' => k ⟨b0', b1', b2', b3', b4'⟩

private theorem withStrictBoxW_eq {α : Type} (b : BoxT) (k : BoxT → α) :
    withStrictBoxW b k = withStrictBoxT b k := by
  rcases b with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  unfold withStrictBoxW withStrictPairZW withStrictBoxT withStrictPairZ
  simp only [strictIntW_eq, strictInt_eq]

def withStrictSegW {α : Type} (s : SegSpec) (k : SegSpecTurbo → α) : α :=
  match s with
  | ⟨v, x, y, dx, dy⟩ =>
    strictNatW v.val fun v' =>
    strictIntW x fun x' => strictIntW y fun y' =>
    strictIntW dx fun dx' => strictIntW dy fun dy' =>
      k ⟨v', x', y', dx', dy'⟩

def withStrictSegsW {α : Type} (s : SegsT) (k : SegsTurbo → α) : α :=
  match s with
  | ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ =>
    withStrictSegW s0 fun s0' => withStrictSegW s1 fun s1' =>
    withStrictSegW s2 fun s2' => withStrictSegW s3 fun s3' =>
    withStrictSegW s4 fun s4' => withStrictSegW s5 fun s5' =>
    withStrictSegW s6 fun s6' => withStrictSegW s7 fun s7' =>
      k ⟨s0', s1', s2', s3', s4', s5', s6', s7'⟩

private theorem withStrictSegW_eq {α : Type} (s : SegSpec) (k : SegSpecTurbo → α) :
    withStrictSegW s k = withStrictSegTurbo s k := by
  rcases s with ⟨⟨v, hv⟩, x, y, dx, dy⟩
  unfold withStrictSegW withStrictSegTurbo
  simp only [strictNatW_eq, strictIntW_eq, strictInt_eq]
  match v with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | _ + 5 => omega

private theorem withStrictSegsW_eq {α : Type} (s : SegsT) (k : SegsTurbo → α) :
    withStrictSegsW s k = withStrictSegsTurbo s k := by
  cases s
  unfold withStrictSegsW withStrictSegsTurbo
  simp only [withStrictSegW_eq]

def verifyWarpLeaf (segs : SegsTurbo) (st : List SideChoices) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (cert : BlitzLeaf) : Bool :=
  withEndPtsWarp segs b fun eps =>
    match cert with
    | .fixed srcs cones mode wits =>
      match buildSrcTreeW eps bp act srcs (nat_lit 0) .empty with
      | none => false
      | some stTree =>
        match buildConeTreeW stTree cones (nat_lit 0) .empty with
        | none => false
        | some ct =>
          withConePoolWide ct fun cp =>
          withModeSpecH mode fun c2 s2 fn =>
          withRotTickW uz0 fun rt0 =>
          withMkRotFrameW rt0 c2 s2 fn fun rf0 =>
            verifyWarpFixed eps cp rf0 st wits
    | .bracket srcs cones ts sp w0 w1 w2 w3 w4 w5 cells =>
      match buildSrcTreeW eps bp act srcs (nat_lit 0) .empty with
      | none => false
      | some stTree =>
        match buildConeTreeW stTree cones (nat_lit 0) .empty with
        | none => false
        | some ct =>
          withConePoolWide ct fun cp =>
          withRotTickW ts fun rtS =>
          match evalWarpHexRowAt eps cp rtS w0 w1 w2 w3 w4 w5 with
          | none => false
          | some hrS =>
            let sOk := if sp then ilt uz0 (mismLoW hrS) else ilt (mismHiW hrS) uz0
            sOk && verifyWarpCells eps st cp sp ts rtS hrS none cells

private theorem verifyWarpLeaf_eq (segs : SegsTurbo) (st : List SideChoices)
    (bp act : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (cert : BlitzLeaf) :
    verifyWarpLeaf segs st bp act b cert = verifyBlitzLeaf segs st bp act b cert := by
  unfold verifyWarpLeaf verifyBlitzLeaf
  rw [withEndPtsWarp_eq]
  apply congrArg (withEndPtsTurbo segs b)
  funext eps
  cases cert with
  | fixed srcs cones mode wits =>
    dsimp only
    rw [buildSrcTreeW_eq]
    cases buildSrcTreeT eps bp act srcs (nat_lit 0) .empty with
    | none => rfl
    | some stTree =>
      dsimp only
      rw [buildConeTreeW_eq]
      cases buildConeTreeT stTree cones (nat_lit 0) .empty with
      | none => rfl
      | some ct =>
        dsimp only
        rw [withConePoolWide_idW, withConePoolWide_idW]
        refine congrArg (withModeSpecH mode) (funext fun c2 => funext fun s2 => funext fun fn => ?_)
        rw [withRotTickW_eq, withRotTickH_idW, withRotTickH_idW,
            withMkRotFrameW_eq, withMkRotFrameH_idW, withMkRotFrameH_idW]
        exact verifyWarpFixed_eq eps (mkConePoolWide ct) _ st wits
  | bracket srcs cones ts sp w0 w1 w2 w3 w4 w5 cells =>
    dsimp only
    rw [buildSrcTreeW_eq]
    cases buildSrcTreeT eps bp act srcs (nat_lit 0) .empty with
    | none => rfl
    | some stTree =>
      dsimp only
      rw [buildConeTreeW_eq]
      cases buildConeTreeT stTree cones (nat_lit 0) .empty with
      | none => rfl
      | some ct =>
        dsimp only
        rw [withConePoolWide_idW, withConePoolWide_idW,
            withRotTickW_eq, withRotTickH_idW, withRotTickH_idW, evalWarpHexRowAt_eq]
        cases evalBlitzHexRowAt eps (mkConePoolWide ct) (mkRotTickW ts) w0 w1 w2 w3 w4 w5 with
        | none => rfl
        | some hrS =>
          dsimp only
          rw [mismLoW_eq, mismHiW_eq, verifyWarpCells_eq]

def verifyWarpNodeCore (useSym : Bool) (segs : SegsTurbo) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat) :
    BlitzNode → Bool
  | .empty steps =>
    (evalTurboContractSym useSym segs bp act b steps).isNone
  | .leaf steps cert =>
    match evalTurboContractSym useSym segs bp act b steps with
    | none => true
    | some b' => verifyWarpLeaf segs st bp act b' cert
  | .splitVar steps j left right =>
    match evalTurboContractSym useSym segs bp act b steps with
    | none => true
    | some b' =>
      match boxGetT b' j with
      | (lo, hi) =>
        strictIntW (fdivPosZW (iaddW lo hi) uz2) fun mid =>
          ilt lo mid && ilt mid hi &&
          boxWithSetW b' j lo mid (fun bL => verifyWarpNodeCore useSym segs st bp bL act actLen left) &&
          boxWithSetW b' j mid hi (fun bR => verifyWarpNodeCore useSym segs st bp bR act actLen right)
  | .splitPlane steps ux uy N M left right =>
    match evalTurboContractSym useSym segs bp act b steps with
    | none => true
    | some b' =>
      strictIntW (imulW uzS N) fun lim =>
        Nat.ble actLen (nat_lit 4000) &&
        ile uz0 N && ile (iaddW (imulW ux ux) (imulW uy uy)) (imulW N N) &&
        ilt uz0 M && ilt M lim &&
        strictIntW (isubW lim M) fun mr =>
        strictNatW (Nat.add actLen (nat_lit 1)) fun nextLen =>
        withPTreeInsertU act actLen (ux, uy, M) fun actL =>
        strictIntW (inegW ux) fun nux =>
        strictIntW (inegW uy) fun nuy =>
        withPTreeInsertU act actLen (nux, nuy, mr) fun actR =>
          verifyWarpNodeCore useSym segs st bp b' actL nextLen left &&
          verifyWarpNodeCore useSym segs st bp b' actR nextLen right

private theorem fdivPosZ_uz2_eq (a : ℤ) : fdivPosZ a uz2 = fdivU a uz2 := by
  cases a <;> rfl

private theorem verifyWarpNodeCore_eq (useSym : Bool) (segs : SegsTurbo) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) :
    ∀ (bn : BlitzNode) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat),
      verifyWarpNodeCore useSym segs st bp b act actLen bn =
      verifyBlitzNodeCore useSym segs st bp b act actLen bn
  | .empty _, _, _, _ => rfl
  | .leaf steps cert, b, act, _ => by
    dsimp only [verifyWarpNodeCore, verifyBlitzNodeCore]
    cases evalTurboContractSym useSym segs bp act b steps with
    | none => rfl
    | some b' => exact verifyWarpLeaf_eq segs st bp act b' cert
  | .splitVar steps j left right, b, act, actLen => by
    dsimp only [verifyWarpNodeCore, verifyBlitzNodeCore]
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
        simp only [boxWithSetW_eq, strictIntW_eq, strictInt_eq, fdivPosZW_eq, iaddW_eq, fdivPosZ_uz2_eq, hws,
          verifyWarpNodeCore_eq useSym segs st bp left _ act actLen,
          verifyWarpNodeCore_eq useSym segs st bp right _ act actLen]
  | .splitPlane steps ux uy N M left right, b, act, actLen => by
    dsimp only [verifyWarpNodeCore, verifyBlitzNodeCore]
    cases evalTurboContractSym useSym segs bp act b steps with
    | none => rfl
    | some b' =>
      dsimp only
      have hsn : ∀ (n : Nat) (k : Nat → Bool), strictNat n k = k n := by intro n k; cases n <;> rfl
      simp only [strictIntW_eq, strictInt_eq, strictNatW_eq, hsn,
                 imulW_eq, iaddW_eq, isubW_eq, inegW_eq,
                 verifyWarpNodeCore_eq useSym segs st bp left,
                 verifyWarpNodeCore_eq useSym segs st bp right]

def verifyWarpNode (useSym : Bool) (segs : SegsT) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ))
    (actLen : Nat) (bn : BlitzNode) : Bool :=
  withStrictSegsW segs fun segs' =>
  withStrictList st fun st' =>
  withStrictPTreeRoot bp fun bp' =>
  withStrictBoxW b fun b' =>
    verifyWarpNodeCore useSym segs' st' bp' b' act actLen bn

theorem verifyWarpNode_eq (useSym : Bool) (segs : SegsT) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ))
    (actLen : Nat) (bn : BlitzNode) :
    verifyWarpNode useSym segs st bp b act actLen bn =
    verifyBlitzNode useSym segs st bp b act actLen bn := by
  unfold verifyWarpNode verifyBlitzNode
  rw [withStrictSegsW_eq]
  refine congrArg (withStrictSegsTurbo segs) (funext fun segs' =>
    congrArg (withStrictList st) (funext fun st' =>
      congrArg (withStrictPTreeRoot bp) (funext fun bp' =>
        (by rw [withStrictBoxW_eq]; exact congrArg (withStrictBoxT b) (funext fun b' =>
          verifyWarpNodeCore_eq useSym segs' st' bp' bn b' act actLen)))))

theorem blitzNode_of_warp
    {useSym : Bool} {segs : SegsT} {st : List SideChoices}
    {bp : PTree (ℤ × ℤ × ℤ)} {b : BoxT} {act : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {bn : BlitzNode}
    (h : verifyWarpNode useSym segs st bp b act actLen bn = true) :
    verifyBlitzNode useSym segs st bp b act actLen bn = true := by
  rw [← verifyWarpNode_eq]
  exact h

theorem turboNode_of_warp
    {useSym : Bool} {segs : SegsT} {st : List SideChoices}
    {bp : PTree (ℤ × ℤ × ℤ)} {b : BoxT} {act : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {bn : BlitzNode}
    (h : verifyWarpNode useSym segs st bp b act actLen bn = true) :
    verifyTurboNode useSym segs st bp b act actLen bn.toFastNode = true :=
  turboNode_of_blitz (blitzNode_of_warp h)

theorem hyperNode_of_warp
    {useSym : Bool} {segs : SegsT} {st : List SideChoices}
    {bp : PTree (ℤ × ℤ × ℤ)} {b : BoxT} {act : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {bn : BlitzNode}
    (h : verifyWarpNode useSym segs st bp b act actLen bn = true) :
    verifyHyperNode useSym segs st bp b act actLen bn.toFastNode = true :=
  hyperNode_of_blitz (blitzNode_of_warp h)

theorem warpNode_splitVar_cut
    {useSym : Bool} {segs : SegsT} {st : List SideChoices} {bp act : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {b bL bR : BoxT} {steps : List FastRule} {j : Nat}
    {left right : BlitzNode}
    (hL : verifyWarpNode useSym segs st bp bL act actLen left = true)
    (hR : verifyWarpNode useSym segs st bp bR act actLen right = true)
    (hStep : checkTurboSplitVar useSym segs bp act b steps j bL bR = true) :
    verifyWarpNode useSym segs st bp b act actLen (.splitVar steps j left right) = true := by
  rw [verifyWarpNode_eq] at hL hR ⊢
  exact blitzNode_splitVar_cut hL hR hStep

theorem warpNode_splitPlane_cut
    {useSym : Bool} {segs : SegsT} {st : List SideChoices} {bp act actL actR : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {b bMid : BoxT} {steps : List FastRule} {ux uy N M : ℤ}
    {left right : BlitzNode}
    (hL : verifyWarpNode useSym segs st bp bMid actL (actLen + 1) left = true)
    (hR : verifyWarpNode useSym segs st bp bMid actR (actLen + 1) right = true)
    (hStep : checkTurboSplitPlane useSym segs bp act actLen b steps ux uy N M bMid actL actR = true) :
    verifyWarpNode useSym segs st bp b act actLen (.splitPlane steps ux uy N M left right) = true := by
  rw [verifyWarpNode_eq] at hL hR ⊢
  exact blitzNode_splitPlane_cut hL hR hStep

theorem pairJobWarp_intro
    {ym qi : (ℚ × ℚ) × (ℚ × ℚ)} {sQi sYm : SegSpec} {useSym : Bool}
    {st : List SideChoices}
    {bp : PTree (ℤ × ℤ × ℤ)} {bpList : List (ℤ × ℤ × ℤ)}
    {bn : BlitzNode}
    (hQi : checkQiSeg qi sQi = true)
    (hYm : checkYmSeg ym sYm = true)
    (hOrd : checkSideTableOrd st = true)
    (hBp : bp = ptreeOfList bpList)
    (hLen : decide (bpList.length ≤ 4095) = true)
    (hTree : verifyWarpNode useSym (mkPairSegsT sQi sYm) st bp initBoxT .empty 0 bn = true) :
    verifyOnePairJob ym qi useSym (Array.mk bpList)
      (fun segs b act c => verifyPlacementLeaf segs st (Array.mk bpList) b act c)
      ⟨mkPairSegs sQi sYm, bn.toFastNode.toCertNode⟩ = true :=
  pairJobBlitz_intro hQi hYm hOrd hBp hLen (blitzNode_of_warp hTree)

end TruthMines.LebesgueUniversalCovering
