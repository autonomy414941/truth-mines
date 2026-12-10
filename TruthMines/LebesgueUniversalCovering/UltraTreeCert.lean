import TruthMines.LebesgueUniversalCovering.FastTreeCert

/-!
# Typeclass-Free Kernel-Reducer Evaluator for Large Multi-Stage Certificate Trees

This module defines `verifyUltraNode` over `FastNode` and proves exact Boolean equivalence
`verifyUltraNode_eq : verifyUltraNode ... fn = verifyFastNode ... fn` (reducing directly to
`pairJobFast_intro` and `verifyNodeF_sound`). It eliminates every remaining Lean 4 kernel WHNF
reducer bottleneck in `FastTreeCert`:

1. `strictInt` reconstructs forced numerals with `Nat.succ k` and raw `nat_lit 0` instead of
   `k + 1`, so Lean's C++ kernel recognizes every stored integer via `to_ext_num_lit` in `O(1)`.
2. Typeclass-free integer arithmetic primitives (`iadd`, `isub`, `imul`, `ineg`, `edivU`, `fdivU`,
   `cdivU`) dispatch directly to C++ `reduce_nat` (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`)
   without unfolding `@HAdd`, `@HSub`, `@HMul`, `@HDiv`, `@OfNat`, or matching denominators against
   `n + 1`, and all fixed scale constants use raw `nat_lit` literals.
3. `ptreeFindU` / `ptreeInsertU` use raw `Nat.mod`, `Nat.div`, `Nat.sub`, and `nat_lit`, while
   `ConePool` caches the 8 hottest cones (`wId = 8..15`) in flat struct fields.
4. `RotFrame` pre-multiplies `(rt.ct, rt.st)` with `(cos2, sin2, flipNeg)` once per `(tick, mode)`
   and reuses `rfY` as `rfX` across same-mode adjacent bracket cells, while `withModeHex`
   dispatches all 12 hexagonal symmetry modes directly on `Nat`.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

/-! ## Raw `nat_lit` Constants & Zero-Typeclass `ℤ` / `PTree` Primitives -/


def strictInt {α : Type} (x : ℤ) (f : ℤ → α) : α :=
  match x with
  | .ofNat 0 => f (.ofNat (nat_lit 0))
  | .ofNat (.succ k) => f (.ofNat (Nat.succ k))
  | .negSucc 0 => f (.negSucc (nat_lit 0))
  | .negSucc (.succ k) => f (.negSucc (Nat.succ k))

theorem strictInt_eq {α : Type} (x : ℤ) (f : ℤ → α) : strictInt x f = f x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

def iabsUltra : ℤ → ℤ
  | .ofNat n => .ofNat n
  | .negSucc n => .ofNat (Nat.succ n)

private theorem iabsUltra_eq (x : ℤ) : iabsUltra x = iabsFast x := by
  cases x <;> rfl

def subNN (m n : Nat) : ℤ :=
  match Nat.sub n m with
  | 0 => .ofNat (Nat.sub m n)
  | .succ k => .negSucc k

def iadd : ℤ → ℤ → ℤ
  | .ofNat m, .ofNat n => .ofNat (Nat.add m n)
  | .ofNat m, .negSucc n => subNN m (Nat.succ n)
  | .negSucc m, .ofNat n => subNN n (Nat.succ m)
  | .negSucc m, .negSucc n => .negSucc (Nat.succ (Nat.add m n))

private theorem iadd_eq (a b : ℤ) : iadd a b = Int.add a b := by
  cases a <;> cases b <;> rfl

def ineg : ℤ → ℤ
  | .ofNat 0 => .ofNat (nat_lit 0)
  | .ofNat (.succ k) => .negSucc k
  | .negSucc k => .ofNat (Nat.succ k)

private theorem ineg_eq (a : ℤ) : ineg a = Int.neg a := by
  cases a with
  | ofNat n => cases n <;> rfl
  | negSucc _ => rfl

def isub (a b : ℤ) : ℤ := iadd a (ineg b)

private theorem isub_eq (a b : ℤ) : isub a b = Int.sub a b := by
  change iadd a (ineg b) = Int.add a (Int.neg b)
  rw [iadd_eq, ineg_eq]

def negOfNatU : Nat → ℤ
  | 0 => .ofNat (nat_lit 0)
  | .succ k => .negSucc k

def imul : ℤ → ℤ → ℤ
  | .ofNat m, .ofNat n => .ofNat (Nat.mul m n)
  | .ofNat m, .negSucc n => negOfNatU (Nat.mul m (Nat.succ n))
  | .negSucc m, .ofNat n => negOfNatU (Nat.mul (Nat.succ m) n)
  | .negSucc m, .negSucc n => .ofNat (Nat.mul (Nat.succ m) (Nat.succ n))

private theorem imul_eq (a b : ℤ) : imul a b = Int.mul a b := by
  cases a <;> cases b <;> rfl

def fdivNat (a : ℤ) (d : Nat) : ℤ :=
  if Nat.beq d (nat_lit 0) then .ofNat (nat_lit 0)
  else match a with
    | .ofNat m => .ofNat (Nat.div m d)
    | .negSucc m => .negSucc (Nat.div m d)

def edivU (a b : ℤ) : ℤ :=
  match b with
  | .ofNat d => fdivNat a d
  | .negSucc k =>
    match a with
    | .ofNat m => negOfNatU (Nat.div m (Nat.succ k))
    | .negSucc m => .ofNat (Nat.succ (Nat.div m (Nat.succ k)))

private theorem edivU_eq (a b : ℤ) : edivU a b = Int.ediv a b := by
  cases b with
  | ofNat d =>
    cases d with
    | zero =>
      cases a with
      | ofNat m => change Int.ofNat 0 = Int.ofNat (m / 0); rw [Nat.div_zero]
      | negSucc m => rfl
    | succ k => cases a <;> rfl
  | negSucc k => cases a <;> rfl

def fdivU (a b : ℤ) : ℤ :=
  match b with
  | .ofNat d => fdivNat a d
  | .negSucc k => fdivNat (ineg a) (Nat.succ k)

private theorem fdivU_eq (a b : ℤ) : fdivU a b = fdiv a b := by
  cases b with
  | ofNat d => exact edivU_eq a (.ofNat d)
  | negSucc k =>
    change edivU (ineg a) (.ofNat (Nat.succ k)) = Int.ediv (Int.neg a) (.ofNat (Nat.succ k))
    rw [edivU_eq, ineg_eq]

def cdivU (a b : ℤ) : ℤ :=
  ineg (edivU (ineg a) b)

private theorem cdivU_eq (a b : ℤ) : cdivU a b = cdiv a b := by
  unfold cdivU cdiv
  rw [ineg_eq, edivU_eq, ineg_eq]

def ptreeInsRaw {α : Type} : Nat → PTree α → Nat → α → PTree α
  | 0, t, _, _ => t
  | .succ f, .empty, n, v =>
    if Nat.beq n (nat_lit 0) then .node (some v) .empty .empty
    else if Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0) then
      .node none (ptreeInsRaw f .empty (Nat.sub (Nat.div n (nat_lit 2)) (nat_lit 1)) v) .empty
    else .node none .empty (ptreeInsRaw f .empty (Nat.div n (nat_lit 2)) v)
  | .succ f, .node cur l r, n, v =>
    if Nat.beq n (nat_lit 0) then .node (some v) l r
    else if Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0) then
      .node cur (ptreeInsRaw f l (Nat.sub (Nat.div n (nat_lit 2)) (nat_lit 1)) v) r
    else .node cur l (ptreeInsRaw f r (Nat.div n (nat_lit 2)) v)

def ptreeInsertU {α : Type} (t : PTree α) (n : Nat) (v : α) : PTree α :=
  ptreeInsRaw (nat_lit 12) t n v

def ptreeFindRaw {α : Type} : Nat → PTree α → Nat → Option α
  | 0, _, _ => none
  | .succ _, .empty, _ => none
  | .succ f, .node v l r, n =>
    if Nat.beq n (nat_lit 0) then v
    else if Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0) then
      ptreeFindRaw f l (Nat.sub (Nat.div n (nat_lit 2)) (nat_lit 1))
    else ptreeFindRaw f r (Nat.div n (nat_lit 2))

def ptreeFindU {α : Type} (t : PTree α) (n : Nat) : Option α :=
  ptreeFindRaw (nat_lit 12) t n

private theorem ptreeInsRaw_eq {α : Type} :
    ∀ (f : Nat) (t : PTree α) (n : Nat) (v : α), ptreeInsRaw f t n v = PTree.insF f t n v
  | 0, _, _, _ => rfl
  | .succ f, .empty, n, v => by
    dsimp only [ptreeInsRaw, PTree.insF]
    rw [ptreeInsRaw_eq f .empty (Nat.sub (Nat.div n 2) 1) v,
        ptreeInsRaw_eq f .empty (Nat.div n 2) v]; rfl
  | .succ f, .node cur l r, n, v => by
    dsimp only [ptreeInsRaw, PTree.insF]
    rw [ptreeInsRaw_eq f l (Nat.sub (Nat.div n 2) 1) v,
        ptreeInsRaw_eq f r (Nat.div n 2) v]; rfl

private theorem ptreeInsertU_eq {α : Type} (t : PTree α) (n : Nat) (v : α) :
    ptreeInsertU t n v = t.insert n v :=
  ptreeInsRaw_eq 12 t n v

private theorem ptreeFindRaw_eq {α : Type} :
    ∀ (f : Nat) (t : PTree α) (n : Nat), ptreeFindRaw f t n = PTree.findF f t n
  | 0, _, _ => rfl
  | .succ _, .empty, _ => rfl
  | .succ f, .node v l r, n => by
    dsimp only [ptreeFindRaw, PTree.findF]
    rw [ptreeFindRaw_eq f l (Nat.sub (Nat.div n 2) 1),
        ptreeFindRaw_eq f r (Nat.div n 2)]; rfl

private theorem ptreeFindU_eq {α : Type} (t : PTree α) (n : Nat) :
    ptreeFindU t n = t.find? n :=
  ptreeFindRaw_eq 12 t n

/-! ## Strict `BoxT`, `EndPts8`, `maxProdSafeU`, and Contraction Evaluators -/


def selectShiftU (qs : QuerySpec) (i : Nat) : ℤ :=
  if Nat.ble i 1 then (if Nat.beq i 0 then z0 else ineg qs.c0Lo)
  else (if Nat.beq i 2 then ineg qs.c1Lo else ineg qs.c2Lo)

private theorem selectShiftU_eq (qs : QuerySpec) (i : Nat) : selectShiftU qs i = selectShiftN qs i := by
  unfold selectShiftU selectShiftN
  simp only [ineg_eq]

def maxProdSafeU (a b lo hi : ℤ) : ℤ :=
  if ile lo hi then
    if ile z0 a then
      if ile z0 hi then imul b hi else imul a hi
    else if ile b z0 then
      if ile lo z0 then imul a lo else imul b lo
    else
      imax (imul a lo) (imul b hi)
  else
    if ile z0 a then
      if ile z0 lo then imul b lo else imul a lo
    else if ile b z0 then
      if ile hi z0 then imul a hi else imul b hi
    else
      imax (imul a hi) (imul b lo)

private theorem maxProdSafeU_eq (a b lo hi : ℤ) : maxProdSafeU a b lo hi = maxProdSafe a b lo hi := by
  unfold maxProdSafeU maxProdSafe
  simp only [imul_eq]

def evalExcessUltra (qs : QuerySpec) (shiftId : Nat) (shift : ℤ)
    (f0 f1 f2 : ℤ × ℤ) (uVal : ℤ) : ℤ :=
  if Nat.beq shiftId (nat_lit 0) then
    let t0 := cdivU (maxProdSafeU qs.c0Lo qs.c0Hi f0.1 f0.2) zS
    let t1 := cdivU (maxProdSafeU qs.c1Lo qs.c1Hi f1.1 f1.2) zS
    let t2 := cdivU (maxProdSafeU qs.c2Lo qs.c2Hi f2.1 f2.2) zS
    iadd (iadd (iadd (isub uVal qs.offLo) t0) t1) t2
  else
    let a0 := iadd qs.c0Lo shift; let b0 := iadd qs.c0Hi shift
    let t0 := cdivU (maxProdSafeU a0 b0 f0.1 f0.2) zS
    let a1 := iadd qs.c1Lo shift; let b1 := iadd qs.c1Hi shift
    let t1 := cdivU (maxProdSafeU a1 b1 f1.1 f1.2) zS
    let a2 := iadd qs.c2Lo shift; let b2 := iadd qs.c2Hi shift
    let t2 := cdivU (maxProdSafeU a2 b2 f2.1 f2.2) zS
    iadd (iadd (iadd (isub uVal qs.offLo) t0) t1) t2

private theorem evalExcessUltra_eq (qs : QuerySpec) (shiftId : Nat) (shift : ℤ)
    (f0 f1 f2 : ℤ × ℤ) (uVal : ℤ) :
    evalExcessUltra qs shiftId shift f0 f1 f2 uVal = evalExcessFast qs shiftId shift f0 f1 f2 uVal := by
  have h0 : (nat_lit 0) = 0 := rfl
  unfold evalExcessUltra evalExcessFast
  rw [h0]
  simp only [maxProdSafeU_eq, cdivU_eq, iadd_eq, isub_eq]

def BoxT.withSetU {α : Type} (b : BoxT) (i : Nat) (lo hi : ℤ) (cont : BoxT → α) : α :=
  strictInt lo fun lo' =>
    strictInt hi fun hi' =>
      let v := (lo', hi')
      match b with
      | ⟨x0, x1, x2, x3, x4⟩ =>
        if Nat.ble i 1 then
          if Nat.beq i 0 then cont ⟨v, x1, x2, x3, x4⟩ else cont ⟨x0, v, x2, x3, x4⟩
        else if Nat.ble i 3 then
          if Nat.beq i 2 then cont ⟨x0, x1, v, x3, x4⟩ else cont ⟨x0, x1, x2, v, x4⟩
        else cont ⟨x0, x1, x2, x3, v⟩

def BoxT.setU (b : BoxT) (i : Nat) (lo hi : ℤ) : BoxT := b.withSetU i lo hi id

def BoxT.setSomeU (b : BoxT) (k : Fin 5) (lo hi : ℤ) : Option BoxT :=
  b.withSetU k.val lo hi some

private theorem BoxT.withSetU_eq {α : Type} (b : BoxT) (i : Nat) (lo hi : ℤ) (cont : BoxT → α) :
    b.withSetU i lo hi cont = b.withSetN i lo hi cont := by
  unfold BoxT.withSetU BoxT.withSetN
  simp only [strictInt_eq, withStrictInt_eq]

private theorem BoxT.setU_eq (b : BoxT) (i : Nat) (lo hi : ℤ) :
    b.setU i lo hi = b.setN i lo hi :=
  BoxT.withSetU_eq b i lo hi id

private theorem BoxT.setSomeU_eq (b : BoxT) (k : Fin 5) (lo hi : ℤ) :
    b.setSomeU k lo hi = b.setSome k lo hi := by
  unfold BoxT.setSomeU BoxT.setSome BoxT.withSetU BoxT.withSet
  simp only [strictInt_eq, withStrictInt_eq]

def withSegEPU {α : Type} (sm : SegSpec) (iv : ℤ × ℤ) (k : SegEP → α) : α :=
  strictInt (iadd sm.x (fdivU (imul sm.dx iv.1) zS)) fun p0 =>
  strictInt (iadd sm.y (fdivU (imul sm.dy iv.1) zS)) fun p1 =>
  strictInt (iadd sm.x (fdivU (imul sm.dx iv.2) zS)) fun q0 =>
  strictInt (iadd sm.y (fdivU (imul sm.dy iv.2) zS)) fun q1 =>
    k ⟨p0, p1, q0, q1⟩

def withEndPts8U {α : Type} (s : SegsT) (b : BoxT) (k : EndPts8 → α) : α :=
  withSegEPU s.s0 (b.getN s.s0.varId.val) fun e0 =>
  withSegEPU s.s1 (b.getN s.s1.varId.val) fun e1 =>
  withSegEPU s.s2 (b.getN s.s2.varId.val) fun e2 =>
  withSegEPU s.s3 (b.getN s.s3.varId.val) fun e3 =>
  withSegEPU s.s4 (b.getN s.s4.varId.val) fun e4 =>
  withSegEPU s.s5 (b.getN s.s5.varId.val) fun e5 =>
  withSegEPU s.s6 (b.getN s.s6.varId.val) fun e6 =>
  withSegEPU s.s7 (b.getN s.s7.varId.val) fun e7 =>
    k ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩

private theorem withSegEPU_eq {α : Type} (sm : SegSpec) (iv : ℤ × ℤ) (k : SegEP → α) :
    withSegEPU sm iv k = withSegEP sm iv k := by
  unfold withSegEPU withSegEP
  rw [strictInt_eq, strictInt_eq, strictInt_eq, strictInt_eq,
      withStrictInt_eq, withStrictInt_eq, withStrictInt_eq, withStrictInt_eq]
  simp only [iadd_eq, fdivU_eq, imul_eq]

private theorem withEndPts8U_eq {α : Type} (s : SegsT) (b : BoxT) (k : EndPts8 → α) :
    withEndPts8U s b k = withEndPts8 s b k := by
  have hs : ∀ {β : Type} (sm : SegSpec) (k5 : Fin 5) (f : SegEP → β),
      withSegEPU sm (b.getN k5.val) f = withSegEP sm (b.get k5) f :=
    fun sm _ f => withSegEPU_eq sm _ f
  unfold withEndPts8U withEndPts8
  exact (hs _ _ _).trans (congrArg _ (funext fun _ =>
    (hs _ _ _).trans (congrArg _ (funext fun _ =>
    (hs _ _ _).trans (congrArg _ (funext fun _ =>
    (hs _ _ _).trans (congrArg _ (funext fun _ =>
    (hs _ _ _).trans (congrArg _ (funext fun _ =>
    (hs _ _ _).trans (congrArg _ (funext fun _ =>
    (hs _ _ _).trans (congrArg _ (funext fun _ =>
    hs _ _ _))))))))))))))

def projEPU (ep : SegEP) (ux uy : ℤ) : ℤ :=
  iadd (imax (iadd (imul ep.p0 ux) (imul ep.p1 uy)) (iadd (imul ep.q0 ux) (imul ep.q1 uy)))
    (imul z3 (iadd (iabsUltra ux) (iabsUltra uy)))

private theorem projEPU_eq (ep : SegEP) (ux uy : ℤ) : projEPU ep ux uy = projEP ep ux uy := by
  unfold projEPU projEP
  simp only [iadd_eq, imul_eq, iabsUltra_eq]


/-! ## Flat 8-Slot Cone Pool, Pre-Multiplied `RotFrame`, and Direct Mode Dispatch -/

def evalUltraPlaneSrc (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) :
    FastPlaneSrc → Option (ℤ × ℤ × ℤ)
  | .disk m ux uy N =>
    if ile z0 N && ile (iadd (imul ux ux) (imul uy uy)) (imul N N) then
      strictInt (iadd (imul N zS) (projEPU (eps.getN m) ux uy)) fun h =>
        some (ux, uy, h)
    else none
  | .base idx => ptreeFindU bp idx
  | .active idx => ptreeFindU act idx

private theorem evalUltraPlaneSrc_eq (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) (fs : FastPlaneSrc) :
    evalUltraPlaneSrc eps bp act fs = evalFastPlaneSrc eps bp act fs := by
  cases fs with
  | disk m ux uy N =>
    unfold evalUltraPlaneSrc evalFastPlaneSrc
    simp only [strictInt_eq, withStrictInt_eq, projEPU_eq, iadd_eq, imul_eq]
  | base idx => exact ptreeFindU_eq bp idx
  | active idx => exact ptreeFindU_eq act idx

def buildSrcTreeU (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) :
    List FastPlaneSrc → Nat → PTree (ℤ × ℤ × ℤ) → Option (PTree (ℤ × ℤ × ℤ))
  | [], _, acc => some acc
  | fs :: rest, idx, acc =>
    if Nat.ble 4095 idx then none
    else match evalUltraPlaneSrc eps bp act fs with
      | none => none
      | some pl => buildSrcTreeU eps bp act rest (Nat.succ idx) (ptreeInsertU acc idx pl)

private theorem buildSrcTreeU_eq (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) :
    ∀ (srcs : List FastPlaneSrc) (idx : Nat) (acc : PTree (ℤ × ℤ × ℤ)),
      buildSrcTreeU eps bp act srcs idx acc = buildSrcTree eps bp act srcs idx acc
  | [], _, _ => rfl
  | fs :: rest, idx, acc => by
    unfold buildSrcTreeU buildSrcTree
    congr 1
    rw [evalUltraPlaneSrc_eq]
    cases evalFastPlaneSrc eps bp act fs with
    | none => rfl
    | some pl =>
      dsimp only
      rw [ptreeInsertU_eq]
      exact buildSrcTreeU_eq eps bp act rest (idx + 1) (acc.insert idx pl)

def buildConeTreeU (srcTree : PTree (ℤ × ℤ × ℤ)) :
    List (Nat × Nat) → Nat → PTree ConeVal → Option (PTree ConeVal)
  | [], _, acc => some acc
  | (ia, ib) :: rest, idx, acc =>
    if Nat.ble 4095 idx then none
    else match ptreeFindU srcTree ia, ptreeFindU srcTree ib with
      | some (ax, ay, ha), some (bx, by_, hb) =>
        let d := isub (imul ax by_) (imul ay bx)
        if ilt z0 d then
          strictInt (imul d zS) fun dzS =>
            buildConeTreeU srcTree rest (Nat.succ idx) (ptreeInsertU acc idx ⟨ax, ay, ha, bx, by_, hb, dzS⟩)
        else none
      | _, _ => none

private theorem buildConeTreeU_eq (srcTree : PTree (ℤ × ℤ × ℤ)) :
    ∀ (cones : List (Nat × Nat)) (idx : Nat) (acc : PTree ConeVal),
      buildConeTreeU srcTree cones idx acc = buildConeTree srcTree cones idx acc
  | [], _, _ => rfl
  | (ia, ib) :: rest, idx, acc => by
    unfold buildConeTreeU buildConeTree
    congr 1
    rw [ptreeFindU_eq, ptreeFindU_eq]
    cases srcTree.find? ia with
    | none => rfl
    | some pa =>
      rcases pa with ⟨ax, ay, ha⟩
      cases srcTree.find? ib with
      | none => rfl
      | some pb =>
        rcases pb with ⟨bx, by_, hb⟩
        dsimp only
        rw [isub_eq, imul_eq, imul_eq]
        congr 1
        rw [strictInt_eq, withStrictInt_eq, imul_eq, ptreeInsertU_eq]
        exact buildConeTreeU_eq srcTree rest (idx + 1) _

structure ConePool where
  c0 : Option ConeVal
  c1 : Option ConeVal
  c2 : Option ConeVal
  c3 : Option ConeVal
  c4 : Option ConeVal
  c5 : Option ConeVal
  c6 : Option ConeVal
  c7 : Option ConeVal
  tree : PTree ConeVal

def mkConePool (ct : PTree ConeVal) : ConePool :=
  ⟨ptreeFindU ct (nat_lit 0), ptreeFindU ct (nat_lit 1), ptreeFindU ct (nat_lit 2), ptreeFindU ct (nat_lit 3),
   ptreeFindU ct (nat_lit 4), ptreeFindU ct (nat_lit 5), ptreeFindU ct (nat_lit 6), ptreeFindU ct (nat_lit 7), ct⟩

def ConePool.getW (cp : ConePool) (wId : Nat) : Option ConeVal :=
  if Nat.ble wId (nat_lit 15) then
    if Nat.ble wId (nat_lit 11) then
      if Nat.ble wId (nat_lit 9) then (if Nat.beq wId (nat_lit 8) then cp.c0 else cp.c1)
      else (if Nat.beq wId (nat_lit 10) then cp.c2 else cp.c3)
    else
      if Nat.ble wId (nat_lit 13) then (if Nat.beq wId (nat_lit 12) then cp.c4 else cp.c5)
      else (if Nat.beq wId (nat_lit 14) then cp.c6 else cp.c7)
  else
    ptreeFindU cp.tree (Nat.sub wId (nat_lit 8))

private theorem conePool_getW_eq (ct : PTree ConeVal) (wId : Nat) (h : Nat.ble wId 7 = false) :
    (mkConePool ct).getW wId = ct.find? (wId - 8) := by
  unfold ConePool.getW mkConePool ptreeFindU PTree.find?
  simp only [ptreeFindRaw_eq]
  match wId with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => cases h
  | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | _ + 16 => rfl

def evalUltraSup (eps : EndPts8) (cp : ConePool) (vx vy : ℤ) (wId : Nat) : Option ℤ :=
  if Nat.ble wId (nat_lit 7) then
    strictInt (iadd zS6 (cdivU (projEPU (eps.getN wId) vx vy) zS)) some
  else
    match cp.getW wId with
    | none => none
    | some cv =>
      let la := isub (imul vx cv.by_) (imul vy cv.bx)
      let lb := isub (imul cv.ax vy) (imul cv.ay vx)
      if ile z0 la && ile z0 lb then
        strictInt (iadd (cdivU (iadd (imul la cv.ha) (imul lb cv.hb)) cv.dzS) z6) some
      else none

private theorem evalUltraSup_eq (eps : EndPts8) (ct : PTree ConeVal) (vx vy : ℤ) (wId : Nat) :
    evalUltraSup eps (mkConePool ct) vx vy wId = evalFastSup eps ct vx vy wId := by
  unfold evalUltraSup evalFastSup
  have h7 : (nat_lit 7) = 7 := rfl; rw [h7]
  cases hble : Nat.ble wId 7
  · simp only [Bool.false_eq_true, ↓reduceIte, conePool_getW_eq ct wId hble]
    cases ct.find? (wId - 8) with
    | none => rfl
    | some cv =>
      dsimp only
      simp only [strictInt_eq, withStrictInt_eq, isub_eq, imul_eq, iadd_eq, cdivU_eq]
  · simp only [↓reduceIte, strictInt_eq, withStrictInt_eq, projEPU_eq, iadd_eq, cdivU_eq]

def withRotTickU {α : Type} (tick : ℤ) (k : RotTick → α) : α :=
  let t2 := imul tick tick
  strictInt (isub zT2 t2) fun ct =>
  strictInt (imul z2T tick) fun st =>
  strictInt (imul zDenBase (iadd zT2 t2)) fun den =>
    k ⟨ct, st, den⟩

private theorem withRotTickU_eq {α : Type} (tick : ℤ) (k : RotTick → α) :
    withRotTickU tick k = withRotTick tick k := by
  unfold withRotTickU withRotTick
  rw [strictInt_eq, strictInt_eq, strictInt_eq,
      withStrictInt_eq, withStrictInt_eq, withStrictInt_eq]
  simp only [imul_eq, isub_eq, iadd_eq]

def withPreRotVecU {α : Type} (rt : RotTick) (bx by_ : ℤ) (cont : ℤ → ℤ → α) : α :=
  strictInt (fdivU (isub (imul rt.ct bx) (imul rt.st by_)) rt.den) fun rx =>
    strictInt (fdivU (iadd (imul rt.st bx) (imul rt.ct by_)) rt.den) fun ry =>
      cont rx ry

def evalUltraHexSup (eps : EndPts8) (cp : ConePool) (rt : RotTick)
    (bx by_ : ℤ) (wId : Nat) : Option ℤ :=
  withPreRotVecU rt bx by_ fun vx vy => evalUltraSup eps cp vx vy wId

def evalUltraHexRowAt (eps : EndPts8) (cp : ConePool) (rt : RotTick)
    (w0 w1 w2 w3 w4 w5 : Nat) : Option HexRow :=
  match evalUltraHexSup eps cp rt hexBx0 hexBy0 w0,
        evalUltraHexSup eps cp rt hexBx1 hexBy1 w1,
        evalUltraHexSup eps cp rt hexBx2 hexBy2 w2,
        evalUltraHexSup eps cp rt hexBx3 hexBy3 w3,
        evalUltraHexSup eps cp rt hexBx4 hexBy4 w4,
        evalUltraHexSup eps cp rt hexBx5 hexBy5 w5 with
  | some u0, some u1, some u2, some u3, some u4, some u5 =>
    strictInt (isub zhS u3) fun a0 => strictInt (isub u0 zhS) fun b0 =>
    strictInt (isub zhS u4) fun a1 => strictInt (isub u1 zhS) fun b1 =>
    strictInt (isub zhS u5) fun a2 => strictInt (isub u2 zhS) fun b2 =>
    strictInt (isub zhS u0) fun a3 => strictInt (isub u3 zhS) fun b3 =>
    strictInt (isub zhS u1) fun a4 => strictInt (isub u4 zhS) fun b4 =>
    strictInt (isub zhS u2) fun a5 => strictInt (isub u5 zhS) fun b5 =>
      some ⟨(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5)⟩
  | _, _, _, _, _, _ => none

private theorem evalUltraHexRowAt_eq (eps : EndPts8) (ct : PTree ConeVal) (rt : RotTick)
    (w0 w1 w2 w3 w4 w5 : Nat) :
    evalUltraHexRowAt eps (mkConePool ct) rt w0 w1 w2 w3 w4 w5 =
      evalFastHexRowAt eps ct rt w0 w1 w2 w3 w4 w5 := by
  have hs : ∀ bx by_ w,
      evalUltraHexSup eps (mkConePool ct) rt bx by_ w = evalFastHexSup eps ct rt bx by_ w := by
    intro bx by_ w
    unfold evalUltraHexSup evalFastHexSup withPreRotVecU withPreRotVec
    rw [strictInt_eq, strictInt_eq, withStrictInt_eq, withStrictInt_eq]
    simp only [evalUltraSup_eq, fdivU_eq, isub_eq, iadd_eq, imul_eq]
  unfold evalUltraHexRowAt evalFastHexRowAt
  rw [hs hexBx0 hexBy0 w0, hs hexBx1 hexBy1 w1, hs hexBx2 hexBy2 w2,
      hs hexBx3 hexBy3 w3, hs hexBx4 hexBy4 w4, hs hexBx5 hexBy5 w5]
  cases evalFastHexSup eps ct rt hexBx0 hexBy0 w0 <;> try rfl
  cases evalFastHexSup eps ct rt hexBx1 hexBy1 w1 <;> try rfl
  cases evalFastHexSup eps ct rt hexBx2 hexBy2 w2 <;> try rfl
  cases evalFastHexSup eps ct rt hexBx3 hexBy3 w3 <;> try rfl
  cases evalFastHexSup eps ct rt hexBx4 hexBy4 w4 <;> try rfl
  cases evalFastHexSup eps ct rt hexBx5 hexBy5 w5 <;> try rfl
  dsimp only
  repeat rw [strictInt_eq]
  repeat rw [withStrictInt_eq]
  simp only [isub_eq]

structure RotFrame where
  mc : ℤ
  ms : ℤ
  mcs : ℤ
  mss : ℤ
  den : ℤ

def withMkRotFrame {α : Type} (rt : RotTick) (c2 s2 : ℤ) (flipNeg : Bool)
    (k : RotFrame → α) : α :=
  strictInt (isub (imul rt.ct c2) (imul rt.st s2)) fun mc =>
  strictInt (iadd (imul rt.st c2) (imul rt.ct s2)) fun ms =>
    if flipNeg then
      strictInt (ineg mc) fun nmc =>
        k ⟨mc, ms, nmc, ms, rt.den⟩
    else
      strictInt (ineg ms) fun nms =>
        k ⟨mc, ms, mc, nms, rt.den⟩

def mkRotFrame (rt : RotTick) (c2 s2 : ℤ) (flipNeg : Bool) : RotFrame :=
  withMkRotFrame rt c2 s2 flipNeg id

private theorem withMkRotFrame_eq {α : Type} (rt : RotTick) (c2 s2 : ℤ) (flipNeg : Bool)
    (k : RotFrame → α) :
    withMkRotFrame rt c2 s2 flipNeg k = k (mkRotFrame rt c2 s2 flipNeg) := by
  unfold mkRotFrame withMkRotFrame
  cases flipNeg <;> simp only [strictInt_eq, ↓reduceIte, Bool.false_eq_true, id_eq]

def withRotFrame {α : Type} (rf : RotFrame) (qx19 qy19 : ℤ) (cont : ℤ → ℤ → α) : α :=
  strictInt (fdivU (iadd (imul rf.mc qx19) (imul rf.mss qy19)) rf.den) fun rx =>
    strictInt (fdivU (iadd (imul rf.ms qx19) (imul rf.mcs qy19)) rf.den) fun ry =>
      cont rx ry

private theorem rot_num_fx (ct st c2 s2 qx qy : ℤ) :
    (ct * c2 - st * s2) * qx + -(st * c2 + ct * s2) * qy =
    ct * (c2 * qx - s2 * qy) - st * (s2 * qx + c2 * qy) := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_add,
    Int.neg_mul, Int.mul_neg, Int.mul_assoc]; ac_rfl

private theorem rot_num_fy (ct st c2 s2 qx qy : ℤ) :
    (st * c2 + ct * s2) * qx + (ct * c2 - st * s2) * qy =
    st * (c2 * qx - s2 * qy) + ct * (s2 * qx + c2 * qy) := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.neg_mul, Int.mul_neg, Int.mul_assoc]; ac_rfl

private theorem rot_num_tx (ct st c2 s2 qx qy : ℤ) :
    (ct * c2 - st * s2) * qx + (st * c2 + ct * s2) * qy =
    ct * (c2 * qx - s2 * -qy) - st * (s2 * qx + c2 * -qy) := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_add,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc]; ac_rfl

private theorem rot_num_ty (ct st c2 s2 qx qy : ℤ) :
    (st * c2 + ct * s2) * qx + -(ct * c2 - st * s2) * qy =
    st * (c2 * qx - s2 * -qy) + ct * (s2 * qx + c2 * -qy) := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_add,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc]; ac_rfl

private theorem withRotFrame_eq {α : Type} (rt : RotTick) (c2 s2 : ℤ) (flipNeg : Bool)
    (qx19 qy19 : ℤ) (cont : ℤ → ℤ → α) :
    withRotFrame (mkRotFrame rt c2 s2 flipNeg) qx19 qy19 cont =
      withRotVecAt rt c2 s2 flipNeg qx19 qy19 cont := by
  unfold withRotFrame mkRotFrame withMkRotFrame withRotVecAt
  have hmul : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  have hadd : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have hsub : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
  have hneg : ∀ a : ℤ, Int.neg a = -a := fun _ => rfl
  cases flipNeg <;>
    simp only [strictInt_eq, withStrictInt_eq, id_eq, ↓reduceIte, Bool.false_eq_true,
      fdivU_eq, iadd_eq, isub_eq, imul_eq, ineg_eq, hmul, hadd, hsub, hneg]
  · rw [rot_num_fx, rot_num_fy]
  · rw [rot_num_tx, rot_num_ty]

def withModeSpecU {α : Type} (mode : Nat) (k : ℤ → ℤ → Bool → α) : α :=
  if Nat.ble mode 5 then
    if Nat.ble mode 2 then
      if Nat.beq mode 0 then k z19 zs3 false
      else if Nat.beq mode 1 then k zn2_19 z0 true
      else k z2_19 z0 true
    else
      if Nat.beq mode 3 then k zn2_19 z0 false
      else if Nat.beq mode 4 then k z19 zs3 true
      else k zn19 zns3 false
  else
    if Nat.ble mode 8 then
      if Nat.beq mode 6 then k zn19 zns3 true
      else if Nat.beq mode 7 then k zn19 zs3 false
      else k zn19 zs3 true
    else
      if Nat.beq mode 9 then k z2_19 z0 false
      else if Nat.beq mode 10 then k z19 zns3 false
      else k z19 zns3 true

private theorem withModeSpecU_eq {α : Type} (mode : Nat) (k : ℤ → ℤ → Bool → α) :
    withModeSpecU mode k =
      let (j, fn) := modeSpec (fin12N mode)
      k (cos2F j) (sin2F j) fn := by
  match mode with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl

def withModeHex {α : Type} (mode : Nat) (hrX hrY : HexRow)
    (k : ℤ → ℤ → Bool → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → α) : α :=
  if Nat.ble mode 5 then
    if Nat.ble mode 2 then
      if Nat.beq mode 0 then k z19 zs3 false hrX.r1 hrX.r3 hrX.r5 hrY.r1 hrY.r3 hrY.r5
      else if Nat.beq mode 1 then k zn2_19 z0 true hrX.r3 hrX.r1 hrX.r5 hrY.r3 hrY.r1 hrY.r5
      else k z2_19 z0 true hrX.r0 hrX.r4 hrX.r2 hrY.r0 hrY.r4 hrY.r2
    else
      if Nat.beq mode 3 then k zn2_19 z0 false hrX.r3 hrX.r5 hrX.r1 hrY.r3 hrY.r5 hrY.r1
      else if Nat.beq mode 4 then k z19 zs3 true hrX.r1 hrX.r5 hrX.r3 hrY.r1 hrY.r5 hrY.r3
      else k zn19 zns3 false hrX.r4 hrX.r0 hrX.r2 hrY.r4 hrY.r0 hrY.r2
  else
    if Nat.ble mode 8 then
      if Nat.beq mode 6 then k zn19 zns3 true hrX.r4 hrX.r2 hrX.r0 hrY.r4 hrY.r2 hrY.r0
      else if Nat.beq mode 7 then k zn19 zs3 false hrX.r2 hrX.r4 hrX.r0 hrY.r2 hrY.r4 hrY.r0
      else k zn19 zs3 true hrX.r2 hrX.r0 hrX.r4 hrY.r2 hrY.r0 hrY.r4
    else
      if Nat.beq mode 9 then k z2_19 z0 false hrX.r0 hrX.r2 hrX.r4 hrY.r0 hrY.r2 hrY.r4
      else if Nat.beq mode 10 then k z19 zns3 false hrX.r5 hrX.r1 hrX.r3 hrY.r5 hrY.r1 hrY.r3
      else k z19 zns3 true hrX.r5 hrX.r3 hrX.r1 hrY.r5 hrY.r3 hrY.r1

private theorem withModeHex_ge11 {α : Type} (n : Nat) (hrX hrY : HexRow)
    (k : ℤ → ℤ → Bool → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → α) :
    withModeHex (n + 11) hrX hrY k = k z19 zns3 true hrX.r5 hrX.r3 hrX.r1 hrY.r5 hrY.r3 hrY.r1 := rfl

private theorem fin12N_ge11 (n : Nat) : fin12N (n + 11) = ⟨11, by decide⟩ := rfl

private theorem withModeHex_eq {α : Type} (mode : Nat) (hrX hrY : HexRow)
    (k : ℤ → ℤ → Bool → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → α) :
    withModeHex mode hrX hrY k =
      let (j, fn) := modeSpec (fin12N mode)
      let j2 := nextJ2 j fn; let j4 := nextJ4 j fn
      k (cos2F j) (sin2F j) fn
        (hexGetF hrX j) (hexGetF hrX j2) (hexGetF hrX j4)
        (hexGetF hrY j) (hexGetF hrY j2) (hexGetF hrY j4) := by
  match mode with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl
  | n + 11 => rw [withModeHex_ge11, fin12N_ge11]; rfl

def mismLoU (hr : HexRow) : ℤ := iadd (iadd hr.r0.1 hr.r2.1) hr.r4.1
def mismHiU (hr : HexRow) : ℤ := iadd (iadd hr.r0.2 hr.r2.2) hr.r4.2

private theorem mismLoU_eq (hr : HexRow) : mismLoU hr = mismLoF hr := by
  unfold mismLoU mismLoF; simp only [iadd_eq]

private theorem mismHiU_eq (hr : HexRow) : mismHiU hr = mismHiF hr := by
  unfold mismHiU mismHiF; simp only [iadd_eq]

/-! ## Ultra Side, Cell, Leaf, and Tree Verifiers -/

def verifyUltraSides (eps : EndPts8) (cp : ConePool)
    (rfX rfY : RotFrame) (negTwoTol : ℤ)
    (fx0 fx1 fx2 fy0 fy1 fy2 : ℤ × ℤ) :
    List SideChoices → List FastSideCert → List PrevSide → Option (List PrevSide)
  | [], [], _ => some []
  | sc :: scs, .full ch sh wx wy :: fscs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    let qs := sideGetN sc ch
    let shift := selectShiftU qs sh
    if ilt shift zShiftLo || ilt zShiftHi shift then none
    else
      withRotFrame rfX qs.qx19 qs.qy19 fun vx1 vx2 =>
      match evalUltraSup eps cp vx1 vx2 wx with
      | none => none
      | some ux =>
        let ex := evalExcessUltra qs sh shift fx0 fx1 fx2 ux
        if !(ilt ex negTwoTol) then none
        else
          withRotFrame rfY qs.qx19 qs.qy19 fun vy1 vy2 =>
          match evalUltraSup eps cp vy1 vy2 wy with
          | none => none
          | some uy =>
            strictInt (evalExcessUltra qs sh shift fy0 fy1 fy2 uy) fun ey =>
              if !(ilt ey negTwoTol) then none
              else match verifyUltraSides eps cp rfX rfY negTwoTol fx0 fx1 fx2 fy0 fy1 fy2 scs fscs pTail with
                | none => none
                | some restPs => some (⟨ch, sh, wy, ey⟩ :: restPs)
  | sc :: scs, .sameY wy :: fscs, ps :: pTail =>
    if !(ilt ps.excessY negTwoTol) then none
    else
      let ch := ps.choice
      let sh := ps.shiftId
      let qs := sideGetN sc ch
      let shift := selectShiftU qs sh
      withRotFrame rfY qs.qx19 qs.qy19 fun vy1 vy2 =>
      match evalUltraSup eps cp vy1 vy2 wy with
      | none => none
      | some uy =>
        strictInt (evalExcessUltra qs sh shift fy0 fy1 fy2 uy) fun ey =>
          if !(ilt ey negTwoTol) then none
          else match verifyUltraSides eps cp rfX rfY negTwoTol fx0 fx1 fx2 fy0 fy1 fy2 scs fscs pTail with
            | none => none
            | some restPs => some (⟨ch, sh, wy, ey⟩ :: restPs)
  | _, _, _ => none

private def mkRotTick (t : ℤ) : RotTick := withRotTick t id

private theorem withRotTick_mk {α : Type} (t : ℤ) (f : RotTick → α) :
    withRotTick t f = f (mkRotTick t) := by
  unfold mkRotTick withRotTick; simp only [withStrictInt_eq]; rfl

private def mkRotVecAt (rt : RotTick) (c2 s2 : ℤ) (fn : Bool) (qx qy : ℤ) : ℤ × ℤ :=
  withRotVecAt rt c2 s2 fn qx qy Prod.mk

private theorem withRotVecAt_mk {α : Type} (rt : RotTick) (c2 s2 : ℤ) (fn : Bool) (qx qy : ℤ)
    (f : ℤ → ℤ → α) :
    withRotVecAt rt c2 s2 fn qx qy f =
      f (mkRotVecAt rt c2 s2 fn qx qy).1 (mkRotVecAt rt c2 s2 fn qx qy).2 := by
  unfold mkRotVecAt withRotVecAt; simp only [withStrictInt_eq]

private theorem verifyUltraSides_eq (eps : EndPts8) (ct : PTree ConeVal)
    (rtX rtY : RotTick) (negTwoTol c2 s2 : ℤ) (flipNeg : Bool)
    (fx0 fx1 fx2 fy0 fy1 fy2 : ℤ × ℤ) :
    ∀ (scs : List SideChoices) (fscs : List FastSideCert) (prev : List PrevSide),
      verifyUltraSides eps (mkConePool ct) (mkRotFrame rtX c2 s2 flipNeg) (mkRotFrame rtY c2 s2 flipNeg)
        negTwoTol fx0 fx1 fx2 fy0 fy1 fy2 scs fscs prev =
      verifyFastSides eps ct rtX rtY negTwoTol c2 s2 flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs fscs prev
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | sc :: scs, .full ch sh wx wy :: fscs, prev => by
    dsimp only [verifyUltraSides, verifyFastSides]
    rw [selectShiftU_eq]
    cases (ilt (selectShiftN (sideGetN sc ch) sh) zShiftLo || ilt zShiftHi (selectShiftN (sideGetN sc ch) sh))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [withRotFrame_eq]
      rw [withRotVecAt_mk, withRotVecAt_mk, evalUltraSup_eq]
      cases evalFastSup eps ct _ _ wx with
      | none => rfl
      | some ux =>
        dsimp only
        rw [evalExcessUltra_eq]
        cases !(ilt (evalExcessFast (sideGetN sc ch) sh (selectShiftN (sideGetN sc ch) sh) fx0 fx1 fx2 ux) negTwoTol)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [withRotFrame_eq, withRotVecAt_mk, withRotVecAt_mk, evalUltraSup_eq]
          cases evalFastSup eps ct _ _ wy with
          | none => rfl
          | some uy =>
            dsimp only
            rw [strictInt_eq, withStrictInt_eq, evalExcessUltra_eq,
                verifyUltraSides_eq eps ct rtX rtY negTwoTol c2 s2 flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs fscs _]; rfl
        · rfl
    · rfl
  | sc :: scs, .sameY wy :: fscs, [] => rfl
  | sc :: scs, .sameY wy :: fscs, ps :: pTail => by
    dsimp only [verifyUltraSides, verifyFastSides]
    cases !(ilt ps.excessY negTwoTol)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [selectShiftU_eq]

      rw [withRotFrame_eq, withRotVecAt_mk, withRotVecAt_mk, evalUltraSup_eq]
      cases evalFastSup eps ct _ _ wy with
      | none => rfl
      | some uy =>
        dsimp only
        rw [strictInt_eq, withStrictInt_eq, evalExcessUltra_eq,
            verifyUltraSides_eq eps ct rtX rtY negTwoTol c2 s2 flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs fscs pTail]; rfl
    · rfl

def evalUltraSidesStep (eps : EndPts8) (st : List SideChoices) (cp : ConePool)
    (rtX : RotTick) (rfY : RotFrame) (n2t c2 s2 : ℤ) (fn : Bool)
    (fx0 fx1 fx2 fy0 fy1 fy2 : ℤ × ℤ) (mode : Nat) (fscs : List FastSideCert)
    (prevState : Option (Nat × RotFrame × List PrevSide)) : Option (List PrevSide) :=
  match prevState with
  | some (pm, rfPrev, ps) =>
    if Nat.beq pm mode then
      verifyUltraSides eps cp rfPrev rfY n2t fx0 fx1 fx2 fy0 fy1 fy2 st fscs ps
    else
      withMkRotFrame rtX c2 s2 fn fun rfX =>
        verifyUltraSides eps cp rfX rfY n2t fx0 fx1 fx2 fy0 fy1 fy2 st fscs []
  | none =>
    withMkRotFrame rtX c2 s2 fn fun rfX =>
      verifyUltraSides eps cp rfX rfY n2t fx0 fx1 fx2 fy0 fy1 fy2 st fscs []

def verifyUltraCells (eps : EndPts8) (st : List SideChoices) (cp : ConePool)
    (startPos : Bool) (x : ℤ) (rtX : RotTick) (hrX : HexRow)
    (prevState : Option (Nat × RotFrame × List PrevSide)) : List FastCell → Bool
  | [] => false
  | [cell] =>
    match cell with
    | .noRoot y w0 w1 w2 w3 w4 w5 =>
      let dx := isub y x
      if ile y x || ilt z512 dx then false
      else
        withRotTickU y fun rtY =>
        match evalUltraHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let endOk := if startPos then ilt (mismHiU hrY) z0 else ilt z0 (mismLoU hrY)
          if !endOk then false
          else
            strictInt (cdivU (imul zS (imul dx dx)) zT2) fun tol =>
              ilt tol (imin (mismLoU hrX) (mismLoU hrY)) ||
              ilt (imax (mismHiU hrX) (mismHiU hrY)) (ineg tol)
    | .placed y w0 w1 w2 w3 w4 w5 mode fscs =>
      let dx := isub y x
      if ile y x || ilt z512 dx then false
      else
        withRotTickU y fun rtY =>
        match evalUltraHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let endOk := if startPos then ilt (mismHiU hrY) z0 else ilt z0 (mismLoU hrY)
          if !endOk then false
          else
            withModeHex mode hrX hrY fun c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 =>
            withMkRotFrame rtY c2 s2 fn fun rfY =>
            strictInt (cdivU (imul zS (imul dx dx)) zT2) fun tol =>
            strictInt (ineg (imul z2 tol)) fun n2t =>
              (evalUltraSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 mode fscs prevState).isSome
  | cell :: next :: rest =>
    match cell with
    | .noRoot y w0 w1 w2 w3 w4 w5 =>
      let dx := isub y x
      if ile y x || ilt z512 dx then false
      else
        withRotTickU y fun rtY =>
        match evalUltraHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let ok := strictInt (cdivU (imul zS (imul dx dx)) zT2) fun tol =>
            ilt tol (imin (mismLoU hrX) (mismLoU hrY)) ||
            ilt (imax (mismHiU hrX) (mismHiU hrY)) (ineg tol)
          ok && verifyUltraCells eps st cp startPos y rtY hrY none (next :: rest)
    | .placed y w0 w1 w2 w3 w4 w5 mode fscs =>
      let dx := isub y x
      if ile y x || ilt z512 dx then false
      else
        withRotTickU y fun rtY =>
        match evalUltraHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          withModeHex mode hrX hrY fun c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 =>
          withMkRotFrame rtY c2 s2 fn fun rfY =>
          let res? :=
            strictInt (cdivU (imul zS (imul dx dx)) zT2) fun tol =>
            strictInt (ineg (imul z2 tol)) fun n2t =>
              evalUltraSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 mode fscs prevState
          match res? with
          | none => false
          | some nextPs =>
            verifyUltraCells eps st cp startPos y rtY hrY (some (mode, rfY, nextPs)) (next :: rest)

private def UltraPrevMatch (rtX : RotTick) :
    Option (Nat × RotFrame × List PrevSide) → Option (Nat × List PrevSide) → Prop
  | none, none => True
  | some (pm, rf, ps), some (pm', ps') =>
    pm = pm' ∧ ps = ps' ∧
    let (j, fn) := modeSpec (fin12N pm)
    rf = mkRotFrame rtX (cos2F j) (sin2F j) fn
  | _, _ => False

private def fastPrevList (mode : Nat) : Option (Nat × List PrevSide) → List PrevSide
  | some (pm, ps) => if Nat.beq pm mode then ps else []
  | none => []

private theorem evalUltraSidesStep_eq (eps : EndPts8) (st : List SideChoices) (ct : PTree ConeVal)
    (rtX rtY : RotTick) (n2t : ℤ) (mode : Nat) (j : Fin 6) (fn : Bool)
    (hms : modeSpec (fin12N mode) = (j, fn))
    (fx0 fx1 fx2 fy0 fy1 fy2 : ℤ × ℤ) (fscs : List FastSideCert)
    (uPrev : Option (Nat × RotFrame × List PrevSide))
    (fPrev : Option (Nat × List PrevSide)) :
    UltraPrevMatch rtX uPrev fPrev →
    evalUltraSidesStep eps st (mkConePool ct) rtX (mkRotFrame rtY (cos2F j) (sin2F j) fn)
      n2t (cos2F j) (sin2F j) fn fx0 fx1 fx2 fy0 fy1 fy2 mode fscs uPrev =
    verifyFastSides eps ct rtX rtY n2t (cos2F j) (sin2F j) fn fx0 fx1 fx2 fy0 fy1 fy2 st fscs
      (fastPrevList mode fPrev) := by
  intro hmatch
  cases uPrev with
  | none =>
    cases fPrev with
    | none =>
      dsimp only [evalUltraSidesStep, fastPrevList]
      rw [withMkRotFrame_eq, verifyUltraSides_eq]
    | some _ => simp [UltraPrevMatch] at hmatch
  | some up =>
    rcases up with ⟨pm, rfPrev, ps⟩
    cases fPrev with
    | none => simp [UltraPrevMatch] at hmatch
    | some fp =>
      rcases fp with ⟨pm', ps'⟩
      rcases hmatch with ⟨hpm, hps, hrf⟩
      subst hpm; subst hps
      dsimp only [evalUltraSidesStep, fastPrevList]
      cases hbeq : Nat.beq pm mode
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [withMkRotFrame_eq, verifyUltraSides_eq]
      · have hmEq : pm = mode := (Nat.beq_eq_true_eq pm mode).mp hbeq
        subst hmEq
        rw [hms] at hrf
        simp only [↓reduceIte]
        rw [hrf, verifyUltraSides_eq]

private theorem if_else_eq {β : Type} (c : Bool) (t e1 e2 : β) (h : e1 = e2) :
    (if c then t else e1) = (if c then t else e2) := by
  cases c
  · exact h
  · rfl

private theorem and_left_eq (a : Bool) {b1 b2 : Bool} (h : b1 = b2) :
    (a && b1) = (a && b2) := by
  rw [h]

private theorem verifyUltraCells_eq (eps : EndPts8) (st : List SideChoices) (ct : PTree ConeVal)
    (startPos : Bool) :
    ∀ (cells : List FastCell) (x : ℤ) (rtX : RotTick) (hrX : HexRow)
      (uPrev : Option (Nat × RotFrame × List PrevSide))
      (fPrev : Option (Nat × List PrevSide)),
      UltraPrevMatch rtX uPrev fPrev →
      verifyUltraCells eps st (mkConePool ct) startPos x rtX hrX uPrev cells =
      verifyFastCells eps st ct startPos x rtX hrX fPrev cells
  | [], _, _, _, _, _, _ => rfl
  | [cell], x, rtX, hrX, uPrev, fPrev, hmatch => by
    cases cell with
    | noRoot y w0 w1 w2 w3 w4 w5 =>
      dsimp only [verifyUltraCells, verifyFastCells]
      rw [isub_eq]
      apply if_else_eq
      rw [withRotTickU_eq, withRotTick_mk, withRotTick_mk, evalUltraHexRowAt_eq]
      suffices h : ∀ (o : Option HexRow),
          (match o with
           | none => false
           | some hrY =>
             if !(if startPos then ilt (mismHiU hrY) z0 else ilt z0 (mismLoU hrY)) then false
             else strictInt (cdivU (imul zS (imul (Int.sub y x) (Int.sub y x))) zT2) fun tol =>
               ilt tol (imin (mismLoU hrX) (mismLoU hrY)) || ilt (imax (mismHiU hrX) (mismHiU hrY)) (ineg tol)) =
          (match o with
           | none => false
           | some hrY =>
             if !(if startPos then ilt (mismHiF hrY) z0 else ilt z0 (mismLoF hrY)) then false
             else withStrictInt (cdiv (Int.mul zS (Int.mul (Int.sub y x) (Int.sub y x))) zT2) fun tol =>
               ilt tol (imin (mismLoF hrX) (mismLoF hrY)) || ilt (imax (mismHiF hrX) (mismHiF hrY)) (Int.neg tol)) from
        h (evalFastHexRowAt eps ct (mkRotTick y) w0 w1 w2 w3 w4 w5)
      intro o; cases o with
      | none => rfl
      | some hrY =>
        dsimp only
        rw [mismLoU_eq, mismHiU_eq]
        apply if_else_eq
        rw [strictInt_eq, withStrictInt_eq]
        simp only [mismLoU_eq, mismHiU_eq, cdivU_eq, imul_eq, ineg_eq]
    | placed y w0 w1 w2 w3 w4 w5 mode fscs =>
      dsimp only [verifyUltraCells, verifyFastCells]
      rw [isub_eq]
      apply if_else_eq
      rw [withRotTickU_eq, withRotTick_mk, withRotTick_mk, evalUltraHexRowAt_eq]
      suffices h : ∀ (o : Option HexRow),
          (match o with
           | none => false
           | some hrY =>
             if !(if startPos then ilt (mismHiU hrY) z0 else ilt z0 (mismLoU hrY)) then false
             else
               withModeHex mode hrX hrY fun c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 =>
               withMkRotFrame (mkRotTick y) c2 s2 fn fun rfY =>
               strictInt (cdivU (imul zS (imul (Int.sub y x) (Int.sub y x))) zT2) fun tol =>
               strictInt (ineg (imul z2 tol)) fun n2t =>
                 (evalUltraSidesStep eps st (mkConePool ct) rtX rfY n2t c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 mode fscs uPrev).isSome) =
          (match o with
           | none => false
           | some hrY =>
             if !(if startPos then ilt (mismHiF hrY) z0 else ilt z0 (mismLoF hrY)) then false
             else
               let (j, fn) := modeSpec (fin12N mode)
               let j2 := nextJ2 j fn; let j4 := nextJ4 j fn
               let pList := match fPrev with | some (pm, ps) => if Nat.beq pm mode then ps else [] | none => []
               withStrictInt (cdiv (Int.mul zS (Int.mul (Int.sub y x) (Int.sub y x))) zT2) fun tol =>
               withStrictInt (Int.neg (Int.mul z2 tol)) fun n2t =>
                 (verifyFastSides eps ct rtX (mkRotTick y) n2t (cos2F j) (sin2F j) fn
                   (hexGetF hrX j) (hexGetF hrX j2) (hexGetF hrX j4)
                   (hexGetF hrY j) (hexGetF hrY j2) (hexGetF hrY j4) st fscs pList).isSome) from
        h (evalFastHexRowAt eps ct (mkRotTick y) w0 w1 w2 w3 w4 w5)
      intro o; cases o with
      | none => rfl
      | some hrY =>
        dsimp only
        rw [mismLoU_eq, mismHiU_eq]
        apply if_else_eq
        rw [withModeHex_eq]
        dsimp only
        rw [withMkRotFrame_eq, strictInt_eq, strictInt_eq, withStrictInt_eq, withStrictInt_eq]
        simp only [cdivU_eq, imul_eq, ineg_eq]
        rw [evalUltraSidesStep_eq eps st ct rtX (mkRotTick y) _
          mode (modeSpec (fin12N mode)).1 (modeSpec (fin12N mode)).2 rfl
          _ _ _ _ _ _ fscs uPrev fPrev hmatch]; rfl
  | cell :: next :: rest, x, rtX, hrX, uPrev, fPrev, hmatch => by
    cases cell with
    | noRoot y w0 w1 w2 w3 w4 w5 =>
      dsimp only [verifyUltraCells, verifyFastCells]
      rw [isub_eq]
      apply if_else_eq
      rw [withRotTickU_eq, withRotTick_mk, withRotTick_mk, evalUltraHexRowAt_eq]
      have ih : ∀ (hrY : HexRow),
          verifyUltraCells eps st (mkConePool ct) startPos y (mkRotTick y) hrY none (next :: rest) =
          verifyFastCells eps st ct startPos y (mkRotTick y) hrY none (next :: rest) :=
        fun hrY => verifyUltraCells_eq eps st ct startPos (next :: rest) y (mkRotTick y) hrY none none trivial
      suffices h : ∀ (o : Option HexRow),
          (match o with
           | none => false
           | some hrY =>
             (strictInt (cdivU (imul zS (imul (Int.sub y x) (Int.sub y x))) zT2) fun tol =>
               ilt tol (imin (mismLoU hrX) (mismLoU hrY)) || ilt (imax (mismHiU hrX) (mismHiU hrY)) (ineg tol)) &&
             verifyUltraCells eps st (mkConePool ct) startPos y (mkRotTick y) hrY none (next :: rest)) =
          (match o with
           | none => false
           | some hrY =>
             (withStrictInt (cdiv (Int.mul zS (Int.mul (Int.sub y x) (Int.sub y x))) zT2) fun tol =>
               ilt tol (imin (mismLoF hrX) (mismLoF hrY)) || ilt (imax (mismHiF hrX) (mismHiF hrY)) (Int.neg tol)) &&
             verifyFastCells eps st ct startPos y (mkRotTick y) hrY none (next :: rest)) from
        h (evalFastHexRowAt eps ct (mkRotTick y) w0 w1 w2 w3 w4 w5)
      intro o; cases o with
      | none => rfl
      | some hrY =>
        dsimp only
        rw [ih hrY, strictInt_eq, withStrictInt_eq]
        simp only [mismLoU_eq, mismHiU_eq, cdivU_eq, imul_eq, ineg_eq]
    | placed y w0 w1 w2 w3 w4 w5 mode fscs =>
      dsimp only [verifyUltraCells, verifyFastCells]
      rw [isub_eq]
      apply if_else_eq
      rw [withRotTickU_eq, withRotTick_mk, withRotTick_mk, evalUltraHexRowAt_eq]
      have ih : ∀ (hrY : HexRow) (nextPs : List PrevSide),
          verifyUltraCells eps st (mkConePool ct) startPos y (mkRotTick y) hrY
            (some (mode, mkRotFrame (mkRotTick y) (cos2F (modeSpec (fin12N mode)).1) (sin2F (modeSpec (fin12N mode)).1) (modeSpec (fin12N mode)).2, nextPs))
            (next :: rest) =
          verifyFastCells eps st ct startPos y (mkRotTick y) hrY (some (mode, nextPs)) (next :: rest) :=
        fun hrY nextPs => verifyUltraCells_eq eps st ct startPos (next :: rest) y (mkRotTick y) hrY
          (some (mode, mkRotFrame (mkRotTick y) (cos2F (modeSpec (fin12N mode)).1) (sin2F (modeSpec (fin12N mode)).1) (modeSpec (fin12N mode)).2, nextPs))
          (some (mode, nextPs)) ⟨rfl, rfl, rfl⟩
      suffices h : ∀ (o : Option HexRow),
          (match o with
           | none => false
           | some hrY =>
             withModeHex mode hrX hrY fun c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 =>
             withMkRotFrame (mkRotTick y) c2 s2 fn fun rfY =>
             match strictInt (cdivU (imul zS (imul (Int.sub y x) (Int.sub y x))) zT2) fun tol =>
                   strictInt (ineg (imul z2 tol)) fun n2t =>
                     evalUltraSidesStep eps st (mkConePool ct) rtX rfY n2t c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 mode fscs uPrev with
             | none => false
             | some nextPs => verifyUltraCells eps st (mkConePool ct) startPos y (mkRotTick y) hrY (some (mode, rfY, nextPs)) (next :: rest)) =
          (match o with
           | none => false
           | some hrY =>
             let (j, fn) := modeSpec (fin12N mode)
             let j2 := nextJ2 j fn; let j4 := nextJ4 j fn
             let pList := match fPrev with | some (pm, ps) => if Nat.beq pm mode then ps else [] | none => []
             match withStrictInt (cdiv (Int.mul zS (Int.mul (Int.sub y x) (Int.sub y x))) zT2) fun tol =>
                   withStrictInt (Int.neg (Int.mul z2 tol)) fun n2t =>
                     verifyFastSides eps ct rtX (mkRotTick y) n2t (cos2F j) (sin2F j) fn
                       (hexGetF hrX j) (hexGetF hrX j2) (hexGetF hrX j4)
                       (hexGetF hrY j) (hexGetF hrY j2) (hexGetF hrY j4) st fscs pList with
             | none => false
             | some nextPs => verifyFastCells eps st ct startPos y (mkRotTick y) hrY (some (mode, nextPs)) (next :: rest)) from
        h (evalFastHexRowAt eps ct (mkRotTick y) w0 w1 w2 w3 w4 w5)
      intro o; cases o with
      | none => rfl
      | some hrY =>
        dsimp only
        rw [withModeHex_eq]
        dsimp only
        rw [withMkRotFrame_eq, strictInt_eq, strictInt_eq, withStrictInt_eq, withStrictInt_eq]
        simp only [cdivU_eq, imul_eq, ineg_eq]
        rw [evalUltraSidesStep_eq eps st ct rtX (mkRotTick y) _
          mode (modeSpec (fin12N mode)).1 (modeSpec (fin12N mode)).2 rfl
          _ _ _ _ _ _ fscs uPrev fPrev hmatch]
        suffices h2 : ∀ (os : Option (List PrevSide)),
            (match os with
             | none => false
             | some nextPs => verifyUltraCells eps st (mkConePool ct) startPos y (mkRotTick y) hrY
               (some (mode, mkRotFrame (mkRotTick y) (cos2F (modeSpec (fin12N mode)).1) (sin2F (modeSpec (fin12N mode)).1) (modeSpec (fin12N mode)).2, nextPs))
               (next :: rest)) =
            (match os with
             | none => false
             | some nextPs => verifyFastCells eps st ct startPos y (mkRotTick y) hrY (some (mode, nextPs)) (next :: rest)) from
          h2 _
        intro os; cases os with
        | none => rfl
        | some nextPs => exact ih hrY nextPs

def verifyUltraFixed (eps : EndPts8) (cp : ConePool) (rf0 : RotFrame) :
    List SideChoices → List Nat → Bool
  | [], [] => true
  | sc :: scs, wId :: wIds =>
    let qs := sc.ch0
    withRotFrame rf0 qs.qx19 qs.qy19 fun vx vy =>
    match evalUltraSup eps cp vx vy wId with
    | none => false
    | some uVal => ile uVal qs.offLo && verifyUltraFixed eps cp rf0 scs wIds
  | _, _ => false

private theorem verifyUltraFixed_eq (eps : EndPts8) (ct : PTree ConeVal)
    (rt0 : RotTick) (c2 s2 : ℤ) (flipNeg : Bool) :
    ∀ (scs : List SideChoices) (wIds : List Nat),
      verifyUltraFixed eps (mkConePool ct) (mkRotFrame rt0 c2 s2 flipNeg) scs wIds =
      verifyFastFixed eps ct rt0 c2 s2 flipNeg scs wIds
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | sc :: scs, wId :: wIds => by
    dsimp only [verifyUltraFixed, verifyFastFixed]
    rw [withRotFrame_eq, withRotVecAt_mk, withRotVecAt_mk, evalUltraSup_eq]
    cases evalFastSup eps ct _ _ wId with
    | none => rfl
    | some uVal =>
      dsimp only
      rw [verifyUltraFixed_eq eps ct rt0 c2 s2 flipNeg scs wIds]

def verifyUltraLeaf (segs : SegsT) (st : List SideChoices) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (cert : FastLeaf) : Bool :=
  withEndPts8U segs b fun eps =>
    match cert with
    | .fixed srcs cones mode wits =>
      match buildSrcTreeU eps bp act srcs (nat_lit 0) .empty with
      | none => false
      | some stTree =>
        match buildConeTreeU stTree cones (nat_lit 0) .empty with
        | none => false
        | some ct =>
          let cp := mkConePool ct
          withModeSpecU mode fun c2 s2 fn =>
          withRotTickU z0 fun rt0 =>
          withMkRotFrame rt0 c2 s2 fn fun rf0 =>
            verifyUltraFixed eps cp rf0 st wits
    | .bracket srcs cones ts sp w0 w1 w2 w3 w4 w5 cells =>
      match buildSrcTreeU eps bp act srcs (nat_lit 0) .empty with
      | none => false
      | some stTree =>
        match buildConeTreeU stTree cones (nat_lit 0) .empty with
        | none => false
        | some ct =>
          let cp := mkConePool ct
          withRotTickU ts fun rtS =>
          match evalUltraHexRowAt eps cp rtS w0 w1 w2 w3 w4 w5 with
          | none => false
          | some hrS =>
            let sOk := if sp then ilt z0 (mismLoU hrS) else ilt (mismHiU hrS) z0
            sOk && verifyUltraCells eps st cp sp ts rtS hrS none cells

private theorem verifyUltraLeaf_eq (segs : SegsT) (st : List SideChoices)
    (bp act : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (cert : FastLeaf) :
    verifyUltraLeaf segs st bp act b cert = verifyFastLeaf segs st bp act b cert := by
  have hep : ∀ {α : Type} (f : EndPts8 → α), withEndPts8 segs b f = f (mkEndPts8 segs b) := by
    intro α f; unfold mkEndPts8 withEndPts8 withSegEP; simp only [withStrictInt_eq]; rfl
  unfold verifyUltraLeaf verifyFastLeaf
  rw [withEndPts8U_eq, hep, hep]
  cases cert with
  | fixed srcs cones mode wits =>
    dsimp only
    rw [buildSrcTreeU_eq]
    have h0 : (nat_lit 0) = 0 := rfl; rw [h0]
    cases buildSrcTree (mkEndPts8 segs b) bp act srcs 0 .empty with
    | none => rfl
    | some stTree =>
      dsimp only
      rw [buildConeTreeU_eq]
      rw [h0]
      cases buildConeTree stTree cones 0 .empty with
      | none => rfl
      | some ct =>
        dsimp only
        rw [withModeSpecU_eq]
        dsimp only
        rw [withRotTickU_eq, withRotTick_mk, withRotTick_mk, withMkRotFrame_eq, verifyUltraFixed_eq]
  | bracket srcs cones ts sp w0 w1 w2 w3 w4 w5 cells =>
    dsimp only
    rw [buildSrcTreeU_eq]
    have h0 : (nat_lit 0) = 0 := rfl; rw [h0]
    cases buildSrcTree (mkEndPts8 segs b) bp act srcs 0 .empty with
    | none => rfl
    | some stTree =>
      dsimp only
      rw [buildConeTreeU_eq]
      rw [h0]
      cases buildConeTree stTree cones 0 .empty with
      | none => rfl
      | some ct =>
        dsimp only
        rw [withRotTickU_eq, withRotTick_mk, withRotTick_mk, evalUltraHexRowAt_eq]
        cases evalFastHexRowAt (mkEndPts8 segs b) ct (mkRotTick ts) w0 w1 w2 w3 w4 w5 with
        | none => rfl
        | some hrS =>
          dsimp only
          rw [mismLoU_eq, mismHiU_eq,
              verifyUltraCells_eq (mkEndPts8 segs b) st ct sp cells ts (mkRotTick ts) hrS none none trivial]

def verifyUltraNode (useSym : Bool) (segs : SegsT) (st : List SideChoices) (bp : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat) : FastNode → Bool
  | .empty steps =>
    (evalContractSymFast useSym segs bp act b steps).isNone
  | .leaf steps cert =>
    match evalContractSymFast useSym segs bp act b steps with
    | none => true
    | some b' => verifyUltraLeaf segs st bp act b' cert
  | .splitVar steps j left right =>
    match evalContractSymFast useSym segs bp act b steps with
    | none => true
    | some b' =>
      let iv := b'.getN j
      strictInt (fdivU (iadd iv.1 iv.2) z2) fun mid =>
        ilt iv.1 mid && ilt mid iv.2 &&
        b'.withSetU j iv.1 mid (fun bL => verifyUltraNode useSym segs st bp bL act actLen left) &&
        b'.withSetU j mid iv.2 (fun bR => verifyUltraNode useSym segs st bp bR act actLen right)
  | .splitPlane steps ux uy N M left right =>
    match evalContractSymFast useSym segs bp act b steps with
    | none => true
    | some b' =>
      let lim := imul zS N
      Nat.ble actLen 4000 &&
      ile z0 N && ile (iadd (imul ux ux) (imul uy uy)) (imul N N) &&
      ilt z0 M && ilt M lim &&
      strictInt (isub lim M) fun mr =>
        verifyUltraNode useSym segs st bp b' (ptreeInsertU act actLen (ux, uy, M)) (Nat.succ actLen) left &&
        verifyUltraNode useSym segs st bp b' (ptreeInsertU act actLen (ineg ux, ineg uy, mr)) (Nat.succ actLen) right

theorem verifyUltraNode_eq (useSym : Bool) (segs : SegsT) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) :
    ∀ (fn : FastNode) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat),
      verifyUltraNode useSym segs st bp b act actLen fn =
      verifyFastNode useSym segs st bp b act actLen fn
  | .empty steps, b, act, _ => rfl
  | .leaf steps cert, b, act, _ => by
    dsimp only [verifyUltraNode, verifyFastNode]
    cases evalContractSymFast useSym segs bp act b steps with
    | none => rfl
    | some b' => dsimp only; exact verifyUltraLeaf_eq segs st bp act b' cert
  | .splitVar steps j left right, b, act, actLen => by
    dsimp only [verifyUltraNode, verifyFastNode]
    cases evalContractSymFast useSym segs bp act b steps with
    | none => rfl
    | some b' =>
      dsimp only
      rw [strictInt_eq, withStrictInt_eq]
      simp only [fdivU_eq, iadd_eq, BoxT.withSetU_eq]
      have hws : ∀ (lo hi : ℤ) (k : BoxT → Bool), b'.withSetN j lo hi k = k (b'.setN j lo hi) := by
        intro lo hi k; unfold BoxT.setN BoxT.withSetN; simp only [withStrictInt_eq]; cases b'
        match j with
        | 0 | 1 | 2 | 3 | _ + 4 => rfl
      simp only [hws]
      rw [verifyUltraNode_eq useSym segs st bp left _ act actLen,
          verifyUltraNode_eq useSym segs st bp right _ act actLen]
  | .splitPlane steps ux uy N M left right, b, act, actLen => by
    dsimp only [verifyUltraNode, verifyFastNode]
    cases evalContractSymFast useSym segs bp act b steps with
    | none => rfl
    | some b' =>
      dsimp only
      rw [strictInt_eq, withStrictInt_eq]
      simp only [ptreeInsertU_eq, imul_eq, iadd_eq, isub_eq, ineg_eq]
      rw [verifyUltraNode_eq useSym segs st bp left b' _ (actLen + 1),
          verifyUltraNode_eq useSym segs st bp right b' _ (actLen + 1)]

def checkUltraSplitVar (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (steps : List FastRule) (j : Nat) (bL bR : BoxT) : Bool :=
  match evalContractSymFast useSym segs bp act b steps with
  | none => true
  | some b' =>
    let iv := b'.getN j
    strictInt (fdivU (iadd iv.1 iv.2) z2) fun mid =>
      ilt iv.1 mid && ilt mid iv.2 &&
      (b'.setU j iv.1 mid == bL) &&
      (b'.setU j mid iv.2 == bR)

theorem ultraNode_splitVar_cut
    {useSym : Bool} {segs : SegsT} {st : List SideChoices} {bp act : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {b bL bR : BoxT} {steps : List FastRule} {j : Nat}
    {left right : FastNode}
    (hL : verifyUltraNode useSym segs st bp bL act actLen left = true)
    (hR : verifyUltraNode useSym segs st bp bR act actLen right = true)
    (hStep : checkUltraSplitVar useSym segs bp act b steps j bL bR = true) :
    verifyUltraNode useSym segs st bp b act actLen (.splitVar steps j left right) = true := by
  unfold checkUltraSplitVar at hStep
  unfold verifyUltraNode
  cases hEv : evalContractSymFast useSym segs bp act b steps with
  | none => rfl
  | some b' =>
    rw [hEv] at hStep
    dsimp only at hStep ⊢
    rw [strictInt_eq] at hStep ⊢
    have hws : ∀ (lo hi : ℤ) (k : BoxT → Bool), b'.withSetU j lo hi k = k (b'.setU j lo hi) := by
      intro lo hi k; unfold BoxT.setU BoxT.withSetU; simp only [strictInt_eq]; cases b'
      match j with
      | 0 | 1 | 2 | 3 | _ + 4 => rfl
    rw [hws, hws]
    simp only [Bool.and_eq_true, beq_iff_eq] at hStep ⊢
    rcases hStep with ⟨⟨⟨h1, h2⟩, heL⟩, heR⟩
    rw [heL, heR]
    exact ⟨⟨⟨h1, h2⟩, hL⟩, hR⟩

def checkUltraSplitPlane (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (actLen : Nat) (b : BoxT) (steps : List FastRule) (ux uy N M : ℤ)
    (bMid : BoxT) (actL actR : PTree (ℤ × ℤ × ℤ)) : Bool :=
  match evalContractSymFast useSym segs bp act b steps with
  | none => true
  | some b' =>
    let lim := imul zS N
    Nat.ble actLen 4000 &&
    ile z0 N && ile (iadd (imul ux ux) (imul uy uy)) (imul N N) &&
    ilt z0 M && ilt M lim &&
    (b' == bMid) &&
    strictInt (isub lim M) fun mr =>
      (ptreeInsertU act actLen (ux, uy, M) == actL) &&
      (ptreeInsertU act actLen (ineg ux, ineg uy, mr) == actR)

theorem ultraNode_splitPlane_cut
    {useSym : Bool} {segs : SegsT} {st : List SideChoices} {bp act actL actR : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {b bMid : BoxT} {steps : List FastRule} {ux uy N M : ℤ}
    {left right : FastNode}
    (hL : verifyUltraNode useSym segs st bp bMid actL (actLen + 1) left = true)
    (hR : verifyUltraNode useSym segs st bp bMid actR (actLen + 1) right = true)
    (hStep : checkUltraSplitPlane useSym segs bp act actLen b steps ux uy N M bMid actL actR = true) :
    verifyUltraNode useSym segs st bp b act actLen (.splitPlane steps ux uy N M left right) = true := by
  unfold checkUltraSplitPlane at hStep
  unfold verifyUltraNode
  cases hEv : evalContractSymFast useSym segs bp act b steps with
  | none => rfl
  | some b' =>
    rw [hEv] at hStep
    dsimp only at hStep ⊢
    rw [strictInt_eq] at hStep ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hStep ⊢
    rcases hStep with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hb⟩, haL, haR⟩
    rw [hb, haL, haR]
    exact ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hL, hR⟩

theorem pairJobUltra_intro
    {ym qi : (ℚ × ℚ) × (ℚ × ℚ)} {sQi sYm : SegSpec} {useSym : Bool}
    {st : List SideChoices}
    {bp : PTree (ℤ × ℤ × ℤ)} {bpList : List (ℤ × ℤ × ℤ)}
    {fn : FastNode}
    (hQi : checkQiSeg qi sQi = true)
    (hYm : checkYmSeg ym sYm = true)
    (hOrd : checkSideTableOrd st = true)
    (hBp : bp = ptreeOfList bpList)
    (hLen : decide (bpList.length ≤ 4095) = true)
    (hTree : verifyUltraNode useSym (mkPairSegsT sQi sYm) st bp initBoxT .empty 0 fn = true) :
    verifyOnePairJob ym qi useSym (Array.mk bpList)
      (fun segs b act c => verifyPlacementLeaf segs st (Array.mk bpList) b act c)
      ⟨mkPairSegs sQi sYm, fn.toCertNode⟩ = true := by
  rw [verifyUltraNode_eq] at hTree
  exact pairJobFast_intro hQi hYm hOrd hBp hLen hTree

end TruthMines.LebesgueUniversalCovering
