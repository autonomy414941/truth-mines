import TruthMines.LebesgueUniversalCovering.UltraTreeCert

/-!
# Strict Call-By-Value Kernel Evaluator (`HyperTreeCert`)

Eliminates call-by-name `let` beta-duplication, struct-projection duplication, `@OfNat` constant
unfolding, and typeclass arithmetic in contraction rules inside Lean's C++ kernel WHNF reducer.
Proves `verifyHyperNode_eq : verifyHyperNode ... fn = verifyUltraNode ... fn`.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

/-! ## Raw `nat_lit` Constants (Zero `@OfNat.ofNat` Unfolding) -/

def uz0 : ℤ := .ofNat (nat_lit 0)
def uz1 : ℤ := .ofNat (nat_lit 1)
def uzn1 : ℤ := .negSucc (nat_lit 0)
def uz2 : ℤ := .ofNat (nat_lit 2)
def uz3 : ℤ := .ofNat (nat_lit 3)
def uz4 : ℤ := .ofNat (nat_lit 4)
def uz6 : ℤ := .ofNat (nat_lit 6)
def uz512 : ℤ := .ofNat (nat_lit 512)
def uz2T : ℤ := .ofNat (nat_lit 65536)
def uzT2 : ℤ := .ofNat (nat_lit 1073741824)
def uzShiftHi : ℤ := .ofNat (nat_lit 7000000000)
def uzShiftLo : ℤ := .negSucc (nat_lit 6999999999)
def uzhS : ℤ := .ofNat (nat_lit 5000000000)
def uzS : ℤ := .ofNat (nat_lit 10000000000)
def uzS6 : ℤ := .ofNat (nat_lit 10000000006)
def uz19 : ℤ := .ofNat (nat_lit 10000000000000000000)
def uz2_19 : ℤ := .ofNat (nat_lit 20000000000000000000)
def uzn19 : ℤ := .negSucc (nat_lit 9999999999999999999)
def uzn2_19 : ℤ := .negSucc (nat_lit 19999999999999999999)
def uzs3 : ℤ := .ofNat (nat_lit 17320508075688772935)
def uzns3 : ℤ := .negSucc (nat_lit 17320508075688772934)
def uzDenBase : ℤ := .ofNat (nat_lit 20000000000000000000000000000)

def uhexBx0 : ℤ := .ofNat (nat_lit 200000000000000000000000000000000000000)
def uhexBy0 : ℤ := .ofNat (nat_lit 0)
def uhexBx1 : ℤ := .ofNat (nat_lit 100000000000000000000000000000000000000)
def uhexBy1 : ℤ := .ofNat (nat_lit 173205080756887729350000000000000000000)
def uhexBx2 : ℤ := .negSucc (nat_lit 99999999999999999999999999999999999999)
def uhexBy2 : ℤ := .ofNat (nat_lit 173205080756887729350000000000000000000)
def uhexBx3 : ℤ := .negSucc (nat_lit 199999999999999999999999999999999999999)
def uhexBy3 : ℤ := .ofNat (nat_lit 0)
def uhexBx4 : ℤ := .negSucc (nat_lit 99999999999999999999999999999999999999)
def uhexBy4 : ℤ := .negSucc (nat_lit 173205080756887729349999999999999999999)
def uhexBx5 : ℤ := .ofNat (nat_lit 100000000000000000000000000000000000000)
def uhexBy5 : ℤ := .negSucc (nat_lit 173205080756887729349999999999999999999)

private theorem uhexBx0_eq : uhexBx0 = hexBx0 := by decide +kernel
private theorem uhexBy0_eq : uhexBy0 = hexBy0 := by decide +kernel
private theorem uhexBx1_eq : uhexBx1 = hexBx1 := by decide +kernel
private theorem uhexBy1_eq : uhexBy1 = hexBy1 := by decide +kernel
private theorem uhexBx2_eq : uhexBx2 = hexBx2 := by decide +kernel
private theorem uhexBy2_eq : uhexBy2 = hexBy2 := by decide +kernel
private theorem uhexBx3_eq : uhexBx3 = hexBx3 := by decide +kernel
private theorem uhexBy3_eq : uhexBy3 = hexBy3 := by decide +kernel
private theorem uhexBx4_eq : uhexBx4 = hexBx4 := by decide +kernel
private theorem uhexBy4_eq : uhexBy4 = hexBy4 := by decide +kernel
private theorem uhexBx5_eq : uhexBx5 = hexBx5 := by decide +kernel
private theorem uhexBy5_eq : uhexBy5 = hexBy5 := by decide +kernel

private theorem iadd_eqH (a b : ℤ) : iadd a b = Int.add a b := by cases a <;> cases b <;> rfl
private theorem ineg_eqH (a : ℤ) : ineg a = Int.neg a := by
  cases a with | ofNat n => cases n <;> rfl | negSucc _ => rfl
private theorem isub_eqH (a b : ℤ) : isub a b = Int.sub a b := by
  change iadd a (ineg b) = Int.add a (Int.neg b); rw [iadd_eqH, ineg_eqH]
private theorem imul_eqH (a b : ℤ) : imul a b = Int.mul a b := by cases a <;> cases b <;> rfl
private theorem iabs_eqH (a : ℤ) : iabsUltra a = iabsFast a := by cases a <;> rfl
private theorem edivU_eqH (a b : ℤ) : edivU a b = Int.ediv a b := by
  cases b with
  | ofNat d =>
    cases d with
    | zero => cases a with | ofNat m => change Int.ofNat 0 = Int.ofNat (m / 0); rw [Nat.div_zero] | negSucc _ => rfl
    | succ _ => cases a <;> rfl
  | negSucc _ => cases a <;> rfl
private theorem fdivU_eqH (a b : ℤ) : fdivU a b = fdiv a b := by
  cases b with
  | ofNat d => exact edivU_eqH a (.ofNat d)
  | negSucc k =>
    change edivU (ineg a) (.ofNat (Nat.succ k)) = Int.ediv (Int.neg a) (.ofNat (Nat.succ k))
    rw [edivU_eqH, ineg_eqH]
private theorem cdivU_eqH (a b : ℤ) : cdivU a b = cdiv a b := by
  unfold cdivU cdiv; rw [ineg_eqH, edivU_eqH, ineg_eqH]
private theorem ptreeFindRaw_eqH {α : Type} : ∀ (f : Nat) (t : PTree α) (n : Nat),
    ptreeFindRaw f t n = PTree.findF f t n
  | 0, _, _ => rfl
  | .succ _, .empty, _ => rfl
  | .succ f, .node v l r, n => by
    dsimp only [ptreeFindRaw, PTree.findF]
    rw [ptreeFindRaw_eqH f l (Nat.sub (Nat.div n 2) 1), ptreeFindRaw_eqH f r (Nat.div n 2)]; rfl
private theorem ptreeFindU_eqH {α : Type} (t : PTree α) (n : Nat) :
    ptreeFindU t n = t.find? n := ptreeFindRaw_eqH 12 t n

/-! ## Strict Segment Normalization & Zero-Typeclass Contraction Evaluator -/

def withStrictSeg {α : Type} (s : SegSpec) (k : SegSpec → α) : α :=
  match s with
  | ⟨v, x, y, dx, dy⟩ =>
    strictInt x fun x' => strictInt y fun y' =>
    strictInt dx fun dx' => strictInt dy fun dy' =>
      k ⟨v, x', y', dx', dy'⟩

private theorem withStrictSeg_eq {α : Type} (s : SegSpec) (k : SegSpec → α) :
    withStrictSeg s k = k s := by
  cases s; unfold withStrictSeg; simp only [strictInt_eq]

def withStrictSegsT {α : Type} (s : SegsT) (k : SegsT → α) : α :=
  match s with
  | ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ =>
    withStrictSeg s0 fun s0' => withStrictSeg s1 fun s1' =>
    withStrictSeg s2 fun s2' => withStrictSeg s3 fun s3' =>
    withStrictSeg s4 fun s4' => withStrictSeg s5 fun s5' =>
    withStrictSeg s6 fun s6' => withStrictSeg s7 fun s7' =>
      k ⟨s0', s1', s2', s3', s4', s5', s6', s7'⟩

private theorem withStrictSegsT_eq {α : Type} (s : SegsT) (k : SegsT → α) :
    withStrictSegsT s k = k s := by
  cases s; unfold withStrictSegsT; simp only [withStrictSeg_eq]

def applyAxisH (b : BoxT) (i : Fin 5) (e A : ℤ) : Option BoxT :=
  match b.getN i.val with
  | (bi1, bi2) =>
    if ilt uz0 e then
      strictInt (imin bi2 (cdivU A e)) fun nhi =>
        if ile bi1 nhi then b.withSetU i.val bi1 nhi some else none
    else if ilt e uz0 then
      strictInt (imax bi1 (fdivU A e)) fun nlo =>
        if ile nlo bi2 then b.withSetU i.val nlo bi2 some else none
    else if ile uz0 A then some b else none

private theorem boxT_getN_fin5 (b : BoxT) (i : Fin 5) : b.getN i.val = b.get i := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
  | ⟨_ + 5, h⟩ => omega

private theorem boxT_setSomeU_fin5 (b : BoxT) (i : Fin 5) (lo hi : ℤ) :
    b.withSetU i.val lo hi some = b.setSome i lo hi := by
  unfold BoxT.setSome BoxT.withSetU BoxT.withSet
  simp only [strictInt_eq, withStrictInt_eq]

private theorem applyAxisH_eq (bx : BoxT) (k : Fin 5) (ev Av : ℤ) :
    applyAxisH bx k ev Av =
    (let bk := bx.get k
     if ilt z0 ev then
       let nhi := imin bk.2 (cdiv Av ev)
       if ile bk.1 nhi then bx.setSome k bk.1 nhi else none
     else if ilt ev z0 then
       let nlo := imax bk.1 (fdiv Av ev)
       if ile nlo bk.2 then bx.setSome k nlo bk.2 else none
     else if ile z0 Av then some bx else none) := by
  have hz0 : uz0 = z0 := rfl
  unfold applyAxisH
  rw [boxT_getN_fin5]
  cases bx.get k with
  | mk lo hi =>
    dsimp only
    simp only [hz0, strictInt_eq, cdivU_eqH, fdivU_eqH, boxT_setSomeU_fin5]

def applyRuleH (b : BoxT) (i j : Fin 5) (e f c : ℤ) : Option BoxT :=
  match b.getN j.val with
  | (bj1, bj2) =>
    strictInt (isub c (imul f (if ile uz0 f then bj1 else bj2))) fun A =>
      match applyAxisH b i e A with
      | none => none
      | some b1 =>
        match b1.getN i.val with
        | (bi1', bi2') =>
          strictInt (isub c (imul e (if ile uz0 e then bi1' else bi2'))) fun B =>
            applyAxisH b1 j f B

private theorem applyRuleH_eq (b : BoxT) (i j : Fin 5) (e f c : ℤ) :
    applyRuleH b i j e f c = applyRuleF b (i, j, e, f, c) := by
  have hz0 : uz0 = z0 := rfl
  unfold applyRuleH applyRuleF
  rw [boxT_getN_fin5]
  cases hbj : b.get j with
  | mk bj1 bj2 =>
    simp only [hbj, strictInt_eq, isub_eqH, imul_eqH, hz0]
    have hA : applyAxisH b i e (Int.sub c (Int.mul f (if ile z0 f then bj1 else bj2))) =
      (if ilt z0 e then
         let nhi := imin (b.get i).2 (cdiv (Int.sub c (Int.mul f (if ile z0 f then bj1 else bj2))) e)
         if ile (b.get i).1 nhi then b.setSome i (b.get i).1 nhi else none
       else if ilt e z0 then
         let nlo := imax (b.get i).1 (fdiv (Int.sub c (Int.mul f (if ile z0 f then bj1 else bj2))) e)
         if ile nlo (b.get i).2 then b.setSome i nlo (b.get i).2 else none
       else if ile z0 (Int.sub c (Int.mul f (if ile z0 f then bj1 else bj2))) then some b else none) :=
      applyAxisH_eq b i e _
    rw [← hA]
    cases applyAxisH b i e (Int.sub c (Int.mul f (if ile z0 f then bj1 else bj2))) with
    | none => rfl
    | some b1 =>
      dsimp only
      rw [boxT_getN_fin5]
      cases b1.get i with
      | mk bi1' bi2' =>
        exact applyAxisH_eq b1 j f _

def stepHyperRule (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ)) (b : BoxT) : FastRule → Option (Option BoxT)
  | .diam m k ux uy N =>
    if ile uz0 N && ile (iadd (imul ux ux) (imul uy uy)) (imul N N) then
      match segs.getN m, segs.getN k with
      | ⟨vm, xm, ym, dxm, dym⟩, ⟨vk, xk, yk, dxk, dyk⟩ =>
        strictInt (iadd (imul ux dxm) (imul uy dym)) fun e =>
        strictInt (isub (ineg (imul ux dxk)) (imul uy dyk)) fun f =>
        strictInt (imul (iadd (isub (isub (imul uzS N) (imul ux (isub xm xk)))
                    (imul uy (isub ym yk)))
                    (imul uz4 (iadd (iabsUltra ux) (iabsUltra uy)))) uzS) fun c =>
          some (applyRuleH b vm vk e f c)
    else none
  | .base idx m =>
    match ptreeFindU bp idx with
    | none => none
    | some (ux, uy, h) =>
      match segs.getN m with
      | ⟨vm, xm, ym, dxm, dym⟩ =>
        strictInt (iadd (imul ux dxm) (imul uy dym)) fun e =>
        strictInt (imul (iadd (isub (isub h (imul xm ux)) (imul ym uy))
                    (imul uz2 (iadd (iabsUltra ux) (iabsUltra uy)))) uzS) fun c =>
          some (applyRuleH b vm vm e uz0 c)
  | .active idx m =>
    match ptreeFindU act idx with
    | none => none
    | some (ux, uy, h) =>
      match segs.getN m with
      | ⟨vm, xm, ym, dxm, dym⟩ =>
        strictInt (iadd (imul ux dxm) (imul uy dym)) fun e =>
        strictInt (imul (iadd (isub (isub h (imul xm ux)) (imul ym uy))
                    (imul uz2 (iadd (iabsUltra ux) (iabsUltra uy)))) uzS) fun c =>
          some (applyRuleH b vm vm e uz0 c)

private theorem stepHyperRule_eq (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (fr : FastRule) :
    stepHyperRule segs bp act b fr = (evalFastRule segs bp act fr).map (applyRuleF b) := by
  have hz0 : uz0 = z0 := rfl; have hz2 : uz2 = z2 := rfl
  have hz4 : uz4 = z4 := rfl; have hzS : uzS = zS := rfl
  cases fr with
  | diam m k ux uy N =>
    dsimp only [stepHyperRule, evalFastRule]
    simp only [hz0, hz4, hzS, iadd_eqH, imul_eqH]
    cases (ile z0 N && ile (Int.add (Int.mul ux ux) (Int.mul uy uy)) (Int.mul N N))
    · rfl
    · simp only [↓reduceIte]
      cases segs.getN m; cases segs.getN k
      dsimp only
      simp only [strictInt_eq, isub_eqH, ineg_eqH, iabs_eqH, applyRuleH_eq]; rfl
  | base idx m =>
    dsimp only [stepHyperRule, evalFastRule]
    rw [ptreeFindU_eqH]
    cases bp.find? idx with
    | none => rfl
    | some pl =>
      rcases pl with ⟨ux, uy, h⟩
      cases segs.getN m
      dsimp only
      simp only [strictInt_eq, hz0, hz2, hzS, iadd_eqH, isub_eqH, imul_eqH, iabs_eqH, applyRuleH_eq]; rfl
  | active idx m =>
    dsimp only [stepHyperRule, evalFastRule]
    rw [ptreeFindU_eqH]
    cases act.find? idx with
    | none => rfl
    | some pl =>
      rcases pl with ⟨ux, uy, h⟩
      cases segs.getN m
      dsimp only
      simp only [strictInt_eq, hz0, hz2, hzS, iadd_eqH, isub_eqH, imul_eqH, iabs_eqH, applyRuleH_eq]; rfl

def contractHyper (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ)) : BoxT → List FastRule → Option BoxT
  | b, [] => some b
  | b, fr :: rest =>
    match stepHyperRule segs bp act b fr with
    | none => contractHyper segs bp act b rest
    | some none => none
    | some (some b') => contractHyper segs bp act b' rest

private theorem contractHyper_eq (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ)) :
    ∀ (b : BoxT) (steps : List FastRule),
      contractHyper segs bp act b steps = contractFast segs bp act b steps
  | _, [] => rfl
  | b, fr :: rest => by
    dsimp only [contractHyper, contractFast]
    rw [stepHyperRule_eq]
    cases evalFastRule segs bp act fr with
    | none => exact contractHyper_eq segs bp act b rest
    | some r =>
      dsimp only [Option.map]
      cases applyRuleF b r with
      | none => rfl
      | some b' => exact contractHyper_eq segs bp act b' rest

def applySymRuleH (b : BoxT) : Option BoxT :=
  applyRuleH b ⟨3, by decide⟩ ⟨0, by decide⟩ uz1 uzn1 uz0

private theorem applySymRuleH_eq (b : BoxT) : applySymRuleH b = applyRuleF b symRuleF :=
  applyRuleH_eq b ⟨3, by decide⟩ ⟨0, by decide⟩ uz1 uzn1 uz0

def evalHyperContractSym (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (steps : List FastRule) : Option BoxT :=
  match (if useSym then applySymRuleH b else some b) with
  | none => none
  | some b1 =>
    match contractHyper segs bp act b1 steps with
    | none => none
    | some b2 => if useSym then applySymRuleH b2 else some b2

private theorem evalHyperContractSym_eq (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (steps : List FastRule) :
    evalHyperContractSym useSym segs bp act b steps = evalContractSymFast useSym segs bp act b steps := by
  unfold evalHyperContractSym evalContractSymFast
  cases useSym
  · simp only [Bool.false_eq_true, ↓reduceIte, contractHyper_eq]; rfl
  · simp only [↓reduceIte, applySymRuleH_eq, contractHyper_eq]; rfl

/-! ## Strict Call-By-Value Leaf, Side, Cell, and Tree Evaluators -/

def withSegEPH {α : Type} (sm : SegSpec) (iv : ℤ × ℤ) (k : SegEP → α) : α :=
  match sm, iv with
  | ⟨_, x, y, dx, dy⟩, (lo, hi) =>
    strictInt (iadd x (fdivU (imul dx lo) uzS)) fun p0 =>
    strictInt (iadd y (fdivU (imul dy lo) uzS)) fun p1 =>
    strictInt (iadd x (fdivU (imul dx hi) uzS)) fun q0 =>
    strictInt (iadd y (fdivU (imul dy hi) uzS)) fun q1 =>
      k ⟨p0, p1, q0, q1⟩

private theorem withSegEPH_eq {α : Type} (sm : SegSpec) (iv : ℤ × ℤ) (k : SegEP → α) :
    withSegEPH sm iv k = withSegEPU sm iv k := by
  cases sm; cases iv; rfl

def withEndPts8H {α : Type} (s : SegsT) (b : BoxT) (k : EndPts8 → α) : α :=
  match s with
  | ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ =>
    withSegEPH s0 (b.getN s0.varId.val) fun e0 =>
    withSegEPH s1 (b.getN s1.varId.val) fun e1 =>
    withSegEPH s2 (b.getN s2.varId.val) fun e2 =>
    withSegEPH s3 (b.getN s3.varId.val) fun e3 =>
    withSegEPH s4 (b.getN s4.varId.val) fun e4 =>
    withSegEPH s5 (b.getN s5.varId.val) fun e5 =>
    withSegEPH s6 (b.getN s6.varId.val) fun e6 =>
    withSegEPH s7 (b.getN s7.varId.val) fun e7 =>
      k ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩

private theorem withEndPts8H_eq {α : Type} (s : SegsT) (b : BoxT) (k : EndPts8 → α) :
    withEndPts8H s b k = withEndPts8U s b k := by
  cases s with
  | mk s0 s1 s2 s3 s4 s5 s6 s7 =>
    unfold withEndPts8H withEndPts8U
    exact (withSegEPH_eq _ _ _).trans (congrArg _ (funext fun _ =>
      (withSegEPH_eq _ _ _).trans (congrArg _ (funext fun _ =>
      (withSegEPH_eq _ _ _).trans (congrArg _ (funext fun _ =>
      (withSegEPH_eq _ _ _).trans (congrArg _ (funext fun _ =>
      (withSegEPH_eq _ _ _).trans (congrArg _ (funext fun _ =>
      (withSegEPH_eq _ _ _).trans (congrArg _ (funext fun _ =>
      (withSegEPH_eq _ _ _).trans (congrArg _ (funext fun _ =>
      withSegEPH_eq _ _ _))))))))))))))

def projEPH (ep : SegEP) (ux uy : ℤ) : ℤ :=
  match ep with
  | ⟨p0, p1, q0, q1⟩ =>
    strictInt (iadd (imul p0 ux) (imul p1 uy)) fun d1 =>
    strictInt (iadd (imul q0 ux) (imul q1 uy)) fun d2 =>
      iadd (imax d1 d2) (imul uz3 (iadd (iabsUltra ux) (iabsUltra uy)))

private theorem projEPH_eq (ep : SegEP) (ux uy : ℤ) : projEPH ep ux uy = projEPU ep ux uy := by
  cases ep; dsimp only [projEPH, projEPU]; rw [strictInt_eq, strictInt_eq]; rfl

def evalHyperPlaneSrc (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) :
    FastPlaneSrc → Option (ℤ × ℤ × ℤ)
  | .disk m ux uy N =>
    if ile uz0 N && ile (iadd (imul ux ux) (imul uy uy)) (imul N N) then
      strictInt (iadd (imul N uzS) (projEPH (eps.getN m) ux uy)) fun h =>
        some (ux, uy, h)
    else none
  | .base idx => ptreeFindU bp idx
  | .active idx => ptreeFindU act idx

private theorem evalHyperPlaneSrc_eq (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) (fs : FastPlaneSrc) :
    evalHyperPlaneSrc eps bp act fs = evalUltraPlaneSrc eps bp act fs := by
  cases fs with
  | disk m ux uy N =>
    dsimp only [evalHyperPlaneSrc, evalUltraPlaneSrc]
    rw [projEPH_eq]; rfl
  | base _ => rfl
  | active _ => rfl

def buildSrcTreeH (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) :
    List FastPlaneSrc → Nat → PTree (ℤ × ℤ × ℤ) → Option (PTree (ℤ × ℤ × ℤ))
  | [], _, acc => some acc
  | fs :: rest, idx, acc =>
    if Nat.ble (nat_lit 4095) idx then none
    else match evalHyperPlaneSrc eps bp act fs with
      | none => none
      | some pl => buildSrcTreeH eps bp act rest (Nat.succ idx) (ptreeInsertU acc idx pl)

private theorem buildSrcTreeH_eq (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) :
    ∀ (srcs : List FastPlaneSrc) (idx : Nat) (acc : PTree (ℤ × ℤ × ℤ)),
      buildSrcTreeH eps bp act srcs idx acc = buildSrcTreeU eps bp act srcs idx acc
  | [], _, _ => rfl
  | fs :: rest, idx, acc => by
    unfold buildSrcTreeH buildSrcTreeU
    have h4095 : (nat_lit 4095) = 4095 := rfl; rw [h4095]
    apply congrArg (if Nat.ble 4095 idx then none else ·)
    rw [evalHyperPlaneSrc_eq]
    cases evalUltraPlaneSrc eps bp act fs with
    | none => rfl
    | some pl => exact buildSrcTreeH_eq eps bp act rest (Nat.succ idx) (ptreeInsertU acc idx pl)

def buildConeTreeH (srcTree : PTree (ℤ × ℤ × ℤ)) :
    List (Nat × Nat) → Nat → PTree ConeVal → Option (PTree ConeVal)
  | [], _, acc => some acc
  | (ia, ib) :: rest, idx, acc =>
    if Nat.ble (nat_lit 4095) idx then none
    else match ptreeFindU srcTree ia, ptreeFindU srcTree ib with
      | some (ax, ay, ha), some (bx, by_, hb) =>
        strictInt (isub (imul ax by_) (imul ay bx)) fun d =>
          if ilt uz0 d then
            strictInt (imul d uzS) fun dzS =>
              buildConeTreeH srcTree rest (Nat.succ idx) (ptreeInsertU acc idx ⟨ax, ay, ha, bx, by_, hb, dzS⟩)
          else none
      | _, _ => none

private theorem buildConeTreeH_eq (srcTree : PTree (ℤ × ℤ × ℤ)) :
    ∀ (cones : List (Nat × Nat)) (idx : Nat) (acc : PTree ConeVal),
      buildConeTreeH srcTree cones idx acc = buildConeTreeU srcTree cones idx acc
  | [], _, _ => rfl
  | (ia, ib) :: rest, idx, acc => by
    unfold buildConeTreeH buildConeTreeU
    have h4095 : (nat_lit 4095) = 4095 := rfl; rw [h4095]
    apply congrArg (if Nat.ble 4095 idx then none else ·)
    cases ptreeFindU srcTree ia with
    | none => rfl
    | some pa =>
      rcases pa with ⟨ax, ay, ha⟩
      cases ptreeFindU srcTree ib with
      | none => rfl
      | some pb =>
        rcases pb with ⟨bx, by_, hb⟩
        dsimp only
        rw [strictInt_eq]
        have hz0 : uz0 = z0 := rfl; have hzS : uzS = zS := rfl
        rw [hz0, hzS]
        apply congrArg (if ilt z0 (isub (imul ax by_) (imul ay bx)) then · else none)
        exact congrArg (strictInt (imul (isub (imul ax by_) (imul ay bx)) zS)) (funext fun dzS =>
          buildConeTreeH_eq srcTree rest (Nat.succ idx) _)

def evalHyperSup (eps : EndPts8) (cp : ConePool) (vx vy : ℤ) (wId : Nat) : Option ℤ :=
  if Nat.ble wId (nat_lit 7) then
    strictInt (iadd uzS6 (cdivU (projEPH (eps.getN wId) vx vy) uzS)) some
  else
    match cp.getW wId with
    | none => none
    | some ⟨ax, ay, ha, bx, by_, hb, dzS⟩ =>
      strictInt (isub (imul vx by_) (imul vy bx)) fun la =>
        if !(ile uz0 la) then none
        else
          strictInt (isub (imul ax vy) (imul ay vx)) fun lb =>
            if !(ile uz0 lb) then none
            else strictInt (iadd (cdivU (iadd (imul la ha) (imul lb hb)) dzS) uz6) some

private theorem evalHyperSup_eq (eps : EndPts8) (cp : ConePool) (vx vy : ℤ) (wId : Nat) :
    evalHyperSup eps cp vx vy wId = evalUltraSup eps cp vx vy wId := by
  unfold evalHyperSup evalUltraSup
  cases Nat.ble wId (nat_lit 7)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases cp.getW wId with
    | none => rfl
    | some cv =>
      rcases cv with ⟨ax, ay, ha, bx, by_, hb, dzS⟩
      dsimp only
      rw [strictInt_eq, strictInt_eq]
      have hz0 : uz0 = z0 := rfl; rw [hz0]
      cases ile z0 (isub (imul vx by_) (imul vy bx)) <;>
        cases ile z0 (isub (imul ax vy) (imul ay vx)) <;> rfl
  · simp only [↓reduceIte, projEPH_eq]; rfl

def withRotTickH {α : Type} (tick : ℤ) (k : RotTick → α) : α :=
  strictInt (imul tick tick) fun t2 =>
  strictInt (isub uzT2 t2) fun ct =>
  strictInt (imul uz2T tick) fun st =>
  strictInt (imul uzDenBase (iadd uzT2 t2)) fun den =>
    k ⟨ct, st, den⟩

private theorem withRotTickH_eq {α : Type} (tick : ℤ) (k : RotTick → α) :
    withRotTickH tick k = withRotTickU tick k := by
  unfold withRotTickH withRotTickU
  rw [strictInt_eq]; rfl

def withPreRotVecH {α : Type} (rt : RotTick) (bx by_ : ℤ) (cont : ℤ → ℤ → α) : α :=
  match rt with
  | ⟨ct, st, den⟩ =>
    strictInt (fdivU (isub (imul ct bx) (imul st by_)) den) fun rx =>
    strictInt (fdivU (iadd (imul st bx) (imul ct by_)) den) fun ry =>
      cont rx ry

private theorem withPreRotVecH_eq {α : Type} (rt : RotTick) (bx by_ : ℤ) (cont : ℤ → ℤ → α) :
    withPreRotVecH rt bx by_ cont = withPreRotVecU rt bx by_ cont := by
  cases rt; rfl

def evalHyperHexSup (eps : EndPts8) (cp : ConePool) (rt : RotTick)
    (bx by_ : ℤ) (wId : Nat) : Option ℤ :=
  withPreRotVecH rt bx by_ fun vx vy => evalHyperSup eps cp vx vy wId

private theorem evalHyperHexSup_eq (eps : EndPts8) (cp : ConePool) (rt : RotTick)
    (bx by_ : ℤ) (wId : Nat) :
    evalHyperHexSup eps cp rt bx by_ wId = evalUltraHexSup eps cp rt bx by_ wId := by
  unfold evalHyperHexSup evalUltraHexSup
  rw [withPreRotVecH_eq]
  unfold withPreRotVecU
  simp only [strictInt_eq, evalHyperSup_eq]

def evalHyperHexRowAt (eps : EndPts8) (cp : ConePool) (rt : RotTick)
    (w0 w1 w2 w3 w4 w5 : Nat) : Option HexRow :=
  match evalHyperHexSup eps cp rt uhexBx0 uhexBy0 w0,
        evalHyperHexSup eps cp rt uhexBx1 uhexBy1 w1,
        evalHyperHexSup eps cp rt uhexBx2 uhexBy2 w2,
        evalHyperHexSup eps cp rt uhexBx3 uhexBy3 w3,
        evalHyperHexSup eps cp rt uhexBx4 uhexBy4 w4,
        evalHyperHexSup eps cp rt uhexBx5 uhexBy5 w5 with
  | some u0, some u1, some u2, some u3, some u4, some u5 =>
    strictInt (isub uzhS u3) fun a0 => strictInt (isub u0 uzhS) fun b0 =>
    strictInt (isub uzhS u4) fun a1 => strictInt (isub u1 uzhS) fun b1 =>
    strictInt (isub uzhS u5) fun a2 => strictInt (isub u2 uzhS) fun b2 =>
    strictInt (isub uzhS u0) fun a3 => strictInt (isub u3 uzhS) fun b3 =>
    strictInt (isub uzhS u1) fun a4 => strictInt (isub u4 uzhS) fun b4 =>
    strictInt (isub uzhS u2) fun a5 => strictInt (isub u5 uzhS) fun b5 =>
      some ⟨(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5)⟩
  | _, _, _, _, _, _ => none

private theorem evalHyperHexRowAt_eq (eps : EndPts8) (cp : ConePool) (rt : RotTick)
    (w0 w1 w2 w3 w4 w5 : Nat) :
    evalHyperHexRowAt eps cp rt w0 w1 w2 w3 w4 w5 =
      evalUltraHexRowAt eps cp rt w0 w1 w2 w3 w4 w5 := by
  unfold evalHyperHexRowAt evalUltraHexRowAt
  rw [uhexBx0_eq, uhexBy0_eq, uhexBx1_eq, uhexBy1_eq, uhexBx2_eq, uhexBy2_eq,
      uhexBx3_eq, uhexBy3_eq, uhexBx4_eq, uhexBy4_eq, uhexBx5_eq, uhexBy5_eq]
  simp only [evalHyperHexSup_eq]
  rfl

def withMkRotFrameH {α : Type} (rt : RotTick) (c2 s2 : ℤ) (flipNeg : Bool)
    (k : RotFrame → α) : α :=
  match rt with
  | ⟨ct, st, den⟩ =>
    strictInt (isub (imul ct c2) (imul st s2)) fun mc =>
    strictInt (iadd (imul st c2) (imul ct s2)) fun ms =>
      if flipNeg then
        strictInt (ineg mc) fun nmc => k ⟨mc, ms, nmc, ms, den⟩
      else
        strictInt (ineg ms) fun nms => k ⟨mc, ms, mc, nms, den⟩

private theorem withMkRotFrameH_eq {α : Type} (rt : RotTick) (c2 s2 : ℤ) (flipNeg : Bool)
    (k : RotFrame → α) :
    withMkRotFrameH rt c2 s2 flipNeg k = withMkRotFrame rt c2 s2 flipNeg k := by
  cases rt; rfl

def withRotFrameH {α : Type} (rf : RotFrame) (qx19 qy19 : ℤ) (cont : ℤ → ℤ → α) : α :=
  match rf with
  | ⟨mc, ms, mcs, mss, den⟩ =>
    strictInt (fdivU (iadd (imul mc qx19) (imul mss qy19)) den) fun rx =>
    strictInt (fdivU (iadd (imul ms qx19) (imul mcs qy19)) den) fun ry =>
      cont rx ry

private theorem withRotFrameH_eq {α : Type} (rf : RotFrame) (qx19 qy19 : ℤ) (cont : ℤ → ℤ → α) :
    withRotFrameH rf qx19 qy19 cont = withRotFrame rf qx19 qy19 cont := by
  cases rf; rfl

def withModeSpecH {α : Type} (mode : Nat) (k : ℤ → ℤ → Bool → α) : α :=
  if Nat.ble mode (nat_lit 5) then
    if Nat.ble mode (nat_lit 2) then
      if Nat.beq mode (nat_lit 0) then k uz19 uzs3 false
      else if Nat.beq mode (nat_lit 1) then k uzn2_19 uz0 true
      else k uz2_19 uz0 true
    else
      if Nat.beq mode (nat_lit 3) then k uzn2_19 uz0 false
      else if Nat.beq mode (nat_lit 4) then k uz19 uzs3 true
      else k uzn19 uzns3 false
  else
    if Nat.ble mode (nat_lit 8) then
      if Nat.beq mode (nat_lit 6) then k uzn19 uzns3 true
      else if Nat.beq mode (nat_lit 7) then k uzn19 uzs3 false
      else k uzn19 uzs3 true
    else
      if Nat.beq mode (nat_lit 9) then k uz2_19 uz0 false
      else if Nat.beq mode (nat_lit 10) then k uz19 uzns3 false
      else k uz19 uzns3 true

private theorem withModeSpecH_eq {α : Type} (mode : Nat) (k : ℤ → ℤ → Bool → α) :
    withModeSpecH mode k = withModeSpecU mode k := rfl

def withModeHexH {α : Type} (mode : Nat) (hrX hrY : HexRow)
    (k : ℤ → ℤ → Bool → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → α) : α :=
  match hrX, hrY with
  | ⟨(x0a, x0b), (x1a, x1b), (x2a, x2b), (x3a, x3b), (x4a, x4b), (x5a, x5b)⟩,
    ⟨(y0a, y0b), (y1a, y1b), (y2a, y2b), (y3a, y3b), (y4a, y4b), (y5a, y5b)⟩ =>
    if Nat.ble mode (nat_lit 5) then
      if Nat.ble mode (nat_lit 2) then
        if Nat.beq mode (nat_lit 0) then k uz19 uzs3 false x1a x1b x3a x3b x5a x5b y1a y1b y3a y3b y5a y5b
        else if Nat.beq mode (nat_lit 1) then k uzn2_19 uz0 true x3a x3b x1a x1b x5a x5b y3a y3b y1a y1b y5a y5b
        else k uz2_19 uz0 true x0a x0b x4a x4b x2a x2b y0a y0b y4a y4b y2a y2b
      else
        if Nat.beq mode (nat_lit 3) then k uzn2_19 uz0 false x3a x3b x5a x5b x1a x1b y3a y3b y5a y5b y1a y1b
        else if Nat.beq mode (nat_lit 4) then k uz19 uzs3 true x1a x1b x5a x5b x3a x3b y1a y1b y5a y5b y3a y3b
        else k uzn19 uzns3 false x4a x4b x0a x0b x2a x2b y4a y4b y0a y0b y2a y2b
    else
      if Nat.ble mode (nat_lit 8) then
        if Nat.beq mode (nat_lit 6) then k uzn19 uzns3 true x4a x4b x2a x2b x0a x0b y4a y4b y2a y2b y0a y0b
        else if Nat.beq mode (nat_lit 7) then k uzn19 uzs3 false x2a x2b x4a x4b x0a x0b y2a y2b y4a y4b y0a y0b
        else k uzn19 uzs3 true x2a x2b x0a x0b x4a x4b y2a y2b y0a y0b y4a y4b
      else
        if Nat.beq mode (nat_lit 9) then k uz2_19 uz0 false x0a x0b x2a x2b x4a x4b y0a y0b y2a y2b y4a y4b
        else if Nat.beq mode (nat_lit 10) then k uz19 uzns3 false x5a x5b x1a x1b x3a x3b y5a y5b y1a y1b y3a y3b
        else k uz19 uzns3 true x5a x5b x3a x3b x1a x1b y5a y5b y3a y3b y1a y1b

private theorem withModeHexH_eq {α : Type} (mode : Nat) (hrX hrY : HexRow)
    (k : ℤ → ℤ → Bool → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → α) :
    withModeHexH mode hrX hrY
      (fun c2 s2 fn x0a x0b x1a x1b x2a x2b y0a y0b y1a y1b y2a y2b =>
        k c2 s2 fn (x0a, x0b) (x1a, x1b) (x2a, x2b) (y0a, y0b) (y1a, y1b) (y2a, y2b)) =
    withModeHex mode hrX hrY k := by
  rcases hrX with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  rcases hrY with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  match mode with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl

def mismLoH (hr : HexRow) : ℤ :=
  match hr with
  | ⟨(r0a, _), _, (r2a, _), _, (r4a, _), _⟩ => iadd (iadd r0a r2a) r4a

def mismHiH (hr : HexRow) : ℤ :=
  match hr with
  | ⟨(_, r0b), _, (_, r2b), _, (_, r4b), _⟩ => iadd (iadd r0b r2b) r4b

private theorem mismLoH_eq (hr : HexRow) : mismLoH hr = mismLoU hr := by
  rcases hr with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl

private theorem mismHiH_eq (hr : HexRow) : mismHiH hr = mismHiU hr := by
  rcases hr with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl

def selectShiftRaw (i : Nat) (c0Lo c1Lo c2Lo : ℤ) : ℤ :=
  if Nat.ble i (nat_lit 1) then (if Nat.beq i (nat_lit 0) then uz0 else ineg c0Lo)
  else (if Nat.beq i (nat_lit 2) then ineg c1Lo else ineg c2Lo)

def maxProdSafeH (a b lo hi : ℤ) : ℤ :=
  if ile lo hi then
    if ile uz0 a then
      if ile uz0 hi then imul b hi else imul a hi
    else if ile b uz0 then
      if ile lo uz0 then imul a lo else imul b lo
    else
      imax (imul a lo) (imul b hi)
  else
    if ile uz0 a then
      if ile uz0 lo then imul b lo else imul a lo
    else if ile b uz0 then
      if ile hi uz0 then imul a hi else imul b hi
    else
      imax (imul a hi) (imul b lo)

def evalExcessHyper (sh : Nat) (shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo : ℤ)
    (f0a f0b f1a f1b f2a f2b uVal : ℤ) : ℤ :=
  if Nat.beq sh (nat_lit 0) then
    iadd (iadd (iadd (isub uVal offLo)
      (cdivU (maxProdSafeH c0Lo c0Hi f0a f0b) uzS))
      (cdivU (maxProdSafeH c1Lo c1Hi f1a f1b) uzS))
      (cdivU (maxProdSafeH c2Lo c2Hi f2a f2b) uzS)
  else
    strictInt (iadd c0Lo shift) fun a0 => strictInt (iadd c0Hi shift) fun b0 =>
    strictInt (iadd c1Lo shift) fun a1 => strictInt (iadd c1Hi shift) fun b1 =>
    strictInt (iadd c2Lo shift) fun a2 => strictInt (iadd c2Hi shift) fun b2 =>
      iadd (iadd (iadd (isub uVal offLo)
        (cdivU (maxProdSafeH a0 b0 f0a f0b) uzS))
        (cdivU (maxProdSafeH a1 b1 f1a f1b) uzS))
        (cdivU (maxProdSafeH a2 b2 f2a f2b) uzS)

private theorem evalExcessHyper_eq (qs : QuerySpec) (sh : Nat) (shift : ℤ)
    (f0a f0b f1a f1b f2a f2b uVal : ℤ) :
    evalExcessHyper sh shift qs.c0Lo qs.c0Hi qs.c1Lo qs.c1Hi qs.c2Lo qs.c2Hi qs.offLo
      f0a f0b f1a f1b f2a f2b uVal =
    evalExcessUltra qs sh shift (f0a, f0b) (f1a, f1b) (f2a, f2b) uVal := by
  cases qs
  unfold evalExcessHyper evalExcessUltra maxProdSafeH maxProdSafeU
  cases Nat.beq sh (nat_lit 0) <;> simp only [strictInt_eq] <;> rfl

def verifyHyperSides (eps : EndPts8) (cp : ConePool)
    (rfX rfY : RotFrame) (negTwoTol : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ) :
    List SideChoices → List FastSideCert → List PrevSide → Option (List PrevSide)
  | [], [], _ => some []
  | sc :: scs, .full ch sh wx wy :: fscs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    match sideGetN sc ch with
    | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
      strictInt (selectShiftRaw sh c0Lo c1Lo c2Lo) fun shift =>
        if ilt shift uzShiftLo || ilt uzShiftHi shift then none
        else
          withRotFrameH rfX qx19 qy19 fun vx1 vx2 =>
          match evalHyperSup eps cp vx1 vx2 wx with
          | none => none
          | some ux =>
            strictInt (evalExcessHyper sh shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fx0a fx0b fx1a fx1b fx2a fx2b ux) fun ex =>
              if !(ilt ex negTwoTol) then none
              else
                withRotFrameH rfY qx19 qy19 fun vy1 vy2 =>
                match evalHyperSup eps cp vy1 vy2 wy with
                | none => none
                | some uy =>
                  strictInt (evalExcessHyper sh shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) fun ey =>
                    if !(ilt ey negTwoTol) then none
                    else match verifyHyperSides eps cp rfX rfY negTwoTol fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs fscs pTail with
                      | none => none
                      | some restPs => some (⟨ch, sh, wy, ey⟩ :: restPs)
  | sc :: scs, .sameY wy :: fscs, ⟨ch, sh, _, prevEy⟩ :: pTail =>
    if !(ilt prevEy negTwoTol) then none
    else
      match sideGetN sc ch with
      | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
        strictInt (selectShiftRaw sh c0Lo c1Lo c2Lo) fun shift =>
          withRotFrameH rfY qx19 qy19 fun vy1 vy2 =>
          match evalHyperSup eps cp vy1 vy2 wy with
          | none => none
          | some uy =>
            strictInt (evalExcessHyper sh shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) fun ey =>
              if !(ilt ey negTwoTol) then none
              else match verifyHyperSides eps cp rfX rfY negTwoTol fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs fscs pTail with
                | none => none
                | some restPs => some (⟨ch, sh, wy, ey⟩ :: restPs)
  | _, _, _ => none

private theorem if_else_eqH {β : Type} {c : Bool} {t e1 e2 : β} (h : e1 = e2) :
    (if c then t else e1) = (if c then t else e2) := by
  cases c; exact h; rfl

private theorem verifyHyperSides_eq (eps : EndPts8) (cp : ConePool)
    (rfX rfY : RotFrame) (negTwoTol : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ) :
    ∀ (scs : List SideChoices) (fscs : List FastSideCert) (prev : List PrevSide),
      verifyHyperSides eps cp rfX rfY negTwoTol fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs fscs prev =
      verifyUltraSides eps cp rfX rfY negTwoTol (fx0a, fx0b) (fx1a, fx1b) (fx2a, fx2b) (fy0a, fy0b) (fy1a, fy1b) (fy2a, fy2b) scs fscs prev
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | sc :: scs, .full ch sh wx wy :: fscs, prev => by
    dsimp only [verifyHyperSides, verifyUltraSides]
    cases hqs : sideGetN sc ch with
    | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
      dsimp only
      rw [strictInt_eq]
      have hsh : selectShiftRaw sh c0Lo c1Lo c2Lo = selectShiftU ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ sh := rfl
      have hlo : uzShiftLo = zShiftLo := rfl; have hhi : uzShiftHi = zShiftHi := rfl
      rw [hsh, hlo, hhi]
      apply if_else_eqH
      rw [withRotFrameH_eq]
      unfold withRotFrame
      simp only [strictInt_eq]
      rw [evalHyperSup_eq]
      cases evalUltraSup eps cp _ _ wx with
      | none => rfl
      | some ux =>
        dsimp only
        rw [evalExcessHyper_eq ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩]
        apply if_else_eqH
        rw [withRotFrameH_eq]
        unfold withRotFrame
        simp only [strictInt_eq]
        rw [evalHyperSup_eq]
        cases evalUltraSup eps cp _ _ wy with
        | none => rfl
        | some uy =>
          dsimp only
          rw [evalExcessHyper_eq ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩,
              verifyHyperSides_eq eps cp rfX rfY negTwoTol fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs fscs _]; rfl
  | sc :: scs, .sameY wy :: fscs, [] => rfl
  | sc :: scs, .sameY wy :: fscs, ⟨ch, sh, pwy, prevEy⟩ :: pTail => by
    dsimp only [verifyHyperSides, verifyUltraSides]
    cases !(ilt prevEy negTwoTol)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hqs : sideGetN sc ch with
      | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
        dsimp only
        rw [strictInt_eq, withRotFrameH_eq]
        unfold withRotFrame
        simp only [strictInt_eq]
        rw [evalHyperSup_eq]
        cases evalUltraSup eps cp _ _ wy with
        | none => rfl
        | some uy =>
          dsimp only
          have hsh : selectShiftRaw sh c0Lo c1Lo c2Lo = selectShiftU ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ sh := rfl
          rw [hsh, evalExcessHyper_eq ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩,
              verifyHyperSides_eq eps cp rfX rfY negTwoTol fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs fscs pTail]; rfl
    · rfl

def evalHyperSidesStep (eps : EndPts8) (st : List SideChoices) (cp : ConePool)
    (rtX : RotTick) (rfY : RotFrame) (n2t c2 s2 : ℤ) (fn : Bool)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (mode : Nat) (fscs : List FastSideCert)
    (prevState : Option (Nat × RotFrame × List PrevSide)) : Option (List PrevSide) :=
  match prevState with
  | some (pm, rfPrev, ps) =>
    if Nat.beq pm mode then
      verifyHyperSides eps cp rfPrev rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b st fscs ps
    else
      withMkRotFrameH rtX c2 s2 fn fun rfX =>
        verifyHyperSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b st fscs []
  | none =>
    withMkRotFrameH rtX c2 s2 fn fun rfX =>
      verifyHyperSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b st fscs []

private theorem evalHyperSidesStep_eq (eps : EndPts8) (st : List SideChoices) (cp : ConePool)
    (rtX : RotTick) (rfY : RotFrame) (n2t c2 s2 : ℤ) (fn : Bool)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (mode : Nat) (fscs : List FastSideCert)
    (prevState : Option (Nat × RotFrame × List PrevSide)) :
    evalHyperSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode fscs prevState =
    evalUltraSidesStep eps st cp rtX rfY n2t c2 s2 fn (fx0a, fx0b) (fx1a, fx1b) (fx2a, fx2b) (fy0a, fy0b) (fy1a, fy1b) (fy2a, fy2b) mode fscs prevState := by
  cases prevState with
  | none =>
    unfold evalHyperSidesStep evalUltraSidesStep
    rw [withMkRotFrameH_eq]
    exact congrArg (withMkRotFrame rtX c2 s2 fn) (funext fun rfX => verifyHyperSides_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  | some p =>
    rcases p with ⟨pm, rfPrev, ps⟩
    dsimp only [evalHyperSidesStep, evalUltraSidesStep]
    cases Nat.beq pm mode
    · simp only [Bool.false_eq_true, ↓reduceIte, withMkRotFrameH_eq]
      exact congrArg (withMkRotFrame rtX c2 s2 fn) (funext fun rfX => verifyHyperSides_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    · simp only [↓reduceIte, verifyHyperSides_eq]

def verifyHyperCells (eps : EndPts8) (st : List SideChoices) (cp : ConePool)
    (startPos : Bool) (x : ℤ) (rtX : RotTick) (hrX : HexRow)
    (prevState : Option (Nat × RotFrame × List PrevSide)) : List FastCell → Bool
  | [] => false
  | [cell] =>
    match cell with
    | .noRoot y w0 w1 w2 w3 w4 w5 =>
      strictInt (isub y x) fun dx =>
      if ile y x || ilt uz512 dx then false
      else
        withRotTickH y fun rtY =>
        match evalHyperHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let endOk := if startPos then ilt (mismHiH hrY) uz0 else ilt uz0 (mismLoH hrY)
          if !endOk then false
          else
            strictInt (cdivU (imul uzS (imul dx dx)) uzT2) fun tol =>
              ilt tol (imin (mismLoH hrX) (mismLoH hrY)) ||
              ilt (imax (mismHiH hrX) (mismHiH hrY)) (ineg tol)
    | .placed y w0 w1 w2 w3 w4 w5 mode fscs =>
      strictInt (isub y x) fun dx =>
      if ile y x || ilt uz512 dx then false
      else
        withRotTickH y fun rtY =>
        match evalHyperHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let endOk := if startPos then ilt (mismHiH hrY) uz0 else ilt uz0 (mismLoH hrY)
          if !endOk then false
          else
            withModeHexH mode hrX hrY fun c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b =>
            withMkRotFrameH rtY c2 s2 fn fun rfY =>
            strictInt (cdivU (imul uzS (imul dx dx)) uzT2) fun tol =>
            strictInt (ineg (imul uz2 tol)) fun n2t =>
              (evalHyperSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode fscs prevState).isSome
  | cell :: next :: rest =>
    match cell with
    | .noRoot y w0 w1 w2 w3 w4 w5 =>
      strictInt (isub y x) fun dx =>
      if ile y x || ilt uz512 dx then false
      else
        withRotTickH y fun rtY =>
        match evalHyperHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let ok := strictInt (cdivU (imul uzS (imul dx dx)) uzT2) fun tol =>
            ilt tol (imin (mismLoH hrX) (mismLoH hrY)) ||
            ilt (imax (mismHiH hrX) (mismHiH hrY)) (ineg tol)
          ok && verifyHyperCells eps st cp startPos y rtY hrY none (next :: rest)
    | .placed y w0 w1 w2 w3 w4 w5 mode fscs =>
      strictInt (isub y x) fun dx =>
      if ile y x || ilt uz512 dx then false
      else
        withRotTickH y fun rtY =>
        match evalHyperHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          withModeHexH mode hrX hrY fun c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b =>
          withMkRotFrameH rtY c2 s2 fn fun rfY =>
          let res? :=
            strictInt (cdivU (imul uzS (imul dx dx)) uzT2) fun tol =>
            strictInt (ineg (imul uz2 tol)) fun n2t =>
              evalHyperSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode fscs prevState
          match res? with
          | none => false
          | some nextPs =>
            verifyHyperCells eps st cp startPos y rtY hrY (some (mode, rfY, nextPs)) (next :: rest)

private def mkRotTickU (t : ℤ) : RotTick := withRotTickU t id
private def mkEndPts8U (s : SegsT) (b : BoxT) : EndPts8 := withEndPts8U s b id

private theorem verifyHyperCells_eq (eps : EndPts8) (st : List SideChoices) (cp : ConePool)
    (startPos : Bool) :
    ∀ (cells : List FastCell) (x : ℤ) (rtX : RotTick) (hrX : HexRow)
      (prevState : Option (Nat × RotFrame × List PrevSide)),
      verifyHyperCells eps st cp startPos x rtX hrX prevState cells =
      verifyUltraCells eps st cp startPos x rtX hrX prevState cells
  | [], _, _, _, _ => rfl
  | [cell], x, rtX, hrX, prevState => by
    have hz0 : uz0 = z0 := rfl; have hz2 : uz2 = z2 := rfl; have hz512 : uz512 = z512 := rfl
    have hzS : uzS = zS := rfl; have hzT2 : uzT2 = zT2 := rfl
    have hrt : ∀ (t : ℤ) {β : Type} (f : RotTick → β), withRotTickU t f = f (mkRotTickU t) := by
      intro t β f; unfold mkRotTickU withRotTickU; simp only [strictInt_eq]; rfl
    cases cell with
    | noRoot y w0 w1 w2 w3 w4 w5 =>
      dsimp only [verifyHyperCells, verifyUltraCells]
      rw [strictInt_eq, hz512]
      cases (ile y x || ilt z512 (isub y x))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [withRotTickH_eq, hrt y, hrt y, evalHyperHexRowAt_eq]
        suffices h : ∀ (o : Option HexRow),
            (match o with
             | none => false
             | some hrY =>
               if !(if startPos then ilt (mismHiH hrY) uz0 else ilt uz0 (mismLoH hrY)) then false
               else strictInt (cdivU (imul uzS (imul (isub y x) (isub y x))) uzT2) fun tol =>
                 ilt tol (imin (mismLoH hrX) (mismLoH hrY)) || ilt (imax (mismHiH hrX) (mismHiH hrY)) (ineg tol)) =
            (match o with
             | none => false
             | some hrY =>
               if !(if startPos then ilt (mismHiU hrY) z0 else ilt z0 (mismLoU hrY)) then false
               else strictInt (cdivU (imul zS (imul (isub y x) (isub y x))) zT2) fun tol =>
                 ilt tol (imin (mismLoU hrX) (mismLoU hrY)) || ilt (imax (mismHiU hrX) (mismHiU hrY)) (ineg tol)) from
          h _
        intro o; cases o with
        | none => rfl
        | some hrY =>
          simp only [mismLoH_eq, mismHiH_eq, hz0, hzS, hzT2]
      · rfl
    | placed y w0 w1 w2 w3 w4 w5 mode fscs =>
      dsimp only [verifyHyperCells, verifyUltraCells]
      rw [strictInt_eq, hz512]
      cases (ile y x || ilt z512 (isub y x))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [withRotTickH_eq, hrt y, hrt y, evalHyperHexRowAt_eq]
        suffices h : ∀ (o : Option HexRow),
            (match o with
             | none => false
             | some hrY =>
               if !(if startPos then ilt (mismHiH hrY) uz0 else ilt uz0 (mismLoH hrY)) then false
               else
                 withModeHexH mode hrX hrY fun c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b =>
                 withMkRotFrameH (mkRotTickU y) c2 s2 fn fun rfY =>
                 strictInt (cdivU (imul uzS (imul (isub y x) (isub y x))) uzT2) fun tol =>
                 strictInt (ineg (imul uz2 tol)) fun n2t =>
                   (evalHyperSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode fscs prevState).isSome) =
            (match o with
             | none => false
             | some hrY =>
               if !(if startPos then ilt (mismHiU hrY) z0 else ilt z0 (mismLoU hrY)) then false
               else
                 withModeHex mode hrX hrY fun c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 =>
                 withMkRotFrame (mkRotTickU y) c2 s2 fn fun rfY =>
                 strictInt (cdivU (imul zS (imul (isub y x) (isub y x))) zT2) fun tol =>
                 strictInt (ineg (imul z2 tol)) fun n2t =>
                   (evalUltraSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 mode fscs prevState).isSome) from
          h _
        intro o; cases o with
        | none => rfl
        | some hrY =>
          dsimp only
          simp only [mismLoH_eq, mismHiH_eq, hz0, hz2, hzS, hzT2, withMkRotFrameH_eq, evalHyperSidesStep_eq]
          apply if_else_eqH
          exact withModeHexH_eq mode hrX hrY (fun c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 =>
            withMkRotFrame (mkRotTickU y) c2 s2 fn fun rfY =>
            strictInt (cdivU (imul zS (imul (isub y x) (isub y x))) zT2) fun tol =>
            strictInt (ineg (imul z2 tol)) fun n2t =>
              (evalUltraSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 mode fscs prevState).isSome)
      · rfl
  | cell :: next :: rest, x, rtX, hrX, prevState => by
    have hz2 : uz2 = z2 := rfl; have hz512 : uz512 = z512 := rfl
    have hzS : uzS = zS := rfl; have hzT2 : uzT2 = zT2 := rfl
    have hrt : ∀ (t : ℤ) {β : Type} (f : RotTick → β), withRotTickU t f = f (mkRotTickU t) := by
      intro t β f; unfold mkRotTickU withRotTickU; simp only [strictInt_eq]; rfl
    cases cell with
    | noRoot y w0 w1 w2 w3 w4 w5 =>
      dsimp only [verifyHyperCells, verifyUltraCells]
      rw [strictInt_eq, hz512]
      cases (ile y x || ilt z512 (isub y x))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [withRotTickH_eq, hrt y, hrt y, evalHyperHexRowAt_eq]
        have ih := fun hrY => verifyHyperCells_eq eps st cp startPos (next :: rest) y (mkRotTickU y) hrY none
        suffices h : ∀ (o : Option HexRow),
            (match o with
             | none => false
             | some hrY =>
               (strictInt (cdivU (imul uzS (imul (isub y x) (isub y x))) uzT2) fun tol =>
                 ilt tol (imin (mismLoH hrX) (mismLoH hrY)) || ilt (imax (mismHiH hrX) (mismHiH hrY)) (ineg tol)) &&
               verifyHyperCells eps st cp startPos y (mkRotTickU y) hrY none (next :: rest)) =
            (match o with
             | none => false
             | some hrY =>
               (strictInt (cdivU (imul zS (imul (isub y x) (isub y x))) zT2) fun tol =>
                 ilt tol (imin (mismLoU hrX) (mismLoU hrY)) || ilt (imax (mismHiU hrX) (mismHiU hrY)) (ineg tol)) &&
               verifyUltraCells eps st cp startPos y (mkRotTickU y) hrY none (next :: rest)) from
          h _
        intro o; cases o with
        | none => rfl
        | some hrY =>
          dsimp only; rw [ih hrY]; simp only [mismLoH_eq, mismHiH_eq, hzS, hzT2]
      · rfl
    | placed y w0 w1 w2 w3 w4 w5 mode fscs =>
      dsimp only [verifyHyperCells, verifyUltraCells]
      rw [strictInt_eq, hz512]
      cases (ile y x || ilt z512 (isub y x))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [withRotTickH_eq, hrt y, hrt y, evalHyperHexRowAt_eq]
        have ih := fun hrY rfY nextPs =>
          verifyHyperCells_eq eps st cp startPos (next :: rest) y (mkRotTickU y) hrY (some (mode, rfY, nextPs))
        suffices h : ∀ (o : Option HexRow),
            (match o with
             | none => false
             | some hrY =>
               withModeHexH mode hrX hrY fun c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b =>
               withMkRotFrameH (mkRotTickU y) c2 s2 fn fun rfY =>
               match strictInt (cdivU (imul uzS (imul (isub y x) (isub y x))) uzT2) fun tol =>
                     strictInt (ineg (imul uz2 tol)) fun n2t =>
                       evalHyperSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode fscs prevState with
               | none => false
               | some nextPs => verifyHyperCells eps st cp startPos y (mkRotTickU y) hrY (some (mode, rfY, nextPs)) (next :: rest)) =
            (match o with
             | none => false
             | some hrY =>
               withModeHex mode hrX hrY fun c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 =>
               withMkRotFrame (mkRotTickU y) c2 s2 fn fun rfY =>
               match strictInt (cdivU (imul zS (imul (isub y x) (isub y x))) zT2) fun tol =>
                     strictInt (ineg (imul z2 tol)) fun n2t =>
                       evalUltraSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 mode fscs prevState with
               | none => false
               | some nextPs => verifyUltraCells eps st cp startPos y (mkRotTickU y) hrY (some (mode, rfY, nextPs)) (next :: rest)) from
          h _
        intro o; cases o with
        | none => rfl
        | some hrY =>
          dsimp only
          simp only [hz2, hzS, hzT2, withMkRotFrameH_eq, evalHyperSidesStep_eq]
          have hrf : ∀ (c2 s2 : ℤ) (fn : Bool) {β : Type} (f : RotFrame → β),
              withMkRotFrame (mkRotTickU y) c2 s2 fn f = f (mkRotFrame (mkRotTickU y) c2 s2 fn) := by
            intro c2 s2 fn β f; unfold mkRotFrame withMkRotFrame; cases fn <;> simp only [strictInt_eq, ↓reduceIte, Bool.false_eq_true, id_eq]
          have hbody : ∀ (c2 s2 : ℤ) (fn : Bool) (fx0 fx1 fx2 fy0 fy1 fy2 : ℤ × ℤ),
              (withMkRotFrame (mkRotTickU y) c2 s2 fn fun rfY =>
               match strictInt (cdivU (imul zS (imul (isub y x) (isub y x))) zT2) fun tol =>
                     strictInt (ineg (imul z2 tol)) fun n2t =>
                       evalUltraSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 mode fscs prevState with
               | none => false
               | some nextPs => verifyHyperCells eps st cp startPos y (mkRotTickU y) hrY (some (mode, rfY, nextPs)) (next :: rest)) =
              (withMkRotFrame (mkRotTickU y) c2 s2 fn fun rfY =>
               match strictInt (cdivU (imul zS (imul (isub y x) (isub y x))) zT2) fun tol =>
                     strictInt (ineg (imul z2 tol)) fun n2t =>
                       evalUltraSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 mode fscs prevState with
               | none => false
               | some nextPs => verifyUltraCells eps st cp startPos y (mkRotTickU y) hrY (some (mode, rfY, nextPs)) (next :: rest)) := by
            intro c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2
            rw [hrf, hrf]
            let rfCur := mkRotFrame (mkRotTickU y) c2 s2 fn
            suffices h2 : ∀ (os : Option (List PrevSide)),
                (match os with | none => false | some nextPs => verifyHyperCells eps st cp startPos y (mkRotTickU y) hrY (some (mode, rfCur, nextPs)) (next :: rest)) =
                (match os with | none => false | some nextPs => verifyUltraCells eps st cp startPos y (mkRotTickU y) hrY (some (mode, rfCur, nextPs)) (next :: rest)) from h2 _
            intro os; cases os with | none => rfl | some nextPs => exact ih hrY rfCur nextPs
          refine (withModeHexH_eq mode hrX hrY (fun c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 =>
            withMkRotFrame (mkRotTickU y) c2 s2 fn fun rfY =>
            match strictInt (cdivU (imul zS (imul (isub y x) (isub y x))) zT2) fun tol =>
                  strictInt (ineg (imul z2 tol)) fun n2t =>
                    evalUltraSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2 mode fscs prevState with
            | none => false
            | some nextPs => verifyHyperCells eps st cp startPos y (mkRotTickU y) hrY (some (mode, rfY, nextPs)) (next :: rest))).trans ?_
          exact congrArg (withModeHex mode hrX hrY)
            (funext fun c2 => funext fun s2 => funext fun fn =>
             funext fun fx0 => funext fun fx1 => funext fun fx2 =>
             funext fun fy0 => funext fun fy1 => funext fun fy2 =>
               hbody c2 s2 fn fx0 fx1 fx2 fy0 fy1 fy2)
      · rfl

def verifyHyperFixed (eps : EndPts8) (cp : ConePool) (rf0 : RotFrame) :
    List SideChoices → List Nat → Bool
  | [], [] => true
  | sc :: scs, wId :: wIds =>
    match sc.ch0 with
    | ⟨qx19, qy19, _, _, _, _, _, _, offLo⟩ =>
      withRotFrameH rf0 qx19 qy19 fun vx vy =>
      match evalHyperSup eps cp vx vy wId with
      | none => false
      | some uVal => ile uVal offLo && verifyHyperFixed eps cp rf0 scs wIds
  | _, _ => false

private theorem verifyHyperFixed_eq (eps : EndPts8) (cp : ConePool) (rf0 : RotFrame) :
    ∀ (scs : List SideChoices) (wIds : List Nat),
      verifyHyperFixed eps cp rf0 scs wIds = verifyUltraFixed eps cp rf0 scs wIds
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | ⟨⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩, _, _, _⟩ :: scs, wId :: wIds => by
    dsimp only [verifyHyperFixed, verifyUltraFixed]
    rw [withRotFrameH_eq]
    unfold withRotFrame
    simp only [strictInt_eq]
    rw [evalHyperSup_eq]
    cases evalUltraSup eps cp _ _ wId with
    | none => rfl
    | some uVal =>
      dsimp only
      rw [verifyHyperFixed_eq eps cp rf0 scs wIds]

def verifyHyperLeaf (segs : SegsT) (st : List SideChoices) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (cert : FastLeaf) : Bool :=
  withEndPts8H segs b fun eps =>
    match cert with
    | .fixed srcs cones mode wits =>
      match buildSrcTreeH eps bp act srcs (nat_lit 0) .empty with
      | none => false
      | some stTree =>
        match buildConeTreeH stTree cones (nat_lit 0) .empty with
        | none => false
        | some ct =>
          let cp := mkConePool ct
          withModeSpecH mode fun c2 s2 fn =>
          withRotTickH uz0 fun rt0 =>
          withMkRotFrameH rt0 c2 s2 fn fun rf0 =>
            verifyHyperFixed eps cp rf0 st wits
    | .bracket srcs cones ts sp w0 w1 w2 w3 w4 w5 cells =>
      match buildSrcTreeH eps bp act srcs (nat_lit 0) .empty with
      | none => false
      | some stTree =>
        match buildConeTreeH stTree cones (nat_lit 0) .empty with
        | none => false
        | some ct =>
          let cp := mkConePool ct
          withRotTickH ts fun rtS =>
          match evalHyperHexRowAt eps cp rtS w0 w1 w2 w3 w4 w5 with
          | none => false
          | some hrS =>
            let sOk := if sp then ilt uz0 (mismLoH hrS) else ilt (mismHiH hrS) uz0
            sOk && verifyHyperCells eps st cp sp ts rtS hrS none cells

private theorem verifyHyperLeaf_eq (segs : SegsT) (st : List SideChoices)
    (bp act : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (cert : FastLeaf) :
    verifyHyperLeaf segs st bp act b cert = verifyUltraLeaf segs st bp act b cert := by
  have hep : ∀ {α : Type} (f : EndPts8 → α), withEndPts8U segs b f = f (mkEndPts8U segs b) := by
    intro α f; unfold mkEndPts8U withEndPts8U withSegEPU; simp only [strictInt_eq]; rfl
  have hrt : ∀ (t : ℤ) {β : Type} (f : RotTick → β), withRotTickU t f = f (mkRotTickU t) := by
    intro t β f; unfold mkRotTickU withRotTickU; simp only [strictInt_eq]; rfl
  have hrf : ∀ (rt : RotTick) (c2 s2 : ℤ) (fn : Bool) {β : Type} (f : RotFrame → β),
      withMkRotFrame rt c2 s2 fn f = f (mkRotFrame rt c2 s2 fn) := by
    intro rt c2 s2 fn β f; unfold mkRotFrame withMkRotFrame; cases fn <;> simp only [strictInt_eq, ↓reduceIte, Bool.false_eq_true, id_eq]
  unfold verifyHyperLeaf verifyUltraLeaf
  rw [withEndPts8H_eq, hep, hep]
  cases cert with
  | fixed srcs cones mode wits =>
    dsimp only
    rw [buildSrcTreeH_eq]
    cases buildSrcTreeU _ bp act srcs (nat_lit 0) .empty with
    | none => rfl
    | some stTree =>
      dsimp only
      rw [buildConeTreeH_eq]
      cases buildConeTreeU stTree cones (nat_lit 0) .empty with
      | none => rfl
      | some ct =>
        dsimp only
        have hz0 : uz0 = z0 := rfl
        rw [withModeSpecH_eq]
        suffices hm : ∀ (c2 s2 : ℤ) (fn : Bool),
            (withRotTickH uz0 fun rt0 => withMkRotFrameH rt0 c2 s2 fn fun rf0 => verifyHyperFixed (mkEndPts8U segs b) (mkConePool ct) rf0 st wits) =
            (withRotTickU z0 fun rt0 => withMkRotFrame rt0 c2 s2 fn fun rf0 => verifyUltraFixed (mkEndPts8U segs b) (mkConePool ct) rf0 st wits) from
          congrArg (withModeSpecU mode) (funext fun c2 => funext fun s2 => funext fun fn => hm c2 s2 fn)
        intro c2 s2 fn
        rw [hz0, withRotTickH_eq, hrt z0, hrt z0, withMkRotFrameH_eq, hrf, hrf, verifyHyperFixed_eq]
  | bracket srcs cones ts sp w0 w1 w2 w3 w4 w5 cells =>
    dsimp only
    rw [buildSrcTreeH_eq]
    cases buildSrcTreeU _ bp act srcs (nat_lit 0) .empty with
    | none => rfl
    | some stTree =>
      dsimp only
      rw [buildConeTreeH_eq]
      cases buildConeTreeU stTree cones (nat_lit 0) .empty with
      | none => rfl
      | some ct =>
        dsimp only
        rw [withRotTickH_eq, hrt ts, hrt ts, evalHyperHexRowAt_eq]
        cases evalUltraHexRowAt _ (mkConePool ct) (mkRotTickU ts) w0 w1 w2 w3 w4 w5 with
        | none => rfl
        | some hrS =>
          dsimp only
          have hz0 : uz0 = z0 := rfl
          rw [mismLoH_eq, mismHiH_eq, hz0, verifyHyperCells_eq]

def verifyHyperNodeCore (useSym : Bool) (segs : SegsT) (st : List SideChoices) (bp : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat) : FastNode → Bool
  | .empty steps =>
    (evalHyperContractSym useSym segs bp act b steps).isNone
  | .leaf steps cert =>
    match evalHyperContractSym useSym segs bp act b steps with
    | none => true
    | some b' => verifyHyperLeaf segs st bp act b' cert
  | .splitVar steps j left right =>
    match evalHyperContractSym useSym segs bp act b steps with
    | none => true
    | some b' =>
      match b'.getN j with
      | (lo, hi) =>
        strictInt (fdivU (iadd lo hi) uz2) fun mid =>
          ilt lo mid && ilt mid hi &&
          b'.withSetU j lo mid (fun bL => verifyHyperNodeCore useSym segs st bp bL act actLen left) &&
          b'.withSetU j mid hi (fun bR => verifyHyperNodeCore useSym segs st bp bR act actLen right)
  | .splitPlane steps ux uy N M left right =>
    match evalHyperContractSym useSym segs bp act b steps with
    | none => true
    | some b' =>
      strictInt (imul uzS N) fun lim =>
        Nat.ble actLen (nat_lit 4000) &&
        ile uz0 N && ile (iadd (imul ux ux) (imul uy uy)) (imul N N) &&
        ilt uz0 M && ilt M lim &&
        strictInt (isub lim M) fun mr =>
          verifyHyperNodeCore useSym segs st bp b' (ptreeInsertU act actLen (ux, uy, M)) (Nat.succ actLen) left &&
          verifyHyperNodeCore useSym segs st bp b' (ptreeInsertU act actLen (ineg ux, ineg uy, mr)) (Nat.succ actLen) right

def verifyHyperNode (useSym : Bool) (segs : SegsT) (st : List SideChoices) (bp : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat) (fn : FastNode) : Bool :=
  withStrictSegsT segs fun segs' => verifyHyperNodeCore useSym segs' st bp b act actLen fn

private theorem verifyHyperNodeCore_eq (useSym : Bool) (segs : SegsT) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) :
    ∀ (fn : FastNode) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat),
      verifyHyperNodeCore useSym segs st bp b act actLen fn =
      verifyUltraNode useSym segs st bp b act actLen fn
  | .empty steps, b, act, _ => by
    dsimp only [verifyHyperNodeCore, verifyUltraNode]
    rw [evalHyperContractSym_eq]
  | .leaf steps cert, b, act, _ => by
    dsimp only [verifyHyperNodeCore, verifyUltraNode]
    rw [evalHyperContractSym_eq]
    cases evalContractSymFast useSym segs bp act b steps with
    | none => rfl
    | some b' => exact verifyHyperLeaf_eq segs st bp act b' cert
  | .splitVar steps j left right, b, act, actLen => by
    dsimp only [verifyHyperNodeCore, verifyUltraNode]
    rw [evalHyperContractSym_eq]
    cases evalContractSymFast useSym segs bp act b steps with
    | none => rfl
    | some b' =>
      dsimp only
      cases b'.getN j with
      | mk lo hi =>
        dsimp only
        have hz2 : uz2 = z2 := rfl; rw [hz2, strictInt_eq, strictInt_eq]
        have hws : ∀ (a c : ℤ) (k : BoxT → Bool), b'.withSetU j a c k = k (b'.setU j a c) := by
          intro a c k; unfold BoxT.setU BoxT.withSetU; simp only [strictInt_eq]; cases b'
          match j with
          | 0 | 1 | 2 | 3 | _ + 4 => rfl
        simp only [hws]
        rw [verifyHyperNodeCore_eq useSym segs st bp left _ act actLen,
            verifyHyperNodeCore_eq useSym segs st bp right _ act actLen]
  | .splitPlane steps ux uy N M left right, b, act, actLen => by
    dsimp only [verifyHyperNodeCore, verifyUltraNode]
    rw [evalHyperContractSym_eq]
    cases evalContractSymFast useSym segs bp act b steps with
    | none => rfl
    | some b' =>
      dsimp only
      rw [strictInt_eq]
      have hz0 : uz0 = z0 := rfl; have hzS : uzS = zS := rfl; have h4000 : (nat_lit 4000) = 4000 := rfl
      rw [hz0, hzS, h4000, strictInt_eq, strictInt_eq]
      rw [verifyHyperNodeCore_eq useSym segs st bp left b' _ (Nat.succ actLen),
          verifyHyperNodeCore_eq useSym segs st bp right b' _ (Nat.succ actLen)]

theorem verifyHyperNode_eq (useSym : Bool) (segs : SegsT) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat) (fn : FastNode) :
    verifyHyperNode useSym segs st bp b act actLen fn =
    verifyUltraNode useSym segs st bp b act actLen fn := by
  unfold verifyHyperNode
  rw [withStrictSegsT_eq]
  exact verifyHyperNodeCore_eq useSym segs st bp fn b act actLen

def checkHyperSplitVar (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (steps : List FastRule) (j : Nat) (bL bR : BoxT) : Bool :=
  withStrictSegsT segs fun segs' =>
  match evalHyperContractSym useSym segs' bp act b steps with
  | none => true
  | some b' =>
    match b'.getN j with
    | (lo, hi) =>
      strictInt (fdivU (iadd lo hi) uz2) fun mid =>
        ilt lo mid && ilt mid hi &&
        (b'.setU j lo mid == bL) &&
        (b'.setU j mid hi == bR)

theorem hyperNode_splitVar_cut
    {useSym : Bool} {segs : SegsT} {st : List SideChoices} {bp act : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {b bL bR : BoxT} {steps : List FastRule} {j : Nat}
    {left right : FastNode}
    (hL : verifyHyperNode useSym segs st bp bL act actLen left = true)
    (hR : verifyHyperNode useSym segs st bp bR act actLen right = true)
    (hStep : checkHyperSplitVar useSym segs bp act b steps j bL bR = true) :
    verifyHyperNode useSym segs st bp b act actLen (.splitVar steps j left right) = true := by
  rw [verifyHyperNode_eq] at hL hR ⊢
  refine ultraNode_splitVar_cut hL hR ?_
  unfold checkHyperSplitVar at hStep
  rw [withStrictSegsT_eq, evalHyperContractSym_eq] at hStep
  unfold checkUltraSplitVar
  cases hEv : evalContractSymFast useSym segs bp act b steps with
  | none => rfl
  | some b' =>
    rw [hEv] at hStep
    dsimp only at hStep ⊢
    cases hbj : b'.getN j with
    | mk lo hi =>
      rw [hbj] at hStep
      exact hStep

def checkHyperSplitPlane (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (actLen : Nat) (b : BoxT) (steps : List FastRule) (ux uy N M : ℤ)
    (bMid : BoxT) (actL actR : PTree (ℤ × ℤ × ℤ)) : Bool :=
  withStrictSegsT segs fun segs' =>
  match evalHyperContractSym useSym segs' bp act b steps with
  | none => true
  | some b' =>
    strictInt (imul uzS N) fun lim =>
      Nat.ble actLen (nat_lit 4000) &&
      ile uz0 N && ile (iadd (imul ux ux) (imul uy uy)) (imul N N) &&
      ilt uz0 M && ilt M lim &&
      (b' == bMid) &&
      strictInt (isub lim M) fun mr =>
        (ptreeInsertU act actLen (ux, uy, M) == actL) &&
        (ptreeInsertU act actLen (ineg ux, ineg uy, mr) == actR)

theorem hyperNode_splitPlane_cut
    {useSym : Bool} {segs : SegsT} {st : List SideChoices} {bp act actL actR : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {b bMid : BoxT} {steps : List FastRule} {ux uy N M : ℤ}
    {left right : FastNode}
    (hL : verifyHyperNode useSym segs st bp bMid actL (actLen + 1) left = true)
    (hR : verifyHyperNode useSym segs st bp bMid actR (actLen + 1) right = true)
    (hStep : checkHyperSplitPlane useSym segs bp act actLen b steps ux uy N M bMid actL actR = true) :
    verifyHyperNode useSym segs st bp b act actLen (.splitPlane steps ux uy N M left right) = true := by
  rw [verifyHyperNode_eq] at hL hR ⊢
  refine ultraNode_splitPlane_cut hL hR ?_
  unfold checkHyperSplitPlane at hStep
  rw [withStrictSegsT_eq, evalHyperContractSym_eq] at hStep
  unfold checkUltraSplitPlane
  cases hEv : evalContractSymFast useSym segs bp act b steps with
  | none => rfl
  | some b' =>
    rw [hEv] at hStep
    dsimp only at hStep ⊢
    rw [strictInt_eq] at hStep
    exact hStep

theorem pairJobHyper_intro
    {ym qi : (ℚ × ℚ) × (ℚ × ℚ)} {sQi sYm : SegSpec} {useSym : Bool}
    {st : List SideChoices}
    {bp : PTree (ℤ × ℤ × ℤ)} {bpList : List (ℤ × ℤ × ℤ)}
    {fn : FastNode}
    (hQi : checkQiSeg qi sQi = true)
    (hYm : checkYmSeg ym sYm = true)
    (hOrd : checkSideTableOrd st = true)
    (hBp : bp = ptreeOfList bpList)
    (hLen : decide (bpList.length ≤ 4095) = true)
    (hTree : verifyHyperNode useSym (mkPairSegsT sQi sYm) st bp initBoxT .empty 0 fn = true) :
    verifyOnePairJob ym qi useSym (Array.mk bpList)
      (fun segs b act c => verifyPlacementLeaf segs st (Array.mk bpList) b act c)
      ⟨mkPairSegs sQi sYm, fn.toCertNode⟩ = true := by
  rw [verifyHyperNode_eq] at hTree
  exact pairJobUltra_intro hQi hYm hOrd hBp hLen hTree

end TruthMines.LebesgueUniversalCovering
