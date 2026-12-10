import TruthMines.LebesgueUniversalCovering.HyperTreeCert

/-!
# Strict Cone-Cached & Spine-Forced Kernel Evaluator (`TurboTreeCert`)

Eliminates the remaining call-by-name WHNF bottlenecks in `HyperTreeCert`:
1. Pre-evaluates the sixteen hottest cones (`wId = 8..23`) once per leaf via `withConePool16`
   (`strictOpt`), eliminating `let cp := mkConePool ct` call-by-name duplication across all
   support queries in a bracket leaf.
2. Forces `PTree` insertion spines strictly in CPS (`withPTreeInsertU`) during `buildSrcTreeT`,
   `buildConeTreeT`, and `.splitPlane`, so `PTree` arguments are always WHNF `.node` trees with
   zero unevaluated `ptreeInsertU` chains.
3. Normalizes `SegSpec.varId` (`Fin 5`) once at `verifyTurboNode` entry into raw `nat_lit` indices
   (`SegSpecT` / `SegsTurbo`), replaces struct-projection accessors with raw `nat_lit` pattern
   matching (`boxGetT`, `boxWithSetT`, `epsGetT`, `sideGetT`), and unfolds `SideTable`, base-plane
   `PTree` root, and root `BoxT` once per `decide +kernel` subtree.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

/-! ## Strict CPS Normalizers & Spine-Forced `PTree` Insertion -/

def strictNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k (nat_lit 0)
  | .succ m => k (Nat.succ m)

private theorem strictNat_eq {α : Type} (n : Nat) (k : Nat → α) :
    strictNat n k = k n := by
  cases n <;> rfl

def strictOpt {α β : Type} (o : Option α) (k : Option α → β) : β :=
  match o with
  | none => k none
  | some x => k (some x)

private theorem strictOpt_eq {α β : Type} (o : Option α) (k : Option α → β) :
    strictOpt o k = k o := by
  cases o <;> rfl

def withStrictPairZ {α : Type} (p : ℤ × ℤ) (k : ℤ × ℤ → α) : α :=
  match p with
  | (a, b) => strictInt a fun a' => strictInt b fun b' => k (a', b')

private theorem withStrictPairZ_eq {α : Type} (p : ℤ × ℤ) (k : ℤ × ℤ → α) :
    withStrictPairZ p k = k p := by
  cases p; unfold withStrictPairZ; simp only [strictInt_eq]

def withStrictBoxT {α : Type} (b : BoxT) (k : BoxT → α) : α :=
  match b with
  | ⟨b0, b1, b2, b3, b4⟩ =>
    withStrictPairZ b0 fun b0' => withStrictPairZ b1 fun b1' =>
    withStrictPairZ b2 fun b2' => withStrictPairZ b3 fun b3' =>
    withStrictPairZ b4 fun b4' => k ⟨b0', b1', b2', b3', b4'⟩

private theorem withStrictBoxT_eq {α : Type} (b : BoxT) (k : BoxT → α) :
    withStrictBoxT b k = k b := by
  cases b; unfold withStrictBoxT; simp only [withStrictPairZ_eq]

def withStrictList {α β : Type} : List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k => withStrictList xs fun xs' => k (x :: xs')

private theorem withStrictList_eq {α β : Type} :
    ∀ (xs : List α) (k : List α → β), withStrictList xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by
    dsimp only [withStrictList]
    exact withStrictList_eq xs (fun xs' => k (x :: xs'))

def withStrictPTreeRoot {α β : Type} (t : PTree α) (k : PTree α → β) : β :=
  match t with
  | .empty => k .empty
  | .node v l r => k (.node v l r)

private theorem withStrictPTreeRoot_eq {α β : Type} (t : PTree α) (k : PTree α → β) :
    withStrictPTreeRoot t k = k t := by
  cases t <;> rfl

def withPTreeInsRaw {α β : Type} : Nat → PTree α → Nat → α → (PTree α → β) → β
  | 0, t, _, _, k => k t
  | .succ f, .empty, n, v, k =>
    if Nat.beq n (nat_lit 0) then k (.node (some v) .empty .empty)
    else if Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0) then
      withPTreeInsRaw f .empty (Nat.sub (Nat.div n (nat_lit 2)) (nat_lit 1)) v fun l' =>
        k (.node none l' .empty)
    else
      withPTreeInsRaw f .empty (Nat.div n (nat_lit 2)) v fun r' =>
        k (.node none .empty r')
  | .succ f, .node cur l r, n, v, k =>
    if Nat.beq n (nat_lit 0) then k (.node (some v) l r)
    else if Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0) then
      withPTreeInsRaw f l (Nat.sub (Nat.div n (nat_lit 2)) (nat_lit 1)) v fun l' =>
        k (.node cur l' r)
    else
      withPTreeInsRaw f r (Nat.div n (nat_lit 2)) v fun r' =>
        k (.node cur l r')

private theorem withPTreeInsRaw_eq {α β : Type} :
    ∀ (f : Nat) (t : PTree α) (n : Nat) (v : α) (k : PTree α → β),
      withPTreeInsRaw f t n v k = k (ptreeInsRaw f t n v)
  | 0, _, _, _, _ => rfl
  | .succ f, .empty, n, v, k => by
    dsimp only [withPTreeInsRaw, ptreeInsRaw]
    cases Nat.beq n (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, withPTreeInsRaw_eq f]
      · simp only [↓reduceIte, withPTreeInsRaw_eq f]
    · rfl
  | .succ f, .node cur l r, n, v, k => by
    dsimp only [withPTreeInsRaw, ptreeInsRaw]
    cases Nat.beq n (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, withPTreeInsRaw_eq f]
      · simp only [↓reduceIte, withPTreeInsRaw_eq f]
    · rfl

def withPTreeInsertU {α β : Type} (t : PTree α) (n : Nat) (v : α) (k : PTree α → β) : β :=
  withPTreeInsRaw (nat_lit 12) t n v k

private theorem withPTreeInsertU_eq {α β : Type} (t : PTree α) (n : Nat) (v : α) (k : PTree α → β) :
    withPTreeInsertU t n v k = k (ptreeInsertU t n v) :=
  withPTreeInsRaw_eq (nat_lit 12) t n v k

/-! ## Raw `nat_lit` Destructuring Accessors & Zero-`Fin` Contraction Engine -/

def boxGetT (b : BoxT) (i : Nat) : ℤ × ℤ :=
  match b with
  | ⟨x0, x1, x2, x3, x4⟩ =>
    if Nat.ble i (nat_lit 1) then (if Nat.beq i (nat_lit 0) then x0 else x1)
    else if Nat.ble i (nat_lit 3) then (if Nat.beq i (nat_lit 2) then x2 else x3)
    else x4

private theorem boxGetT_eq (b : BoxT) (i : Nat) : boxGetT b i = b.getN i := by
  cases b; rfl

def boxWithSetT {α : Type} (b : BoxT) (i : Nat) (lo hi : ℤ) (cont : BoxT → α) : α :=
  strictInt lo fun lo' =>
  strictInt hi fun hi' =>
    match b with
    | ⟨x0, x1, x2, x3, x4⟩ =>
      if Nat.ble i (nat_lit 1) then
        if Nat.beq i (nat_lit 0) then cont ⟨(lo', hi'), x1, x2, x3, x4⟩
        else cont ⟨x0, (lo', hi'), x2, x3, x4⟩
      else if Nat.ble i (nat_lit 3) then
        if Nat.beq i (nat_lit 2) then cont ⟨x0, x1, (lo', hi'), x3, x4⟩
        else cont ⟨x0, x1, x2, (lo', hi'), x4⟩
      else cont ⟨x0, x1, x2, x3, (lo', hi')⟩

private theorem boxWithSetT_eq {α : Type} (b : BoxT) (i : Nat) (lo hi : ℤ) (cont : BoxT → α) :
    boxWithSetT b i lo hi cont = b.withSetU i lo hi cont := by
  cases b; rfl

def boxSetT (b : BoxT) (i : Nat) (lo hi : ℤ) : BoxT :=
  boxWithSetT b i lo hi id

private theorem boxSetT_eq (b : BoxT) (i : Nat) (lo hi : ℤ) :
    boxSetT b i lo hi = b.setU i lo hi :=
  boxWithSetT_eq b i lo hi id

def epsGetT (e : EndPts8) (i : Nat) : SegEP :=
  match e with
  | ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ =>
    if Nat.ble i (nat_lit 3) then
      if Nat.ble i (nat_lit 1) then (if Nat.beq i (nat_lit 0) then e0 else e1)
      else (if Nat.beq i (nat_lit 2) then e2 else e3)
    else
      if Nat.ble i (nat_lit 5) then (if Nat.beq i (nat_lit 4) then e4 else e5)
      else (if Nat.beq i (nat_lit 6) then e6 else e7)

private theorem epsGetT_eq (e : EndPts8) (i : Nat) : epsGetT e i = e.getN i := by
  cases e; rfl

def sideGetT (sc : SideChoices) (i : Nat) : QuerySpec :=
  match sc with
  | ⟨c0, c1, c2, c3⟩ =>
    if Nat.ble i (nat_lit 1) then (if Nat.beq i (nat_lit 0) then c0 else c1)
    else (if Nat.beq i (nat_lit 2) then c2 else c3)

private theorem sideGetT_eq (sc : SideChoices) (i : Nat) : sideGetT sc i = sideGetN sc i := by
  cases sc; rfl

structure SegSpecTurbo where
  v : Nat
  x : ℤ
  y : ℤ
  dx : ℤ
  dy : ℤ

structure SegsTurbo where
  sA : SegSpecTurbo
  sB : SegSpecTurbo
  sC : SegSpecTurbo
  sD : SegSpecTurbo
  sE : SegSpecTurbo
  sF : SegSpecTurbo
  sG : SegSpecTurbo
  sH : SegSpecTurbo

def toSegSpecTurbo (s : SegSpec) : SegSpecTurbo :=
  ⟨s.varId.val, s.x, s.y, s.dx, s.dy⟩

def toSegsTurbo (s : SegsT) : SegsTurbo :=
  ⟨toSegSpecTurbo s.s0, toSegSpecTurbo s.s1, toSegSpecTurbo s.s2, toSegSpecTurbo s.s3,
   toSegSpecTurbo s.s4, toSegSpecTurbo s.s5, toSegSpecTurbo s.s6, toSegSpecTurbo s.s7⟩

def withStrictNatFive {α : Type} (n : Nat) (k : Nat → α) : α :=
  if Nat.ble n (nat_lit 1) then
    if Nat.beq n (nat_lit 0) then k (nat_lit 0) else k (nat_lit 1)
  else if Nat.ble n (nat_lit 3) then
    if Nat.beq n (nat_lit 2) then k (nat_lit 2) else k (nat_lit 3)
  else k (nat_lit 4)

private theorem withStrictNatFive_fin (v : Fin 5) {α : Type} (k : Nat → α) :
    withStrictNatFive v.val k = k v.val := by
  match v with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
  | ⟨_ + 5, h⟩ => omega

def withStrictSegTurbo {α : Type} (s : SegSpec) (k : SegSpecTurbo → α) : α :=
  match s with
  | ⟨v, x, y, dx, dy⟩ =>
    withStrictNatFive v.val fun v' =>
    strictInt x fun x' => strictInt y fun y' =>
    strictInt dx fun dx' => strictInt dy fun dy' =>
      k ⟨v', x', y', dx', dy'⟩

private theorem withStrictSegTurbo_eq {α : Type} (s : SegSpec) (k : SegSpecTurbo → α) :
    withStrictSegTurbo s k = k (toSegSpecTurbo s) := by
  cases s with
  | mk v x y dx dy =>
    unfold withStrictSegTurbo toSegSpecTurbo
    dsimp only
    rw [withStrictNatFive_fin]
    simp only [strictInt_eq]

def withStrictSegsTurbo {α : Type} (s : SegsT) (k : SegsTurbo → α) : α :=
  match s with
  | ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ =>
    withStrictSegTurbo s0 fun s0' => withStrictSegTurbo s1 fun s1' =>
    withStrictSegTurbo s2 fun s2' => withStrictSegTurbo s3 fun s3' =>
    withStrictSegTurbo s4 fun s4' => withStrictSegTurbo s5 fun s5' =>
    withStrictSegTurbo s6 fun s6' => withStrictSegTurbo s7 fun s7' =>
      k ⟨s0', s1', s2', s3', s4', s5', s6', s7'⟩

private theorem withStrictSegsTurbo_eq {α : Type} (s : SegsT) (k : SegsTurbo → α) :
    withStrictSegsTurbo s k = k (toSegsTurbo s) := by
  cases s
  unfold withStrictSegsTurbo toSegsTurbo
  simp only [withStrictSegTurbo_eq]

def segsTurboGet (s : SegsTurbo) (i : Nat) : SegSpecTurbo :=
  match s with
  | ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ =>
    if Nat.ble i (nat_lit 3) then
      if Nat.ble i (nat_lit 1) then (if Nat.beq i (nat_lit 0) then s0 else s1)
      else (if Nat.beq i (nat_lit 2) then s2 else s3)
    else
      if Nat.ble i (nat_lit 5) then (if Nat.beq i (nat_lit 4) then s4 else s5)
      else (if Nat.beq i (nat_lit 6) then s6 else s7)

private theorem segsTurboGet_eq (s : SegsT) (i : Nat) :
    segsTurboGet (toSegsTurbo s) i = toSegSpecTurbo (s.getN i) := by
  cases s
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

def applyAxisT (b : BoxT) (i : Nat) (e A : ℤ) : Option BoxT :=
  match boxGetT b i with
  | (bi1, bi2) =>
    if ilt uz0 e then
      strictInt (imin bi2 (cdivU A e)) fun nhi =>
        if ile bi1 nhi then boxWithSetT b i bi1 nhi some else none
    else if ilt e uz0 then
      strictInt (imax bi1 (fdivU A e)) fun nlo =>
        if ile nlo bi2 then boxWithSetT b i nlo bi2 some else none
    else if ile uz0 A then some b else none

private theorem applyAxisT_eq (b : BoxT) (i : Fin 5) (e A : ℤ) :
    applyAxisT b i.val e A = applyAxisH b i e A := by
  unfold applyAxisT applyAxisH
  rw [boxGetT_eq]
  cases b.getN i.val with
  | mk bi1 bi2 =>
    dsimp only
    simp only [boxWithSetT_eq]

def applyRuleT (b : BoxT) (i j : Nat) (e f c : ℤ) : Option BoxT :=
  match boxGetT b j with
  | (bj1, bj2) =>
    strictInt (isub c (imul f (if ile uz0 f then bj1 else bj2))) fun A =>
      match applyAxisT b i e A with
      | none => none
      | some b1 =>
        match boxGetT b1 i with
        | (bi1', bi2') =>
          strictInt (isub c (imul e (if ile uz0 e then bi1' else bi2'))) fun B =>
            applyAxisT b1 j f B

private theorem applyRuleT_eq (b : BoxT) (i j : Fin 5) (e f c : ℤ) :
    applyRuleT b i.val j.val e f c = applyRuleH b i j e f c := by
  unfold applyRuleT applyRuleH
  rw [boxGetT_eq]
  cases b.getN j.val with
  | mk bj1 bj2 =>
    dsimp only
    rw [strictInt_eq, strictInt_eq, applyAxisT_eq]
    cases applyAxisH b i e _ with
    | none => rfl
    | some b1 =>
      dsimp only
      rw [boxGetT_eq]
      cases b1.getN i.val with
      | mk bi1' bi2' =>
        dsimp only
        simp only [strictInt_eq, applyAxisT_eq]

def stepTurboRule (segs : SegsTurbo) (bp act : PTree (ℤ × ℤ × ℤ)) (b : BoxT) :
    FastRule → Option (Option BoxT)
  | .diam m k ux uy N =>
    if ile uz0 N && ile (iadd (imul ux ux) (imul uy uy)) (imul N N) then
      match segsTurboGet segs m, segsTurboGet segs k with
      | ⟨vm, xm, ym, dxm, dym⟩, ⟨vk, xk, yk, dxk, dyk⟩ =>
        strictInt (iadd (imul ux dxm) (imul uy dym)) fun e =>
        strictInt (isub (ineg (imul ux dxk)) (imul uy dyk)) fun f =>
        strictInt (imul (iadd (isub (isub (imul uzS N) (imul ux (isub xm xk)))
                    (imul uy (isub ym yk)))
                    (imul uz4 (iadd (iabsUltra ux) (iabsUltra uy)))) uzS) fun c =>
          some (applyRuleT b vm vk e f c)
    else none
  | .base idx m =>
    match ptreeFindU bp idx with
    | none => none
    | some (ux, uy, h) =>
      match segsTurboGet segs m with
      | ⟨vm, xm, ym, dxm, dym⟩ =>
        strictInt (iadd (imul ux dxm) (imul uy dym)) fun e =>
        strictInt (imul (iadd (isub (isub h (imul xm ux)) (imul ym uy))
                    (imul uz2 (iadd (iabsUltra ux) (iabsUltra uy)))) uzS) fun c =>
          some (applyRuleT b vm vm e uz0 c)
  | .active idx m =>
    match ptreeFindU act idx with
    | none => none
    | some (ux, uy, h) =>
      match segsTurboGet segs m with
      | ⟨vm, xm, ym, dxm, dym⟩ =>
        strictInt (iadd (imul ux dxm) (imul uy dym)) fun e =>
        strictInt (imul (iadd (isub (isub h (imul xm ux)) (imul ym uy))
                    (imul uz2 (iadd (iabsUltra ux) (iabsUltra uy)))) uzS) fun c =>
          some (applyRuleT b vm vm e uz0 c)

private theorem stepTurboRule_eq (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (fr : FastRule) :
    stepTurboRule (toSegsTurbo segs) bp act b fr = stepHyperRule segs bp act b fr := by
  cases fr with
  | diam m k ux uy N =>
    dsimp only [stepTurboRule, stepHyperRule]
    rw [segsTurboGet_eq, segsTurboGet_eq]
    cases segs.getN m; cases segs.getN k
    dsimp only [toSegSpecTurbo]
    cases (ile uz0 N && ile (iadd (imul ux ux) (imul uy uy)) (imul N N))
    · rfl
    · simp only [↓reduceIte, strictInt_eq, applyRuleT_eq]
  | base idx m =>
    dsimp only [stepTurboRule, stepHyperRule]
    cases ptreeFindU bp idx with
    | none => rfl
    | some pl =>
      rcases pl with ⟨ux, uy, h⟩
      rw [segsTurboGet_eq]
      cases segs.getN m
      dsimp only [toSegSpecTurbo]
      simp only [strictInt_eq, applyRuleT_eq]
  | active idx m =>
    dsimp only [stepTurboRule, stepHyperRule]
    cases ptreeFindU act idx with
    | none => rfl
    | some pl =>
      rcases pl with ⟨ux, uy, h⟩
      rw [segsTurboGet_eq]
      cases segs.getN m
      dsimp only [toSegSpecTurbo]
      simp only [strictInt_eq, applyRuleT_eq]

def contractTurbo (segs : SegsTurbo) (bp act : PTree (ℤ × ℤ × ℤ)) :
    BoxT → List FastRule → Option BoxT
  | b, [] => some b
  | b, fr :: rest =>
    match stepTurboRule segs bp act b fr with
    | none => contractTurbo segs bp act b rest
    | some none => none
    | some (some b') => contractTurbo segs bp act b' rest

private theorem contractTurbo_eq (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ)) :
    ∀ (b : BoxT) (steps : List FastRule),
      contractTurbo (toSegsTurbo segs) bp act b steps = contractHyper segs bp act b steps
  | _, [] => rfl
  | b, fr :: rest => by
    dsimp only [contractTurbo, contractHyper]
    rw [stepTurboRule_eq]
    cases stepHyperRule segs bp act b fr with
    | none => exact contractTurbo_eq segs bp act b rest
    | some ob =>
      cases ob with
      | none => rfl
      | some b' => exact contractTurbo_eq segs bp act b' rest

def applySymRuleT (b : BoxT) : Option BoxT :=
  applyRuleT b (nat_lit 3) (nat_lit 0) uz1 uzn1 uz0

private theorem applySymRuleT_eq (b : BoxT) : applySymRuleT b = applySymRuleH b :=
  applyRuleT_eq b ⟨3, by decide⟩ ⟨0, by decide⟩ uz1 uzn1 uz0

def evalTurboContractSym (useSym : Bool) (segs : SegsTurbo) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (steps : List FastRule) : Option BoxT :=
  match (if useSym then applySymRuleT b else some b) with
  | none => none
  | some b1 =>
    match contractTurbo segs bp act b1 steps with
    | none => none
    | some b2 => if useSym then applySymRuleT b2 else some b2

private theorem evalTurboContractSym_eq (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (steps : List FastRule) :
    evalTurboContractSym useSym (toSegsTurbo segs) bp act b steps =
    evalHyperContractSym useSym segs bp act b steps := by
  unfold evalTurboContractSym evalHyperContractSym
  cases useSym
  · simp only [Bool.false_eq_true, ↓reduceIte, contractTurbo_eq]; rfl
  · simp only [↓reduceIte, applySymRuleT_eq, contractTurbo_eq]; rfl

/-! ## Strict `EndPts8`, Spine-Forced `PTree` Builders, and Wide Pre-Forced Cone Cache -/

def withSegEPT {α : Type} (sm : SegSpecTurbo) (iv : ℤ × ℤ) (k : SegEP → α) : α :=
  match sm, iv with
  | ⟨_, x, y, dx, dy⟩, (lo, hi) =>
    strictInt (iadd x (fdivU (imul dx lo) uzS)) fun p0 =>
    strictInt (iadd y (fdivU (imul dy lo) uzS)) fun p1 =>
    strictInt (iadd x (fdivU (imul dx hi) uzS)) fun q0 =>
    strictInt (iadd y (fdivU (imul dy hi) uzS)) fun q1 =>
      k ⟨p0, p1, q0, q1⟩

def withEndPtsTurbo {α : Type} (s : SegsTurbo) (b : BoxT) (k : EndPts8 → α) : α :=
  match s with
  | ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ =>
    withSegEPT s0 (boxGetT b s0.v) fun e0 =>
    withSegEPT s1 (boxGetT b s1.v) fun e1 =>
    withSegEPT s2 (boxGetT b s2.v) fun e2 =>
    withSegEPT s3 (boxGetT b s3.v) fun e3 =>
    withSegEPT s4 (boxGetT b s4.v) fun e4 =>
    withSegEPT s5 (boxGetT b s5.v) fun e5 =>
    withSegEPT s6 (boxGetT b s6.v) fun e6 =>
    withSegEPT s7 (boxGetT b s7.v) fun e7 =>
      k ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩

private theorem withEndPtsTurbo_eq {α : Type} (s : SegsT) (b : BoxT) (k : EndPts8 → α) :
    withEndPtsTurbo (toSegsTurbo s) b k = withEndPts8H s b k := by
  rcases s with ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩,
                 ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩⟩
  cases b
  rfl

def evalTurboPlaneSrc (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) :
    FastPlaneSrc → Option (ℤ × ℤ × ℤ)
  | .disk m ux uy N =>
    if ile uz0 N && ile (iadd (imul ux ux) (imul uy uy)) (imul N N) then
      strictInt (iadd (imul N uzS) (projEPH (epsGetT eps m) ux uy)) fun h =>
        some (ux, uy, h)
    else none
  | .base idx => ptreeFindU bp idx
  | .active idx => ptreeFindU act idx

private theorem evalTurboPlaneSrc_eq (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ))
    (fs : FastPlaneSrc) :
    evalTurboPlaneSrc eps bp act fs = evalHyperPlaneSrc eps bp act fs := by
  cases fs with
  | disk m ux uy N =>
    dsimp only [evalTurboPlaneSrc, evalHyperPlaneSrc]
    rw [epsGetT_eq]
  | base _ => rfl
  | active _ => rfl

def buildSrcTreeT (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) :
    List FastPlaneSrc → Nat → PTree (ℤ × ℤ × ℤ) → Option (PTree (ℤ × ℤ × ℤ))
  | [], _, acc => some acc
  | fs :: rest, idx, acc =>
    if Nat.ble (nat_lit 4095) idx then none
    else match evalTurboPlaneSrc eps bp act fs with
      | none => none
      | some pl =>
        strictNat (Nat.add idx (nat_lit 1)) fun idx' =>
        withPTreeInsertU acc idx pl fun acc' =>
          buildSrcTreeT eps bp act rest idx' acc'

private theorem buildSrcTreeT_eq (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) :
    ∀ (srcs : List FastPlaneSrc) (idx : Nat) (acc : PTree (ℤ × ℤ × ℤ)),
      buildSrcTreeT eps bp act srcs idx acc = buildSrcTreeH eps bp act srcs idx acc
  | [], _, _ => rfl
  | fs :: rest, idx, acc => by
    unfold buildSrcTreeT buildSrcTreeH
    apply congrArg (if Nat.ble (nat_lit 4095) idx then none else ·)
    rw [evalTurboPlaneSrc_eq]
    cases evalHyperPlaneSrc eps bp act fs with
    | none => rfl
    | some pl =>
      dsimp only
      rw [strictNat_eq, withPTreeInsertU_eq]
      exact buildSrcTreeT_eq eps bp act rest (Nat.succ idx) (ptreeInsertU acc idx pl)

def buildConeTreeT (srcTree : PTree (ℤ × ℤ × ℤ)) :
    List (Nat × Nat) → Nat → PTree ConeVal → Option (PTree ConeVal)
  | [], _, acc => some acc
  | (ia, ib) :: rest, idx, acc =>
    if Nat.ble (nat_lit 4095) idx then none
    else match ptreeFindU srcTree ia, ptreeFindU srcTree ib with
      | some (ax, ay, ha), some (bx, by_, hb) =>
        strictInt (isub (imul ax by_) (imul ay bx)) fun d =>
          if ilt uz0 d then
            strictInt (imul d uzS) fun dzS =>
            strictNat (Nat.add idx (nat_lit 1)) fun idx' =>
            withPTreeInsertU acc idx ⟨ax, ay, ha, bx, by_, hb, dzS⟩ fun acc' =>
              buildConeTreeT srcTree rest idx' acc'
          else none
      | _, _ => none

private theorem buildConeTreeT_eq (srcTree : PTree (ℤ × ℤ × ℤ)) :
    ∀ (cones : List (Nat × Nat)) (idx : Nat) (acc : PTree ConeVal),
      buildConeTreeT srcTree cones idx acc = buildConeTreeH srcTree cones idx acc
  | [], _, _ => rfl
  | (ia, ib) :: rest, idx, acc => by
    unfold buildConeTreeT buildConeTreeH
    apply congrArg (if Nat.ble (nat_lit 4095) idx then none else ·)
    cases ptreeFindU srcTree ia with
    | none => rfl
    | some pa =>
      rcases pa with ⟨ax, ay, ha⟩
      cases ptreeFindU srcTree ib with
      | none => rfl
      | some pb =>
        rcases pb with ⟨bx, by_, hb⟩
        dsimp only
        simp only [strictInt_eq, strictNat_eq, withPTreeInsertU_eq]
        have hsucc : Nat.add idx (nat_lit 1) = Nat.succ idx := rfl
        rw [hsucc, buildConeTreeT_eq srcTree rest (Nat.succ idx) _]

structure ConePoolWide where
  cA : Option ConeVal
  cB : Option ConeVal
  cC : Option ConeVal
  cD : Option ConeVal
  cE : Option ConeVal
  cF : Option ConeVal
  cG : Option ConeVal
  cH : Option ConeVal
  cI : Option ConeVal
  cJ : Option ConeVal
  cK : Option ConeVal
  cL : Option ConeVal
  cM : Option ConeVal
  cN : Option ConeVal
  cO : Option ConeVal
  cP : Option ConeVal
  tree : PTree ConeVal

def mkConePoolWide (ct : PTree ConeVal) : ConePoolWide :=
  ⟨ptreeFindU ct (nat_lit 0), ptreeFindU ct (nat_lit 1), ptreeFindU ct (nat_lit 2), ptreeFindU ct (nat_lit 3),
   ptreeFindU ct (nat_lit 4), ptreeFindU ct (nat_lit 5), ptreeFindU ct (nat_lit 6), ptreeFindU ct (nat_lit 7),
   ptreeFindU ct (nat_lit 8), ptreeFindU ct (nat_lit 9), ptreeFindU ct (nat_lit 10), ptreeFindU ct (nat_lit 11),
   ptreeFindU ct (nat_lit 12), ptreeFindU ct (nat_lit 13), ptreeFindU ct (nat_lit 14), ptreeFindU ct (nat_lit 15),
   ct⟩

def withConePoolWide {α : Type} (ct : PTree ConeVal) (k : ConePoolWide → α) : α :=
  strictOpt (ptreeFindU ct (nat_lit 0)) fun c0 =>
  strictOpt (ptreeFindU ct (nat_lit 1)) fun c1 =>
  strictOpt (ptreeFindU ct (nat_lit 2)) fun c2 =>
  strictOpt (ptreeFindU ct (nat_lit 3)) fun c3 =>
  strictOpt (ptreeFindU ct (nat_lit 4)) fun c4 =>
  strictOpt (ptreeFindU ct (nat_lit 5)) fun c5 =>
  strictOpt (ptreeFindU ct (nat_lit 6)) fun c6 =>
  strictOpt (ptreeFindU ct (nat_lit 7)) fun c7 =>
  strictOpt (ptreeFindU ct (nat_lit 8)) fun c8 =>
  strictOpt (ptreeFindU ct (nat_lit 9)) fun c9 =>
  strictOpt (ptreeFindU ct (nat_lit 10)) fun c10 =>
  strictOpt (ptreeFindU ct (nat_lit 11)) fun c11 =>
  strictOpt (ptreeFindU ct (nat_lit 12)) fun c12 =>
  strictOpt (ptreeFindU ct (nat_lit 13)) fun c13 =>
  strictOpt (ptreeFindU ct (nat_lit 14)) fun c14 =>
  strictOpt (ptreeFindU ct (nat_lit 15)) fun c15 =>
    k ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, ct⟩

private theorem withConePoolWide_eq {α : Type} (ct : PTree ConeVal) (k : ConePoolWide → α) :
    withConePoolWide ct k = k (mkConePoolWide ct) := by
  unfold withConePoolWide mkConePoolWide
  simp only [strictOpt_eq]

def ConePoolWide.getW (cp : ConePoolWide) (wId : Nat) : Option ConeVal :=
  match cp with
  | ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, tree⟩ =>
    if Nat.ble wId (nat_lit 23) then
      if Nat.ble wId (nat_lit 15) then
        if Nat.ble wId (nat_lit 11) then
          if Nat.ble wId (nat_lit 9) then (if Nat.beq wId (nat_lit 8) then c0 else c1)
          else (if Nat.beq wId (nat_lit 10) then c2 else c3)
        else
          if Nat.ble wId (nat_lit 13) then (if Nat.beq wId (nat_lit 12) then c4 else c5)
          else (if Nat.beq wId (nat_lit 14) then c6 else c7)
      else
        if Nat.ble wId (nat_lit 19) then
          if Nat.ble wId (nat_lit 17) then (if Nat.beq wId (nat_lit 16) then c8 else c9)
          else (if Nat.beq wId (nat_lit 18) then c10 else c11)
        else
          if Nat.ble wId (nat_lit 21) then (if Nat.beq wId (nat_lit 20) then c12 else c13)
          else (if Nat.beq wId (nat_lit 22) then c14 else c15)
    else
      ptreeFindU tree (Nat.sub wId (nat_lit 8))

private theorem conePoolWide_getW_eq (ct : PTree ConeVal) (wId : Nat)
    (h : Nat.ble wId (nat_lit 7) = false) :
    (mkConePoolWide ct).getW wId = (mkConePool ct).getW wId := by
  match wId with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => cases h
  | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | _ + 24 => rfl

def evalTurboSup (eps : EndPts8) (cp : ConePoolWide) (vx vy : ℤ) (wId : Nat) : Option ℤ :=
  if Nat.ble wId (nat_lit 7) then
    strictInt (iadd uzS6 (cdivU (projEPH (epsGetT eps wId) vx vy) uzS)) some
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

private theorem evalTurboSup_eq (eps : EndPts8) (ct : PTree ConeVal) (vx vy : ℤ) (wId : Nat) :
    evalTurboSup eps (mkConePoolWide ct) vx vy wId = evalHyperSup eps (mkConePool ct) vx vy wId := by
  unfold evalTurboSup evalHyperSup
  cases hble : Nat.ble wId (nat_lit 7)
  · simp only [Bool.false_eq_true, ↓reduceIte, conePoolWide_getW_eq ct wId hble]; rfl
  · simp only [↓reduceIte, epsGetT_eq]

def evalTurboHexSup (eps : EndPts8) (cp : ConePoolWide) (rt : RotTick)
    (bx by_ : ℤ) (wId : Nat) : Option ℤ :=
  withPreRotVecH rt bx by_ fun vx vy => evalTurboSup eps cp vx vy wId

private theorem evalTurboHexSup_eq (eps : EndPts8) (ct : PTree ConeVal) (rt : RotTick)
    (bx by_ : ℤ) (wId : Nat) :
    evalTurboHexSup eps (mkConePoolWide ct) rt bx by_ wId =
      evalHyperHexSup eps (mkConePool ct) rt bx by_ wId := by
  unfold evalTurboHexSup evalHyperHexSup
  exact congrArg (withPreRotVecH rt bx by_) (funext fun vx => funext fun vy => evalTurboSup_eq eps ct vx vy wId)

def evalTurboHexRowAt (eps : EndPts8) (cp : ConePoolWide) (rt : RotTick)
    (w0 w1 w2 w3 w4 w5 : Nat) : Option HexRow :=
  match evalTurboHexSup eps cp rt uhexBx0 uhexBy0 w0,
        evalTurboHexSup eps cp rt uhexBx1 uhexBy1 w1,
        evalTurboHexSup eps cp rt uhexBx2 uhexBy2 w2,
        evalTurboHexSup eps cp rt uhexBx3 uhexBy3 w3,
        evalTurboHexSup eps cp rt uhexBx4 uhexBy4 w4,
        evalTurboHexSup eps cp rt uhexBx5 uhexBy5 w5 with
  | some u0, some u1, some u2, some u3, some u4, some u5 =>
    strictInt (isub uzhS u3) fun a0 => strictInt (isub u0 uzhS) fun b0 =>
    strictInt (isub uzhS u4) fun a1 => strictInt (isub u1 uzhS) fun b1 =>
    strictInt (isub uzhS u5) fun a2 => strictInt (isub u2 uzhS) fun b2 =>
    strictInt (isub uzhS u0) fun a3 => strictInt (isub u3 uzhS) fun b3 =>
    strictInt (isub uzhS u1) fun a4 => strictInt (isub u4 uzhS) fun b4 =>
    strictInt (isub uzhS u2) fun a5 => strictInt (isub u5 uzhS) fun b5 =>
      some ⟨(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5)⟩
  | _, _, _, _, _, _ => none

private theorem evalTurboHexRowAt_eq (eps : EndPts8) (ct : PTree ConeVal) (rt : RotTick)
    (w0 w1 w2 w3 w4 w5 : Nat) :
    evalTurboHexRowAt eps (mkConePoolWide ct) rt w0 w1 w2 w3 w4 w5 =
      evalHyperHexRowAt eps (mkConePool ct) rt w0 w1 w2 w3 w4 w5 := by
  unfold evalTurboHexRowAt evalHyperHexRowAt
  simp only [evalTurboHexSup_eq]
  rfl

/-! ## Strict Cone-Cached Side, Cell, Leaf, and Tree Evaluators -/

def verifyTurboSides (eps : EndPts8) (cp : ConePoolWide)
    (rfX rfY : RotFrame) (negTwoTol : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ) :
    List SideChoices → List FastSideCert → List PrevSide → Option (List PrevSide)
  | [], [], _ => some []
  | sc :: scs, .full ch sh wx wy :: fscs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    match sideGetT sc ch with
    | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
      strictInt (selectShiftRaw sh c0Lo c1Lo c2Lo) fun shift =>
        if ilt shift uzShiftLo || ilt uzShiftHi shift then none
        else
          withRotFrameH rfX qx19 qy19 fun vx1 vx2 =>
          match evalTurboSup eps cp vx1 vx2 wx with
          | none => none
          | some ux =>
            strictInt (evalExcessHyper sh shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fx0a fx0b fx1a fx1b fx2a fx2b ux) fun ex =>
              if !(ilt ex negTwoTol) then none
              else
                withRotFrameH rfY qx19 qy19 fun vy1 vy2 =>
                match evalTurboSup eps cp vy1 vy2 wy with
                | none => none
                | some uy =>
                  strictInt (evalExcessHyper sh shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) fun ey =>
                    if !(ilt ey negTwoTol) then none
                    else match verifyTurboSides eps cp rfX rfY negTwoTol fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs fscs pTail with
                      | none => none
                      | some restPs => some (⟨ch, sh, wy, ey⟩ :: restPs)
  | sc :: scs, .sameY wy :: fscs, ⟨ch, sh, _, prevEy⟩ :: pTail =>
    if !(ilt prevEy negTwoTol) then none
    else
      match sideGetT sc ch with
      | ⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩ =>
        strictInt (selectShiftRaw sh c0Lo c1Lo c2Lo) fun shift =>
          withRotFrameH rfY qx19 qy19 fun vy1 vy2 =>
          match evalTurboSup eps cp vy1 vy2 wy with
          | none => none
          | some uy =>
            strictInt (evalExcessHyper sh shift c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo fy0a fy0b fy1a fy1b fy2a fy2b uy) fun ey =>
              if !(ilt ey negTwoTol) then none
              else match verifyTurboSides eps cp rfX rfY negTwoTol fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs fscs pTail with
                | none => none
                | some restPs => some (⟨ch, sh, wy, ey⟩ :: restPs)
  | _, _, _ => none

private def rotVecPair (rf : RotFrame) (qx qy : ℤ) : ℤ × ℤ :=
  withRotFrameH rf qx qy Prod.mk

private theorem withRotFrameH_pair {β : Type} (rf : RotFrame) (qx qy : ℤ) (f : ℤ → ℤ → β) :
    withRotFrameH rf qx qy f = f (rotVecPair rf qx qy).1 (rotVecPair rf qx qy).2 := by
  cases rf; unfold rotVecPair withRotFrameH; simp only [strictInt_eq]

private theorem if_else_eqT {β : Type} {c : Bool} {t e1 e2 : β} (h : e1 = e2) :
    (if c then t else e1) = (if c then t else e2) := by
  cases c; exact h; rfl

private theorem verifyTurboSides_eq (eps : EndPts8) (ct : PTree ConeVal)
    (rfX rfY : RotFrame) (negTwoTol : ℤ)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ) :
    ∀ (scs : List SideChoices) (fscs : List FastSideCert) (prev : List PrevSide),
      verifyTurboSides eps (mkConePoolWide ct) rfX rfY negTwoTol fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs fscs prev =
      verifyHyperSides eps (mkConePool ct) rfX rfY negTwoTol fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs fscs prev
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | sc :: scs, .full ch sh wx wy :: fscs, prev => by
    dsimp only [verifyTurboSides, verifyHyperSides]
    rw [sideGetT_eq]
    cases sideGetN sc ch with
    | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
      dsimp only
      rw [strictInt_eq, strictInt_eq]
      apply if_else_eqT
      rw [withRotFrameH_pair rfX, withRotFrameH_pair rfX, evalTurboSup_eq]
      cases evalHyperSup eps (mkConePool ct) _ _ wx with
      | none => rfl
      | some ux =>
        dsimp only
        rw [strictInt_eq, strictInt_eq]
        apply if_else_eqT
        rw [withRotFrameH_pair rfY, withRotFrameH_pair rfY, evalTurboSup_eq]
        cases evalHyperSup eps (mkConePool ct) _ _ wy with
        | none => rfl
        | some uy =>
          dsimp only
          rw [strictInt_eq, strictInt_eq]
          apply if_else_eqT
          rw [verifyTurboSides_eq eps ct rfX rfY negTwoTol fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs fscs _]
          rfl
  | _ :: _, .sameY _ :: _, [] => rfl
  | sc :: scs, .sameY wy :: fscs, ⟨ch, sh, pwy, prevEy⟩ :: pTail => by
    dsimp only [verifyTurboSides, verifyHyperSides]
    apply if_else_eqT
    rw [sideGetT_eq]
    cases sideGetN sc ch with
    | mk qx19 qy19 c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo =>
      dsimp only
      rw [strictInt_eq, strictInt_eq, withRotFrameH_pair rfY, withRotFrameH_pair rfY, evalTurboSup_eq]
      cases evalHyperSup eps (mkConePool ct) _ _ wy with
      | none => rfl
      | some uy =>
        dsimp only
        rw [strictInt_eq, strictInt_eq]
        apply if_else_eqT
        rw [verifyTurboSides_eq eps ct rfX rfY negTwoTol fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b scs fscs pTail]
        rfl

def evalTurboSidesStep (eps : EndPts8) (st : List SideChoices) (cp : ConePoolWide)
    (rtX : RotTick) (rfY : RotFrame) (n2t c2 s2 : ℤ) (fn : Bool)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (mode : Nat) (fscs : List FastSideCert)
    (prevState : Option (Nat × RotFrame × List PrevSide)) : Option (List PrevSide) :=
  match prevState with
  | some (pm, rfPrev, ps) =>
    if Nat.beq pm mode then
      verifyTurboSides eps cp rfPrev rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b st fscs ps
    else
      withMkRotFrameH rtX c2 s2 fn fun rfX =>
        verifyTurboSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b st fscs []
  | none =>
    withMkRotFrameH rtX c2 s2 fn fun rfX =>
      verifyTurboSides eps cp rfX rfY n2t fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b st fscs []

private theorem evalTurboSidesStep_eq (eps : EndPts8) (st : List SideChoices) (ct : PTree ConeVal)
    (rtX : RotTick) (rfY : RotFrame) (n2t c2 s2 : ℤ) (fn : Bool)
    (fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ)
    (mode : Nat) (fscs : List FastSideCert)
    (prevState : Option (Nat × RotFrame × List PrevSide)) :
    evalTurboSidesStep eps st (mkConePoolWide ct) rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode fscs prevState =
    evalHyperSidesStep eps st (mkConePool ct) rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode fscs prevState := by
  cases prevState with
  | none =>
    unfold evalTurboSidesStep evalHyperSidesStep
    exact congrArg (withMkRotFrameH rtX c2 s2 fn) (funext fun rfX => verifyTurboSides_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  | some p =>
    rcases p with ⟨pm, rfPrev, ps⟩
    dsimp only [evalTurboSidesStep, evalHyperSidesStep]
    cases Nat.beq pm mode
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg (withMkRotFrameH rtX c2 s2 fn) (funext fun rfX => verifyTurboSides_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    · simp only [↓reduceIte, verifyTurboSides_eq]

def verifyTurboCells (eps : EndPts8) (st : List SideChoices) (cp : ConePoolWide)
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
        match evalTurboHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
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
        match evalTurboHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let endOk := if startPos then ilt (mismHiH hrY) uz0 else ilt uz0 (mismLoH hrY)
          if !endOk then false
          else
            withModeHexH mode hrX hrY fun c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b =>
            withMkRotFrameH rtY c2 s2 fn fun rfY =>
            strictInt (cdivU (imul uzS (imul dx dx)) uzT2) fun tol =>
            strictInt (ineg (imul uz2 tol)) fun n2t =>
              (evalTurboSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode fscs prevState).isSome
  | cell :: next :: rest =>
    match cell with
    | .noRoot y w0 w1 w2 w3 w4 w5 =>
      strictInt (isub y x) fun dx =>
      if ile y x || ilt uz512 dx then false
      else
        withRotTickH y fun rtY =>
        match evalTurboHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let ok := strictInt (cdivU (imul uzS (imul dx dx)) uzT2) fun tol =>
            ilt tol (imin (mismLoH hrX) (mismLoH hrY)) ||
            ilt (imax (mismHiH hrX) (mismHiH hrY)) (ineg tol)
          ok && verifyTurboCells eps st cp startPos y rtY hrY none (next :: rest)
    | .placed y w0 w1 w2 w3 w4 w5 mode fscs =>
      strictInt (isub y x) fun dx =>
      if ile y x || ilt uz512 dx then false
      else
        withRotTickH y fun rtY =>
        match evalTurboHexRowAt eps cp rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          withModeHexH mode hrX hrY fun c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b =>
          withMkRotFrameH rtY c2 s2 fn fun rfY =>
          let res? :=
            strictInt (cdivU (imul uzS (imul dx dx)) uzT2) fun tol =>
            strictInt (ineg (imul uz2 tol)) fun n2t =>
              evalTurboSidesStep eps st cp rtX rfY n2t c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode fscs prevState
          match res? with
          | none => false
          | some nextPs =>
            verifyTurboCells eps st cp startPos y rtY hrY (some (mode, rfY, nextPs)) (next :: rest)

private def mkRotTickT (t : ℤ) : RotTick := withRotTickH t id
private def mkRotFrameT (rt : RotTick) (c2 s2 : ℤ) (fn : Bool) : RotFrame := withMkRotFrameH rt c2 s2 fn id

private theorem withRotTickH_id {β : Type} (t : ℤ) (f : RotTick → β) :
    withRotTickH t f = f (mkRotTickT t) := by
  unfold mkRotTickT withRotTickH; simp only [strictInt_eq]; rfl

private theorem withMkRotFrameH_id {β : Type} (rt : RotTick) (c2 s2 : ℤ) (fn : Bool) (f : RotFrame → β) :
    withMkRotFrameH rt c2 s2 fn f = f (mkRotFrameT rt c2 s2 fn) := by
  cases rt; unfold mkRotFrameT withMkRotFrameH; cases fn <;> simp only [strictInt_eq, ↓reduceIte, Bool.false_eq_true, id_eq]

private theorem verifyTurboCells_eq (eps : EndPts8) (st : List SideChoices) (ct : PTree ConeVal)
    (startPos : Bool) :
    ∀ (cells : List FastCell) (x : ℤ) (rtX : RotTick) (hrX : HexRow)
      (prevState : Option (Nat × RotFrame × List PrevSide)),
      verifyTurboCells eps st (mkConePoolWide ct) startPos x rtX hrX prevState cells =
      verifyHyperCells eps st (mkConePool ct) startPos x rtX hrX prevState cells
  | [], _, _, _, _ => rfl
  | [cell], x, rtX, hrX, prevState => by
    cases cell with
    | noRoot y w0 w1 w2 w3 w4 w5 =>
      dsimp only [verifyTurboCells, verifyHyperCells]
      rw [strictInt_eq, strictInt_eq]
      apply if_else_eqT
      rw [withRotTickH_id y, withRotTickH_id y, evalTurboHexRowAt_eq]
      rfl
    | placed y w0 w1 w2 w3 w4 w5 mode fscs =>
      dsimp only [verifyTurboCells, verifyHyperCells]
      rw [strictInt_eq, strictInt_eq]
      apply if_else_eqT
      rw [withRotTickH_id y, withRotTickH_id y, evalTurboHexRowAt_eq]
      cases evalHyperHexRowAt eps (mkConePool ct) (mkRotTickT y) w0 w1 w2 w3 w4 w5 with
      | none => rfl
      | some hrY =>
        dsimp only
        apply if_else_eqT
        exact congrArg (withModeHexH mode hrX hrY)
          (funext fun c2 => funext fun s2 => funext fun fn =>
           funext fun fx0a => funext fun fx0b => funext fun fx1a => funext fun fx1b =>
           funext fun fx2a => funext fun fx2b => funext fun fy0a => funext fun fy0b =>
           funext fun fy1a => funext fun fy1b => funext fun fy2a => funext fun fy2b => by
             rw [withMkRotFrameH_id, withMkRotFrameH_id]
             simp only [strictInt_eq, evalTurboSidesStep_eq])
  | cell :: next :: rest, x, rtX, hrX, prevState => by
    cases cell with
    | noRoot y w0 w1 w2 w3 w4 w5 =>
      dsimp only [verifyTurboCells, verifyHyperCells]
      rw [strictInt_eq, strictInt_eq]
      apply if_else_eqT
      rw [withRotTickH_id y, withRotTickH_id y, evalTurboHexRowAt_eq]
      cases evalHyperHexRowAt eps (mkConePool ct) (mkRotTickT y) w0 w1 w2 w3 w4 w5 with
      | none => rfl
      | some hrY =>
        dsimp only
        rw [verifyTurboCells_eq eps st ct startPos (next :: rest) y (mkRotTickT y) hrY none]
    | placed y w0 w1 w2 w3 w4 w5 mode fscs =>
      dsimp only [verifyTurboCells, verifyHyperCells]
      rw [strictInt_eq, strictInt_eq]
      apply if_else_eqT
      rw [withRotTickH_id y, withRotTickH_id y, evalTurboHexRowAt_eq]
      cases evalHyperHexRowAt eps (mkConePool ct) (mkRotTickT y) w0 w1 w2 w3 w4 w5 with
      | none => rfl
      | some hrY =>
        dsimp only
        exact congrArg (withModeHexH mode hrX hrY)
          (funext fun c2 => funext fun s2 => funext fun fn =>
           funext fun fx0a => funext fun fx0b => funext fun fx1a => funext fun fx1b =>
           funext fun fx2a => funext fun fx2b => funext fun fy0a => funext fun fy0b =>
           funext fun fy1a => funext fun fy1b => funext fun fy2a => funext fun fy2b => by
             rw [withMkRotFrameH_id, withMkRotFrameH_id]
             simp only [strictInt_eq, evalTurboSidesStep_eq]
             cases evalHyperSidesStep eps st (mkConePool ct) rtX (mkRotFrameT (mkRotTickT y) c2 s2 fn)
               (ineg (imul uz2 (cdivU (imul uzS (imul (isub y x) (isub y x))) uzT2)))
               c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b mode fscs prevState with
             | none => rfl
             | some nextPs =>
               exact verifyTurboCells_eq eps st ct startPos (next :: rest) y (mkRotTickT y) hrY
                 (some (mode, mkRotFrameT (mkRotTickT y) c2 s2 fn, nextPs)))

def verifyTurboFixed (eps : EndPts8) (cp : ConePoolWide) (rf0 : RotFrame) :
    List SideChoices → List Nat → Bool
  | [], [] => true
  | sc :: scs, wId :: wIds =>
    match sc.ch0 with
    | ⟨qx19, qy19, _, _, _, _, _, _, offLo⟩ =>
      withRotFrameH rf0 qx19 qy19 fun vx vy =>
      match evalTurboSup eps cp vx vy wId with
      | none => false
      | some uVal => ile uVal offLo && verifyTurboFixed eps cp rf0 scs wIds
  | _, _ => false

private theorem verifyTurboFixed_eq (eps : EndPts8) (ct : PTree ConeVal) (rf0 : RotFrame) :
    ∀ (scs : List SideChoices) (wIds : List Nat),
      verifyTurboFixed eps (mkConePoolWide ct) rf0 scs wIds =
      verifyHyperFixed eps (mkConePool ct) rf0 scs wIds
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | ⟨⟨qx19, qy19, c0Lo, c0Hi, c1Lo, c1Hi, c2Lo, c2Hi, offLo⟩, _, _, _⟩ :: scs, wId :: wIds => by
    dsimp only [verifyTurboFixed, verifyHyperFixed]
    rw [withRotFrameH_pair, withRotFrameH_pair, evalTurboSup_eq]
    cases evalHyperSup eps (mkConePool ct) _ _ wId with
    | none => rfl
    | some uVal =>
      dsimp only
      rw [verifyTurboFixed_eq eps ct rf0 scs wIds]

def verifyTurboLeaf (segs : SegsTurbo) (st : List SideChoices) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (cert : FastLeaf) : Bool :=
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
            verifyTurboFixed eps cp rf0 st wits
    | .bracket srcs cones ts sp w0 w1 w2 w3 w4 w5 cells =>
      match buildSrcTreeT eps bp act srcs (nat_lit 0) .empty with
      | none => false
      | some stTree =>
        match buildConeTreeT stTree cones (nat_lit 0) .empty with
        | none => false
        | some ct =>
          withConePoolWide ct fun cp =>
          withRotTickH ts fun rtS =>
          match evalTurboHexRowAt eps cp rtS w0 w1 w2 w3 w4 w5 with
          | none => false
          | some hrS =>
            let sOk := if sp then ilt uz0 (mismLoH hrS) else ilt (mismHiH hrS) uz0
            sOk && verifyTurboCells eps st cp sp ts rtS hrS none cells

private def mkEndPtsH (s : SegsT) (b : BoxT) : EndPts8 := withEndPts8H s b id

private theorem withEndPts8H_id {α : Type} (s : SegsT) (b : BoxT) (f : EndPts8 → α) :
    withEndPts8H s b f = f (mkEndPtsH s b) := by
  rcases s with ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩,
                 ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩⟩
  cases b
  unfold mkEndPtsH withEndPts8H withSegEPH BoxT.getN
  simp only [strictInt_eq]
  rfl

private theorem verifyTurboLeaf_eq (segs : SegsT) (st : List SideChoices)
    (bp act : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (cert : FastLeaf) :
    verifyTurboLeaf (toSegsTurbo segs) st bp act b cert =
    verifyHyperLeaf segs st bp act b cert := by
  unfold verifyTurboLeaf verifyHyperLeaf
  rw [withEndPtsTurbo_eq, withEndPts8H_id, withEndPts8H_id]
  cases cert with
  | fixed srcs cones mode wits =>
    dsimp only
    rw [buildSrcTreeT_eq]
    cases buildSrcTreeH _ bp act srcs (nat_lit 0) .empty with
    | none => rfl
    | some stTree =>
      dsimp only
      rw [buildConeTreeT_eq]
      cases buildConeTreeH stTree cones (nat_lit 0) .empty with
      | none => rfl
      | some ct =>
        dsimp only
        rw [withConePoolWide_eq]
        exact congrArg (withModeSpecH mode) (funext fun c2 => funext fun s2 => funext fun fn => by
          rw [withRotTickH_id, withRotTickH_id, withMkRotFrameH_id, withMkRotFrameH_id, verifyTurboFixed_eq])
  | bracket srcs cones ts sp w0 w1 w2 w3 w4 w5 cells =>
    dsimp only
    rw [buildSrcTreeT_eq]
    cases buildSrcTreeH _ bp act srcs (nat_lit 0) .empty with
    | none => rfl
    | some stTree =>
      dsimp only
      rw [buildConeTreeT_eq]
      cases buildConeTreeH stTree cones (nat_lit 0) .empty with
      | none => rfl
      | some ct =>
        dsimp only
        rw [withConePoolWide_eq, withRotTickH_id, withRotTickH_id, evalTurboHexRowAt_eq]
        cases evalHyperHexRowAt _ (mkConePool ct) (mkRotTickT ts) w0 w1 w2 w3 w4 w5 with
        | none => rfl
        | some hrS =>
          dsimp only
          rw [verifyTurboCells_eq]

def verifyTurboNodeCore (useSym : Bool) (segs : SegsTurbo) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat) :
    FastNode → Bool
  | .empty steps =>
    (evalTurboContractSym useSym segs bp act b steps).isNone
  | .leaf steps cert =>
    match evalTurboContractSym useSym segs bp act b steps with
    | none => true
    | some b' => verifyTurboLeaf segs st bp act b' cert
  | .splitVar steps j left right =>
    match evalTurboContractSym useSym segs bp act b steps with
    | none => true
    | some b' =>
      match boxGetT b' j with
      | (lo, hi) =>
        strictInt (fdivU (iadd lo hi) uz2) fun mid =>
          ilt lo mid && ilt mid hi &&
          boxWithSetT b' j lo mid (fun bL => verifyTurboNodeCore useSym segs st bp bL act actLen left) &&
          boxWithSetT b' j mid hi (fun bR => verifyTurboNodeCore useSym segs st bp bR act actLen right)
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
          verifyTurboNodeCore useSym segs st bp b' actL nextLen left &&
          verifyTurboNodeCore useSym segs st bp b' actR nextLen right

private theorem verifyTurboNodeCore_eq (useSym : Bool) (segs : SegsT) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) :
    ∀ (fn : FastNode) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat),
      verifyTurboNodeCore useSym (toSegsTurbo segs) st bp b act actLen fn =
      verifyHyperNodeCore useSym segs st bp b act actLen fn
  | .empty steps, b, act, _ => by
    dsimp only [verifyTurboNodeCore, verifyHyperNodeCore]
    rw [evalTurboContractSym_eq]
  | .leaf steps cert, b, act, _ => by
    dsimp only [verifyTurboNodeCore, verifyHyperNodeCore]
    rw [evalTurboContractSym_eq]
    cases evalHyperContractSym useSym segs bp act b steps with
    | none => rfl
    | some b' => exact verifyTurboLeaf_eq segs st bp act b' cert
  | .splitVar steps j left right, b, act, actLen => by
    dsimp only [verifyTurboNodeCore, verifyHyperNodeCore]
    rw [evalTurboContractSym_eq]
    cases evalHyperContractSym useSym segs bp act b steps with
    | none => rfl
    | some b' =>
      dsimp only
      rw [boxGetT_eq]
      cases b'.getN j with
      | mk lo hi =>
        dsimp only
        rw [strictInt_eq, strictInt_eq, boxWithSetT_eq, boxWithSetT_eq]
        have hws : ∀ (a c : ℤ) (k : BoxT → Bool), b'.withSetU j a c k = k (b'.setU j a c) := by
          intro a c k; unfold BoxT.setU BoxT.withSetU; simp only [strictInt_eq]; cases b'
          match j with
          | 0 | 1 | 2 | 3 | _ + 4 => rfl
        simp only [hws]
        rw [verifyTurboNodeCore_eq useSym segs st bp left _ act actLen,
            verifyTurboNodeCore_eq useSym segs st bp right _ act actLen]
  | .splitPlane steps ux uy N M left right, b, act, actLen => by
    dsimp only [verifyTurboNodeCore, verifyHyperNodeCore]
    rw [evalTurboContractSym_eq]
    cases evalHyperContractSym useSym segs bp act b steps with
    | none => rfl
    | some b' =>
      dsimp only
      simp only [strictInt_eq, strictNat_eq, withPTreeInsertU_eq]
      have hsucc : Nat.add actLen (nat_lit 1) = Nat.succ actLen := rfl
      rw [hsucc,
          verifyTurboNodeCore_eq useSym segs st bp left b' _ (Nat.succ actLen),
          verifyTurboNodeCore_eq useSym segs st bp right b' _ (Nat.succ actLen)]

def verifyTurboNode (useSym : Bool) (segs : SegsT) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ))
    (actLen : Nat) (fn : FastNode) : Bool :=
  withStrictSegsTurbo segs fun segs' =>
  withStrictList st fun st' =>
  withStrictPTreeRoot bp fun bp' =>
  withStrictBoxT b fun b' =>
    verifyTurboNodeCore useSym segs' st' bp' b' act actLen fn

theorem verifyTurboNode_eq (useSym : Bool) (segs : SegsT) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ))
    (actLen : Nat) (fn : FastNode) :
    verifyTurboNode useSym segs st bp b act actLen fn =
    verifyHyperNode useSym segs st bp b act actLen fn := by
  unfold verifyTurboNode verifyHyperNode
  have hseg : ∀ {α : Type} (s : SegsT) (k : SegsT → α), withStrictSegsT s k = k s := by
    intro α s k
    rcases s with ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩,
                   ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩⟩
    unfold withStrictSegsT withStrictSeg
    simp only [strictInt_eq]
  rw [withStrictSegsTurbo_eq, withStrictList_eq, withStrictPTreeRoot_eq, withStrictBoxT_eq, hseg]
  exact verifyTurboNodeCore_eq useSym segs st bp fn b act actLen

theorem hyperNode_of_turbo
    {useSym : Bool} {segs : SegsT} {st : List SideChoices}
    {bp : PTree (ℤ × ℤ × ℤ)} {b : BoxT} {act : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {fn : FastNode}
    (h : verifyTurboNode useSym segs st bp b act actLen fn = true) :
    verifyHyperNode useSym segs st bp b act actLen fn = true := by
  rw [← verifyTurboNode_eq]
  exact h

def checkTurboSplitVar (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (steps : List FastRule) (j : Nat) (bL bR : BoxT) : Bool :=
  withStrictSegsTurbo segs fun segs' =>
  withStrictPTreeRoot bp fun bp' =>
  withStrictBoxT b fun b0 =>
  match evalTurboContractSym useSym segs' bp' act b0 steps with
  | none => true
  | some b' =>
    match boxGetT b' j with
    | (lo, hi) =>
      strictInt (fdivU (iadd lo hi) uz2) fun mid =>
        ilt lo mid && ilt mid hi &&
        (boxSetT b' j lo mid == bL) &&
        (boxSetT b' j mid hi == bR)

theorem turboNode_splitVar_cut
    {useSym : Bool} {segs : SegsT} {st : List SideChoices} {bp act : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {b bL bR : BoxT} {steps : List FastRule} {j : Nat}
    {left right : FastNode}
    (hL : verifyTurboNode useSym segs st bp bL act actLen left = true)
    (hR : verifyTurboNode useSym segs st bp bR act actLen right = true)
    (hStep : checkTurboSplitVar useSym segs bp act b steps j bL bR = true) :
    verifyTurboNode useSym segs st bp b act actLen (.splitVar steps j left right) = true := by
  have hseg : ∀ {α : Type} (s : SegsT) (k : SegsT → α), withStrictSegsT s k = k s := by
    intro α s k
    rcases s with ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩,
                   ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩⟩
    unfold withStrictSegsT withStrictSeg
    simp only [strictInt_eq]
  rw [verifyTurboNode_eq] at hL hR ⊢
  refine hyperNode_splitVar_cut hL hR ?_
  unfold checkTurboSplitVar at hStep
  unfold checkHyperSplitVar
  rw [withStrictSegsTurbo_eq, withStrictPTreeRoot_eq, withStrictBoxT_eq, evalTurboContractSym_eq] at hStep
  rw [hseg]
  cases hEv : evalHyperContractSym useSym segs bp act b steps with
  | none => rfl
  | some b' =>
    rw [hEv] at hStep
    dsimp only at hStep ⊢
    rw [boxGetT_eq] at hStep
    cases hbj : b'.getN j with
    | mk lo hi =>
      rw [hbj] at hStep
      dsimp only at hStep ⊢
      simp only [boxSetT_eq] at hStep
      exact hStep

def checkTurboSplitPlane (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (actLen : Nat) (b : BoxT) (steps : List FastRule) (ux uy N M : ℤ)
    (bMid : BoxT) (actL actR : PTree (ℤ × ℤ × ℤ)) : Bool :=
  withStrictSegsTurbo segs fun segs' =>
  withStrictPTreeRoot bp fun bp' =>
  withStrictBoxT b fun b0 =>
  match evalTurboContractSym useSym segs' bp' act b0 steps with
  | none => true
  | some b' =>
    strictInt (imul uzS N) fun lim =>
      Nat.ble actLen (nat_lit 4000) &&
      ile uz0 N && ile (iadd (imul ux ux) (imul uy uy)) (imul N N) &&
      ilt uz0 M && ilt M lim &&
      (b' == bMid) &&
      strictInt (isub lim M) fun mr =>
      withPTreeInsertU act actLen (ux, uy, M) fun insL =>
      strictInt (ineg ux) fun nux =>
      strictInt (ineg uy) fun nuy =>
      withPTreeInsertU act actLen (nux, nuy, mr) fun insR =>
        (insL == actL) && (insR == actR)

theorem turboNode_splitPlane_cut
    {useSym : Bool} {segs : SegsT} {st : List SideChoices} {bp act actL actR : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {b bMid : BoxT} {steps : List FastRule} {ux uy N M : ℤ}
    {left right : FastNode}
    (hL : verifyTurboNode useSym segs st bp bMid actL (actLen + 1) left = true)
    (hR : verifyTurboNode useSym segs st bp bMid actR (actLen + 1) right = true)
    (hStep : checkTurboSplitPlane useSym segs bp act actLen b steps ux uy N M bMid actL actR = true) :
    verifyTurboNode useSym segs st bp b act actLen (.splitPlane steps ux uy N M left right) = true := by
  have hseg : ∀ {α : Type} (s : SegsT) (k : SegsT → α), withStrictSegsT s k = k s := by
    intro α s k
    rcases s with ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩,
                   ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩⟩
    unfold withStrictSegsT withStrictSeg
    simp only [strictInt_eq]
  rw [verifyTurboNode_eq] at hL hR ⊢
  refine hyperNode_splitPlane_cut hL hR ?_
  unfold checkTurboSplitPlane at hStep
  unfold checkHyperSplitPlane
  rw [withStrictSegsTurbo_eq, withStrictPTreeRoot_eq, withStrictBoxT_eq, evalTurboContractSym_eq] at hStep
  rw [hseg]
  cases hEv : evalHyperContractSym useSym segs bp act b steps with
  | none => rfl
  | some b' =>
    rw [hEv] at hStep
    dsimp only at hStep ⊢
    simp only [strictInt_eq, withPTreeInsertU_eq] at hStep ⊢
    exact hStep

theorem pairJobTurbo_intro
    {ym qi : (ℚ × ℚ) × (ℚ × ℚ)} {sQi sYm : SegSpec} {useSym : Bool}
    {st : List SideChoices}
    {bp : PTree (ℤ × ℤ × ℤ)} {bpList : List (ℤ × ℤ × ℤ)}
    {fn : FastNode}
    (hQi : checkQiSeg qi sQi = true)
    (hYm : checkYmSeg ym sYm = true)
    (hOrd : checkSideTableOrd st = true)
    (hBp : bp = ptreeOfList bpList)
    (hLen : decide (bpList.length ≤ 4095) = true)
    (hTree : verifyTurboNode useSym (mkPairSegsT sQi sYm) st bp initBoxT .empty 0 fn = true) :
    verifyOnePairJob ym qi useSym (Array.mk bpList)
      (fun segs b act c => verifyPlacementLeaf segs st (Array.mk bpList) b act c)
      ⟨mkPairSegs sQi sYm, fn.toCertNode⟩ = true := by
  rw [verifyTurboNode_eq] at hTree
  exact pairJobHyper_intro hQi hYm hOrd hBp hLen hTree

end TruthMines.LebesgueUniversalCovering
