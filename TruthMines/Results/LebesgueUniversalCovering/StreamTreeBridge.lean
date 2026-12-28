module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import TruthMines.Results.LebesgueUniversalCovering.WarpTreeCert
public import TruthMines.Results.LebesgueUniversalCovering.StreamTreeCert

/-!
# Soundness Bridge from `StreamTreeCert` to `WarpTreeCert` (`StreamTreeBridge`)

Connects the zero-import (`Init`-only) hex-packed biased-`Nat` streaming certificate verifier
`StreamCert.verifyStreamTree` to `verifyWarpNode` (and hence `pairJobWarp_intro` and
`verifyNode_sound`).

All arithmetic non-underflow invariants are discharged symbolically via `biased_fdiv_eq`,
`biased_cdiv_eq`, and `SupResRel` from the explicit boolean guards enforced in `StreamTreeCert`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

/-! ## AST & Context Conversions -/

def toPlaneJ : ℤ × ℤ × ℤ → StreamCert.PlaneJ
  | (ux, uy, h) => ⟨ux, uy, h⟩

def PlaneJ.toTuple (p : StreamCert.PlaneJ) : ℤ × ℤ × ℤ :=
  (p.ux, p.uy, p.h)

def toSegSpecJ (s : SegSpec) : StreamCert.SegSpecJ :=
  ⟨s.varId.val, s.x, s.y, s.dx, s.dy⟩

def toSegsJ (s : SegsT) : StreamCert.SegsJ :=
  ⟨⟨toSegSpecJ s.s0, toSegSpecJ s.s1, toSegSpecJ s.s2, toSegSpecJ s.s3⟩,
   ⟨toSegSpecJ s.s4, toSegSpecJ s.s5, toSegSpecJ s.s6, toSegSpecJ s.s7⟩⟩

def toBoxJ (b : BoxT) : StreamCert.BoxJ :=
  ⟨⟨b.b0.1, b.b0.2⟩, ⟨b.b1.1, b.b1.2⟩, ⟨b.b2.1, b.b2.2⟩, ⟨b.b3.1, b.b3.2⟩, ⟨b.b4.1, b.b4.2⟩⟩

noncomputable def mkPurePairNat (lo hi : ℤ) : Bool × Nat × Nat :=
  if StreamCert.ileJ StreamCert.uz0 lo then
    (StreamCert.ileJ lo hi, nat_lit 0, StreamCert.natAbsJ hi)
  else if StreamCert.ileJ hi StreamCert.uz0 then
    (StreamCert.ileJ lo hi, StreamCert.natAbsJ lo, nat_lit 0)
  else
    (false, nat_lit 0, nat_lit 0)

noncomputable def toQuerySpecNat (qs : QuerySpec) : StreamCert.QuerySpecNat :=
  let qxu := StreamCert.intToBiased qs.qx19 StreamCert.B40
  let qyu := StreamCert.intToBiased qs.qy19 StreamCert.B40
  let qsum32 := Nat.mul StreamCert.B32 (Nat.add qxu qyu)
  let offLou := StreamCert.intToBiased qs.offLo StreamCert.B14
  let (p0, c0Neg, c0Pos) := mkPurePairNat qs.c0Lo qs.c0Hi
  let (p1, c1Neg, c1Pos) := mkPurePairNat qs.c1Lo qs.c1Hi
  let (p2, c2Neg, c2Pos) := mkPurePairNat qs.c2Lo qs.c2Hi
  ⟨qs.qx19, qs.qy19, qxu, qyu, qsum32, offLou,
   StreamCert.bandJ p0 (StreamCert.bandJ p1 p2),
   c0Neg, c0Pos, c1Neg, c1Pos, c2Neg, c2Pos,
   qs.c0Lo, qs.c0Hi, qs.c1Lo, qs.c1Hi, qs.c2Lo, qs.c2Hi, qs.offLo⟩

noncomputable def toSideDeckNat : List SideChoices → StreamCert.SideDeckNat
  | [] => .nil
  | sc :: tl =>
    .cons (toQuerySpecNat sc.ch0) (toQuerySpecNat sc.ch1)
          (toQuerySpecNat sc.ch2) (toQuerySpecNat sc.ch3) (toSideDeckNat tl)

def toPTreeJ {α β : Type} (f : α → β) : PTree α → StreamCert.PTreeJ β
  | .empty => .empty
  | .node v l r => .node (v.map f) (toPTreeJ f l) (toPTreeJ f r)

def mkPool16At (bp : PTree (ℤ × ℤ × ℤ)) (base : Nat) : StreamCert.Pool16 StreamCert.PlaneJ :=
  let g (k : Nat) : Option StreamCert.PlaneJ := (ptreeFindU bp (base + k)).map toPlaneJ
  ⟨⟨⟨g 0, g 1, g 2, g 3⟩, ⟨g 4, g 5, g 6, g 7⟩, ⟨g 8, g 9, g 10, g 11⟩, ⟨g 12, g 13, g 14, g 15⟩⟩,
   .empty⟩

def toBasePool128 (bp : PTree (ℤ × ℤ × ℤ)) : StreamCert.BasePool128 :=
  ⟨⟨mkPool16At bp 0, mkPool16At bp 16, mkPool16At bp 32, mkPool16At bp 48⟩,
   ⟨mkPool16At bp 64, mkPool16At bp 80, mkPool16At bp 96, mkPool16At bp 112⟩,
   toPTreeJ toPlaneJ bp⟩

def mkActPTree : List (ℤ × ℤ × ℤ) → Nat → PTree (ℤ × ℤ × ℤ) → PTree (ℤ × ℤ × ℤ)
  | [], _, acc => acc
  | pl :: tl, idx, acc => mkActPTree tl (Nat.add idx (nat_lit 1)) (ptreeInsertU acc idx pl)

def actPTreeOfList (pls : List (ℤ × ℤ × ℤ)) : PTree (ℤ × ℤ × ℤ) :=
  mkActPTree pls (nat_lit 0) .empty

def jSideToBlitz : StreamCert.JSide → List BlitzSideCert
  | .nil => []
  | .fz1 wx wy tl => .full (nat_lit 0) (nat_lit 0) wx wy :: jSideToBlitz tl
  | .fl1 ch sh wx wy tl => .full ch sh wx wy :: jSideToBlitz tl
  | .sy1 wy tl => .sameY wy :: jSideToBlitz tl
  | .fz cnt wx wy tl => .repFullZero cnt wx wy :: jSideToBlitz tl
  | .fl cnt ch sh wx wy tl => .repFull cnt ch sh wx wy :: jSideToBlitz tl
  | .sy cnt wy tl => .repSameY cnt wy :: jSideToBlitz tl

def jCellToBlitz : StreamCert.JCell → List BlitzCell
  | .lastNr y w0 w1 w2 w3 w4 w5 => [.noRoot y w0 w1 w2 w3 w4 w5]
  | .lastPl y w0 w1 w2 w3 w4 w5 mode s => [.placed y w0 w1 w2 w3 w4 w5 mode (jSideToBlitz s)]
  | .nr y w0 w1 w2 w3 w4 w5 rest => .noRoot y w0 w1 w2 w3 w4 w5 :: jCellToBlitz rest
  | .plB y w0 w1 w2 w3 w4 w5 mode s rest =>
    .placed y w0 w1 w2 w3 w4 w5 mode (jSideToBlitz s) :: jCellToBlitz rest
  | .plP y w0 w1 w2 w3 w4 w5 mode s rest =>
    .placed y w0 w1 w2 w3 w4 w5 mode (jSideToBlitz s) :: jCellToBlitz rest

def jRuleToFast : StreamCert.JRule → List FastRule
  | .nil => []
  | .bs idx m tl => .base idx m :: jRuleToFast tl
  | .ac idx m tl => .active idx m :: jRuleToFast tl
  | .dm m k ux uy N tl => .diam m k ux uy N :: jRuleToFast tl

def jSrcToFast : StreamCert.JSrc → List FastPlaneSrc
  | .nil => []
  | .bs idx tl => .base idx :: jSrcToFast tl
  | .ac idx tl => .active idx :: jSrcToFast tl
  | .dk m ux uy N tl => .disk m ux uy N :: jSrcToFast tl

def jConeToList : StreamCert.JCone → List (Nat × Nat)
  | .nil => []
  | .mk ia ib tl => (ia, ib) :: jConeToList tl

def jWitToList : StreamCert.JWit → List Nat
  | .nil => []
  | .mk w tl => w :: jWitToList tl

def jLeafToBlitz : StreamCert.JLeaf → BlitzLeaf
  | .fx srcs cones mode wits =>
    .fixed (jSrcToFast srcs) (jConeToList cones) mode (jWitToList wits)
  | .br srcs cones ts sp w0 w1 w2 w3 w4 w5 cells =>
    .bracket (jSrcToFast srcs) (jConeToList cones) ts sp w0 w1 w2 w3 w4 w5 (jCellToBlitz cells)

def jNodeToBlitz : StreamCert.JNode → BlitzNode
  | .em rules => .empty (jRuleToFast rules)
  | .lf rules lf => .leaf (jRuleToFast rules) (jLeafToBlitz lf)
  | .sv rules j l r => .splitVar (jRuleToFast rules) j (jNodeToBlitz l) (jNodeToBlitz r)
  | .sp rules ux uy N M l r =>
    .splitPlane (jRuleToFast rules) ux uy N M (jNodeToBlitz l) (jNodeToBlitz r)

noncomputable def decodeBlitzTree
    (dict : StreamCert.PTreeJ StreamCert.PlaneJ) (ws : List Nat) : BlitzNode :=
  jNodeToBlitz (StreamCert.decodeJNode dict ws)

/-! ## Primitive Arithmetic & Boolean Equivalences -/

private theorem ite_cond_true {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private theorem ite_cond_false {α : Type} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private theorem bool_rec_ite {α : Type} (f t : α) (b : Bool) :
    (Bool.rec f t b : α) = if b then t else f := by
  cases b <;> rfl

private theorem strictNatW_eq {α : Type} (n : Nat) (f : Nat → α) :
    strictNatW n f = f n := rfl

private theorem strictIntW_eq {α : Type} (x : ℤ) (f : ℤ → α) :
    strictIntW x f = f x := by
  cases x <;> rfl

private theorem negOfNatW_eq (x : Nat) : negOfNatW x = negOfNatU x := by
  cases x with
  | zero => rfl
  | succ k =>
    unfold negOfNatW negOfNatU
    have h0 : Nat.beq (Nat.succ k) (nat_lit 0) = false := rfl
    have h1 : Nat.sub (Nat.succ k) (nat_lit 1) = k := Nat.succ_sub_one k
    rw [h0, h1]; rfl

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

private theorem inegW_eq (a : ℤ) : inegW a = ineg a := by
  cases a with
  | ofNat m => cases m <;> rfl
  | negSucc _ => rfl

private theorem iaddW_eq (a b : ℤ) : iaddW a b = iadd a b := by
  cases a <;> cases b <;> dsimp only [iaddW, iadd] <;>
    simp only [show ∀ x : Nat, Nat.add x (nat_lit 1) = Nat.succ x from fun _ => rfl, subNNW_eq]

private theorem isubW_eq (a b : ℤ) : isubW a b = isub a b := by
  unfold isubW isub
  rw [iaddW_eq, inegW_eq]

private theorem imulW_eq (a b : ℤ) : imulW a b = imul a b := by
  cases a <;> cases b <;> dsimp only [imulW, imul] <;>
    simp only [show ∀ x : Nat, Nat.add x (nat_lit 1) = Nat.succ x from fun _ => rfl, negOfNatW_eq]

private theorem fdivUW_eq (a b : ℤ) : fdivUW a b = fdivU a b := by
  cases b with
  | ofNat _ => rfl
  | negSucc _ =>
    unfold fdivUW fdivU
    rw [inegW_eq]

private theorem edivUW_eq (a b : ℤ) : edivUW a b = edivU a b := by
  cases b with
  | ofNat _ => rfl
  | negSucc k =>
    cases a with
    | ofNat m =>
      dsimp only [edivUW, edivU]
      have h1 : Nat.add k (nat_lit 1) = Nat.succ k := rfl
      rw [h1]; exact negOfNatW_eq _
    | negSucc m => rfl

private theorem cdivUW_eq (a b : ℤ) : cdivUW a b = cdivU a b := by
  unfold cdivUW cdivU
  rw [inegW_eq, edivUW_eq, inegW_eq]

private theorem imaxStrictW_eq (x y : ℤ) : imaxStrictW x y = imax x y := by
  unfold imaxStrictW imax
  rw [strictIntW_eq, strictIntW_eq]

private theorem bandJ_eq (a b : Bool) : StreamCert.bandJ a b = (a && b) := by
  cases a <;> cases b <;> rfl

private theorem borJ_eq (a b : Bool) : StreamCert.borJ a b = (a || b) := by
  cases a <;> cases b <;> rfl

private theorem strictNatJ_eq {α : Type} (n : Nat) (f : Nat → α) :
    StreamCert.strictNatJ n f = f n := rfl

private theorem strictIntJ_eq {α : Type} (x : ℤ) (f : ℤ → α) :
    StreamCert.strictIntJ x f = f x := by
  cases x <;> rfl

private theorem negOfNatJ_eq (x : Nat) : StreamCert.negOfNatJ x = negOfNatW x := by
  unfold StreamCert.negOfNatJ negOfNatW
  cases Nat.beq x (nat_lit 0) <;> rfl

private theorem subNNJ_eq (m n : Nat) : StreamCert.subNNJ m n = subNNW m n := by
  unfold StreamCert.subNNJ subNNW
  cases Nat.ble n m <;> rfl

private theorem inegJ_eq (a : ℤ) : StreamCert.inegJ a = inegW a := by
  cases a with
  | ofNat m => exact negOfNatJ_eq m
  | negSucc k => rfl

private theorem iaddJ_eq (a b : ℤ) : StreamCert.iaddJ a b = iaddW a b := by
  cases a <;> cases b <;> dsimp only [StreamCert.iaddJ, iaddW] <;> simp only [subNNJ_eq]

private theorem isubJ_eq (a b : ℤ) : StreamCert.isubJ a b = isubW a b := by
  unfold StreamCert.isubJ isubW
  rw [iaddJ_eq, inegJ_eq]

private theorem imulJ_eq (a b : ℤ) : StreamCert.imulJ a b = imulW a b := by
  cases a <;> cases b <;> dsimp only [StreamCert.imulJ, imulW] <;> simp only [negOfNatJ_eq]

private theorem ileJ_eq (a b : ℤ) : StreamCert.ileJ a b = ile a b := by
  cases a <;> cases b <;> rfl

private theorem nat_ble_succ_not (x y : Nat) :
    Nat.ble (Nat.add x (nat_lit 1)) y = !(Nat.ble y x) := by
  change Nat.ble (x + 1) y = !(Nat.ble y x)
  cases hxy : Nat.ble y x
  · have hnot : ¬ y ≤ x := fun h => by rw [Nat.ble_eq.mpr h] at hxy; cases hxy
    exact Nat.ble_eq.mpr (by omega)
  · have hle : y ≤ x := Nat.ble_eq.mp hxy
    exact Bool.eq_false_iff.mpr (fun h => by have := Nat.ble_eq.mp h; omega)

private theorem iltJ_eq (a b : ℤ) : StreamCert.iltJ a b = ilt a b := by
  cases a <;> cases b <;> dsimp only [StreamCert.iltJ, ilt, ile] <;>
    first | rfl | exact nat_ble_succ_not _ _

private theorem imaxJ_eq (a b : ℤ) : StreamCert.imaxJ a b = imax a b := by
  unfold StreamCert.imaxJ imax
  rw [ileJ_eq]
  cases ile a b <;> rfl

private theorem iminJ_eq (a b : ℤ) : StreamCert.iminJ a b = imin a b := by
  unfold StreamCert.iminJ imin
  rw [ileJ_eq]
  cases ile a b <;> rfl

private theorem natAbsJ_eq (a : ℤ) : StreamCert.natAbsJ a = natAbsW a := by
  cases a <;> rfl

private theorem natAbsW_eq_natAbs (a : ℤ) : natAbsW a = a.natAbs := by
  cases a <;> rfl

private theorem natAbsW_nonneg_eq {a : ℤ} (h : 0 ≤ a) : (natAbsW a : ℤ) = a := by
  rw [natAbsW_eq_natAbs]; omega

private theorem natAbsW_nonpos_eq {a : ℤ} (h : a ≤ 0) : (natAbsW a : ℤ) = -a := by
  rw [natAbsW_eq_natAbs]; omega

private theorem iedivPosJ_eq (a : ℤ) (d : Nat) : StreamCert.iedivPosJ a d = fdivNat a d := by
  unfold StreamCert.iedivPosJ fdivNat
  cases Nat.beq d (nat_lit 0) <;> cases a <;> rfl

private theorem fdivUJ_eq (a b : ℤ) : StreamCert.fdivUJ a b = fdivU a b := by
  rw [← fdivUW_eq]
  cases b with
  | ofNat d => exact iedivPosJ_eq a d
  | negSucc k =>
    dsimp only [StreamCert.fdivUJ, fdivUW]
    rw [iedivPosJ_eq, inegJ_eq]

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
private theorem edivUJ_eq (a b : ℤ) : StreamCert.edivUJ a b = edivU a b := by
  rw [← edivUW_eq]
  cases b with
  | ofNat d => exact iedivPosJ_eq a d
  | negSucc k =>
    cases a <;> dsimp only [StreamCert.edivUJ, edivUW] <;> simp only [negOfNatJ_eq]

private theorem cdivUJ_eq (a b : ℤ) : StreamCert.cdivUJ a b = cdivU a b := by
  rw [← cdivUW_eq]
  unfold StreamCert.cdivUJ cdivUW
  rw [inegJ_eq, edivUJ_eq, inegJ_eq, edivUW_eq]

private theorem fdivPosZJ_eq (a b : ℤ) : StreamCert.fdivPosZJ a b = fdivPosZW a b := by
  cases b with
  | ofNat d =>
    cases d with
    | zero => rfl
    | succ d' =>
      cases a <;> rfl
  | negSucc k =>
    change StreamCert.fdivUJ a (.negSucc k) = fdivU a (.negSucc k)
    exact fdivUJ_eq a (.negSucc k)

private theorem cdivPosZJ_eq (a b : ℤ) : StreamCert.cdivPosZJ a b = cdivPosZW a b := by
  cases b with
  | ofNat d =>
    cases d with
    | zero => rfl
    | succ d' =>
      cases a with
      | ofNat m => cases m <;> rfl
      | negSucc k =>
        dsimp only [StreamCert.cdivPosZJ, cdivPosZW]
        have h0 : Nat.beq (d' + 1) (nat_lit 0) = false := rfl
        rw [h0]
        dsimp only
        exact negOfNatJ_eq _
  | negSucc k =>
    dsimp only [StreamCert.cdivPosZJ, cdivPosZW]
    exact cdivUJ_eq a (.negSucc k)

private theorem cdivSJ_eq (a : ℤ) : StreamCert.cdivSJ a = cdivSW a := by
  cases a with
  | ofNat m => cases m <;> rfl
  | negSucc k =>
    dsimp only [StreamCert.cdivSJ, cdivSW]
    exact negOfNatJ_eq _

/-! ## Bridge from `W` Arithmetic to Standard `ℤ` (`+`, `-`, `*`, `≤`, `<`) -/

private theorem inegW_int (a : ℤ) : inegW a = -a := by
  cases a with
  | ofNat m => cases m <;> rfl
  | negSucc _ => rfl

private theorem subNNW_int (m n : Nat) : subNNW m n = (m : ℤ) - (n : ℤ) := by
  unfold subNNW
  cases h : Nat.ble n m
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hgt : ¬ n ≤ m := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    change Int.negSucc ((n - m) - 1) = (m : ℤ) - (n : ℤ)
    omega
  · simp only [↓reduceIte]
    have hle : n ≤ m := Nat.ble_eq.mp h
    change ((m - n : Nat) : ℤ) = (m : ℤ) - (n : ℤ)
    omega

private theorem iaddW_int (a b : ℤ) : iaddW a b = a + b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change ((m + n : Nat) : ℤ) = (m : ℤ) + (n : ℤ)
      omega
    | negSucc n =>
      dsimp only [iaddW]
      rw [subNNW_int]
      change (m : ℤ) - ((n + 1 : Nat) : ℤ) = (m : ℤ) + Int.negSucc n
      omega
  | negSucc m =>
    cases b with
    | ofNat n =>
      dsimp only [iaddW]
      rw [subNNW_int]
      change (n : ℤ) - ((m + 1 : Nat) : ℤ) = Int.negSucc m + (n : ℤ)
      omega
    | negSucc n =>
      change Int.negSucc (m + n + 1) = Int.negSucc m + Int.negSucc n
      omega

private theorem isubW_int (a b : ℤ) : isubW a b = a - b := by
  unfold isubW
  rw [iaddW_int, inegW_int]
  omega

private theorem negOfNatW_int (x : Nat) : negOfNatW x = -(x : ℤ) := by
  cases x <;> rfl

private theorem imulW_int (a b : ℤ) : imulW a b = a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change ((m * n : Nat) : ℤ) = (m : ℤ) * (n : ℤ)
      push_cast; ring
    | negSucc n =>
      dsimp only [imulW]
      rw [negOfNatW_int]
      have hm : ((Nat.mul m (Nat.add n (nat_lit 1)) : Nat) : ℤ) = (m : ℤ) * ((n : ℤ) + 1) := by
        change ((m * (n + 1) : Nat) : ℤ) = (m : ℤ) * ((n : ℤ) + 1)
        push_cast; ring
      rw [hm]
      have hn : Int.negSucc n = -((n : ℤ) + 1) := by omega
      rw [hn]; simp only [Int.ofNat_eq_natCast]; ring
  | negSucc m =>
    cases b with
    | ofNat n =>
      dsimp only [imulW]
      rw [negOfNatW_int]
      have hm : ((Nat.mul (Nat.add m (nat_lit 1)) n : Nat) : ℤ) = ((m : ℤ) + 1) * (n : ℤ) := by
        change (((m + 1) * n : Nat) : ℤ) = ((m : ℤ) + 1) * (n : ℤ)
        push_cast; ring
      rw [hm]
      have hm' : Int.negSucc m = -((m : ℤ) + 1) := by omega
      rw [hm']; simp only [Int.ofNat_eq_natCast]; ring
    | negSucc n =>
      dsimp only [imulW]
      change (((m + 1) * (n + 1) : Nat) : ℤ) = Int.negSucc m * Int.negSucc n
      have hm' : Int.negSucc m = -((m : ℤ) + 1) := by omega
      have hn' : Int.negSucc n = -((n : ℤ) + 1) := by omega
      rw [hm', hn']
      push_cast; ring

private theorem ile_iff (a b : ℤ) : ile a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [ile, Nat.ble_eq] <;> omega

private theorem ile_false_iff (a b : ℤ) : ile a b = false ↔ b < a := by
  cases h : ile a b
  · simp only [true_iff]
    have hnot : ¬ a ≤ b := fun hle => by rw [(ile_iff a b).mpr hle] at h; cases h
    omega
  · simp only [Bool.true_eq_false, false_iff]
    have hle : a ≤ b := (ile_iff a b).mp h
    omega

private theorem ilt_iff (a b : ℤ) : ilt a b = true ↔ a < b := by
  unfold ilt
  cases h : ile b a
  · simp only [Bool.not_false, true_iff]
    exact (ile_false_iff b a).mp h
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    have hle : b ≤ a := (ile_iff b a).mp h
    omega

private theorem ilt_false_iff (a b : ℤ) : ilt a b = false ↔ b ≤ a := by
  cases h : ilt a b
  · simp only [true_iff]
    have hnot : ¬ a < b := fun hlt => by rw [(ilt_iff a b).mpr hlt] at h; cases h
    omega
  · simp only [Bool.true_eq_false, false_iff]
    have hlt : a < b := (ilt_iff a b).mp h
    omega

private theorem imax_int (a b : ℤ) : imax a b = max a b := by
  unfold imax
  cases h : ile a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hgt : b < a := (ile_false_iff a b).mp h
    omega
  · simp only [↓reduceIte]
    have hle : a ≤ b := (ile_iff a b).mp h
    omega

private theorem imin_int (a b : ℤ) : imin a b = min a b := by
  unfold imin
  cases h : ile a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hgt : b < a := (ile_false_iff a b).mp h
    omega
  · simp only [↓reduceIte]
    have hle : a ≤ b := (ile_iff a b).mp h
    omega

/-! ## Symbolic Biased-`Nat` Floor & Ceiling Division Identities -/

private theorem intToBiased_eq {x : ℤ} {bias : Nat} (h : -(bias : ℤ) ≤ x) :
    (StreamCert.intToBiased x bias : ℤ) = (bias : ℤ) + x := by
  cases x with
  | ofNat m =>
    change ((bias + m : Nat) : ℤ) = (bias : ℤ) + (m : ℤ)
    omega
  | negSucc k =>
    change ((bias - (k + 1) : Nat) : ℤ) = (bias : ℤ) + Int.negSucc k
    omega

private theorem biasedToInt_eq {u bias : Nat} {x : ℤ}
    (hu : (u : ℤ) = (bias : ℤ) + x) :
    StreamCert.biasedToInt u bias = x := by
  unfold StreamCert.biasedToInt
  rw [bool_rec_ite]
  cases hble : Nat.ble bias u
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : u < bias := by
      have hnot : ¬ bias ≤ u := fun hle => by rw [Nat.ble_eq.mpr hle] at hble; cases hble
      omega
    change Int.negSucc ((bias - u) - 1) = x
    omega
  · simp only [↓reduceIte]
    have hle : bias ≤ u := Nat.ble_eq.mp hble
    change ((u - bias : Nat) : ℤ) = x
    omega

private theorem nat_max_sub_trick (a b : Nat) :
    Nat.add a (Nat.sub b a) = max a b := by
  change a + (b - a) = max a b
  omega

private theorem nat_abs_sub_trick (u bias : Nat) (x : ℤ)
    (hu : (u : ℤ) = (bias : ℤ) + x) :
    Nat.add (Nat.sub u bias) (Nat.sub bias u) = natAbsW x := by
  rw [natAbsW_eq_natAbs]
  change (u - bias) + (bias - u) = x.natAbs
  omega

private theorem biased_fdiv_eq {K d u : Nat} {num : ℤ}
    (hd : 0 < d)
    (hu : (u : ℤ) = ((K * d : Nat) : ℤ) + num) :
    ((Nat.div u d : Nat) : ℤ) = (K : ℤ) + fdivPosZW num (.ofNat d) := by
  cases d with
  | zero => omega
  | succ d' =>
    have hdpos : 0 < d' + 1 := Nat.succ_pos d'
    have hbeq : Nat.beq (d' + 1) (nat_lit 0) = false := rfl
    cases num with
    | ofNat m =>
      have hm_coe : (Int.ofNat m : ℤ) = (m : ℤ) := rfl
      rw [hm_coe] at hu
      have huNat : u = m + K * (d' + 1) := by omega
      have hdiv : Nat.div u (d' + 1) = m / (d' + 1) + K := by
        change u / (d' + 1) = m / (d' + 1) + K
        rw [huNat, Nat.add_mul_div_right m K hdpos]
      rw [hdiv]
      have hf : fdivPosZW (.ofNat m) (.ofNat (d' + 1)) = ((m / (d' + 1) : Nat) : ℤ) := by
        unfold fdivPosZW; dsimp only; rw [hbeq]; rfl
      rw [hf]
      omega
    | negSucc k =>
      have hk_le : k + 1 ≤ K * (d' + 1) := by omega
      let q := k / (d' + 1)
      let r := k % (d' + 1)
      have hdivmod : (d' + 1) * q + r = k := Nat.div_add_mod k (d' + 1)
      have hr : r < d' + 1 := Nat.mod_lt k hdpos
      have hmul_comm : (d' + 1) * q = q * (d' + 1) := Nat.mul_comm _ _
      have hq_lt : q + 1 ≤ K := by
        have hlt_mul : k < K * (d' + 1) := by omega
        have hqK : q < K := (Nat.div_lt_iff_lt_mul hdpos).mpr hlt_mul
        omega
      have huNat : u = (d' - r) + (K - (q + 1)) * (d' + 1) := by
        have hKsplit : (K - (q + 1)) * (d' + 1) + (q + 1) * (d' + 1) = K * (d' + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hq_lt]
        have hq1split : (q + 1) * (d' + 1) = q * (d' + 1) + (d' + 1) := by ring
        omega
      have hdr : (d' - r) / (d' + 1) = 0 := Nat.div_eq_of_lt (by omega)
      have hdiv : Nat.div u (d' + 1) = K - (q + 1) := by
        change u / (d' + 1) = K - (q + 1)
        rw [huNat, Nat.add_mul_div_right _ _ hdpos, hdr, Nat.zero_add]
      rw [hdiv]
      have hf : fdivPosZW (.negSucc k) (.ofNat (d' + 1)) = Int.negSucc q := by
        unfold fdivPosZW; dsimp only; rw [hbeq]; rfl
      rw [hf]
      change ((K - (q + 1) : Nat) : ℤ) = (K : ℤ) + Int.negSucc q
      omega

private theorem fdivPosZW_abs_bound {num : ℤ} {d B : Nat}
    (hd : 0 < d)
    (hnum : -(B * d : ℤ) ≤ num ∧ num ≤ (B * d : ℤ)) :
    -(B : ℤ) ≤ fdivPosZW num (.ofNat d) ∧ fdivPosZW num (.ofNat d) ≤ (B : ℤ) := by
  cases d with
  | zero => omega
  | succ d' =>
    have hdpos : 0 < d' + 1 := Nat.succ_pos d'
    have hbeq : Nat.beq (d' + 1) (nat_lit 0) = false := rfl
    have hBd : ((B * (d' + 1) : Nat) : ℤ) = (B : ℤ) * ((d' + 1 : Nat) : ℤ) := by push_cast; ring
    rw [← hBd] at hnum
    cases num with
    | ofNat m =>
      have hm_coe : (Int.ofNat m : ℤ) = (m : ℤ) := rfl
      rw [hm_coe] at hnum
      have hf : fdivPosZW (.ofNat m) (.ofNat (d' + 1)) = ((m / (d' + 1) : Nat) : ℤ) := by
        unfold fdivPosZW; dsimp only; rw [hbeq]; rfl
      rw [hf]
      have hm : m ≤ B * (d' + 1) := by omega
      have hq : m / (d' + 1) ≤ B := by
        have h1 : m < (B + 1) * (d' + 1) := by
          calc m ≤ B * (d' + 1) := hm
            _ < B * (d' + 1) + (d' + 1) := by omega
            _ = (B + 1) * (d' + 1) := by ring
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hdpos).mpr h1)
      generalize m / (d' + 1) = q at hq ⊢
      omega
    | negSucc k =>
      have hf : fdivPosZW (.negSucc k) (.ofNat (d' + 1)) = Int.negSucc (k / (d' + 1)) := by
        unfold fdivPosZW; dsimp only; rw [hbeq]; rfl
      rw [hf]
      have hk : k + 1 ≤ B * (d' + 1) := by omega
      have hq : k / (d' + 1) + 1 ≤ B := by
        have hlt : k < B * (d' + 1) := by omega
        have hdiv : k / (d' + 1) < B := (Nat.div_lt_iff_lt_mul hdpos).mpr hlt
        omega
      generalize k / (d' + 1) = q at hq ⊢
      omega

private theorem cdivNat_eq (m d : Nat) (hd : 0 < d) :
    ((Nat.div (m + (d - 1)) d : Nat) : ℤ) = cdivPosZW (.ofNat m) (.ofNat d) := by
  cases d with
  | zero => omega
  | succ d' =>
    have hdpos : 0 < d' + 1 := Nat.succ_pos d'
    have hbeq : Nat.beq (d' + 1) (nat_lit 0) = false := rfl
    cases m with
    | zero =>
      have hc : cdivPosZW (.ofNat 0) (.ofNat (d' + 1)) = 0 := by
        unfold cdivPosZW; dsimp only; rw [hbeq]; rfl
      rw [hc]
      have hdiv : Nat.div (0 + d') (d' + 1) = 0 := Nat.div_eq_of_lt (by omega)
      change ((Nat.div (0 + d') (d' + 1) : Nat) : ℤ) = 0
      rw [hdiv]; rfl
    | succ k =>
      have h0 : Nat.beq (k + 1) (nat_lit 0) = false := rfl
      have hsub : Nat.sub (k + 1) (nat_lit 1) = k := Nat.succ_sub_one k
      have hc : cdivPosZW (.ofNat (k + 1)) (.ofNat (d' + 1)) = ((k / (d' + 1) + 1 : Nat) : ℤ) := by
        unfold cdivPosZW; dsimp only; rw [hbeq, h0, hsub]; rfl
      rw [hc]
      have hadd : k + 1 + d' = k + (d' + 1) := by omega
      have hdiv : Nat.div (k + 1 + d') (d' + 1) = k / (d' + 1) + 1 := by
        change (k + 1 + d') / (d' + 1) = k / (d' + 1) + 1
        rw [hadd, Nat.add_div_right k hdpos]
      change ((Nat.div (k + 1 + d') (d' + 1) : Nat) : ℤ) = ((k / (d' + 1) + 1 : Nat) : ℤ)
      rw [hdiv]

private theorem biased_cdiv_eq {K d u : Nat} {num : ℤ}
    (hd : 0 < d)
    (hu : (u : ℤ) = ((K * d : Nat) : ℤ) + num) :
    ((Nat.div (Nat.add u (d - 1)) d : Nat) : ℤ) = (K : ℤ) + cdivPosZW num (.ofNat d) := by
  cases d with
  | zero => omega
  | succ d' =>
    have hdpos : 0 < d' + 1 := Nat.succ_pos d'
    have hbeq : Nat.beq (d' + 1) (nat_lit 0) = false := rfl
    cases num with
    | ofNat m =>
      have hm_coe : (Int.ofNat m : ℤ) = (m : ℤ) := rfl
      rw [hm_coe] at hu
      have huNat : Nat.add u (d' + 1 - 1) = (m + d') + K * (d' + 1) := by
        change u + d' = (m + d') + K * (d' + 1)
        omega
      have hdiv : Nat.div (Nat.add u (d' + 1 - 1)) (d' + 1) = (m + d') / (d' + 1) + K := by
        change (Nat.add u (d' + 1 - 1)) / (d' + 1) = (m + d') / (d' + 1) + K
        rw [huNat, Nat.add_mul_div_right _ _ hdpos]
      rw [hdiv]
      have hc := cdivNat_eq m (d' + 1) hdpos
      change (((m + d') / (d' + 1) + K : Nat) : ℤ) = (K : ℤ) + cdivPosZW (.ofNat m) (.ofNat (d' + 1))
      have hcast : (((m + d') / (d' + 1) + K : Nat) : ℤ) = (K : ℤ) + (((m + d') / (d' + 1) : Nat) : ℤ) := by omega
      rw [hcast, ← hc]; rfl
    | negSucc k =>
      have hk_le : k + 1 ≤ K * (d' + 1) := by omega
      let q := (k + 1) / (d' + 1)
      let r := (k + 1) % (d' + 1)
      have hdivmod : (d' + 1) * q + r = k + 1 := Nat.div_add_mod (k + 1) (d' + 1)
      have hr : r < d' + 1 := Nat.mod_lt (k + 1) hdpos
      have hmul_comm : (d' + 1) * q = q * (d' + 1) := Nat.mul_comm _ _
      have hq_le : q ≤ K := by
        have hlt_mul : k + 1 < (K + 1) * (d' + 1) := by
          calc k + 1 ≤ K * (d' + 1) := hk_le
            _ < K * (d' + 1) + (d' + 1) := by omega
            _ = (K + 1) * (d' + 1) := by ring
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hdpos).mpr hlt_mul)
      have huNat : Nat.add u (d' + 1 - 1) = (d' - r) + (K - q) * (d' + 1) := by
        change u + d' = (d' - r) + (K - q) * (d' + 1)
        have hmul1 : (K - q) * (d' + 1) + q * (d' + 1) = K * (d' + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hq_le]
        omega
      have hdr : (d' - r) / (d' + 1) = 0 := Nat.div_eq_of_lt (by omega)
      have hdiv : Nat.div (Nat.add u (d' + 1 - 1)) (d' + 1) = K - q := by
        change (Nat.add u (d' + 1 - 1)) / (d' + 1) = K - q
        rw [huNat, Nat.add_mul_div_right _ _ hdpos, hdr, Nat.zero_add]
      rw [hdiv]
      have hc : cdivPosZW (.negSucc k) (.ofNat (d' + 1)) = -(q : ℤ) := by
        unfold cdivPosZW; dsimp only; rw [hbeq]
        change negOfNatW ((Nat.add k 1) / (d' + 1)) = -(q : ℤ)
        exact negOfNatW_int q
      rw [hc]
      change ((K - q : Nat) : ℤ) = (K : ℤ) + -(q : ℤ)
      omega

private theorem cdivSW_eq_cdivPosZW (a : ℤ) :
    cdivSW a = cdivPosZW a (.ofNat StreamCert.S10) := by
  cases a with
  | ofNat m => cases m <;> rfl
  | negSucc _ => rfl

/-! ## Structural Pool & Deck Lookup Lemmas -/

private theorem ptreeFindStep_eq {α β : Type} (g : α → β) :
    ∀ (fuel : Nat) (t : PTree α) (n : Nat),
      Nat.rec (fun _ _ => none) StreamCert.ptreeFindStep fuel (toPTreeJ g t) n =
      (ptreeFindRaw fuel t n).map g
  | 0, _, _ => rfl
  | .succ f, .empty, _ => rfl
  | .succ f, .node v l r, n => by
    dsimp only [toPTreeJ, StreamCert.ptreeFindStep, ptreeFindRaw]
    rw [bool_rec_ite, bool_rec_ite]
    cases Nat.beq n (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ptreeFindStep_eq g f r (Nat.div n (nat_lit 2))
      · simp only [↓reduceIte]
        exact ptreeFindStep_eq g f l (Nat.sub (Nat.div n (nat_lit 2)) (nat_lit 1))
    · simp only [↓reduceIte]

private theorem ptreeFindJ_toPTreeJ {α β : Type} (g : α → β) (t : PTree α) (n : Nat) :
    StreamCert.ptreeFindJ (toPTreeJ g t) n = (ptreeFindU t n).map g :=
  ptreeFindStep_eq g 12 t n

private theorem ptreeInsStep_eq {α β : Type} (g : α → β) (v : α) :
    ∀ (fuel : Nat) (t : PTree α) (n : Nat),
      Nat.rec (fun t' _ => t') (StreamCert.ptreeInsStep (g v)) fuel (toPTreeJ g t) n =
      toPTreeJ g (ptreeInsRaw fuel t n v)
  | 0, _, _ => rfl
  | .succ f, .empty, n => by
    dsimp only [toPTreeJ, StreamCert.ptreeInsStep, ptreeInsRaw]
    rw [bool_rec_ite, bool_rec_ite]
    cases Nat.beq n (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, toPTreeJ, Option.map]
        change StreamCert.PTreeJ.node none .empty (Nat.rec (fun t' _ => t') (StreamCert.ptreeInsStep (g v)) f (toPTreeJ g .empty) (Nat.div n 2)) = _
        rw [ptreeInsStep_eq g v f .empty]
      · simp only [↓reduceIte, toPTreeJ, Option.map]
        change StreamCert.PTreeJ.node none (Nat.rec (fun t' _ => t') (StreamCert.ptreeInsStep (g v)) f (toPTreeJ g .empty) (Nat.sub (Nat.div n 2) 1)) .empty = _
        rw [ptreeInsStep_eq g v f .empty]
    · rfl
  | .succ f, .node cur l r, n => by
    dsimp only [toPTreeJ, StreamCert.ptreeInsStep, ptreeInsRaw]
    rw [bool_rec_ite, bool_rec_ite]
    cases Nat.beq n (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, toPTreeJ]
        rw [ptreeInsStep_eq g v f r]
      · simp only [↓reduceIte, toPTreeJ]
        rw [ptreeInsStep_eq g v f l]
    · rfl

private theorem ptreeMaxBound :
    ∀ (fuel : Nat) (n : Nat), (2 ^ fuel - 1) ≤ n →
      ∀ {α : Type} (t : PTree α), ptreeFindRaw fuel t n = none
  | 0, _, _, _, _ => rfl
  | .succ f, n, hn, _, .empty => rfl
  | .succ f, n, hn, α, .node v l r => by
    have hpow : 1 ≤ 2 ^ f := Nat.one_le_two_pow
    have hn_pos : 0 < n := by
      have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      omega
    have hbeq0 : Nat.beq n (nat_lit 0) = false := by
      cases n with
      | zero => omega
      | succ _ => rfl
    dsimp only [ptreeFindRaw]
    rw [hbeq0]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h2 : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
    cases hmod : Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ptreeMaxBound f (n / 2)
      omega
    · simp only [↓reduceIte]
      have heven : n % 2 = 0 := Nat.eq_of_beq_eq_true hmod
      apply ptreeMaxBound f (n / 2 - 1)
      omega

private theorem ptreeInsFindRaw :
    ∀ (fuel : Nat) (idx j : Nat), idx + 1 < 2 ^ fuel →
      ∀ {α : Type} (t : PTree α) (v : α),
        ptreeFindRaw fuel (ptreeInsRaw fuel t idx v) j =
        if j = idx then some v else ptreeFindRaw fuel t j
  | 0, idx, _, hlt, _, _, _ => by omega
  | .succ f, idx, j, hlt, α, t, v => by
    have h2 : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
    have hdiv_eq : ∀ a c : Nat, Nat.div a c = a / c := fun _ _ => rfl
    have hsub_eq : ∀ a c : Nat, Nat.sub a c = a - c := fun _ _ => rfl
    cases t with
    | empty =>
      dsimp only [ptreeInsRaw]
      cases hidx0 : Nat.beq idx (nat_lit 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hidx_ne : idx ≠ 0 := fun h0 => by subst h0; cases hidx0
        cases hmod : Nat.beq (Nat.mod idx (nat_lit 2)) (nat_lit 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hodd : idx % 2 = 1 := by
            have hne0 : idx % 2 ≠ 0 := fun he => by
              change Nat.beq (idx % 2) 0 = false at hmod; rw [he] at hmod; cases hmod
            omega
          dsimp only [ptreeFindRaw]
          cases hj0 : Nat.beq j (nat_lit 0)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hj_ne : j ≠ 0 := fun h0 => by subst h0; cases hj0
            cases hjmod : Nat.beq (Nat.mod j (nat_lit 2)) (nat_lit 0)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hjodd : j % 2 = 1 := by
                have hne0 : j % 2 ≠ 0 := fun he => by
                  change Nat.beq (j % 2) 0 = false at hjmod; rw [he] at hjmod; cases hjmod
                omega
              simp only [hdiv_eq]
              rw [ptreeInsFindRaw f (idx / 2) (j / 2) (by omega) .empty v]
              have heq : (j / 2 = idx / 2) ↔ (j = idx) := by omega
              by_cases hji : j = idx
              · simp only [hji, ↓reduceIte]
              · have h1 : ¬ (j / 2 = idx / 2) := mt heq.mp hji
                simp only [h1, hji, ↓reduceIte]; cases f <;> rfl
            · simp only [↓reduceIte]
              have hjeven : j % 2 = 0 := Nat.eq_of_beq_eq_true hjmod
              have hji : j ≠ idx := by omega
              simp only [hji, ↓reduceIte]
              cases f <;> rfl
          · simp only [↓reduceIte]
            have hj_eq : j = 0 := Nat.eq_of_beq_eq_true hj0
            have hji : j ≠ idx := by omega
            simp only [hji, ↓reduceIte]
        · simp only [↓reduceIte]
          have heven : idx % 2 = 0 := Nat.eq_of_beq_eq_true hmod
          dsimp only [ptreeFindRaw]
          cases hj0 : Nat.beq j (nat_lit 0)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hj_ne : j ≠ 0 := fun h0 => by subst h0; cases hj0
            cases hjmod : Nat.beq (Nat.mod j (nat_lit 2)) (nat_lit 0)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hjodd : j % 2 = 1 := by
                have hne0 : j % 2 ≠ 0 := fun he => by
                  change Nat.beq (j % 2) 0 = false at hjmod; rw [he] at hjmod; cases hjmod
                omega
              have hji : j ≠ idx := by omega
              simp only [hji, ↓reduceIte]
              cases f <;> rfl
            · simp only [↓reduceIte]
              have hjeven : j % 2 = 0 := Nat.eq_of_beq_eq_true hjmod
              simp only [hdiv_eq, hsub_eq]
              rw [ptreeInsFindRaw f (idx / 2 - 1) (j / 2 - 1) (by omega) .empty v]
              have heq : (j / 2 - 1 = idx / 2 - 1) ↔ (j = idx) := by omega
              by_cases hji : j = idx
              · simp only [hji, ↓reduceIte]
              · have h1 : ¬ (j / 2 - 1 = idx / 2 - 1) := mt heq.mp hji
                simp only [h1, hji, ↓reduceIte]; cases f <;> rfl
          · simp only [↓reduceIte]
            have hj_eq : j = 0 := Nat.eq_of_beq_eq_true hj0
            have hji : j ≠ idx := by omega
            simp only [hji, ↓reduceIte]
      · simp only [↓reduceIte, ptreeFindRaw]
        have hidx_eq : idx = 0 := Nat.eq_of_beq_eq_true hidx0
        subst hidx_eq
        cases hj0 : Nat.beq j (nat_lit 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hj_ne : j ≠ 0 := fun h0 => by subst h0; cases hj0
          simp only [hj_ne, ↓reduceIte]
          cases Nat.beq (Nat.mod j (nat_lit 2)) (nat_lit 0) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> (cases f <;> rfl)
        · simp only [↓reduceIte]
          have hj_eq : j = 0 := Nat.eq_of_beq_eq_true hj0
          simp only [hj_eq, ↓reduceIte]
    | node cur l r =>
      dsimp only [ptreeInsRaw]
      cases hidx0 : Nat.beq idx (nat_lit 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hidx_ne : idx ≠ 0 := fun h0 => by subst h0; cases hidx0
        cases hmod : Nat.beq (Nat.mod idx (nat_lit 2)) (nat_lit 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, ptreeFindRaw]
          have hodd : idx % 2 = 1 := by
            have hne0 : idx % 2 ≠ 0 := fun he => by
              change Nat.beq (idx % 2) 0 = false at hmod; rw [he] at hmod; cases hmod
            omega
          cases hj0 : Nat.beq j (nat_lit 0)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hj_ne : j ≠ 0 := fun h0 => by subst h0; cases hj0
            cases hjmod : Nat.beq (Nat.mod j (nat_lit 2)) (nat_lit 0)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hjodd : j % 2 = 1 := by
                have hne0 : j % 2 ≠ 0 := fun he => by
                  change Nat.beq (j % 2) 0 = false at hjmod; rw [he] at hjmod; cases hjmod
                omega
              simp only [hdiv_eq]
              rw [ptreeInsFindRaw f (idx / 2) (j / 2) (by omega) r v]
              have heq : (j / 2 = idx / 2) ↔ (j = idx) := by omega
              by_cases hji : j = idx
              · simp only [hji, ↓reduceIte]
              · have h1 : ¬ (j / 2 = idx / 2) := mt heq.mp hji
                simp only [h1, hji, ↓reduceIte]
            · simp only [↓reduceIte]
              have hjeven : j % 2 = 0 := Nat.eq_of_beq_eq_true hjmod
              have hji : j ≠ idx := by omega
              simp only [hji, ↓reduceIte]
          · simp only [↓reduceIte]
            have hj_eq : j = 0 := Nat.eq_of_beq_eq_true hj0
            have hji : j ≠ idx := by omega
            simp only [hji, ↓reduceIte]
        · simp only [↓reduceIte, ptreeFindRaw]
          have heven : idx % 2 = 0 := Nat.eq_of_beq_eq_true hmod
          cases hj0 : Nat.beq j (nat_lit 0)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hj_ne : j ≠ 0 := fun h0 => by subst h0; cases hj0
            cases hjmod : Nat.beq (Nat.mod j (nat_lit 2)) (nat_lit 0)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hjodd : j % 2 = 1 := by
                have hne0 : j % 2 ≠ 0 := fun he => by
                  change Nat.beq (j % 2) 0 = false at hjmod; rw [he] at hjmod; cases hjmod
                omega
              have hji : j ≠ idx := by omega
              simp only [hji, ↓reduceIte]
            · simp only [↓reduceIte]
              have hjeven : j % 2 = 0 := Nat.eq_of_beq_eq_true hjmod
              simp only [hdiv_eq, hsub_eq]
              rw [ptreeInsFindRaw f (idx / 2 - 1) (j / 2 - 1) (by omega) l v]
              have heq : (j / 2 - 1 = idx / 2 - 1) ↔ (j = idx) := by omega
              by_cases hji : j = idx
              · simp only [hji, ↓reduceIte]
              · have h1 : ¬ (j / 2 - 1 = idx / 2 - 1) := mt heq.mp hji
                simp only [h1, hji, ↓reduceIte]
          · simp only [↓reduceIte]
            have hj_eq : j = 0 := Nat.eq_of_beq_eq_true hj0
            have hji : j ≠ idx := by omega
            simp only [hji, ↓reduceIte]
      · simp only [↓reduceIte, ptreeFindRaw]
        have hidx_eq : idx = 0 := Nat.eq_of_beq_eq_true hidx0
        subst hidx_eq
        cases hj0 : Nat.beq j (nat_lit 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hj_ne : j ≠ 0 := fun h0 => by subst h0; cases hj0
          simp only [hj_ne, ↓reduceIte]
        · simp only [↓reduceIte]
          have hj_eq : j = 0 := Nat.eq_of_beq_eq_true hj0
          simp only [hj_eq, ↓reduceIte]

private theorem ptreeInsertU_find {α : Type} (t : PTree α) (idx j : Nat) (v : α) (hidx : idx ≤ 4094) :
    ptreeFindU (ptreeInsertU t idx v) j = if j = idx then some v else ptreeFindU t j :=
  ptreeInsFindRaw 12 idx j (by omega) t v

private def ptreeJToPTree {α : Type} : StreamCert.PTreeJ α → PTree α
  | .empty => .empty
  | .node v l r => .node v (ptreeJToPTree l) (ptreeJToPTree r)

private theorem option_map_id_eq {α : Type} (v : Option α) : v.map id = v := by
  cases v <;> rfl

private theorem ptreeJ_to_from {α : Type} :
    ∀ (t : StreamCert.PTreeJ α), toPTreeJ id (ptreeJToPTree t) = t
  | .empty => rfl
  | .node v l r => by
    dsimp only [ptreeJToPTree, toPTreeJ]
    rw [option_map_id_eq, ptreeJ_to_from l, ptreeJ_to_from r]

private theorem ptreeInsJ_find {α : Type} (t : StreamCert.PTreeJ α) (idx j : Nat) (v : α)
    (hidx : idx ≤ 4094) :
    StreamCert.ptreeFindJ (StreamCert.ptreeInsJ t idx v) j =
    if j = idx then some v else StreamCert.ptreeFindJ t j := by
  have h1 : StreamCert.ptreeInsJ t idx v = toPTreeJ id (ptreeInsertU (ptreeJToPTree t) idx v) := by
    have hstep := ptreeInsStep_eq id v 12 (ptreeJToPTree t) idx
    rw [ptreeJ_to_from t] at hstep
    exact hstep
  have h2 : StreamCert.ptreeFindJ t j = ptreeFindU (ptreeJToPTree t) j := by
    have hf := ptreeFindJ_toPTreeJ id (ptreeJToPTree t) j
    rw [ptreeJ_to_from t, option_map_id_eq] at hf
    exact hf
  rw [h1, ptreeFindJ_toPTreeJ, option_map_id_eq, ptreeInsertU_find _ idx j v hidx, h2]

private theorem deck4Get_set {α : Type} (d : StreamCert.Deck4 α) (i j : Nat) (x : α)
    (hi : i < 4) (hj : j < 4) :
    StreamCert.deck4Get (StreamCert.deck4Set d i x) j =
    if j = i then x else StreamCert.deck4Get d j := by
  rcases d with ⟨d0, d1, d2, d3⟩
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  | _ + 4, _ => omega
  | _, _ + 4 => omega

private theorem block16Get_empty {α : Type} (j : Nat) :
    StreamCert.block16Get (StreamCert.block16Empty (α := α)) j = none := by
  unfold StreamCert.block16Get StreamCert.block16Empty StreamCert.deck4None StreamCert.deck4Get
  cases Nat.ble (Nat.div j 4) 1 <;>
    cases Nat.beq (Nat.div j 4) 0 <;>
    cases Nat.beq (Nat.div j 4) 2 <;>
    cases Nat.ble (Nat.mod j 4) 1 <;>
    cases Nat.beq (Nat.mod j 4) 0 <;>
    cases Nat.beq (Nat.mod j 4) 2 <;> rfl

private theorem pool32Get_empty {α : Type} (j : Nat) :
    StreamCert.pool32Get (StreamCert.pool32Empty (α := α)) j = none := by
  unfold StreamCert.pool32Get StreamCert.pool32Empty
  rw [bool_rec_ite, bool_rec_ite]
  split
  · split <;> exact block16Get_empty _
  · rfl

private theorem block16Get_set {α : Type}
    (b : StreamCert.Deck4 (StreamCert.Deck4 (Option α))) (i j : Nat) (x : α)
    (hi : i < 16) (hj : j < 16) :
    StreamCert.block16Get (StreamCert.block16Set b i x) j =
    if j = i then some x else StreamCert.block16Get b j := by
  unfold StreamCert.block16Get StreamCert.block16Set
  dsimp only
  have hir : i / 4 < 4 := by omega
  have hic : i % 4 < 4 := by omega
  have hjr : j / 4 < 4 := by omega
  have hjc : j % 4 < 4 := by omega
  have hdiv : Nat.div i (nat_lit 4) = i / 4 := rfl
  have hmod : Nat.mod i (nat_lit 4) = i % 4 := rfl
  have hjdiv : Nat.div j (nat_lit 4) = j / 4 := rfl
  have hjmod : Nat.mod j (nat_lit 4) = j % 4 := rfl
  rw [hdiv, hmod, hjdiv, hjmod, deck4Get_set _ _ _ _ hir hjr]
  by_cases hr : j / 4 = i / 4
  · simp only [hr, ↓reduceIte, deck4Get_set _ _ _ _ hic hjc]
    by_cases hc : j % 4 = i % 4
    · have hji : j = i := by omega
      simp only [hji, ↓reduceIte]
    · have hji : j ≠ i := by omega
      simp only [hc, hji, ↓reduceIte]
  · have hji : j ≠ i := by omega
    simp only [hr, hji, ↓reduceIte]

private theorem pool32Get_set {α : Type} (p : StreamCert.Pool32 α) (idx j : Nat) (x : α)
    (hidx : idx ≤ 4094) :
    StreamCert.pool32Get (StreamCert.pool32Set p idx x) j =
    if j = idx then some x else StreamCert.pool32Get p j := by
  unfold StreamCert.pool32Get StreamCert.pool32Set
  simp only [bool_rec_ite, show ∀ a b : Nat, Nat.sub a b = a - b from fun _ _ => rfl]
  cases h31 : Nat.ble idx (nat_lit 31)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hidx32 : 32 ≤ idx := by
      have : ¬ idx ≤ 31 := fun h => by rw [Nat.ble_eq.mpr h] at h31; cases h31
      omega
    cases hj31 : Nat.ble j (nat_lit 31)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hj32 : 32 ≤ j := by
        have : ¬ j ≤ 31 := fun h => by rw [Nat.ble_eq.mpr h] at hj31; cases hj31
        omega
      rw [ptreeInsJ_find p.more (idx - 32) (j - 32) x (by omega)]
      by_cases hji : j = idx
      · simp only [hji, ↓reduceIte]
      · have hsub : j - 32 ≠ idx - 32 := by omega
        simp only [hsub, hji, ↓reduceIte]
    · simp only [↓reduceIte]
      have hj_le : j ≤ 31 := Nat.ble_eq.mp hj31
      have hne : j ≠ idx := by omega
      simp only [hne, ↓reduceIte]
  · simp only [↓reduceIte]
    have hidx_le : idx ≤ 31 := Nat.ble_eq.mp h31
    cases h15 : Nat.ble idx (nat_lit 15)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hidx16 : 16 ≤ idx := by
        have : ¬ idx ≤ 15 := fun h => by rw [Nat.ble_eq.mpr h] at h15; cases h15
        omega
      cases hj31 : Nat.ble j (nat_lit 31)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hj32 : 32 ≤ j := by
          have : ¬ j ≤ 31 := fun h => by rw [Nat.ble_eq.mpr h] at hj31; cases hj31
          omega
        have hne : j ≠ idx := by omega
        simp only [hne, ↓reduceIte]
      · simp only [↓reduceIte]
        have hj_le : j ≤ 31 := Nat.ble_eq.mp hj31
        cases hj15 : Nat.ble j (nat_lit 15)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hj16 : 16 ≤ j := by
            have : ¬ j ≤ 15 := fun h => by rw [Nat.ble_eq.mpr h] at hj15; cases hj15
            omega
          rw [block16Get_set p.hi (idx - 16) (j - 16) x (by omega) (by omega)]
          by_cases hji : j = idx
          · simp only [hji, ↓reduceIte]
          · have hsub : j - 16 ≠ idx - 16 := by omega
            simp only [hsub, hji, ↓reduceIte]
        · simp only [↓reduceIte]
          have hj_le15 : j ≤ 15 := Nat.ble_eq.mp hj15
          have hne : j ≠ idx := by omega
          simp only [hne, ↓reduceIte]
    · simp only [↓reduceIte]
      have hidx_le15 : idx ≤ 15 := Nat.ble_eq.mp h15
      cases hj31 : Nat.ble j (nat_lit 31)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hj32 : 32 ≤ j := by
          have : ¬ j ≤ 31 := fun h => by rw [Nat.ble_eq.mpr h] at hj31; cases hj31
          omega
        have hne : j ≠ idx := by omega
        simp only [hne, ↓reduceIte]
      · simp only [↓reduceIte]
        have hj_le : j ≤ 31 := Nat.ble_eq.mp hj31
        cases hj15 : Nat.ble j (nat_lit 15)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hj16 : 16 ≤ j := by
            have : ¬ j ≤ 15 := fun h => by rw [Nat.ble_eq.mpr h] at hj15; cases hj15
            omega
          have hne : j ≠ idx := by omega
          simp only [hne, ↓reduceIte]
        · simp only [↓reduceIte]
          have hj_le15 : j ≤ 15 := Nat.ble_eq.mp hj15
          exact block16Get_set p.lo idx j x (by omega) (by omega)

private theorem pool16Get_mkPool16At (bp : PTree (ℤ × ℤ × ℤ)) (base rem : Nat) (hrem : rem < 16) :
    StreamCert.pool16Get (mkPool16At bp base) rem =
    (ptreeFindU bp (base + rem)).map toPlaneJ := by
  have hble : Nat.ble rem (nat_lit 15) = true := Nat.ble_eq.mpr (show rem ≤ 15 by omega)
  unfold StreamCert.pool16Get mkPool16At
  rw [bool_rec_ite, hble]; simp only [↓reduceIte, StreamCert.block16Get]
  match rem with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | _ + 16 => omega

private theorem basePoolGet_toBasePool128 (bp : PTree (ℤ × ℤ × ℤ)) (i : Nat) :
    StreamCert.basePoolGet (toBasePool128 bp) i = (ptreeFindU bp i).map toPlaneJ := by
  unfold StreamCert.basePoolGet toBasePool128
  rw [bool_rec_ite]
  cases h127 : Nat.ble i (nat_lit 127)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ptreeFindJ_toPTreeJ toPlaneJ bp i
  · simp only [↓reduceIte]
    have hi : i ≤ 127 := Nat.ble_eq.mp h127
    rw [bool_rec_ite]
    have hrem : i % 16 < 16 := Nat.mod_lt i (by decide)
    have hblk : i / 16 < 8 := by omega
    have hdiv : Nat.div i (nat_lit 16) = i / 16 := rfl
    have hmod : Nat.mod i (nat_lit 16) = i % 16 := rfl
    rw [hdiv, hmod]
    have hdecomp : 16 * (i / 16) + i % 16 = i := Nat.div_add_mod i 16
    revert hdecomp
    generalize i / 16 = blk at hblk
    generalize i % 16 = rem at hrem
    intro hdecomp
    subst hdecomp
    match blk with
    | 0 => change StreamCert.pool16Get (mkPool16At bp 0) rem = _; exact pool16Get_mkPool16At bp 0 rem hrem
    | 1 => change StreamCert.pool16Get (mkPool16At bp 16) rem = _; exact pool16Get_mkPool16At bp 16 rem hrem
    | 2 => change StreamCert.pool16Get (mkPool16At bp 32) rem = _; exact pool16Get_mkPool16At bp 32 rem hrem
    | 3 => change StreamCert.pool16Get (mkPool16At bp 48) rem = _; exact pool16Get_mkPool16At bp 48 rem hrem
    | 4 => change StreamCert.pool16Get (mkPool16At bp 64) rem = _; exact pool16Get_mkPool16At bp 64 rem hrem
    | 5 => change StreamCert.pool16Get (mkPool16At bp 80) rem = _; exact pool16Get_mkPool16At bp 80 rem hrem
    | 6 => change StreamCert.pool16Get (mkPool16At bp 96) rem = _; exact pool16Get_mkPool16At bp 96 rem hrem
    | 7 => change StreamCert.pool16Get (mkPool16At bp 112) rem = _; exact pool16Get_mkPool16At bp 112 rem hrem
    | _ + 8 => omega

private def PlanePoolRel (p : StreamCert.Pool32 StreamCert.PlaneJ) (t : PTree (ℤ × ℤ × ℤ)) : Prop :=
  ∀ i : Nat, StreamCert.pool32Get p i = (ptreeFindU t i).map toPlaneJ

private theorem planePoolRel_empty : PlanePoolRel StreamCert.pool32Empty .empty := by
  intro i
  rw [pool32Get_empty]
  rfl

private theorem planePoolRel_insert {p : StreamCert.Pool32 StreamCert.PlaneJ} {t : PTree (ℤ × ℤ × ℤ)}
    (hRel : PlanePoolRel p t) (idx : Nat) (pl : ℤ × ℤ × ℤ) (hidx : idx ≤ 4094) :
    PlanePoolRel (StreamCert.pool32Set p idx (toPlaneJ pl)) (ptreeInsertU t idx pl) := by
  intro j
  rw [pool32Get_set p idx j (toPlaneJ pl) hidx, ptreeInsertU_find t idx j pl hidx]
  by_cases hji : j = idx
  · simp only [hji, ↓reduceIte, Option.map]
  · simp only [hji, ↓reduceIte]; exact hRel j

private theorem planePoolRel_mkActAux :
    ∀ (pls : List (ℤ × ℤ × ℤ)) (idx : Nat)
      (p : StreamCert.Pool32 StreamCert.PlaneJ) (t : PTree (ℤ × ℤ × ℤ)),
      PlanePoolRel p t → idx + pls.length ≤ 4095 →
      PlanePoolRel
        ((List.rec (motive := fun _ => Nat → StreamCert.Pool32 StreamCert.PlaneJ → StreamCert.Pool32 StreamCert.PlaneJ)
          (fun _ acc => acc)
          (fun pl _ ih idx' acc => ih (Nat.add idx' (nat_lit 1)) (StreamCert.pool32Set acc idx' pl))
          (pls.map toPlaneJ)) idx p)
        (mkActPTree pls idx t)
  | [], _, p, t, hRel, _ => hRel
  | pl :: tl, idx, p, t, hRel, hlen => by
    dsimp only [List.map, mkActPTree]
    apply planePoolRel_mkActAux tl (Nat.add idx 1)
    · exact planePoolRel_insert hRel idx pl (by dsimp [List.length] at hlen; omega)
    · dsimp [List.length] at hlen; change idx + 1 + tl.length ≤ 4095; omega

private theorem planePoolRel_actList (pls : List (ℤ × ℤ × ℤ)) (hlen : pls.length ≤ 4095) :
    PlanePoolRel (StreamCert.mkActPool32 (pls.map toPlaneJ)) (actPTreeOfList pls) :=
  planePoolRel_mkActAux pls 0 StreamCert.pool32Empty .empty planePoolRel_empty (by omega)

/-! ## Box, Segment, and Contraction Equivalence -/

private theorem boxGetJ_eq (b : BoxT) (i : Nat) :
    StreamCert.boxGetJ (toBoxJ b) i = ⟨(boxGetT b i).1, (boxGetT b i).2⟩ := by
  rcases b with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  unfold StreamCert.boxGetJ toBoxJ boxGetT
  simp only [bool_rec_ite]
  have h1 : (nat_lit 1) = 1 := rfl
  have h0 : (nat_lit 0) = 0 := rfl
  have h3 : (nat_lit 3) = 3 := rfl
  have h2 : (nat_lit 2) = 2 := rfl
  rw [h1, h0, h3, h2]
  cases Nat.ble i 1 <;> cases Nat.beq i 0 <;> cases Nat.ble i 3 <;> cases Nat.beq i 2 <;> rfl

private theorem boxSetJ_eq (b : BoxT) (i : Nat) (lo hi : ℤ) :
    StreamCert.boxSetJ (toBoxJ b) i lo hi = toBoxJ (boxSetT b i lo hi) := by
  rcases b with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  unfold StreamCert.boxSetJ boxSetT boxWithSetT toBoxJ
  rw [strictIntJ_eq, strictIntJ_eq, strictInt_eq, strictInt_eq]
  dsimp only [id]
  simp only [bool_rec_ite]
  have h1 : (nat_lit 1) = 1 := rfl
  have h0 : (nat_lit 0) = 0 := rfl
  have h3 : (nat_lit 3) = 3 := rfl
  have h2 : (nat_lit 2) = 2 := rfl
  rw [h1, h0, h3, h2]
  cases Nat.ble i 1 <;> cases Nat.beq i 0 <;> cases Nat.ble i 3 <;> cases Nat.beq i 2 <;> rfl

private theorem segsGetJ_eq (s : SegsT) (i : Nat) :
    StreamCert.segsGetJ (toSegsJ s) i =
    ⟨(segsTurboGet (toSegsTurbo s) i).v,
     (segsTurboGet (toSegsTurbo s) i).x,
     (segsTurboGet (toSegsTurbo s) i).y,
     (segsTurboGet (toSegsTurbo s) i).dx,
     (segsTurboGet (toSegsTurbo s) i).dy⟩ := by
  rcases s with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

private theorem applyAxisJ_eq (b : BoxT) (i : Nat) (e A : ℤ) :
    StreamCert.applyAxisJ (toBoxJ b) i e A = (applyAxisT b i e A).map toBoxJ := by
  unfold StreamCert.applyAxisJ applyAxisT
  rw [boxGetJ_eq]
  cases boxGetT b i with
  | mk bi1 bi2 =>
    dsimp only
    rw [bool_rec_ite, bool_rec_ite, bool_rec_ite, bool_rec_ite, bool_rec_ite]
    have hz0 : StreamCert.uz0 = uz0 := rfl
    simp only [hz0, iltJ_eq, ileJ_eq, iminJ_eq, imaxJ_eq, cdivUJ_eq, fdivUJ_eq, strictInt_eq]
    cases ilt uz0 e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases ilt e uz0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases ile uz0 A <;> rfl
      · simp only [↓reduceIte]
        cases ile (imax bi1 (fdivU A e)) bi2
        · rfl
        · simp only [↓reduceIte, boxSetJ_eq]
          change some (toBoxJ (boxSetT b i (imax bi1 (fdivU A e)) bi2)) =
            (boxWithSetT b i (imax bi1 (fdivU A e)) bi2 some).map toBoxJ
          have hws : boxWithSetT b i (imax bi1 (fdivU A e)) bi2 some =
              some (boxSetT b i (imax bi1 (fdivU A e)) bi2) := by
            cases b; unfold boxSetT boxWithSetT; simp only [strictInt_eq]
            cases Nat.ble i 1 <;> cases Nat.beq i 0 <;> cases Nat.ble i 3 <;> cases Nat.beq i 2 <;> rfl
          rw [hws]; rfl
    · simp only [↓reduceIte]
      cases ile bi1 (imin bi2 (cdivU A e))
      · rfl
      · simp only [↓reduceIte, boxSetJ_eq]
        have hws : boxWithSetT b i bi1 (imin bi2 (cdivU A e)) some =
            some (boxSetT b i bi1 (imin bi2 (cdivU A e))) := by
          cases b; unfold boxSetT boxWithSetT; simp only [strictInt_eq]
          cases Nat.ble i 1 <;> cases Nat.beq i 0 <;> cases Nat.ble i 3 <;> cases Nat.beq i 2 <;> rfl
        rw [hws]; rfl

private theorem applyRuleJ_eq (b : BoxT) (i j : Nat) (e f c : ℤ) :
    StreamCert.applyRuleJ (toBoxJ b) i j e f c = (applyRuleT b i j e f c).map toBoxJ := by
  unfold StreamCert.applyRuleJ applyRuleT
  rw [boxGetJ_eq]
  cases hbj : boxGetT b j with
  | mk bj1 bj2 =>
    dsimp only
    have hz0 : StreamCert.uz0 = uz0 := rfl
    simp only [bool_rec_ite, hz0, ileJ_eq, isubJ_eq, imulJ_eq, isubW_eq, imulW_eq, strictInt_eq, applyAxisJ_eq]
    cases hAx : applyAxisT b i e (isub c (imul f (if ile uz0 f then bj1 else bj2))) with
    | none => rfl
    | some b1 =>
      dsimp only [Option.map]
      rw [boxGetJ_eq]
      cases hbi : boxGetT b1 i with
      | mk bi1' bi2' =>
        dsimp only
        rw [applyAxisJ_eq]
        cases applyAxisT b1 j f (isub c (imul e (if ile uz0 e then bi1' else bi2'))) <;> rfl

private theorem applySymRuleJ_eq (b : BoxT) :
    StreamCert.applySymRuleJ (toBoxJ b) = (applySymRuleT b).map toBoxJ :=
  applyRuleJ_eq b 3 0 uz1 uzn1 uz0

private theorem contractJRule_none (segsJ : StreamCert.SegsJ) (bpJ : StreamCert.BasePool128)
    (actJ : StreamCert.Pool32 StreamCert.PlaneJ) :
    ∀ (rules : StreamCert.JRule),
      StreamCert.contractJRule segsJ bpJ actJ rules none = none
  | .nil => rfl
  | .bs _ _ _ => rfl
  | .ac _ _ _ => rfl
  | .dm _ _ _ _ _ _ => rfl

private theorem absSum2_eq (ux uy : ℤ) :
    (.ofNat (Nat.mul (nat_lit 2) (Nat.add (StreamCert.natAbsJ ux) (StreamCert.natAbsJ uy))) : ℤ) =
    imul uz2 (iadd (iabsUltra ux) (iabsUltra uy)) := by
  cases ux <;> cases uy <;> rfl

private theorem absSum4_eq (ux uy : ℤ) :
    (.ofNat (Nat.mul (nat_lit 4) (Nat.add (StreamCert.natAbsJ ux) (StreamCert.natAbsJ uy))) : ℤ) =
    imul uz4 (iadd (iabsUltra ux) (iabsUltra uy)) := by
  cases ux <;> cases uy <;> rfl

private theorem contractJRule_bs_some (segs : StreamCert.SegsJ) (bp : StreamCert.BasePool128)
    (act : StreamCert.Pool32 StreamCert.PlaneJ) (idx m : Nat) (tl : StreamCert.JRule) (b : StreamCert.BoxJ) :
    StreamCert.contractJRule segs bp act (.bs idx m tl) (some b) =
    Option.casesOn (StreamCert.basePoolGet bp idx) (StreamCert.contractJRule segs bp act tl (some b)) fun pl =>
      let sm := StreamCert.segsGetJ segs m
      let e := StreamCert.iaddJ (StreamCert.imulJ pl.ux sm.dx) (StreamCert.imulJ pl.uy sm.dy)
      let absSum := .ofNat (Nat.mul (nat_lit 2) (Nat.add (StreamCert.natAbsJ pl.ux) (StreamCert.natAbsJ pl.uy)))
      let c := StreamCert.imulJ (StreamCert.iaddJ (StreamCert.isubJ (StreamCert.isubJ pl.h (StreamCert.imulJ sm.x pl.ux)) (StreamCert.imulJ sm.y pl.uy)) absSum) StreamCert.uzS
      StreamCert.contractJRule segs bp act tl (StreamCert.applyRuleJ b sm.v sm.v e StreamCert.uz0 c) := rfl

private theorem contractJRule_ac_some (segs : StreamCert.SegsJ) (bp : StreamCert.BasePool128)
    (act : StreamCert.Pool32 StreamCert.PlaneJ) (idx m : Nat) (tl : StreamCert.JRule) (b : StreamCert.BoxJ) :
    StreamCert.contractJRule segs bp act (.ac idx m tl) (some b) =
    Option.casesOn (StreamCert.pool32Get act idx) (StreamCert.contractJRule segs bp act tl (some b)) fun pl =>
      let sm := StreamCert.segsGetJ segs m
      let e := StreamCert.iaddJ (StreamCert.imulJ pl.ux sm.dx) (StreamCert.imulJ pl.uy sm.dy)
      let absSum := .ofNat (Nat.mul (nat_lit 2) (Nat.add (StreamCert.natAbsJ pl.ux) (StreamCert.natAbsJ pl.uy)))
      let c := StreamCert.imulJ (StreamCert.iaddJ (StreamCert.isubJ (StreamCert.isubJ pl.h (StreamCert.imulJ sm.x pl.ux)) (StreamCert.imulJ sm.y pl.uy)) absSum) StreamCert.uzS
      StreamCert.contractJRule segs bp act tl (StreamCert.applyRuleJ b sm.v sm.v e StreamCert.uz0 c) := rfl

private theorem contractJRule_dm_some (segs : StreamCert.SegsJ) (bp : StreamCert.BasePool128)
    (act : StreamCert.Pool32 StreamCert.PlaneJ) (m k : Nat) (ux uy N : ℤ) (tl : StreamCert.JRule) (b : StreamCert.BoxJ) :
    StreamCert.contractJRule segs bp act (.dm m k ux uy N tl) (some b) =
    let okNorm := Bool.rec false (StreamCert.ileJ (StreamCert.iaddJ (StreamCert.imulJ ux ux) (StreamCert.imulJ uy uy)) (StreamCert.imulJ N N)) (StreamCert.ileJ StreamCert.uz0 N)
    Bool.rec (StreamCert.contractJRule segs bp act tl (some b))
      (let sm := StreamCert.segsGetJ segs m
       let sk := StreamCert.segsGetJ segs k
       let e := StreamCert.iaddJ (StreamCert.imulJ ux sm.dx) (StreamCert.imulJ uy sm.dy)
       let f := StreamCert.isubJ (StreamCert.inegJ (StreamCert.imulJ ux sk.dx)) (StreamCert.imulJ uy sk.dy)
       let abs4 := .ofNat (Nat.mul (nat_lit 4) (Nat.add (StreamCert.natAbsJ ux) (StreamCert.natAbsJ uy)))
       let c := StreamCert.imulJ (StreamCert.iaddJ (StreamCert.isubJ (StreamCert.isubJ (StreamCert.imulJ StreamCert.uzS N) (StreamCert.imulJ ux (StreamCert.isubJ sm.x sk.x)))
                     (StreamCert.imulJ uy (StreamCert.isubJ sm.y sk.y))) abs4) StreamCert.uzS
       StreamCert.contractJRule segs bp act tl (StreamCert.applyRuleJ b sm.v sk.v e f c))
      okNorm := rfl

private theorem contractJRule_eq (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (actJ : StreamCert.Pool32 StreamCert.PlaneJ) (hAct : PlanePoolRel actJ act) :
    ∀ (rules : StreamCert.JRule) (b : BoxT),
      StreamCert.contractJRule (toSegsJ segs) (toBasePool128 bp) actJ rules (some (toBoxJ b)) =
      (contractTurbo (toSegsTurbo segs) bp act b (jRuleToFast rules)).map toBoxJ
  | .nil, _ => rfl
  | .bs idx m tl, b => by
    rw [contractJRule_bs_some]
    dsimp only [jRuleToFast, contractTurbo, stepTurboRule]
    rw [basePoolGet_toBasePool128]
    cases ptreeFindU bp idx with
    | none => exact contractJRule_eq segs bp act actJ hAct tl b
    | some pl =>
      rcases pl with ⟨ux, uy, h⟩
      dsimp only [Option.map, toPlaneJ]
      rw [segsGetJ_eq]
      cases segsTurboGet (toSegsTurbo segs) m with
      | mk vm xm ym dxm dym =>
        dsimp only
        rw [absSum2_eq]
        have hz0 : StreamCert.uz0 = uz0 := rfl
        have hzS : StreamCert.uzS = uzS := rfl
        simp only [hz0, hzS, iaddJ_eq, isubJ_eq, imulJ_eq, iaddW_eq, isubW_eq, imulW_eq, strictInt_eq, applyRuleJ_eq]
        have hcomm : imul xm ux = imul ux xm ∧ imul ym uy = imul uy ym := by
          constructor <;> (rw [← imulW_eq, ← imulW_eq, imulW_int, imulW_int]; ring)
        try rw [hcomm.1, hcomm.2]
        cases applyRuleT b vm vm (iadd (imul ux dxm) (imul uy dym)) uz0
          (imul (iadd (isub (isub h (imul ux xm)) (imul uy ym)) (imul uz2 (iadd (iabsUltra ux) (iabsUltra uy)))) uzS) with
        | none => exact contractJRule_none _ _ _ tl
        | some b' => exact contractJRule_eq segs bp act actJ hAct tl b'
  | .ac idx m tl, b => by
    rw [contractJRule_ac_some]
    dsimp only [jRuleToFast, contractTurbo, stepTurboRule]
    rw [hAct idx]
    cases ptreeFindU act idx with
    | none => exact contractJRule_eq segs bp act actJ hAct tl b
    | some pl =>
      rcases pl with ⟨ux, uy, h⟩
      dsimp only [Option.map, toPlaneJ]
      rw [segsGetJ_eq]
      cases segsTurboGet (toSegsTurbo segs) m with
      | mk vm xm ym dxm dym =>
        dsimp only
        rw [absSum2_eq]
        have hz0 : StreamCert.uz0 = uz0 := rfl
        have hzS : StreamCert.uzS = uzS := rfl
        simp only [hz0, hzS, iaddJ_eq, isubJ_eq, imulJ_eq, iaddW_eq, isubW_eq, imulW_eq, strictInt_eq, applyRuleJ_eq]
        have hcomm : imul xm ux = imul ux xm ∧ imul ym uy = imul uy ym := by
          constructor <;> (rw [← imulW_eq, ← imulW_eq, imulW_int, imulW_int]; ring)
        try rw [hcomm.1, hcomm.2]
        cases applyRuleT b vm vm (iadd (imul ux dxm) (imul uy dym)) uz0
          (imul (iadd (isub (isub h (imul ux xm)) (imul uy ym)) (imul uz2 (iadd (iabsUltra ux) (iabsUltra uy)))) uzS) with
        | none => exact contractJRule_none _ _ _ tl
        | some b' => exact contractJRule_eq segs bp act actJ hAct tl b'
  | .dm m k ux uy N tl, b => by
    rw [contractJRule_dm_some]
    dsimp only [jRuleToFast, contractTurbo, stepTurboRule]
    have hz0 : StreamCert.uz0 = uz0 := rfl
    have hzS : StreamCert.uzS = uzS := rfl
    have hok : Bool.rec false (StreamCert.ileJ (StreamCert.iaddJ (StreamCert.imulJ ux ux) (StreamCert.imulJ uy uy)) (StreamCert.imulJ N N)) (StreamCert.ileJ StreamCert.uz0 N) =
        (ile uz0 N && ile (iadd (imul ux ux) (imul uy uy)) (imul N N)) := by
      rw [bool_rec_ite]
      simp only [hz0, ileJ_eq, iaddJ_eq, imulJ_eq, iaddW_eq, imulW_eq]
      cases ile uz0 N <;> rfl
    rw [hok]
    cases (ile uz0 N && ile (iadd (imul ux ux) (imul uy uy)) (imul N N))
    · exact contractJRule_eq segs bp act actJ hAct tl b
    · change (let sm := StreamCert.segsGetJ (toSegsJ segs) m
              let sk := StreamCert.segsGetJ (toSegsJ segs) k
              let e := StreamCert.iaddJ (StreamCert.imulJ ux sm.dx) (StreamCert.imulJ uy sm.dy)
              let f := StreamCert.isubJ (StreamCert.inegJ (StreamCert.imulJ ux sk.dx)) (StreamCert.imulJ uy sk.dy)
              let abs4 := .ofNat (Nat.mul (nat_lit 4) (Nat.add (StreamCert.natAbsJ ux) (StreamCert.natAbsJ uy)))
              let c := StreamCert.imulJ (StreamCert.iaddJ (StreamCert.isubJ (StreamCert.isubJ (StreamCert.imulJ StreamCert.uzS N) (StreamCert.imulJ ux (StreamCert.isubJ sm.x sk.x)))
                            (StreamCert.imulJ uy (StreamCert.isubJ sm.y sk.y))) abs4) StreamCert.uzS
              StreamCert.contractJRule (toSegsJ segs) (toBasePool128 bp) actJ tl (StreamCert.applyRuleJ (toBoxJ b) sm.v sk.v e f c)) = _
      rw [segsGetJ_eq, segsGetJ_eq]
      cases segsTurboGet (toSegsTurbo segs) m with
      | mk vm xm ym dxm dym =>
        cases segsTurboGet (toSegsTurbo segs) k with
        | mk vk xk yk dxk dyk =>
          dsimp only
          rw [absSum4_eq]
          simp only [hzS, iaddJ_eq, isubJ_eq, inegJ_eq, imulJ_eq,
                     iaddW_eq, isubW_eq, inegW_eq, imulW_eq, strictInt_eq, applyRuleJ_eq]
          cases applyRuleT b vm vk
            (iadd (imul ux dxm) (imul uy dym))
            (isub (ineg (imul ux dxk)) (imul uy dyk))
            (imul (iadd (isub (isub (imul uzS N) (imul ux (isub xm xk))) (imul uy (isub ym yk)))
              (imul uz4 (iadd (iabsUltra ux) (iabsUltra uy)))) uzS) with
          | none => exact contractJRule_none _ _ _ tl
          | some b' => exact contractJRule_eq segs bp act actJ hAct tl b'

private theorem evalContractJ_eq (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (actJ : StreamCert.Pool32 StreamCert.PlaneJ) (hAct : PlanePoolRel actJ act)
    (b : BoxT) (rules : StreamCert.JRule) :
    StreamCert.evalContractJ useSym (toSegsJ segs) (toBasePool128 bp) actJ (toBoxJ b) rules =
    (evalTurboContractSym useSym (toSegsTurbo segs) bp act b (jRuleToFast rules)).map toBoxJ := by
  unfold StreamCert.evalContractJ evalTurboContractSym
  cases useSym
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [contractJRule_eq segs bp act actJ hAct rules b]
    cases hC : contractTurbo (toSegsTurbo segs) bp act b (jRuleToFast rules) <;> rfl
  · simp only [↓reduceIte]
    rw [applySymRuleJ_eq]
    cases hSym : applySymRuleT b with
    | none =>
      dsimp only [Option.map]
      rw [contractJRule_none]
    | some b1 =>
      dsimp only [Option.map]
      rw [contractJRule_eq segs bp act actJ hAct rules b1]
      cases hC : contractTurbo (toSegsTurbo segs) bp act b1 (jRuleToFast rules) with
      | none => rfl
      | some b2 =>
        simpa only [Option.map] using applySymRuleJ_eq b2

/-! ## Biased-`Nat` Rotation, Support, HexRow, and Excess Soundness (`SupResRel`) -/

private def SupResRel (u_u : Nat) (o : Option ℤ) : Prop :=
  u_u < StreamCert.FAIL_U → ∃ uVal : ℤ, o = some uVal ∧ (u_u : ℤ) = (StreamCert.B14 : ℤ) + uVal

private def SegEPRel (epNat : StreamCert.SegEPNat) (epW : SegEP) : Prop :=
  epW = ⟨epNat.p0, epNat.p1, epNat.q0, epNat.q1⟩ ∧
  -(100000000000 : ℤ) ≤ epNat.p0 ∧ epNat.p0 ≤ 100000000000 ∧
  -(100000000000 : ℤ) ≤ epNat.p1 ∧ epNat.p1 ≤ 100000000000 ∧
  -(100000000000 : ℤ) ≤ epNat.q0 ∧ epNat.q0 ≤ 100000000000 ∧
  -(100000000000 : ℤ) ≤ epNat.q1 ∧ epNat.q1 ≤ 100000000000 ∧
  (epNat.p0u : ℤ) = (StreamCert.B14 : ℤ) + epNat.p0 ∧
  (epNat.p1u : ℤ) = (StreamCert.B14 : ℤ) + epNat.p1 ∧
  (epNat.offP : ℤ) = (StreamCert.B28 : ℤ) - (StreamCert.B14 : ℤ) * (epNat.p0 + epNat.p1) ∧
  (epNat.q0u : ℤ) = (StreamCert.B14 : ℤ) + epNat.q0 ∧
  (epNat.q1u : ℤ) = (StreamCert.B14 : ℤ) + epNat.q1 ∧
  (epNat.offQ : ℤ) = (StreamCert.B28 : ℤ) - (StreamCert.B14 : ℤ) * (epNat.q0 + epNat.q1)

private def EndPtsRel (epsNat : StreamCert.EndPtsNat) (epsW : EndPts8) : Prop :=
  ∀ i : Nat, SegEPRel (StreamCert.epsGetNat epsNat i) (epsGetB epsW i)

private theorem checkInB11_iff (z : ℤ) :
    StreamCert.checkInB11 z = true ↔ -(100000000000 : ℤ) ≤ z ∧ z ≤ 100000000000 := by
  unfold StreamCert.checkInB11
  rw [bandJ_eq, Bool.and_eq_true, ileJ_eq, ileJ_eq, ile_iff, ile_iff]
  rfl

private theorem mkSegEPNat_rel (sm : SegSpecTurbo) (iv : ℤ × ℤ)
    (hChk : StreamCert.checkSegEPNat (StreamCert.mkSegEPNat ⟨sm.v, sm.x, sm.y, sm.dx, sm.dy⟩ ⟨iv.1, iv.2⟩) = true) :
    SegEPRel (StreamCert.mkSegEPNat ⟨sm.v, sm.x, sm.y, sm.dx, sm.dy⟩ ⟨iv.1, iv.2⟩)
             (withSegEPW sm iv id) := by
  rcases sm with ⟨v, x, y, dx, dy⟩
  rcases iv with ⟨lo, hi⟩
  unfold StreamCert.checkSegEPNat at hChk
  simp only [bandJ_eq, Bool.and_eq_true, checkInB11_iff] at hChk
  rcases hChk with ⟨⟨⟨hp0a, hp0b⟩, ⟨hp1a, hp1b⟩⟩, ⟨⟨hq0a, hq0b⟩, ⟨hq1a, hq1b⟩⟩⟩
  unfold StreamCert.mkSegEPNat withSegEPW at *
  dsimp only [id] at *
  have hS : StreamCert.uzS = uzS := rfl
  simp only [strictIntJ_eq, strictIntW_eq, iaddJ_eq, fdivPosZJ_eq, imulJ_eq, hS] at *
  set p0 := iaddW x (fdivPosZW (imulW dx lo) uzS)
  set p1 := iaddW y (fdivPosZW (imulW dy lo) uzS)
  set q0 := iaddW x (fdivPosZW (imulW dx hi) uzS)
  set q1 := iaddW y (fdivPosZW (imulW dy hi) uzS)
  have hB14 : (StreamCert.B14 : ℤ) = 100000000000000 := rfl
  have hB28 : (StreamCert.B28 : ℤ) = 10000000000000000000000000000 := rfl
  have hp0u := intToBiased_eq (bias := StreamCert.B14) (x := p0) (by omega)
  have hp1u := intToBiased_eq (bias := StreamCert.B14) (x := p1) (by omega)
  have hq0u := intToBiased_eq (bias := StreamCert.B14) (x := q0) (by omega)
  have hq1u := intToBiased_eq (bias := StreamCert.B14) (x := q1) (by omega)
  refine ⟨rfl, hp0a, hp0b, hp1a, hp1b, hq0a, hq0b, hq1a, hq1b, hp0u, hp1u, ?_, hq0u, hq1u, ?_⟩
  · dsimp only
    set topN : Nat := StreamCert.B28 + 2 * (StreamCert.B14 * StreamCert.B14)
    set subP : Nat := StreamCert.B14 * (StreamCert.intToBiased p0 StreamCert.B14 + StreamCert.intToBiased p1 StreamCert.B14)
    have htop : (topN : ℤ) = 3 * (StreamCert.B28 : ℤ) := by decide
    have hmul : (subP : ℤ) = (StreamCert.B14 : ℤ) * ((StreamCert.intToBiased p0 StreamCert.B14 : ℤ) + (StreamCert.intToBiased p1 StreamCert.B14 : ℤ)) := by
      dsimp only [subP]; push_cast; ring
    have hleP : subP ≤ topN := by
      apply Int.ofNat_le.mp
      rw [hmul, htop, hp0u, hp1u, hB14, hB28]
      omega
    change ((topN - subP : Nat) : ℤ) = _
    rw [Int.ofNat_sub hleP, htop, hmul, hp0u, hp1u, hB28, hB14]
    ring
  · dsimp only
    set topN : Nat := StreamCert.B28 + 2 * (StreamCert.B14 * StreamCert.B14)
    set subQ : Nat := StreamCert.B14 * (StreamCert.intToBiased q0 StreamCert.B14 + StreamCert.intToBiased q1 StreamCert.B14)
    have htop : (topN : ℤ) = 3 * (StreamCert.B28 : ℤ) := by decide
    have hmul : (subQ : ℤ) = (StreamCert.B14 : ℤ) * ((StreamCert.intToBiased q0 StreamCert.B14 : ℤ) + (StreamCert.intToBiased q1 StreamCert.B14 : ℤ)) := by
      dsimp only [subQ]; push_cast; ring
    have hleQ : subQ ≤ topN := by
      apply Int.ofNat_le.mp
      rw [hmul, htop, hq0u, hq1u, hB14, hB28]
      omega
    change ((topN - subQ : Nat) : ℤ) = _
    rw [Int.ofNat_sub hleQ, htop, hmul, hq0u, hq1u, hB28, hB14]
    ring

private theorem mkEndPtsNat_rel (segs : SegsT) (b : BoxT)
    (hChk : StreamCert.checkEndPtsNat (StreamCert.mkEndPtsNat (toSegsJ segs) (toBoxJ b)) = true) :
    EndPtsRel (StreamCert.mkEndPtsNat (toSegsJ segs) (toBoxJ b))
              (withEndPtsWarp (toSegsTurbo segs) b id) := by
  rcases segs with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
  unfold StreamCert.checkEndPtsNat at hChk
  simp only [bandJ_eq, Bool.and_eq_true] at hChk
  rcases hChk with ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, ⟨⟨h4, h5⟩, ⟨h6, h7⟩⟩⟩
  unfold StreamCert.mkEndPtsNat toSegsJ toSegSpecJ at *
  dsimp only at *
  simp only [boxGetJ_eq] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  have r0 := mkSegEPNat_rel (toSegSpecTurbo s0) (boxGetT b s0.varId.val) h0
  have r1 := mkSegEPNat_rel (toSegSpecTurbo s1) (boxGetT b s1.varId.val) h1
  have r2 := mkSegEPNat_rel (toSegSpecTurbo s2) (boxGetT b s2.varId.val) h2
  have r3 := mkSegEPNat_rel (toSegSpecTurbo s3) (boxGetT b s3.varId.val) h3
  have r4 := mkSegEPNat_rel (toSegSpecTurbo s4) (boxGetT b s4.varId.val) h4
  have r5 := mkSegEPNat_rel (toSegSpecTurbo s5) (boxGetT b s5.varId.val) h5
  have r6 := mkSegEPNat_rel (toSegSpecTurbo s6) (boxGetT b s6.varId.val) h6
  have r7 := mkSegEPNat_rel (toSegSpecTurbo s7) (boxGetT b s7.varId.val) h7
  intro i
  have hw : withEndPtsWarp (toSegsTurbo ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩) b id =
      ⟨withSegEPW (toSegSpecTurbo s0) (boxGetT b s0.varId.val) id,
       withSegEPW (toSegSpecTurbo s1) (boxGetT b s1.varId.val) id,
       withSegEPW (toSegSpecTurbo s2) (boxGetT b s2.varId.val) id,
       withSegEPW (toSegSpecTurbo s3) (boxGetT b s3.varId.val) id,
       withSegEPW (toSegSpecTurbo s4) (boxGetT b s4.varId.val) id,
       withSegEPW (toSegSpecTurbo s5) (boxGetT b s5.varId.val) id,
       withSegEPW (toSegSpecTurbo s6) (boxGetT b s6.varId.val) id,
       withSegEPW (toSegSpecTurbo s7) (boxGetT b s7.varId.val) id⟩ := by
    unfold withEndPtsWarp toSegsTurbo toSegSpecTurbo withSegEPW
    simp only [strictIntW_eq]; rfl
  rw [hw]
  match i with
  | 0 => exact r0 | 1 => exact r1 | 2 => exact r2 | 3 => exact r3
  | 4 => exact r4 | 5 => exact r5 | 6 => exact r6 | _ + 7 => exact r7

private def ConeValRel (cvNat : StreamCert.ConeValNat) (cvW : ConeVal) : Prop :=
  -(100000000000 : ℤ) ≤ cvW.ax ∧ cvW.ax ≤ 100000000000 ∧
  -(100000000000 : ℤ) ≤ cvW.ay ∧ cvW.ay ≤ 100000000000 ∧
  -(100000000000 : ℤ) ≤ cvW.bx ∧ cvW.bx ≤ 100000000000 ∧
  -(100000000000 : ℤ) ≤ cvW.by_ ∧ cvW.by_ ≤ 100000000000 ∧
  0 ≤ cvW.ha ∧ (cvNat.haNat : ℤ) = cvW.ha ∧
  0 ≤ cvW.hb ∧ (cvNat.hbNat : ℤ) = cvW.hb ∧
  0 < cvNat.dzS ∧ (cvNat.dzS : ℤ) = cvW.dzS ∧
  (cvNat.axu : ℤ) = (StreamCert.B14 : ℤ) + cvW.ax ∧
  (cvNat.ayu : ℤ) = (StreamCert.B14 : ℤ) + cvW.ay ∧
  (cvNat.bxu : ℤ) = (StreamCert.B14 : ℤ) + cvW.bx ∧
  (cvNat.byu : ℤ) = (StreamCert.B14 : ℤ) + cvW.by_ ∧
  (cvNat.offA : ℤ) = (StreamCert.B28 : ℤ) + (StreamCert.B14 : ℤ) * (cvW.bx - cvW.by_) ∧
  (cvNat.offB : ℤ) = (StreamCert.B28 : ℤ) + (StreamCert.B14 : ℤ) * (cvW.ay - cvW.ax) ∧
  cvNat.dzCeil = (StreamCert.B14 + 6) * cvNat.dzS + (cvNat.dzS - 1)

private def ConePoolRel (cpNat : StreamCert.Pool32 StreamCert.ConeValNat) (cpW : ConePoolWide) : Prop :=
  ∀ i : Nat, ∀ cvNat : StreamCert.ConeValNat,
    StreamCert.pool32Get cpNat i = some cvNat →
    ∃ cvW : ConeVal, conePoolGetB cpW (i + 8) = some cvW ∧ ConeValRel cvNat cvW

private theorem mul_abs_bound {a x A X : ℤ}
    (ha1 : -A ≤ a) (ha2 : a ≤ A) (hx1 : -X ≤ x) (hx2 : x ≤ X)
    (_hA : 0 ≤ A) (_hX : 0 ≤ X) :
    -(A * X) ≤ a * x ∧ a * x ≤ A * X := by
  constructor <;> nlinarith

private theorem bilinear_bound {a b x y A B X Y M : ℤ}
    (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : -B ≤ b) (hb2 : b ≤ B)
    (hx1 : -X ≤ x) (hx2 : x ≤ X) (hy1 : -Y ≤ y) (hy2 : y ≤ Y)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hM : A * X + B * Y ≤ M) :
    -M ≤ a * x + b * y ∧ a * x + b * y ≤ M := by
  obtain ⟨h1, h2⟩ := mul_abs_bound ha1 ha2 hx1 hx2 hA hX
  obtain ⟨h3, h4⟩ := mul_abs_bound hb1 hb2 hy1 hy2 hB hY
  omega

private theorem sq_bound_65536 {t : ℤ} (h1 : -65536 ≤ t) (h2 : t ≤ 65536) :
    0 ≤ t * t ∧ t * t ≤ 4294967296 := by
  constructor <;> nlinarith

private theorem evalSegSupNat_sound {epNat : StreamCert.SegEPNat} {epW : SegEP}
    (hRel : SegEPRel epNat epW)
    {rx ry : ℤ} (hrx : -(2000000000000 : ℤ) ≤ rx ∧ rx ≤ 2000000000000)
    (hry : -(2000000000000 : ℤ) ≤ ry ∧ ry ≤ 2000000000000)
    {rxu ryu : Nat}
    (hrxu : (rxu : ℤ) = (StreamCert.B14 : ℤ) + rx)
    (hryu : (ryu : ℤ) = (StreamCert.B14 : ℤ) + ry) :
    SupResRel (StreamCert.evalSegSupNat epNat rxu ryu) (evalTargetSupW (.seg epW) rx ry) := by
  rcases hRel with ⟨rfl, hp0a, hp0b, hp1a, hp1b, hq0a, hq0b, hq1a, hq1b,
                    hp0u, hp1u, hoffP, hq0u, hq1u, hoffQ⟩
  intro _
  refine ⟨iaddW uzS6 (cdivSW (projEPW ⟨epNat.p0, epNat.p1, epNat.q0, epNat.q1⟩ rx ry)), rfl, ?_⟩
  unfold StreamCert.evalSegSupNat
  have hB14 : (StreamCert.B14 : ℤ) = 100000000000000 := rfl
  have hB28 : (StreamCert.B28 : ℤ) = 10000000000000000000000000000 := rfl
  set d1 : ℤ := epNat.p0 * rx + epNat.p1 * ry
  set d2 : ℤ := epNat.q0 * rx + epNat.q1 * ry
  have hd1_bnd : -(500000000000000000000000 : ℤ) ≤ d1 ∧ d1 ≤ 500000000000000000000000 :=
    bilinear_bound hp0a hp0b hp1a hp1b hrx.1 hrx.2 hry.1 hry.2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd2_bnd : -(500000000000000000000000 : ℤ) ≤ d2 ∧ d2 ≤ 500000000000000000000000 :=
    bilinear_bound hq0a hq0b hq1a hq1b hrx.1 hrx.2 hry.1 hry.2 (by decide) (by decide) (by decide) (by decide) (by decide)
  set sumR := Nat.mul StreamCert.B14 (Nat.add rxu ryu)
  have hsumR : (sumR : ℤ) = (StreamCert.B14 : ℤ) * ((rxu : ℤ) + (ryu : ℤ)) := by
    change ((StreamCert.B14 * (rxu + ryu) : Nat) : ℤ) = _; push_cast; ring
  set lhs1 := Nat.add epNat.offP (Nat.add (Nat.mul epNat.p0u rxu) (Nat.mul epNat.p1u ryu))
  have hlhs1 : (lhs1 : ℤ) = (epNat.offP : ℤ) + ((epNat.p0u : ℤ) * (rxu : ℤ) + (epNat.p1u : ℤ) * (ryu : ℤ)) := by
    change ((epNat.offP + (epNat.p0u * rxu + epNat.p1u * ryu) : Nat) : ℤ) = _; push_cast; ring
  have hdiff1 : (lhs1 : ℤ) - (sumR : ℤ) = (StreamCert.B28 : ℤ) + d1 := by
    rw [hlhs1, hsumR, hoffP, hp0u, hp1u, hrxu, hryu, hB14, hB28]
    dsimp only [d1]; ring
  set d1u := Nat.sub lhs1 sumR
  have hd1u : (d1u : ℤ) = (StreamCert.B28 : ℤ) + d1 := by
    change ((lhs1 - sumR : Nat) : ℤ) = _; omega
  set lhs2 := Nat.add epNat.offQ (Nat.add (Nat.mul epNat.q0u rxu) (Nat.mul epNat.q1u ryu))
  have hlhs2 : (lhs2 : ℤ) = (epNat.offQ : ℤ) + ((epNat.q0u : ℤ) * (rxu : ℤ) + (epNat.q1u : ℤ) * (ryu : ℤ)) := by
    change ((epNat.offQ + (epNat.q0u * rxu + epNat.q1u * ryu) : Nat) : ℤ) = _; push_cast; ring
  have hdiff2 : (lhs2 : ℤ) - (sumR : ℤ) = (StreamCert.B28 : ℤ) + d2 := by
    rw [hlhs2, hsumR, hoffQ, hq0u, hq1u, hrxu, hryu, hB14, hB28]
    dsimp only [d2]; ring
  set d2u := Nat.sub lhs2 sumR
  have hd2u : (d2u : ℤ) = (StreamCert.B28 : ℤ) + d2 := by
    change ((lhs2 - sumR : Nat) : ℤ) = _; omega
  set maxDu := Nat.add d1u (Nat.sub d2u d1u)
  have hmaxDu : (maxDu : ℤ) = (StreamCert.B28 : ℤ) + max d1 d2 := by
    have hm : maxDu = max d1u d2u := nat_max_sub_trick d1u d2u
    rw [hm]
    by_cases h12 : d1 ≤ d2
    · have h12u : d1u ≤ d2u := by omega
      rw [Nat.max_eq_right h12u, max_eq_right h12]; exact hd2u
    · have h21 : d2 ≤ d1 := by omega
      have h21u : d2u ≤ d1u := by omega
      rw [Nat.max_eq_left h21u, max_eq_left h21]; exact hd1u
  have habsX := nat_abs_sub_trick rxu StreamCert.B14 rx hrxu
  have habsY := nat_abs_sub_trick ryu StreamCert.B14 ry hryu
  set proj := projEPW ⟨epNat.p0, epNat.p1, epNat.q0, epNat.q1⟩ rx ry
  have hproj : proj = max d1 d2 + 3 * ((natAbsW rx : ℤ) + (natAbsW ry : ℤ)) := by
    unfold proj projEPW
    simp only [strictIntW_eq, iaddW_int, imulW_int]
    have hif : (if ile d1 d2 then d2 else d1) = max d1 d2 := by
      cases h : ile d1 d2
      · have hgt : d2 < d1 := (ile_false_iff d1 d2).mp h
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (max_eq_left (by omega)).symm
      · have hle : d1 ≤ d2 := (ile_iff d1 d2).mp h
        simp only [↓reduceIte]
        exact (max_eq_right hle).symm
    rw [hif]
    change max d1 d2 + ((3 * (natAbsW rx + natAbsW ry) : Nat) : ℤ) = _
    push_cast; ring
  set projU := Nat.add maxDu (Nat.mul (nat_lit 3) (Nat.add (Nat.add (Nat.sub rxu StreamCert.B14) (Nat.sub StreamCert.B14 rxu))
    (Nat.add (Nat.sub ryu StreamCert.B14) (Nat.sub StreamCert.B14 ryu))))
  have hprojU : (projU : ℤ) = ((1000000000000000000 * StreamCert.S10 : Nat) : ℤ) + proj := by
    have hmulK : ((1000000000000000000 * StreamCert.S10 : Nat) : ℤ) = (StreamCert.B28 : ℤ) := by decide
    rw [hmulK]
    change ((maxDu + 3 * (((rxu - StreamCert.B14) + (StreamCert.B14 - rxu)) +
      ((ryu - StreamCert.B14) + (StreamCert.B14 - ryu))) : Nat) : ℤ) = _
    rw [show (rxu - StreamCert.B14) + (StreamCert.B14 - rxu) = natAbsW rx from habsX,
        show (ryu - StreamCert.B14) + (StreamCert.B14 - ryu) = natAbsW ry from habsY]
    push_cast
    rw [hmaxDu, hproj]; ring
  have hcdiv := biased_cdiv_eq (K := 1000000000000000000) (d := StreamCert.S10) (u := projU) (num := proj) (by decide) hprojU
  have hS10m1 : StreamCert.S10 - 1 = StreamCert.S10m1 := rfl
  rw [hS10m1, ← cdivSW_eq_cdivPosZW] at hcdiv
  have hproj_bnd : -(600000000000000000000000 : ℤ) ≤ proj ∧ proj ≤ 600000000000000000000000 := by
    rw [hproj, natAbsW_eq_natAbs, natAbsW_eq_natAbs]; omega
  have hcdiv_bnd : -(100000000000000 : ℤ) ≤ cdivSW proj := by
    rw [cdivSW_eq_cdivPosZW]
    cases h : proj with
    | ofNat m =>
      have hm := cdivNat_eq m StreamCert.S10 (by decide)
      omega
    | negSucc k =>
      unfold cdivPosZW; dsimp only
      have h0 : Nat.beq StreamCert.S10 (nat_lit 0) = false := rfl
      rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [negOfNatW_int]
      have hk : k + 1 ≤ 600000000000000000000000 := by omega
      have hS10_val : StreamCert.S10 = 10000000000 := rfl
      rw [hS10_val]
      change -(100000000000000 : ℤ) ≤ -(((k + 1) / 10000000000 : Nat) : ℤ)
      omega
  rw [iaddW_int]
  have huzS6 : uzS6 = 10000000006 := rfl
  rw [huzS6]
  set qNat := Nat.div (Nat.add projU StreamCert.S10m1) StreamCert.S10
  have hqNat_int : (qNat : ℤ) = 1000000000000000000 + cdivSW proj := hcdiv
  have hqLe : 999899989999999994 ≤ qNat := by
    apply Int.ofNat_le.mp
    change (999899989999999994 : ℤ) ≤ (qNat : ℤ)
    rw [hqNat_int]
    omega
  change ((qNat - 999899989999999994 : Nat) : ℤ) = _
  rw [Int.ofNat_sub hqLe, hqNat_int, hB14]
  push_cast
  omega

private theorem evalConeSupNat_sound {cvNat : StreamCert.ConeValNat} {cvW : ConeVal}
    (hRel : ConeValRel cvNat cvW)
    {rx ry : ℤ} (hrx : -(2000000000000 : ℤ) ≤ rx ∧ rx ≤ 2000000000000)
    (hry : -(2000000000000 : ℤ) ≤ ry ∧ ry ≤ 2000000000000)
    {rxu ryu : Nat}
    (hrxu : (rxu : ℤ) = (StreamCert.B14 : ℤ) + rx)
    (hryu : (ryu : ℤ) = (StreamCert.B14 : ℤ) + ry) :
    SupResRel (StreamCert.evalConeSupNat cvNat rxu ryu) (evalTargetSupW (.cone cvW) rx ry) := by
  rcases cvW with ⟨ax, ay, ha, bx, by_, hb, dzS⟩
  rcases hRel with ⟨haxa, haxb, haya, hayb, hbxa, hbxb, hbya, hbyb,
                    hha0, hha, hhb0, hhb, hdzPos, hdzS,
                    haxu, hayu, hbxu, hbyu, hoffA, hoffB, hdzCeil⟩
  dsimp only at *
  unfold StreamCert.evalConeSupNat evalTargetSupW
  simp only [strictIntW_eq]
  have hB14 : (StreamCert.B14 : ℤ) = 100000000000000 := rfl
  have hB28 : (StreamCert.B28 : ℤ) = 10000000000000000000000000000 := rfl
  set la : ℤ := isubW (imulW rx by_) (imulW ry bx)
  set lb : ℤ := isubW (imulW ax ry) (imulW ay rx)
  have hla_val : la = rx * by_ - ry * bx := by simp [la, isubW_int, imulW_int]
  have hlb_val : lb = ax * ry - ay * rx := by simp [lb, isubW_int, imulW_int]
  have hla_bnd : -(500000000000000000000000 : ℤ) ≤ la ∧ la ≤ 500000000000000000000000 := by
    have hEq : la = by_ * rx + (-bx) * ry := by rw [hla_val]; ring
    rw [hEq]
    exact bilinear_bound hbya hbyb (by omega : -100000000000 ≤ -bx) (by omega : -bx ≤ 100000000000)
      hrx.1 hrx.2 hry.1 hry.2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlb_bnd : -(500000000000000000000000 : ℤ) ≤ lb ∧ lb ≤ 500000000000000000000000 := by
    have hEq : lb = (-ay) * rx + ax * ry := by rw [hlb_val]; ring
    rw [hEq]
    exact bilinear_bound (by omega : -100000000000 ≤ -ay) (by omega : -ay ≤ 100000000000) haxa haxb
      hrx.1 hrx.2 hry.1 hry.2 (by decide) (by decide) (by decide) (by decide) (by decide)
  set lau := Nat.sub (Nat.add cvNat.offA (Nat.add (Nat.mul rxu cvNat.byu) (Nat.mul ryu StreamCert.B14)))
                     (Nat.add (Nat.mul rxu StreamCert.B14) (Nat.mul ryu cvNat.bxu))
  have hlau : (lau : ℤ) = (StreamCert.B28 : ℤ) + la := by
    set pA := Nat.add cvNat.offA (Nat.add (Nat.mul rxu cvNat.byu) (Nat.mul ryu StreamCert.B14))
    set mA := Nat.add (Nat.mul rxu StreamCert.B14) (Nat.mul ryu cvNat.bxu)
    have hpA : (pA : ℤ) = (cvNat.offA : ℤ) + ((rxu : ℤ) * (cvNat.byu : ℤ) + (ryu : ℤ) * (StreamCert.B14 : ℤ)) := by
      change ((cvNat.offA + (rxu * cvNat.byu + ryu * StreamCert.B14) : Nat) : ℤ) = _; push_cast; ring
    have hmA : (mA : ℤ) = (rxu : ℤ) * (StreamCert.B14 : ℤ) + (ryu : ℤ) * (cvNat.bxu : ℤ) := by
      change ((rxu * StreamCert.B14 + ryu * cvNat.bxu : Nat) : ℤ) = _; push_cast; ring
    have hdA : (pA : ℤ) - (mA : ℤ) = (StreamCert.B28 : ℤ) + la := by
      rw [hpA, hmA, hoffA, hrxu, hryu, hbxu, hbyu, hla_val, hB14, hB28]; ring
    change ((pA - mA : Nat) : ℤ) = _; omega
  set lbu := Nat.sub (Nat.add cvNat.offB (Nat.add (Nat.mul cvNat.axu ryu) (Nat.mul rxu StreamCert.B14)))
                     (Nat.add (Nat.mul ryu StreamCert.B14) (Nat.mul cvNat.ayu rxu))
  have hlbu : (lbu : ℤ) = (StreamCert.B28 : ℤ) + lb := by
    set pB := Nat.add cvNat.offB (Nat.add (Nat.mul cvNat.axu ryu) (Nat.mul rxu StreamCert.B14))
    set mB := Nat.add (Nat.mul ryu StreamCert.B14) (Nat.mul cvNat.ayu rxu)
    have hpB : (pB : ℤ) = (cvNat.offB : ℤ) + ((cvNat.axu : ℤ) * (ryu : ℤ) + (rxu : ℤ) * (StreamCert.B14 : ℤ)) := by
      change ((cvNat.offB + (cvNat.axu * ryu + rxu * StreamCert.B14) : Nat) : ℤ) = _; push_cast; ring
    have hmB : (mB : ℤ) = (ryu : ℤ) * (StreamCert.B14 : ℤ) + (cvNat.ayu : ℤ) * (rxu : ℤ) := by
      change ((ryu * StreamCert.B14 + cvNat.ayu * rxu : Nat) : ℤ) = _; push_cast; ring
    have hdB : (pB : ℤ) - (mB : ℤ) = (StreamCert.B28 : ℤ) + lb := by
      rw [hpB, hmB, hoffB, hrxu, hryu, haxu, hayu, hlb_val, hB14, hB28]; ring
    change ((pB - mB : Nat) : ℤ) = _; omega
  set miss := Nat.add (Nat.sub StreamCert.B28 lau) (Nat.sub StreamCert.B28 lbu)
  cases hla_chk : ile uz0 la
  · intro hlt
    have hla_neg : la < 0 := (ile_false_iff uz0 la).mp hla_chk
    have hmiss : 1 ≤ miss := by change 1 ≤ (StreamCert.B28 - lau) + (StreamCert.B28 - lbu); omega
    have hge : StreamCert.FAIL_U ≤ Nat.add (Nat.mul StreamCert.FAIL_U miss)
        (Nat.div (Nat.add cvNat.dzCeil (Nat.add (Nat.mul (Nat.sub lau StreamCert.B28) cvNat.haNat)
          (Nat.mul (Nat.sub lbu StreamCert.B28) cvNat.hbNat))) cvNat.dzS) := by
      change StreamCert.FAIL_U ≤ StreamCert.FAIL_U * miss + _
      have : StreamCert.FAIL_U * 1 ≤ StreamCert.FAIL_U * miss := Nat.mul_le_mul_left _ hmiss
      omega
    omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hlb_chk : ile uz0 lb
    · intro hlt
      have hlb_neg : lb < 0 := (ile_false_iff uz0 lb).mp hlb_chk
      have hmiss : 1 ≤ miss := by change 1 ≤ (StreamCert.B28 - lau) + (StreamCert.B28 - lbu); omega
      have hge : StreamCert.FAIL_U ≤ Nat.add (Nat.mul StreamCert.FAIL_U miss)
          (Nat.div (Nat.add cvNat.dzCeil (Nat.add (Nat.mul (Nat.sub lau StreamCert.B28) cvNat.haNat)
            (Nat.mul (Nat.sub lbu StreamCert.B28) cvNat.hbNat))) cvNat.dzS) := by
        change StreamCert.FAIL_U ≤ StreamCert.FAIL_U * miss + _
        have : StreamCert.FAIL_U * 1 ≤ StreamCert.FAIL_U * miss := Nat.mul_le_mul_left _ hmiss
        omega
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      intro _
      have hla0 : 0 ≤ la := (ile_iff uz0 la).mp hla_chk
      have hlb0 : 0 ≤ lb := (ile_iff uz0 lb).mp hlb_chk
      have hmiss0 : miss = 0 := by change (StreamCert.B28 - lau) + (StreamCert.B28 - lbu) = 0; omega
      refine ⟨iaddW (cdivPosZW (iaddW (imulW la ha) (imulW lb hb)) dzS) uz6, rfl, ?_⟩
      rw [hmiss0]
      set laN := Nat.sub lau StreamCert.B28
      set lbN := Nat.sub lbu StreamCert.B28
      have hlaN : (laN : ℤ) = la := by change ((lau - StreamCert.B28 : Nat) : ℤ) = la; omega
      have hlbN : (lbN : ℤ) = lb := by change ((lbu - StreamCert.B28 : Nat) : ℤ) = lb; omega
      set numN := Nat.add (Nat.mul laN cvNat.haNat) (Nat.mul lbN cvNat.hbNat)
      have hnumN : (.ofNat numN : ℤ) = iaddW (imulW la ha) (imulW lb hb) := by
        rw [iaddW_int, imulW_int, imulW_int, ← hlaN, ← hlbN, ← hha, ← hhb]
        change ((laN * cvNat.haNat + lbN * cvNat.hbNat : Nat) : ℤ) = _
        push_cast; ring
      have haddCeil : Nat.add cvNat.dzCeil numN =
          (numN + (cvNat.dzS - 1)) + (StreamCert.B14 + 6) * cvNat.dzS := by
        change cvNat.dzCeil + numN = _
        rw [hdzCeil]; omega
      have hdiv : Nat.div (Nat.add cvNat.dzCeil numN) cvNat.dzS =
          (numN + (cvNat.dzS - 1)) / cvNat.dzS + (StreamCert.B14 + 6) := by
        change (Nat.add cvNat.dzCeil numN) / cvNat.dzS = _
        rw [haddCeil, Nat.add_mul_div_right _ _ hdzPos]
      have hmul0 : Nat.mul StreamCert.FAIL_U 0 = 0 := Nat.mul_zero _
      have hza : ∀ n : Nat, Nat.add 0 n = n := Nat.zero_add
      rw [hmul0, hza, hdiv]
      have hc := cdivNat_eq numN cvNat.dzS hdzPos
      have hdz_eq : (.ofNat cvNat.dzS : ℤ) = dzS := hdzS
      rw [hnumN, hdz_eq] at hc
      rw [iaddW_int]
      have huz6 : uz6 = 6 := rfl
      rw [huz6]
      change (((numN + (cvNat.dzS - 1)) / cvNat.dzS + (StreamCert.B14 + 6) : Nat) : ℤ) = _
      have hcast : (((numN + (cvNat.dzS - 1)) / cvNat.dzS + (StreamCert.B14 + 6) : Nat) : ℤ) =
          ((Nat.div (numN + (cvNat.dzS - 1)) cvNat.dzS : Nat) : ℤ) + ((StreamCert.B14 : ℤ) + 6) := by
        change (((numN + (cvNat.dzS - 1)) / cvNat.dzS + (StreamCert.B14 + 6) : Nat) : ℤ) =
          (((numN + (cvNat.dzS - 1)) / cvNat.dzS : Nat) : ℤ) + ((StreamCert.B14 : ℤ) + 6)
        omega
      rw [hcast, hc]; ring

/-! ## Rotation Tick & Frame Soundness -/

private def RotTickRel (rtNat : StreamCert.RotTickNat) (rtW : RotTick) : Prop :=
  rtW = ⟨rtNat.ct, rtNat.st, (rtNat.den : ℤ)⟩ ∧
  -(4300000000 : ℤ) ≤ rtNat.ct ∧ rtNat.ct ≤ 4300000000 ∧
  -(4300000000 : ℤ) ≤ rtNat.st ∧ rtNat.st ≤ 4300000000 ∧
  20000000000000000000000000000000000000 ≤ rtNat.den ∧
  (rtNat.ctu : ℤ) = (StreamCert.B32 : ℤ) + rtNat.ct ∧
  (rtNat.stu : ℤ) = (StreamCert.B32 : ℤ) + rtNat.st ∧
  (rtNat.nstu : ℤ) = (StreamCert.B32 : ℤ) - rtNat.st ∧
  rtNat.addBase = StreamCert.B14 * rtNat.den + 2 * (StreamCert.B32 * StreamCert.B40) ∧
  rtNat.subX = StreamCert.B40 * (rtNat.ctu + rtNat.nstu) ∧
  rtNat.subY = StreamCert.B40 * (rtNat.stu + rtNat.ctu)

private def RotFrameRel (rfNat : StreamCert.RotFrameNat) (rfW : RotFrame) : Prop :=
  rfW.den = (rfNat.den : ℤ) ∧
  -(200000000000000000000000000000 : ℤ) ≤ rfW.mc ∧ rfW.mc ≤ 200000000000000000000000000000 ∧
  -(200000000000000000000000000000 : ℤ) ≤ rfW.ms ∧ rfW.ms ≤ 200000000000000000000000000000 ∧
  -(200000000000000000000000000000 : ℤ) ≤ rfW.mcs ∧ rfW.mcs ≤ 200000000000000000000000000000 ∧
  -(200000000000000000000000000000 : ℤ) ≤ rfW.mss ∧ rfW.mss ≤ 200000000000000000000000000000 ∧
  20000000000000000000000000000000000000 ≤ rfNat.den ∧
  (rfNat.mcu : ℤ) = (StreamCert.B32 : ℤ) + rfW.mc ∧
  (rfNat.msu : ℤ) = (StreamCert.B32 : ℤ) + rfW.ms ∧
  (rfNat.mcsu : ℤ) = (StreamCert.B32 : ℤ) + rfW.mcs ∧
  (rfNat.mssu : ℤ) = (StreamCert.B32 : ℤ) + rfW.mss ∧
  rfNat.addBase = StreamCert.B14 * rfNat.den + 2 * (StreamCert.B32 * StreamCert.B40) ∧
  rfNat.subX = StreamCert.B40 * (rfNat.mcu + rfNat.mssu) ∧
  rfNat.subY = StreamCert.B40 * (rfNat.msu + rfNat.mcsu)

private theorem mkRotTickNat_rel (tick : ℤ) (hTick : StreamCert.checkTickJ tick = true) :
    RotTickRel (StreamCert.mkRotTickNat tick) (withRotTickW tick id) := by
  unfold StreamCert.checkTickJ at hTick
  rw [bandJ_eq, Bool.and_eq_true, ileJ_eq, ileJ_eq, ile_iff, ile_iff] at hTick
  have htLo : -(65536 : ℤ) ≤ tick := hTick.1
  have htHi : tick ≤ 65536 := hTick.2
  unfold StreamCert.mkRotTickNat withRotTickW
  simp only [strictIntW_eq, imulJ_eq, isubJ_eq, iaddJ_eq, inegJ_eq, natAbsJ_eq]
  have hT2 : StreamCert.uzT2 = uzT2 := rfl
  have h2T : StreamCert.uz2T = uz2T := rfl
  have hDB : StreamCert.uzDenBase = uzDenBase := rfl
  rw [hT2, h2T, hDB]; dsimp only [id]
  have ht2_bnd : 0 ≤ imulW tick tick ∧ imulW tick tick ≤ 4294967296 := by
    rw [imulW_int]; exact sq_bound_65536 htLo htHi
  set ct := isubW uzT2 (imulW tick tick)
  set st := imulW uz2T tick
  set denZ := imulW uzDenBase (iaddW uzT2 (imulW tick tick))
  have hct_bnd : -(4300000000 : ℤ) ≤ ct ∧ ct ≤ 4300000000 := by
    dsimp only [ct]; rw [isubW_int, show uzT2 = 1073741824 from rfl]; omega
  have hst_bnd : -(4300000000 : ℤ) ≤ st ∧ st ≤ 4300000000 := by
    dsimp only [st]; rw [imulW_int, show uz2T = 65536 from rfl]; omega
  have hdenZ : 20000000000000000000000000000000000000 ≤ denZ := by
    dsimp only [denZ]; rw [imulW_int, iaddW_int,
      show uzDenBase = 20000000000000000000000000000 from rfl,
      show uzT2 = 1073741824 from rfl]
    omega
  have hdenNat : ((natAbsW denZ : Nat) : ℤ) = denZ := by
    rw [natAbsW_eq_natAbs]; omega
  have hB32 : (StreamCert.B32 : ℤ) = 100000000000000000000000000000000 := rfl
  unfold RotTickRel
  dsimp only
  refine ⟨congrArg (fun d => RotTick.mk ct st d) hdenNat.symm, hct_bnd.1, hct_bnd.2, hst_bnd.1, hst_bnd.2, by omega,
          intToBiased_eq (by omega), intToBiased_eq (by omega), ?_, rfl, rfl, rfl⟩
  rw [intToBiased_eq (by rw [inegW_int]; omega), inegW_int]; omega

private theorem mkRotFrameNat_rel {rtNat : StreamCert.RotTickNat} {rtW : RotTick}
    (hRt : RotTickRel rtNat rtW)
    (c2 s2 : ℤ) (fn : Bool)
    (hc2 : -(20000000000000000000 : ℤ) ≤ c2 ∧ c2 ≤ 20000000000000000000)
    (hs2 : -(20000000000000000000 : ℤ) ≤ s2 ∧ s2 ≤ 20000000000000000000) :
    RotFrameRel (StreamCert.mkRotFrameNat rtNat c2 s2 fn) (withMkRotFrameW rtW c2 s2 fn id) := by
  rcases hRt with ⟨rfl, hcta, hctb, hsta, hstb, hden, _, _, _, haddBase, _, _⟩
  unfold StreamCert.mkRotFrameNat withMkRotFrameW
  simp only [strictIntW_eq, isubJ_eq, iaddJ_eq, imulJ_eq, inegJ_eq]
  set mc := isubW (imulW rtNat.ct c2) (imulW rtNat.st s2)
  set ms := iaddW (imulW rtNat.st c2) (imulW rtNat.ct s2)
  have hmc_bnd : -(200000000000000000000000000000 : ℤ) ≤ mc ∧ mc ≤ 200000000000000000000000000000 := by
    have hEq : mc = rtNat.ct * c2 + (-rtNat.st) * s2 := by dsimp [mc]; rw [isubW_int, imulW_int, imulW_int]; ring
    rw [hEq]
    exact bilinear_bound hcta hctb (by omega : -4300000000 ≤ -rtNat.st) (by omega : -rtNat.st ≤ 4300000000)
      hc2.1 hc2.2 hs2.1 hs2.2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hms_bnd : -(200000000000000000000000000000 : ℤ) ≤ ms ∧ ms ≤ 200000000000000000000000000000 := by
    have hEq : ms = rtNat.st * c2 + rtNat.ct * s2 := by dsimp [ms]; rw [iaddW_int, imulW_int, imulW_int]
    rw [hEq]
    exact bilinear_bound hsta hstb hcta hctb hc2.1 hc2.2 hs2.1 hs2.2
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hB32 : (StreamCert.B32 : ℤ) = 100000000000000000000000000000000 := rfl
  cases fn
  · dsimp only [Bool.false_eq_true, ↓reduceIte, id]
    have hnm_bnd : -(200000000000000000000000000000 : ℤ) ≤ inegW ms ∧ inegW ms ≤ 200000000000000000000000000000 := by
      rw [inegW_int]; omega
    exact ⟨rfl, hmc_bnd.1, hmc_bnd.2, hms_bnd.1, hms_bnd.2, hmc_bnd.1, hmc_bnd.2, hnm_bnd.1, hnm_bnd.2,
           hden, intToBiased_eq (by omega), intToBiased_eq (by omega),
           intToBiased_eq (by omega), intToBiased_eq (by omega), haddBase, rfl, rfl⟩
  · dsimp only [↓reduceIte, id]
    have hnm_bnd : -(200000000000000000000000000000 : ℤ) ≤ inegW mc ∧ inegW mc ≤ 200000000000000000000000000000 := by
      rw [inegW_int]; omega
    exact ⟨rfl, hmc_bnd.1, hmc_bnd.2, hms_bnd.1, hms_bnd.2, hnm_bnd.1, hnm_bnd.2, hms_bnd.1, hms_bnd.2,
           hden, intToBiased_eq (by omega), intToBiased_eq (by omega),
           intToBiased_eq (by omega), intToBiased_eq (by omega), haddBase, rfl, rfl⟩

private theorem rot_coord_biased_eq
    {den m1u m2u qu1 qu2 addBase subV qsum32 : Nat} {m1 m2 q1 q2 : ℤ}
    (hden : 20000000000000000000000000000000000000 ≤ den)
    (hm1u : (m1u : ℤ) = (StreamCert.B32 : ℤ) + m1)
    (hm2u : (m2u : ℤ) = (StreamCert.B32 : ℤ) + m2)
    (hqu1 : (qu1 : ℤ) = (StreamCert.B40 : ℤ) + q1)
    (hqu2 : (qu2 : ℤ) = (StreamCert.B40 : ℤ) + q2)
    (haddBase : addBase = StreamCert.B14 * den + 2 * (StreamCert.B32 * StreamCert.B40))
    (hsubV : subV = StreamCert.B40 * (m1u + m2u))
    (hqsum : qsum32 = StreamCert.B32 * (qu1 + qu2))
    (hnum_bnd : -(40000000000000000000000000000000000000000000000000 : ℤ) ≤ m1 * q1 + m2 * q2 ∧
                m1 * q1 + m2 * q2 ≤ 40000000000000000000000000000000000000000000000000) :
    let ru := Nat.div (Nat.sub (Nat.add addBase (Nat.add (Nat.mul m1u qu1) (Nat.mul m2u qu2)))
                               (Nat.add subV qsum32)) den
    let r := fdivPosZW (iaddW (imulW m1 q1) (imulW m2 q2)) (den : ℤ)
    (ru : ℤ) = (StreamCert.B14 : ℤ) + r ∧ -(2000000000000 : ℤ) ≤ r ∧ r ≤ 2000000000000 := by
  dsimp only
  set num := iaddW (imulW m1 q1) (imulW m2 q2)
  have hnum_val : num = m1 * q1 + m2 * q2 := by simp [num, iaddW_int, imulW_int]
  set lhs := Nat.add addBase (Nat.add (Nat.mul m1u qu1) (Nat.mul m2u qu2))
  set rhs := Nat.add subV qsum32
  have hlhs : (lhs : ℤ) = (StreamCert.B14 : ℤ) * (den : ℤ) +
      2 * ((StreamCert.B32 : ℤ) * (StreamCert.B40 : ℤ)) +
      ((m1u : ℤ) * (qu1 : ℤ) + (m2u : ℤ) * (qu2 : ℤ)) := by
    change ((addBase + (m1u * qu1 + m2u * qu2) : Nat) : ℤ) = _
    rw [haddBase]; push_cast; ring
  have hrhs : (rhs : ℤ) = (StreamCert.B40 : ℤ) * ((m1u : ℤ) + (m2u : ℤ)) +
      (StreamCert.B32 : ℤ) * ((qu1 : ℤ) + (qu2 : ℤ)) := by
    change ((subV + qsum32 : Nat) : ℤ) = _
    rw [hsubV, hqsum]; push_cast; ring
  have hdiff : (lhs : ℤ) - (rhs : ℤ) = (StreamCert.B14 : ℤ) * (den : ℤ) + num := by
    rw [hlhs, hrhs, hm1u, hm2u, hqu1, hqu2, hnum_val]; ring
  have hB14 : (StreamCert.B14 : ℤ) = 100000000000000 := rfl
  have hpos : 0 ≤ (StreamCert.B14 : ℤ) * (den : ℤ) + num := by
    rw [hB14, hnum_val]; omega
  have hu : ((Nat.sub lhs rhs : Nat) : ℤ) = ((StreamCert.B14 * den : Nat) : ℤ) + num := by
    have hmulK : ((StreamCert.B14 * den : Nat) : ℤ) = (StreamCert.B14 : ℤ) * (den : ℤ) := by push_cast; ring
    change ((lhs - rhs : Nat) : ℤ) = _; omega
  have hfdiv := biased_fdiv_eq (K := StreamCert.B14) (d := den) (u := Nat.sub lhs rhs) (num := num) (by omega) hu
  have hbnd := fdivPosZW_abs_bound (num := num) (d := den) (B := 2000000000000) (by omega) (by rw [hnum_val]; constructor <;> omega)
  exact ⟨hfdiv, hbnd.1, hbnd.2⟩

private theorem resolveTarget_sound
    {epsNat : StreamCert.EndPtsNat} {epsW : EndPts8} (hEps : EndPtsRel epsNat epsW)
    {cpNat : StreamCert.Pool32 StreamCert.ConeValNat} {cpW : ConePoolWide} (hCp : ConePoolRel cpNat cpW)
    {rx ry : ℤ} (hrx : -(2000000000000 : ℤ) ≤ rx ∧ rx ≤ 2000000000000)
    (hry : -(2000000000000 : ℤ) ≤ ry ∧ ry ≤ 2000000000000)
    {rxu ryu : Nat} (hrxu : (rxu : ℤ) = (StreamCert.B14 : ℤ) + rx)
    (hryu : (ryu : ℤ) = (StreamCert.B14 : ℤ) + ry)
    (wId : Nat) :
    SupResRel
      (StreamCert.SupTargetNat.casesOn (StreamCert.resolveTargetNat epsNat cpNat wId)
        StreamCert.FAIL_U
        (fun ep => StreamCert.evalSegSupNat ep rxu ryu)
        (fun cv => StreamCert.evalConeSupNat cv rxu ryu))
      (evalWarpSup epsW cpW rx ry wId) := by
  unfold StreamCert.resolveTargetNat evalWarpSup resolveSupTarget
  rw [bool_rec_ite]
  cases h7 : Nat.ble wId (nat_lit 7)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hw8 : 8 ≤ wId := by
      have : ¬ wId ≤ 7 := fun h => by rw [Nat.ble_eq.mpr h] at h7; cases h7
      omega
    cases hget : StreamCert.pool32Get cpNat (Nat.sub wId (nat_lit 8)) with
    | none =>
      dsimp only
      intro hlt; exact absurd hlt (Nat.lt_irrefl _)
    | some cvNat =>
      dsimp only
      obtain ⟨cvW, hcpW, hcvRel⟩ := hCp (wId - 8) cvNat hget
      have hadd8 : wId - 8 + 8 = wId := by omega
      rw [hadd8] at hcpW
      rw [hcpW]
      exact evalConeSupNat_sound hcvRel hrx hry hrxu hryu
  · simp only [↓reduceIte]
    exact evalSegSupNat_sound (hEps wId) hrx hry hrxu hryu

private theorem evalRotTargetNat_sound
    {epsNat : StreamCert.EndPtsNat} {epsW : EndPts8} (hEps : EndPtsRel epsNat epsW)
    {cpNat : StreamCert.Pool32 StreamCert.ConeValNat} {cpW : ConePoolWide} (hCp : ConePoolRel cpNat cpW)
    {rfNat : StreamCert.RotFrameNat} {rfW : RotFrame} (hRf : RotFrameRel rfNat rfW)
    {q : StreamCert.QuerySpecNat} (hq : StreamCert.checkQuerySpecNat q = true)
    (wId : Nat) :
    SupResRel (StreamCert.evalRotTargetNat rfNat (StreamCert.resolveTargetNat epsNat cpNat wId) q.qxu q.qyu q.qsum32)
              (evalRotSupW epsW cpW rfW q.qx19 q.qy19 wId) := by
  unfold StreamCert.checkQuerySpecNat at hq
  simp only [bandJ_eq, Bool.and_eq_true, ileJ_eq, ile_iff, Nat.beq_eq] at hq
  rcases hq with ⟨⟨⟨⟨⟨hqxa, hqxb⟩, ⟨hqya, hqyb⟩⟩, ⟨⟨hqxu_eq, hqyu_eq⟩, hqsum_eq⟩⟩, _⟩, _⟩
  have hB20Lo : StreamCert.uzB20Lo = -100000000000000000000 := rfl
  have hB20Hi : StreamCert.uzB20Hi = 100000000000000000000 := rfl
  rw [hB20Lo] at hqxa hqya; rw [hB20Hi] at hqxb hqyb
  have hB40 : (StreamCert.B40 : ℤ) = 10000000000000000000000000000000000000000 := rfl
  have hqxu : (q.qxu : ℤ) = (StreamCert.B40 : ℤ) + q.qx19 := by
    rw [hqxu_eq]; exact intToBiased_eq (by omega)
  have hqyu : (q.qyu : ℤ) = (StreamCert.B40 : ℤ) + q.qy19 := by
    rw [hqyu_eq]; exact intToBiased_eq (by omega)
  rcases rfW with ⟨mc, ms, mcs, mss, denW⟩
  rcases hRf with ⟨hdenEq, hmca, hmcb, hmsa, hmsb, hmcsa, hmcsb, hmssa, hmssb,
                   hden, hmcu, hmsu, hmcsu, hmssu, haddBase, hsubX, hsubY⟩
  dsimp only at *
  subst hdenEq
  obtain ⟨hrxu, hrxa, hrxb⟩ := rot_coord_biased_eq hden hmcu hmssu hqxu hqyu haddBase hsubX hqsum_eq
    (bilinear_bound hmca hmcb hmssa hmssb hqxa hqxb hqya hqyb (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨hryu, hrya, hryb⟩ := rot_coord_biased_eq hden hmsu hmcsu hqxu hqyu haddBase hsubY hqsum_eq
    (bilinear_bound hmsa hmsb hmcsa hmcsb hqxa hqxb hqya hqyb (by decide) (by decide) (by decide) (by decide) (by decide))
  unfold StreamCert.evalRotTargetNat
  have hRW : evalRotSupW epsW cpW ⟨mc, ms, mcs, mss, (rfNat.den : ℤ)⟩ q.qx19 q.qy19 wId =
      evalWarpSup epsW cpW
        (fdivPosZW (iaddW (imulW mc q.qx19) (imulW mss q.qy19)) (rfNat.den : ℤ))
        (fdivPosZW (iaddW (imulW ms q.qx19) (imulW mcs q.qy19)) (rfNat.den : ℤ)) wId := by
    unfold evalRotSupW evalWarpSup evalRotTargetW
    cases resolveSupTarget epsW cpW wId <;> simp only [strictIntW_eq]
  rw [hRW]
  exact resolveTarget_sound hEps hCp ⟨hrxa, hrxb⟩ ⟨hrya, hryb⟩ hrxu hryu wId

private theorem evalHexSupNat_sound
    {epsNat : StreamCert.EndPtsNat} {epsW : EndPts8} (hEps : EndPtsRel epsNat epsW)
    {cpNat : StreamCert.Pool32 StreamCert.ConeValNat} {cpW : ConePoolWide} (hCp : ConePoolRel cpNat cpW)
    {rtNat : StreamCert.RotTickNat} {rtW : RotTick} (hRt : RotTickRel rtNat rtW)
    {bxu byu : Nat} {bx by_ : ℤ}
    (hbx : -(200000000000000000000000000000000000000 : ℤ) ≤ bx ∧ bx ≤ 200000000000000000000000000000000000000)
    (hby : -(200000000000000000000000000000000000000 : ℤ) ≤ by_ ∧ by_ ≤ 200000000000000000000000000000000000000)
    (hbxu : (bxu : ℤ) = (StreamCert.B40 : ℤ) + bx)
    (hbyu : (byu : ℤ) = (StreamCert.B40 : ℤ) + by_)
    (wId : Nat) :
    SupResRel (StreamCert.evalHexSupNat epsNat cpNat rtNat bxu byu wId)
              (evalWarpHexSup epsW cpW rtW bx by_ wId) := by
  rcases hRt with ⟨rfl, hcta, hctb, hsta, hstb, hden, hctu, hstu, hnstu, haddBase, hsubX, hsubY⟩
  have hnstu' : (rtNat.nstu : ℤ) = (StreamCert.B32 : ℤ) + (-rtNat.st) := by omega
  obtain ⟨hrxu, hrxa, hrxb⟩ := rot_coord_biased_eq hden hctu hnstu' hbxu hbyu haddBase hsubX rfl
    (bilinear_bound hcta hctb (by omega : -4300000000 ≤ -rtNat.st) (by omega : -rtNat.st ≤ 4300000000)
      hbx.1 hbx.2 hby.1 hby.2 (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨hryu, hrya, hryb⟩ := rot_coord_biased_eq hden hstu hctu hbxu hbyu haddBase hsubY rfl
    (bilinear_bound hsta hstb hcta hctb hbx.1 hbx.2 hby.1 hby.2 (by decide) (by decide) (by decide) (by decide) (by decide))
  unfold StreamCert.evalHexSupNat evalWarpHexSup
  simp only [strictIntW_eq]
  have hsubEq : isubW (imulW rtNat.ct bx) (imulW rtNat.st by_) =
      iaddW (imulW rtNat.ct bx) (imulW (-rtNat.st) by_) := by
    simp only [isubW_int, iaddW_int, imulW_int]; ring
  rw [hsubEq]
  have hRes := resolveTarget_sound hEps hCp ⟨hrxa, hrxb⟩ ⟨hrya, hryb⟩ hrxu hryu wId
  revert hRes
  generalize evalWarpSup epsW cpW
    (fdivPosZW (iaddW (imulW rtNat.ct bx) (imulW (-rtNat.st) by_)) (rtNat.den : ℤ))
    (fdivPosZW (iaddW (imulW rtNat.st bx) (imulW rtNat.ct by_)) (rtNat.den : ℤ)) wId = o
  intro hRes
  cases o <;> (dsimp only; exact hRes)

private def hexRowJToW (h : StreamCert.HexRowJ) : HexRow :=
  ⟨(h.a0, h.b0), (h.a1, h.b1), (h.a2, h.b2), (h.a3, h.b3), (h.a4, h.b4), (h.a5, h.b5)⟩

private theorem evalHexRowOptNat_sound
    {epsNat : StreamCert.EndPtsNat} {epsW : EndPts8} (hEps : EndPtsRel epsNat epsW)
    {cpNat : StreamCert.Pool32 StreamCert.ConeValNat} {cpW : ConePoolWide} (hCp : ConePoolRel cpNat cpW)
    {rtNat : StreamCert.RotTickNat} {rtW : RotTick} (hRt : RotTickRel rtNat rtW)
    (w0 w1 w2 w3 w4 w5 : Nat) {hrJ : StreamCert.HexRowJ}
    (hSome : StreamCert.evalHexRowOptNat epsNat cpNat rtNat w0 w1 w2 w3 w4 w5 = some hrJ) :
    evalWarpHexRowAt epsW cpW rtW w0 w1 w2 w3 w4 w5 = some (hexRowJToW hrJ) := by
  have s0 := evalHexSupNat_sound hEps hCp hRt (bxu := StreamCert.uhexBx0_u) (byu := StreamCert.uhexBy0_u)
    (bx := uhexBx0) (by_ := uhexBy0) (by decide) (by decide) (by decide) (by decide) w0
  have s1 := evalHexSupNat_sound hEps hCp hRt (bxu := StreamCert.uhexBx1_u) (byu := StreamCert.uhexBy1_u)
    (bx := uhexBx1) (by_ := uhexBy1) (by decide) (by decide) (by decide) (by decide) w1
  have s2 := evalHexSupNat_sound hEps hCp hRt (bxu := StreamCert.uhexBx2_u) (byu := StreamCert.uhexBy2_u)
    (bx := uhexBx2) (by_ := uhexBy2) (by decide) (by decide) (by decide) (by decide) w2
  have s3 := evalHexSupNat_sound hEps hCp hRt (bxu := StreamCert.uhexBx3_u) (byu := StreamCert.uhexBy3_u)
    (bx := uhexBx3) (by_ := uhexBy3) (by decide) (by decide) (by decide) (by decide) w3
  have s4 := evalHexSupNat_sound hEps hCp hRt (bxu := StreamCert.uhexBx4_u) (byu := StreamCert.uhexBy4_u)
    (bx := uhexBx4) (by_ := uhexBy4) (by decide) (by decide) (by decide) (by decide) w4
  have s5 := evalHexSupNat_sound hEps hCp hRt (bxu := StreamCert.uhexBx5_u) (byu := StreamCert.uhexBy5_u)
    (bx := uhexBx5) (by_ := uhexBy5) (by decide) (by decide) (by decide) (by decide) w5
  unfold StreamCert.evalHexRowOptNat at hSome
  rw [bool_rec_ite] at hSome
  set u0u := StreamCert.evalHexSupNat epsNat cpNat rtNat StreamCert.uhexBx0_u StreamCert.uhexBy0_u w0
  set u1u := StreamCert.evalHexSupNat epsNat cpNat rtNat StreamCert.uhexBx1_u StreamCert.uhexBy1_u w1
  set u2u := StreamCert.evalHexSupNat epsNat cpNat rtNat StreamCert.uhexBx2_u StreamCert.uhexBy2_u w2
  set u3u := StreamCert.evalHexSupNat epsNat cpNat rtNat StreamCert.uhexBx3_u StreamCert.uhexBy3_u w3
  set u4u := StreamCert.evalHexSupNat epsNat cpNat rtNat StreamCert.uhexBx4_u StreamCert.uhexBy4_u w4
  set u5u := StreamCert.evalHexSupNat epsNat cpNat rtNat StreamCert.uhexBx5_u StreamCert.uhexBy5_u w5
  set maxU := Nat.add (Nat.add (Nat.add u0u (Nat.sub u1u u0u)) (Nat.sub (Nat.add u2u (Nat.sub u3u u2u)) (Nat.add u0u (Nat.sub u1u u0u))))
    (Nat.sub (Nat.add u4u (Nat.sub u5u u4u)) (Nat.add (Nat.add u0u (Nat.sub u1u u0u)) (Nat.sub (Nat.add u2u (Nat.sub u3u u2u)) (Nat.add u0u (Nat.sub u1u u0u)))))
  cases hble : Nat.ble StreamCert.FAIL_U maxU
  · rw [hble] at hSome
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hSome
    have hltMax : maxU < StreamCert.FAIL_U := by
      have : ¬ StreamCert.FAIL_U ≤ maxU := fun h => by rw [Nat.ble_eq.mpr h] at hble; cases hble
      omega
    have hmax_ge : u0u ≤ maxU ∧ u1u ≤ maxU ∧ u2u ≤ maxU ∧ u3u ≤ maxU ∧ u4u ≤ maxU ∧ u5u ≤ maxU := by
      dsimp only [maxU]
      simp only [nat_max_sub_trick]
      omega
    obtain ⟨u0, hw0, hu0⟩ := s0 (by omega)
    obtain ⟨u1, hw1, hu1⟩ := s1 (by omega)
    obtain ⟨u2, hw2, hu2⟩ := s2 (by omega)
    obtain ⟨u3, hw3, hu3⟩ := s3 (by omega)
    obtain ⟨u4, hw4, hu4⟩ := s4 (by omega)
    obtain ⟨u5, hw5, hu5⟩ := s5 (by omega)
    unfold evalWarpHexRowAt
    rw [hw0, hw1, hw2, hw3, hw4, hw5, ← hSome]
    simp only [strictIntW_eq, hexRowJToW, isubJ_eq,
      biasedToInt_eq hu0, biasedToInt_eq hu1, biasedToInt_eq hu2,
      biasedToInt_eq hu3, biasedToInt_eq hu4, biasedToInt_eq hu5]
    rfl
  · rw [hble] at hSome; simp at hSome

/-! ## Excess, Side-Step, Cell, Leaf, and Node Soundness -/

private theorem maxProdGeneralJ_eq (a b lo hi : ℤ) :
    StreamCert.maxProdGeneralJ a b lo hi = maxProdGeneralW a b lo hi := by
  unfold StreamCert.maxProdGeneralJ maxProdGeneralW
  repeat rw [bool_rec_ite]
  have hz0 : StreamCert.uz0 = uz0 := rfl
  simp only [hz0, ileJ_eq, imulJ_eq, imaxJ_eq, imaxStrictW_eq]

private theorem maxProdStraddleW_eq_general (a b : ℤ) {lo hi : ℤ}
    (hlo : ile lo uz0 = true) (hhi : ile uz0 hi = true) :
    maxProdStraddleW a b lo hi = maxProdGeneralW a b lo hi := by
  have hord : ile lo hi = true := (ile_iff lo hi).mpr (by
    have := (ile_iff lo uz0).mp hlo; have := (ile_iff uz0 hi).mp hhi; have : uz0 = 0 := rfl; omega)
  unfold maxProdStraddleW maxProdGeneralW
  rw [hord]; simp only [↓reduceIte]
  cases a with
  | ofNat m =>
    have hm : ile uz0 (.ofNat m) = true := rfl
    rw [hm, hhi]; rfl
  | negSucc m =>
    have hm : ile uz0 (.negSucc m) = false := rfl
    rw [hm]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases b with
    | negSucc n =>
      have hn : ile (.negSucc n) uz0 = true := rfl
      rw [hn, hlo]; rfl
    | ofNat n =>
      cases n with
      | zero =>
        have h0 : ile (.ofNat 0) uz0 = true := rfl
        rw [h0, hlo]; rfl
      | succ k =>
        have hk : ile (.ofNat (Nat.succ k)) uz0 = false := rfl
        rw [hk]; rfl

private theorem evalExcessZeroW_general
    (f0a f0b f1a f1b f2a f2b c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uVal : ℤ) :
    evalExcessZeroW (mkExcessEnv f0a f0b f1a f1b f2a f2b) c0Lo c0Hi c1Lo c1Hi c2Lo c2Hi offLo uVal =
    iaddW (iaddW (iaddW (isubW uVal offLo)
      (cdivSW (maxProdGeneralW c0Lo c0Hi f0a f0b)))
      (cdivSW (maxProdGeneralW c1Lo c1Hi f1a f1b)))
      (cdivSW (maxProdGeneralW c2Lo c2Hi f2a f2b)) := by
  unfold evalExcessZeroW mkExcessEnv; dsimp only
  cases hs : (ile f0a uz0 && (ile uz0 f0b && (ile f1a uz0 && (ile uz0 f1b && (ile f2a uz0 && ile uz0 f2b)))))
  · rfl
  · simp only [↓reduceIte]
    simp only [Bool.and_eq_true] at hs
    rcases hs with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
    rw [maxProdStraddleW_eq_general _ _ h0a h0b,
        maxProdStraddleW_eq_general _ _ h1a h1b,
        maxProdStraddleW_eq_general _ _ h2a h2b]

private theorem mkExcessEnvNat_straddle (f0a f0b f1a f1b f2a f2b : ℤ) :
    (StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b).straddle =
    (mkExcessEnv f0a f0b f1a f1b f2a f2b).straddle := by
  dsimp only [StreamCert.mkExcessEnvNat, mkExcessEnv]
  simp only [bool_rec_ite, show StreamCert.uz0 = uz0 from rfl, ileJ_eq]
  cases ile f0a uz0 <;> cases ile uz0 f0b <;> cases ile f1a uz0 <;>
    cases ile uz0 f1b <;> cases ile f2a uz0 <;> cases ile uz0 f2b <;> rfl

private theorem purePair_ceil_eq {lo hi fa fb : ℤ} {negNat posNat : Nat}
    (hOrd : lo ≤ hi)
    (hfa : fa ≤ 0) (hfb : 0 ≤ fb)
    (hPure : StreamCert.checkPurePair lo hi negNat posNat = true) :
    ((Nat.div (Nat.add (Nat.add (Nat.mul negNat (natAbsW fa)) (Nat.mul posNat (natAbsW fb))) StreamCert.S10m1) StreamCert.S10 : Nat) : ℤ) =
    cdivSW (maxProdStraddleW lo hi fa fb) := by
  unfold StreamCert.checkPurePair at hPure
  rw [borJ_eq, Bool.or_eq_true, bandJ_eq, bandJ_eq, bandJ_eq, bandJ_eq] at hPure
  simp only [Bool.and_eq_true, ileJ_eq, ile_iff, Nat.beq_eq, natAbsJ_eq] at hPure
  have hz0 : StreamCert.uz0 = 0 := rfl
  rw [hz0] at hPure
  have hS10m1 : StreamCert.S10m1 = StreamCert.S10 - 1 := rfl
  rw [hS10m1, cdivSW_eq_cdivPosZW]
  have hmulNat : ∀ a b : Nat, Nat.mul a b = a * b := fun _ _ => rfl
  rcases hPure with ⟨hlo0, hneg0, hpos⟩ | ⟨hhi0, hneg, hpos0⟩
  · subst hneg0 hpos
    have hhi0 : 0 ≤ hi := by omega
    have hprod : maxProdStraddleW lo hi fa fb = .ofNat (Nat.mul (natAbsW hi) (natAbsW fb)) := by
      cases lo with
      | negSucc k =>
        have : Int.negSucc k < 0 := Int.negSucc_lt_zero k
        omega
      | ofNat m =>
        dsimp only [maxProdStraddleW]
        rw [imulW_int, hmulNat]
        have h1 : (natAbsW hi : ℤ) = hi := by rw [natAbsW_eq_natAbs]; omega
        have h2 : (natAbsW fb : ℤ) = fb := by rw [natAbsW_eq_natAbs]; omega
        simp only [Int.ofNat_eq_natCast]
        push_cast; rw [h1, h2]
    rw [hprod]
    have h0mul : Nat.add (Nat.mul 0 (natAbsW fa)) (Nat.mul (natAbsW hi) (natAbsW fb)) =
        Nat.mul (natAbsW hi) (natAbsW fb) := by
      change 0 * natAbsW fa + natAbsW hi * natAbsW fb = natAbsW hi * natAbsW fb; omega
    rw [h0mul]
    exact cdivNat_eq _ StreamCert.S10 (by decide)
  · subst hneg hpos0
    have hlo0 : lo ≤ 0 := by omega
    have hprod : maxProdStraddleW lo hi fa fb = .ofNat (Nat.mul (natAbsW lo) (natAbsW fa)) := by
      cases lo with
      | ofNat m =>
        change (m : ℤ) ≤ 0 at hlo0
        change (m : ℤ) ≤ hi at hOrd
        have hm0 : m = 0 := by omega
        subst hm0
        have hhiEq0 : hi = 0 := by omega
        subst hhiEq0
        dsimp only [maxProdStraddleW]
        rw [imulW_int]; simp [natAbsW]
      | negSucc k =>
        dsimp only [maxProdStraddleW]
        have hmul_eq : imulW (Int.negSucc k) fa = .ofNat (Nat.mul (natAbsW (Int.negSucc k)) (natAbsW fa)) := by
          rw [imulW_int, hmulNat]
          have h1 : (natAbsW (Int.negSucc k) : ℤ) = -Int.negSucc k := by
            rw [natAbsW_eq_natAbs]
            have : Int.negSucc k < 0 := Int.negSucc_lt_zero k
            omega
          have h2 : (natAbsW fa : ℤ) = -fa := by rw [natAbsW_eq_natAbs]; omega
          simp only [Int.ofNat_eq_natCast]
          push_cast; rw [h1, h2]; ring
        cases hi with
        | negSucc _ => exact hmul_eq
        | ofNat n =>
          cases n with
          | zero => exact hmul_eq
          | succ n' =>
            simp only [Int.ofNat_eq_natCast] at hhi0
            omega
    rw [hprod]
    have hmul0 : Nat.add (Nat.mul (natAbsW lo) (natAbsW fa)) (Nat.mul 0 (natAbsW fb)) =
        Nat.mul (natAbsW lo) (natAbsW fa) := by
      change natAbsW lo * natAbsW fa + 0 * natAbsW fb = natAbsW lo * natAbsW fa; omega
    rw [hmul0]
    exact cdivNat_eq _ StreamCert.S10 (by decide)

private theorem intToBiased_lt_n2tu {exZ n2t : ℤ} {n2tu : Nat}
    (_hn2t_pos : 1 ≤ n2tu)
    (hn2tu : (n2tu : ℤ) = (StreamCert.B14_2 : ℤ) + n2t)
    (hble : Nat.ble (Nat.add (StreamCert.intToBiased exZ StreamCert.B14_2) (nat_lit 1)) n2tu = true) :
    ilt exZ n2t = true := by
  have hle : StreamCert.intToBiased exZ StreamCert.B14_2 + 1 ≤ n2tu := Nat.ble_eq.mp hble
  rw [ilt_iff]
  cases exZ with
  | ofNat m =>
    have hb : StreamCert.intToBiased (.ofNat m) StreamCert.B14_2 = StreamCert.B14_2 + m := rfl
    rw [hb] at hle
    simp only [Int.ofNat_eq_natCast]
    omega
  | negSucc k =>
    have hb : StreamCert.intToBiased (.negSucc k) StreamCert.B14_2 = StreamCert.B14_2 - (k + 1) := rfl
    rw [hb] at hle
    omega

private theorem evalExcessZeroNat_lt_sound
    {f0a f0b f1a f1b f2a f2b n2t : ℤ} {n2tu u_u : Nat} {o : Option ℤ}
    {q : StreamCert.QuerySpecNat}
    (hq : StreamCert.checkQuerySpecNat q = true)
    (hSup : SupResRel u_u o)
    (hn2t_chk : StreamCert.checkN2tNat n2tu = true)
    (hn2tu : (n2tu : ℤ) = (StreamCert.B14_2 : ℤ) + n2t) :
    let eeN := StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b
    let eeW := mkExcessEnv f0a f0b f1a f1b f2a f2b
    let exu := StreamCert.evalExcessZeroNat eeN q u_u
    Nat.ble (Nat.add exu (nat_lit 1)) n2tu = true →
    ∃ uVal : ℤ, o = some uVal ∧
      ilt (evalExcessZeroW eeW q.c0Lo q.c0Hi q.c1Lo q.c1Hi q.c2Lo q.c2Hi q.offLo uVal) n2t = true ∧
      (Nat.beq exu (nat_lit 0) = false →
        (exu : ℤ) = (StreamCert.B14_2 : ℤ) + evalExcessZeroW eeW q.c0Lo q.c0Hi q.c1Lo q.c1Hi q.c2Lo q.c2Hi q.offLo uVal) := by
  dsimp only
  unfold StreamCert.checkN2tNat at hn2t_chk
  rw [bandJ_eq, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hn2t_chk
  rcases hn2t_chk with ⟨hn2t1, hn2tHi⟩
  have hqOrig := hq
  unfold StreamCert.checkQuerySpecNat at hq
  simp only [bandJ_eq, Bool.and_eq_true, ileJ_eq, ile_iff, Nat.beq_eq] at hq
  rcases hq with ⟨⟨_, ⟨⟨hoffLoa, hoffLob⟩, hoffLou_eq⟩⟩, ⟨⟨hc0Ord, hc1Ord, hc2Ord⟩, hPure⟩⟩
  have hB13Lo : StreamCert.uzB13Lo = -10000000000000 := rfl
  have hB13Hi : StreamCert.uzB13Hi = 10000000000000 := rfl
  rw [hB13Lo] at hoffLoa; rw [hB13Hi] at hoffLob
  have hB14 : (StreamCert.B14 : ℤ) = 100000000000000 := rfl
  have hB14_2 : (StreamCert.B14_2 : ℤ) = 200000000000000 := rfl
  have hFAIL : StreamCert.FAIL_U = 100000000000000000000 := rfl
  have hoffLou : (q.offLou : ℤ) = (StreamCert.B14 : ℤ) + q.offLo := by
    rw [hoffLou_eq]; exact intToBiased_eq (by omega)
  have hstradEq := mkExcessEnvNat_straddle f0a f0b f1a f1b f2a f2b
  unfold StreamCert.evalExcessZeroNat
  rw [bool_rec_ite, bool_rec_ite]
  cases hfast : (if (StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b).straddle then q.pureSigns else false)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold StreamCert.evalExcessFallbackNat
    rw [bool_rec_ite]
    cases hfail : Nat.ble StreamCert.FAIL_U u_u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hu_lt : u_u < StreamCert.FAIL_U := by
        have : ¬ StreamCert.FAIL_U ≤ u_u := fun h => by rw [Nat.ble_eq.mpr h] at hfail; cases hfail
        omega
      obtain ⟨uVal, ho, hu_eq⟩ := hSup hu_lt
      rw [biasedToInt_eq hu_eq]
      have hexEq : StreamCert.iaddJ (StreamCert.iaddJ (StreamCert.iaddJ (StreamCert.isubJ uVal q.offLo)
          (StreamCert.cdivSJ (StreamCert.maxProdGeneralJ q.c0Lo q.c0Hi (StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b).f0a (StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b).f0b)))
          (StreamCert.cdivSJ (StreamCert.maxProdGeneralJ q.c1Lo q.c1Hi (StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b).f1a (StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b).f1b)))
          (StreamCert.cdivSJ (StreamCert.maxProdGeneralJ q.c2Lo q.c2Hi (StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b).f2a (StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b).f2b)) =
          evalExcessZeroW (mkExcessEnv f0a f0b f1a f1b f2a f2b) q.c0Lo q.c0Hi q.c1Lo q.c1Hi q.c2Lo q.c2Hi q.offLo uVal := by
        dsimp only [StreamCert.mkExcessEnvNat]
        simp only [iaddJ_eq, isubJ_eq, cdivSJ_eq, maxProdGeneralJ_eq, evalExcessZeroW_general]
      rw [hexEq]
      intro hble
      refine ⟨uVal, ho, intToBiased_lt_n2tu hn2t1 hn2tu hble, ?_⟩
      intro hne0
      set exZ := evalExcessZeroW (mkExcessEnv f0a f0b f1a f1b f2a f2b) q.c0Lo q.c0Hi q.c1Lo q.c1Hi q.c2Lo q.c2Hi q.offLo uVal
      have hpos_exu : 1 ≤ StreamCert.intToBiased exZ StreamCert.B14_2 := by
        cases h0 : StreamCert.intToBiased exZ StreamCert.B14_2 with
        | zero => rw [h0] at hne0; cases hne0
        | succ _ => omega
      apply intToBiased_eq
      cases hEx : exZ with
      | ofNat m => simp only [Int.ofNat_eq_natCast]; omega
      | negSucc k =>
        rw [hEx] at hpos_exu
        change 1 ≤ StreamCert.B14_2 - (k + 1) at hpos_exu
        omega
    · simp only [↓reduceIte]
      intro hble
      have hfail_le : StreamCert.FAIL_U + 1 ≤ n2tu := Nat.ble_eq.mp hble
      omega
  · simp only [↓reduceIte]
    have hstrad : (mkExcessEnv f0a f0b f1a f1b f2a f2b).straddle = true := by
      rw [← hstradEq]
      cases h1 : (StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b).straddle
      · rw [h1] at hfast; simp at hfast
      · rfl
    have hpureTrue : q.pureSigns = true := by
      rw [hstradEq, hstrad] at hfast; simpa using hfast
    rw [bool_rec_ite, hpureTrue] at hPure
    simp only [↓reduceIte, Bool.and_eq_true] at hPure
    rcases hPure with ⟨hp0, hp1, hp2⟩
    have hstradBounds : f0a ≤ 0 ∧ 0 ≤ f0b ∧ f1a ≤ 0 ∧ 0 ≤ f1b ∧ f2a ≤ 0 ∧ 0 ≤ f2b := by
      unfold mkExcessEnv at hstrad
      dsimp only at hstrad
      simp only [Bool.and_eq_true, ile_iff] at hstrad
      rcases hstrad with ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    unfold StreamCert.evalExcessStraddleFast
    dsimp only [StreamCert.mkExcessEnvNat]
    simp only [natAbsJ_eq]
    intro hble
    have hle := Nat.ble_eq.mp hble
    have hu_lt : u_u < StreamCert.FAIL_U := by
      change (u_u + StreamCert.B14_2 + _) - q.offLou + 1 ≤ n2tu at hle
      omega
    obtain ⟨uVal, ho, hu_eq⟩ := hSup hu_lt
    have hc0 := purePair_ceil_eq hc0Ord hstradBounds.1 hstradBounds.2.1 hp0
    have hc1 := purePair_ceil_eq hc1Ord hstradBounds.2.2.1 hstradBounds.2.2.2.1 hp1
    have hc2 := purePair_ceil_eq hc2Ord hstradBounds.2.2.2.2.1 hstradBounds.2.2.2.2.2 hp2
    have hexW : evalExcessZeroW (mkExcessEnv f0a f0b f1a f1b f2a f2b) q.c0Lo q.c0Hi q.c1Lo q.c1Hi q.c2Lo q.c2Hi q.offLo uVal =
        (uVal - q.offLo) + cdivSW (maxProdStraddleW q.c0Lo q.c0Hi f0a f0b) +
          cdivSW (maxProdStraddleW q.c1Lo q.c1Hi f1a f1b) +
          cdivSW (maxProdStraddleW q.c2Lo q.c2Hi f2a f2b) := by
      unfold evalExcessZeroW
      rw [hstrad]; simp only [↓reduceIte, iaddW_int, isubW_int]; rfl
    set fastU := Nat.sub
      (Nat.add (Nat.add u_u StreamCert.B14_2)
        (Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul q.c0Neg (natAbsW f0a)) (Nat.mul q.c0Pos (natAbsW f0b))) StreamCert.S10m1) StreamCert.S10)
          (Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul q.c1Neg (natAbsW f1a)) (Nat.mul q.c1Pos (natAbsW f1b))) StreamCert.S10m1) StreamCert.S10)
            (Nat.div (Nat.add (Nat.add (Nat.mul q.c2Neg (natAbsW f2a)) (Nat.mul q.c2Pos (natAbsW f2b))) StreamCert.S10m1) StreamCert.S10))))
      q.offLou
    have hfastU_eq : (fastU : ℤ) = (StreamCert.B14_2 : ℤ) +
        evalExcessZeroW (mkExcessEnv f0a f0b f1a f1b f2a f2b) q.c0Lo q.c0Hi q.c1Lo q.c1Hi q.c2Lo q.c2Hi q.offLo uVal := by
      rw [hexW, ← hc0, ← hc1, ← hc2]
      set t0 := Nat.div (Nat.add (Nat.add (Nat.mul q.c0Neg (natAbsW f0a)) (Nat.mul q.c0Pos (natAbsW f0b))) StreamCert.S10m1) StreamCert.S10
      set t1 := Nat.div (Nat.add (Nat.add (Nat.mul q.c1Neg (natAbsW f1a)) (Nat.mul q.c1Pos (natAbsW f1b))) StreamCert.S10m1) StreamCert.S10
      set t2 := Nat.div (Nat.add (Nat.add (Nat.mul q.c2Neg (natAbsW f2a)) (Nat.mul q.c2Pos (natAbsW f2b))) StreamCert.S10m1) StreamCert.S10
      change (((u_u + StreamCert.B14_2 + (t0 + (t1 + t2))) - q.offLou : Nat) : ℤ) = _
      omega
    refine ⟨uVal, ho, ?_, fun _ => hfastU_eq⟩
    rw [ilt_iff]
    change fastU + 1 ≤ n2tu at hle
    omega

private theorem evalExcessShiftNat_lt_sound
    {f0a f0b f1a f1b f2a f2b shift n2t : ℤ} {n2tu u_u : Nat} {o : Option ℤ}
    {q : StreamCert.QuerySpecNat}
    (hSup : SupResRel u_u o)
    (hn2t_chk : StreamCert.checkN2tNat n2tu = true)
    (hn2tu : (n2tu : ℤ) = (StreamCert.B14_2 : ℤ) + n2t) :
    let eeN := StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b
    let eeW := mkExcessEnv f0a f0b f1a f1b f2a f2b
    let exu := StreamCert.evalExcessShiftNat eeN shift q u_u
    Nat.ble (Nat.add exu (nat_lit 1)) n2tu = true →
    ∃ uVal : ℤ, o = some uVal ∧
      ilt (evalExcessShiftW eeW shift q.c0Lo q.c0Hi q.c1Lo q.c1Hi q.c2Lo q.c2Hi q.offLo uVal) n2t = true ∧
      (Nat.beq exu (nat_lit 0) = false →
        (exu : ℤ) = (StreamCert.B14_2 : ℤ) + evalExcessShiftW eeW shift q.c0Lo q.c0Hi q.c1Lo q.c1Hi q.c2Lo q.c2Hi q.offLo uVal) := by
  dsimp only
  unfold StreamCert.checkN2tNat at hn2t_chk
  rw [bandJ_eq, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hn2t_chk
  rcases hn2t_chk with ⟨hn2t1, hn2tHi⟩
  have hB14_2 : (StreamCert.B14_2 : ℤ) = 200000000000000 := rfl
  have hFAIL : StreamCert.FAIL_U = 100000000000000000000 := rfl

  unfold StreamCert.evalExcessShiftNat
  rw [bool_rec_ite]
  cases hfail : Nat.ble StreamCert.FAIL_U u_u
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hu_lt : u_u < StreamCert.FAIL_U := by
      have : ¬ StreamCert.FAIL_U ≤ u_u := fun h => by rw [Nat.ble_eq.mpr h] at hfail; cases hfail
      omega
    obtain ⟨uVal, ho, hu_eq⟩ := hSup hu_lt
    rw [biasedToInt_eq hu_eq]
    have hexEq : StreamCert.iaddJ (StreamCert.iaddJ (StreamCert.iaddJ (StreamCert.isubJ uVal q.offLo)
        (StreamCert.cdivSJ (StreamCert.maxProdGeneralJ (StreamCert.iaddJ q.c0Lo shift) (StreamCert.iaddJ q.c0Hi shift) (StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b).f0a (StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b).f0b)))
        (StreamCert.cdivSJ (StreamCert.maxProdGeneralJ (StreamCert.iaddJ q.c1Lo shift) (StreamCert.iaddJ q.c1Hi shift) (StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b).f1a (StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b).f1b)))
        (StreamCert.cdivSJ (StreamCert.maxProdGeneralJ (StreamCert.iaddJ q.c2Lo shift) (StreamCert.iaddJ q.c2Hi shift) (StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b).f2a (StreamCert.mkExcessEnvNat f0a f0b f1a f1b f2a f2b).f2b)) =
        evalExcessShiftW (mkExcessEnv f0a f0b f1a f1b f2a f2b) shift q.c0Lo q.c0Hi q.c1Lo q.c1Hi q.c2Lo q.c2Hi q.offLo uVal := by
      dsimp only [StreamCert.mkExcessEnvNat]
      unfold evalExcessShiftW
      simp only [strictIntW_eq, iaddJ_eq, isubJ_eq, cdivSJ_eq, maxProdGeneralJ_eq, evalExcessZeroW_general]
    rw [hexEq]
    intro hble
    refine ⟨uVal, ho, intToBiased_lt_n2tu hn2t1 hn2tu hble, ?_⟩
    intro hne0
    set exZ := evalExcessShiftW (mkExcessEnv f0a f0b f1a f1b f2a f2b) shift q.c0Lo q.c0Hi q.c1Lo q.c1Hi q.c2Lo q.c2Hi q.offLo uVal
    have hpos_exu : 1 ≤ StreamCert.intToBiased exZ StreamCert.B14_2 := by
      cases h0 : StreamCert.intToBiased exZ StreamCert.B14_2 with
      | zero => rw [h0] at hne0; cases hne0
      | succ _ => omega
    apply intToBiased_eq
    cases hEx : exZ with
    | ofNat m => simp only [Int.ofNat_eq_natCast]; omega
    | negSucc k =>
      rw [hEx] at hpos_exu
      change 1 ≤ StreamCert.B14_2 - (k + 1) at hpos_exu
      omega
  · simp only [↓reduceIte]
    intro hble
    have hfail_le : StreamCert.FAIL_U + 1 ≤ n2tu := Nat.ble_eq.mp hble
    omega

/-! ## Side, Cell, Leaf, and Tree Soundness -/

private def QueryRel (q : StreamCert.QuerySpecNat) (qs : QuerySpec) : Prop :=
  StreamCert.checkQuerySpecNat q = true ∧
  qs = ⟨q.qx19, q.qy19, q.c0Lo, q.c0Hi, q.c1Lo, q.c1Hi, q.c2Lo, q.c2Hi, q.offLo⟩

private inductive SideDeckRel : StreamCert.SideDeckNat → List SideChoices → Prop
  | nil : SideDeckRel .nil []
  | cons {q0 q1 q2 q3 sdTl sc scTl} :
      QueryRel q0 sc.ch0 → QueryRel q1 sc.ch1 → QueryRel q2 sc.ch2 → QueryRel q3 sc.ch3 →
      SideDeckRel sdTl scTl →
      SideDeckRel (.cons q0 q1 q2 q3 sdTl) (sc :: scTl)

private theorem sideDeckRel_of_eq :
    ∀ (st : List SideChoices) (sd : StreamCert.SideDeckNat),
      toSideDeckNat st = sd → StreamCert.checkSideDeckNat sd = true →
      SideDeckRel sd st
  | [], sd, hEq, _ => by subst hEq; exact .nil
  | sc :: tl, sd, hEq, hChk => by
    subst hEq
    unfold toSideDeckNat; unfold toSideDeckNat StreamCert.checkSideDeckNat at hChk
    dsimp only at hChk
    simp only [bandJ_eq, Bool.and_eq_true] at hChk
    rcases hChk with ⟨⟨hq0, hq1⟩, ⟨⟨hq2, hq3⟩, hTl⟩⟩
    have hqr : ∀ qs, StreamCert.checkQuerySpecNat (toQuerySpecNat qs) = true →
        QueryRel (toQuerySpecNat qs) qs := by
      intro qs hq; cases qs; exact ⟨hq, rfl⟩
    exact .cons (hqr sc.ch0 hq0) (hqr sc.ch1 hq1) (hqr sc.ch2 hq2) (hqr sc.ch3 hq3)
      (sideDeckRel_of_eq tl (toSideDeckNat tl) rfl hTl)

private theorem sidePick_rel {q0 q1 q2 q3 : StreamCert.QuerySpecNat} {sc : SideChoices}
    (h0 : QueryRel q0 sc.ch0) (h1 : QueryRel q1 sc.ch1)
    (h2 : QueryRel q2 sc.ch2) (h3 : QueryRel q3 sc.ch3) (ch : Nat) :
    QueryRel (StreamCert.sidePickNat ch q0 q1 q2 q3) (sideGetB sc ch) := by
  unfold StreamCert.sidePickNat sideGetB
  repeat rw [bool_rec_ite]
  cases Nat.ble ch 1 <;> cases Nat.beq ch 0 <;> cases Nat.beq ch 2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> assumption

private theorem sideGetB_ch0_ite (sc : SideChoices) (ch : Nat) :
    (if Nat.beq ch (nat_lit 0) then sc.ch0 else sideGetB sc ch) = sideGetB sc ch := by
  cases h : Nat.beq ch (nat_lit 0)
  · rfl
  · have h0 : ch = 0 := Nat.eq_of_beq_eq_true h
    subst h0; rfl

private theorem selectShiftNat_eq (sh : Nat) (q : StreamCert.QuerySpecNat) :
    StreamCert.selectShiftNat sh q = selectShiftRaw sh q.c0Lo q.c1Lo q.c2Lo := by
  unfold StreamCert.selectShiftNat selectShiftRaw
  repeat rw [bool_rec_ite]
  have hz0 : StreamCert.uz0 = uz0 := rfl
  simp only [hz0, inegJ_eq, inegW_eq]

private theorem resolveSupTarget_of_evalRotSupW {eps : EndPts8} {cp : ConePoolWide}
    {rf : RotFrame} {qx qy u : ℤ} {wId : Nat}
    (h : evalRotSupW eps cp rf qx qy wId = some u) :
    ∃ tgt : SupTarget, resolveSupTarget eps cp wId = some tgt ∧ evalRotTargetW rf tgt qx qy = some u := by
  unfold evalRotSupW at h
  cases hT : resolveSupTarget eps cp wId with
  | none => rw [hT] at h; cases h
  | some tgt => rw [hT] at h; exact ⟨tgt, rfl, h⟩

private inductive PrevListRel : StreamCert.PrevListNat → List PrevSide → Prop
  | nil : PrevListRel .nil []
  | cons {ch sh eyu : Nat} {pvTl : StreamCert.PrevListNat} {wy : Nat} {eyVal : ℤ} {psTl : List PrevSide} :
      (eyu : ℤ) = (StreamCert.B14_2 : ℤ) + eyVal →
      PrevListRel pvTl psTl →
      PrevListRel (.cons ch sh eyu pvTl) (⟨ch, sh, wy, eyVal⟩ :: psTl)

private def psTail (ps : List PrevSide) : List PrevSide :=
  match ps with
  | [] => []
  | _ :: tl => tl

private theorem prevTail_rel {pv : StreamCert.PrevListNat} {ps : List PrevSide}
    (h : PrevListRel pv ps) :
    PrevListRel (StreamCert.prevTailNat pv) (psTail ps) := by
  cases h with
  | nil => exact .nil
  | cons _ hTl => exact hTl

private theorem stepFZ_sound
    {epsNat : StreamCert.EndPtsNat} {epsW : EndPts8} (hEps : EndPtsRel epsNat epsW)
    {cpNat : StreamCert.Pool32 StreamCert.ConeValNat} {cpW : ConePoolWide} (hCp : ConePoolRel cpNat cpW)
    {rfXNat rfYNat : StreamCert.RotFrameNat} {rfXW rfYW : RotFrame}
    (hRfX : RotFrameRel rfXNat rfXW) (hRfY : RotFrameRel rfYNat rfYW)
    {n2tu : Nat} {n2t : ℤ} (hn2t_chk : StreamCert.checkN2tNat n2tu = true)
    (hn2tu : (n2tu : ℤ) = (StreamCert.B14_2 : ℤ) + n2t)
    {fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ}
    {q0 : StreamCert.QuerySpecNat} {sc : SideChoices} (hq0 : QueryRel q0 sc.ch0)
    (wx wy : Nat) :
    let exN := StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b
    let eyN := StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b
    let exW := mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b
    let eyW := mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b
    let tx := StreamCert.resolveTargetNat epsNat cpNat wx
    let ty := StreamCert.resolveTargetNat epsNat cpNat wy
    (StreamCert.stepFZBoolNat rfXNat rfYNat tx ty n2tu exN eyN q0 = true →
      ∃ tgtX tgtY : SupTarget,
        resolveSupTarget epsW cpW wx = some tgtX ∧
        resolveSupTarget epsW cpW wy = some tgtY ∧
        stepWarpFullZeroTgtBool ⟨rfXW, rfYW, tgtX, tgtY, n2t, exW, eyW⟩ sc = true ∧
        stepWarpFullBool ⟨rfXW, exW, ⟨epsW, cpW, rfYW, n2t, eyW⟩⟩ sc 0 0 wx wy = true) ∧
    (Nat.beq (StreamCert.stepFZPsNat rfXNat rfYNat tx ty n2tu exN eyN q0) (nat_lit 0) = false →
      ∃ tgtX tgtY : SupTarget, ∃ eyVal : ℤ,
        resolveSupTarget epsW cpW wx = some tgtX ∧
        resolveSupTarget epsW cpW wy = some tgtY ∧
        stepWarpFullZeroTgt ⟨rfXW, rfYW, tgtX, tgtY, n2t, exW, eyW⟩ wy sc = some ⟨0, 0, wy, eyVal⟩ ∧
        stepWarpFull ⟨rfXW, exW, ⟨epsW, cpW, rfYW, n2t, eyW⟩⟩ sc 0 0 wx wy = some ⟨0, 0, wy, eyVal⟩ ∧
        ((StreamCert.stepFZPsNat rfXNat rfYNat tx ty n2tu exN eyN q0 : Nat) : ℤ) = (StreamCert.B14_2 : ℤ) + eyVal) := by
  dsimp only
  rcases hq0 with ⟨hq0Chk, hsc0⟩
  have hSupX := evalRotTargetNat_sound hEps hCp hRfX hq0Chk wx
  have hSupY := evalRotTargetNat_sound hEps hCp hRfY hq0Chk wy
  let exN := StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b
  let eyN := StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b
  let uX := StreamCert.evalRotTargetNat rfXNat (StreamCert.resolveTargetNat epsNat cpNat wx) q0.qxu q0.qyu q0.qsum32
  let uY := StreamCert.evalRotTargetNat rfYNat (StreamCert.resolveTargetNat epsNat cpNat wy) q0.qxu q0.qyu q0.qsum32
  constructor
  · intro hStep
    change Nat.ble (Nat.add (Nat.add (StreamCert.evalExcessZeroNat exN q0 uX)
      (Nat.sub (StreamCert.evalExcessZeroNat eyN q0 uY) (StreamCert.evalExcessZeroNat exN q0 uX))) 1) n2tu = true at hStep
    rw [nat_max_sub_trick] at hStep
    have hle := Nat.ble_eq.mp hStep
    have hbleX : Nat.ble (Nat.add (StreamCert.evalExcessZeroNat exN q0 uX) 1) n2tu = true :=
      Nat.ble_eq.mpr (by change _ + 1 ≤ n2tu; change max _ _ + 1 ≤ n2tu at hle; omega)
    have hbleY : Nat.ble (Nat.add (StreamCert.evalExcessZeroNat eyN q0 uY) 1) n2tu = true :=
      Nat.ble_eq.mpr (by change _ + 1 ≤ n2tu; change max _ _ + 1 ≤ n2tu at hle; omega)
    obtain ⟨ux, hux, hltX, _⟩ := evalExcessZeroNat_lt_sound hq0Chk hSupX hn2t_chk hn2tu hbleX
    obtain ⟨uy, huy, hltY, _⟩ := evalExcessZeroNat_lt_sound hq0Chk hSupY hn2t_chk hn2tu hbleY
    obtain ⟨tgtX, htgtX, hrotX⟩ := resolveSupTarget_of_evalRotSupW hux
    obtain ⟨tgtY, htgtY, hrotY⟩ := resolveSupTarget_of_evalRotSupW huy
    refine ⟨tgtX, tgtY, htgtX, htgtY, ?_, ?_⟩
    · unfold stepWarpFullZeroTgtBool
      rw [hsc0]; dsimp only
      rw [hrotX, hrotY]; dsimp only
      rw [hltX, hltY]; rfl
    · unfold stepWarpFullBool
      dsimp only
      have h0beq : Nat.beq 0 0 = true := rfl
      rw [h0beq]; simp only [↓reduceIte]
      rw [hsc0]; dsimp only
      rw [hux, huy]; dsimp only
      rw [hltX, hltY]; rfl
  · intro hNe0
    unfold StreamCert.stepFZPsNat at hNe0
    change Nat.beq (Bool.rec 0 (Bool.rec 0 (StreamCert.evalExcessZeroNat eyN q0 uY)
      (Nat.ble (Nat.add (StreamCert.evalExcessZeroNat eyN q0 uY) 1) n2tu))
      (Nat.ble (Nat.add (StreamCert.evalExcessZeroNat exN q0 uX) 1) n2tu)) 0 = false at hNe0
    cases hbleX : Nat.ble (Nat.add (StreamCert.evalExcessZeroNat exN q0 uX) 1) n2tu
    · rw [hbleX] at hNe0; cases hNe0
    · rw [hbleX] at hNe0; dsimp only at hNe0
      cases hbleY : Nat.ble (Nat.add (StreamCert.evalExcessZeroNat eyN q0 uY) 1) n2tu
      · rw [hbleY] at hNe0; cases hNe0
      · rw [hbleY] at hNe0; dsimp only at hNe0
        obtain ⟨ux, hux, hltX, _⟩ := evalExcessZeroNat_lt_sound hq0Chk hSupX hn2t_chk hn2tu hbleX
        obtain ⟨uy, huy, hltY, heyuEq⟩ := evalExcessZeroNat_lt_sound hq0Chk hSupY hn2t_chk hn2tu hbleY
        obtain ⟨tgtX, htgtX, hrotX⟩ := resolveSupTarget_of_evalRotSupW hux
        obtain ⟨tgtY, htgtY, hrotY⟩ := resolveSupTarget_of_evalRotSupW huy
        refine ⟨tgtX, tgtY,
          evalExcessZeroW (mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b) q0.c0Lo q0.c0Hi q0.c1Lo q0.c1Hi q0.c2Lo q0.c2Hi q0.offLo uy,
          htgtX, htgtY, ?_, ?_, ?_⟩
        · unfold stepWarpFullZeroTgt
          rw [hsc0]; dsimp only
          rw [hrotX, hrotY]; dsimp only
          rw [hltX, strictIntW_eq, hltY]; rfl
        · unfold stepWarpFull
          dsimp only
          have h0beq : Nat.beq 0 0 = true := rfl
          rw [h0beq]; simp only [↓reduceIte]
          rw [hsc0]; dsimp only
          rw [hux, huy]; dsimp only
          rw [hltX, strictIntW_eq, hltY]; rfl
        · unfold StreamCert.stepFZPsNat
          change ((Bool.rec 0 (Bool.rec 0 (StreamCert.evalExcessZeroNat eyN q0 uY)
            (Nat.ble (Nat.add (StreamCert.evalExcessZeroNat eyN q0 uY) 1) n2tu))
            (Nat.ble (Nat.add (StreamCert.evalExcessZeroNat exN q0 uX) 1) n2tu) : Nat) : ℤ) = _
          rw [hbleX]; dsimp only; rw [hbleY]; dsimp only
          exact heyuEq hNe0

private theorem stepFL_sound
    {epsNat : StreamCert.EndPtsNat} {epsW : EndPts8} (hEps : EndPtsRel epsNat epsW)
    {cpNat : StreamCert.Pool32 StreamCert.ConeValNat} {cpW : ConePoolWide} (hCp : ConePoolRel cpNat cpW)
    {rfXNat rfYNat : StreamCert.RotFrameNat} {rfXW rfYW : RotFrame}
    (hRfX : RotFrameRel rfXNat rfXW) (hRfY : RotFrameRel rfYNat rfYW)
    {n2tu : Nat} {n2t : ℤ} (hn2t_chk : StreamCert.checkN2tNat n2tu = true)
    (hn2tu : (n2tu : ℤ) = (StreamCert.B14_2 : ℤ) + n2t)
    {fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ}
    {q0 q1 q2 q3 : StreamCert.QuerySpecNat} {sc : SideChoices}
    (h0 : QueryRel q0 sc.ch0) (h1 : QueryRel q1 sc.ch1)
    (h2 : QueryRel q2 sc.ch2) (h3 : QueryRel q3 sc.ch3)
    (ch sh wx wy : Nat) :
    let exN := StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b
    let eyN := StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b
    let exW := mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b
    let eyW := mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b
    let tx := StreamCert.resolveTargetNat epsNat cpNat wx
    let ty := StreamCert.resolveTargetNat epsNat cpNat wy
    (StreamCert.stepFLBoolNat rfXNat rfYNat tx ty n2tu exN eyN ch sh q0 q1 q2 q3 = true →
      ∃ tgtX tgtY : SupTarget,
        resolveSupTarget epsW cpW wx = some tgtX ∧
        resolveSupTarget epsW cpW wy = some tgtY ∧
        stepWarpFullTgtBool ⟨rfXW, rfYW, tgtX, tgtY, n2t, exW, eyW⟩ ch sh sc = true ∧
        stepWarpFullBool ⟨rfXW, exW, ⟨epsW, cpW, rfYW, n2t, eyW⟩⟩ sc ch sh wx wy = true) ∧
    (Nat.beq (StreamCert.stepFLPsNat rfXNat rfYNat tx ty n2tu exN eyN ch sh q0 q1 q2 q3) (nat_lit 0) = false →
      ∃ tgtX tgtY : SupTarget, ∃ eyVal : ℤ,
        resolveSupTarget epsW cpW wx = some tgtX ∧
        resolveSupTarget epsW cpW wy = some tgtY ∧
        stepWarpFullTgt ⟨rfXW, rfYW, tgtX, tgtY, n2t, exW, eyW⟩ ch sh wy sc = some ⟨ch, sh, wy, eyVal⟩ ∧
        stepWarpFull ⟨rfXW, exW, ⟨epsW, cpW, rfYW, n2t, eyW⟩⟩ sc ch sh wx wy = some ⟨ch, sh, wy, eyVal⟩ ∧
        ((StreamCert.stepFLPsNat rfXNat rfYNat tx ty n2tu exN eyN ch sh q0 q1 q2 q3 : Nat) : ℤ) = (StreamCert.B14_2 : ℤ) + eyVal) := by
  dsimp only
  obtain ⟨hqChk, hscEq⟩ := sidePick_rel h0 h1 h2 h3 ch
  let q := StreamCert.sidePickNat ch q0 q1 q2 q3
  have hSupX : SupResRel (StreamCert.evalRotTargetNat rfXNat (StreamCert.resolveTargetNat epsNat cpNat wx) q.qxu q.qyu q.qsum32)
      (evalRotSupW epsW cpW rfXW q.qx19 q.qy19 wx) := evalRotTargetNat_sound hEps hCp hRfX hqChk wx
  have hSupY : SupResRel (StreamCert.evalRotTargetNat rfYNat (StreamCert.resolveTargetNat epsNat cpNat wy) q.qxu q.qyu q.qsum32)
      (evalRotSupW epsW cpW rfYW q.qx19 q.qy19 wy) := evalRotTargetNat_sound hEps hCp hRfY hqChk wy
  have hShiftLo : StreamCert.uzShiftLo = uzShiftLo := rfl
  have hShiftHi : StreamCert.uzShiftHi = uzShiftHi := rfl
  let exN := StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b
  let eyN := StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b
  let uX := StreamCert.evalRotTargetNat rfXNat (StreamCert.resolveTargetNat epsNat cpNat wx) q.qxu q.qyu q.qsum32
  let uY := StreamCert.evalRotTargetNat rfYNat (StreamCert.resolveTargetNat epsNat cpNat wy) q.qxu q.qyu q.qsum32
  let shVal := selectShiftRaw sh q.c0Lo q.c1Lo q.c2Lo
  constructor
  · intro hStep
    unfold StreamCert.stepFLBoolNat at hStep
    cases hsh0 : Nat.beq sh (nat_lit 0)
    · rw [hsh0] at hStep; dsimp only at hStep
      change Bool.rec (Nat.ble (Nat.add (Nat.add (StreamCert.evalExcessShiftNat exN (StreamCert.selectShiftNat sh q) q uX)
        (Nat.sub (StreamCert.evalExcessShiftNat eyN (StreamCert.selectShiftNat sh q) q uY)
          (StreamCert.evalExcessShiftNat exN (StreamCert.selectShiftNat sh q) q uX))) 1) n2tu)
        false (Bool.rec (StreamCert.iltJ StreamCert.uzShiftHi (StreamCert.selectShiftNat sh q)) true
          (StreamCert.iltJ (StreamCert.selectShiftNat sh q) StreamCert.uzShiftLo)) = true at hStep
      rw [selectShiftNat_eq sh q, hShiftLo, hShiftHi, iltJ_eq, iltJ_eq] at hStep
      cases hA : ilt shVal uzShiftLo
      · rw [hA] at hStep; dsimp only at hStep
        cases hB : ilt uzShiftHi shVal
        · rw [hB] at hStep; dsimp only at hStep
          rw [nat_max_sub_trick] at hStep
          have hle := Nat.ble_eq.mp hStep
          have hbleX : Nat.ble (Nat.add (StreamCert.evalExcessShiftNat exN shVal q uX) 1) n2tu = true :=
            Nat.ble_eq.mpr (by dsimp only [shVal]; change _ + 1 ≤ n2tu; change max _ _ + 1 ≤ n2tu at hle; omega)
          have hbleY : Nat.ble (Nat.add (StreamCert.evalExcessShiftNat eyN shVal q uY) 1) n2tu = true :=
            Nat.ble_eq.mpr (by dsimp only [shVal]; change _ + 1 ≤ n2tu; change max _ _ + 1 ≤ n2tu at hle; omega)
          obtain ⟨ux, hux, hltX, _⟩ := evalExcessShiftNat_lt_sound hSupX hn2t_chk hn2tu hbleX
          obtain ⟨uy, huy, hltY, _⟩ := evalExcessShiftNat_lt_sound hSupY hn2t_chk hn2tu hbleY
          obtain ⟨tgtX, htgtX, hrotX⟩ := resolveSupTarget_of_evalRotSupW hux
          obtain ⟨tgtY, htgtY, hrotY⟩ := resolveSupTarget_of_evalRotSupW huy
          refine ⟨tgtX, tgtY, htgtX, htgtY, ?_, ?_⟩
          · unfold stepWarpFullTgtBool
            rw [hsh0]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hscEq]; dsimp only
            rw [strictIntW_eq]
            change (if (ilt shVal uzShiftLo || ilt uzShiftHi shVal) then false else _) = true
            rw [hA, hB]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            rw [hrotX, hrotY]; dsimp only
            rw [hltX, hltY]; rfl
          · unfold stepWarpFullBool
            dsimp only; rw [hsh0]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hscEq]; dsimp only
            rw [strictIntW_eq]
            change (if (ilt shVal uzShiftLo || ilt uzShiftHi shVal) then false else _) = true
            rw [hA, hB]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            rw [hux, huy]; dsimp only
            rw [hltX, hltY]; rfl
        · rw [hB] at hStep; cases hStep
      · rw [hA] at hStep; cases hStep
    · rw [hsh0] at hStep; dsimp only at hStep
      change Nat.ble (Nat.add (Nat.add (StreamCert.evalExcessZeroNat exN q uX)
        (Nat.sub (StreamCert.evalExcessZeroNat eyN q uY) (StreamCert.evalExcessZeroNat exN q uX))) 1) n2tu = true at hStep
      rw [nat_max_sub_trick] at hStep
      have hle := Nat.ble_eq.mp hStep
      have hbleX : Nat.ble (Nat.add (StreamCert.evalExcessZeroNat exN q uX) 1) n2tu = true :=
        Nat.ble_eq.mpr (by change _ + 1 ≤ n2tu; change max _ _ + 1 ≤ n2tu at hle; omega)
      have hbleY : Nat.ble (Nat.add (StreamCert.evalExcessZeroNat eyN q uY) 1) n2tu = true :=
        Nat.ble_eq.mpr (by change _ + 1 ≤ n2tu; change max _ _ + 1 ≤ n2tu at hle; omega)
      obtain ⟨ux, hux, hltX, _⟩ := evalExcessZeroNat_lt_sound hqChk hSupX hn2t_chk hn2tu hbleX
      obtain ⟨uy, huy, hltY, _⟩ := evalExcessZeroNat_lt_sound hqChk hSupY hn2t_chk hn2tu hbleY
      obtain ⟨tgtX, htgtX, hrotX⟩ := resolveSupTarget_of_evalRotSupW hux
      obtain ⟨tgtY, htgtY, hrotY⟩ := resolveSupTarget_of_evalRotSupW huy
      refine ⟨tgtX, tgtY, htgtX, htgtY, ?_, ?_⟩
      · unfold stepWarpFullTgtBool
        rw [hsh0]; simp only [↓reduceIte]
        rw [sideGetB_ch0_ite, hscEq]; dsimp only
        rw [hrotX, hrotY]; dsimp only
        rw [hltX, hltY]; rfl
      · unfold stepWarpFullBool
        dsimp only; rw [hsh0]; simp only [↓reduceIte]
        rw [sideGetB_ch0_ite, hscEq]; dsimp only
        rw [hux, huy]; dsimp only
        rw [hltX, hltY]; rfl
  · intro hNe0
    unfold StreamCert.stepFLPsNat at hNe0
    cases hsh0 : Nat.beq sh (nat_lit 0)
    · try rw [hsh0] at hNe0
      dsimp only at hNe0
      change Nat.beq (Bool.rec (Bool.rec 0 (Bool.rec 0 (StreamCert.evalExcessShiftNat eyN (StreamCert.selectShiftNat sh q) q uY)
        (Nat.ble (Nat.add (StreamCert.evalExcessShiftNat eyN (StreamCert.selectShiftNat sh q) q uY) 1) n2tu))
        (Nat.ble (Nat.add (StreamCert.evalExcessShiftNat exN (StreamCert.selectShiftNat sh q) q uX) 1) n2tu)) 0
        (Bool.rec (StreamCert.iltJ StreamCert.uzShiftHi (StreamCert.selectShiftNat sh q)) true
          (StreamCert.iltJ (StreamCert.selectShiftNat sh q) StreamCert.uzShiftLo))) 0 = false at hNe0
      rw [selectShiftNat_eq sh q, hShiftLo, hShiftHi, iltJ_eq, iltJ_eq] at hNe0
      cases hA : ilt shVal uzShiftLo
      · rw [hA] at hNe0; dsimp only at hNe0
        cases hB : ilt uzShiftHi shVal
        · rw [hB] at hNe0; dsimp only at hNe0
          cases hbleX : Nat.ble (Nat.add (StreamCert.evalExcessShiftNat exN shVal q uX) 1) n2tu
          · rw [hbleX] at hNe0; cases hNe0
          · rw [hbleX] at hNe0; dsimp only at hNe0
            cases hbleY : Nat.ble (Nat.add (StreamCert.evalExcessShiftNat eyN shVal q uY) 1) n2tu
            · rw [hbleY] at hNe0; cases hNe0
            · rw [hbleY] at hNe0; dsimp only at hNe0
              obtain ⟨ux, hux, hltX, _⟩ := evalExcessShiftNat_lt_sound hSupX hn2t_chk hn2tu hbleX
              obtain ⟨uy, huy, hltY, heyuEq⟩ := evalExcessShiftNat_lt_sound hSupY hn2t_chk hn2tu hbleY
              obtain ⟨tgtX, htgtX, hrotX⟩ := resolveSupTarget_of_evalRotSupW hux
              obtain ⟨tgtY, htgtY, hrotY⟩ := resolveSupTarget_of_evalRotSupW huy
              refine ⟨tgtX, tgtY,
                evalExcessShiftW (mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b)
                  shVal q.c0Lo q.c0Hi q.c1Lo q.c1Hi q.c2Lo q.c2Hi q.offLo uy,
                htgtX, htgtY, ?_, ?_, ?_⟩
              · unfold stepWarpFullTgt
                rw [hsh0]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hscEq]; dsimp only; rw [strictIntW_eq]
                change (if (ilt shVal uzShiftLo || ilt uzShiftHi shVal) then none else _) = _
                rw [hA, hB]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                rw [hrotX, hrotY]; dsimp only
                rw [hltX, strictIntW_eq, hltY]; rfl
              · unfold stepWarpFull
                dsimp only; rw [hsh0]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hscEq]; dsimp only; rw [strictIntW_eq]
                change (if (ilt shVal uzShiftLo || ilt uzShiftHi shVal) then none else _) = _
                rw [hA, hB]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                rw [hux, huy]; dsimp only
                rw [hltX, strictIntW_eq, hltY]; rfl
              · unfold StreamCert.stepFLPsNat
                rw [hsh0]; dsimp only
                change ((Bool.rec (Bool.rec 0 (Bool.rec 0 (StreamCert.evalExcessShiftNat eyN (StreamCert.selectShiftNat sh q) q uY)
                  (Nat.ble (Nat.add (StreamCert.evalExcessShiftNat eyN (StreamCert.selectShiftNat sh q) q uY) 1) n2tu))
                  (Nat.ble (Nat.add (StreamCert.evalExcessShiftNat exN (StreamCert.selectShiftNat sh q) q uX) 1) n2tu)) 0
                  (Bool.rec (StreamCert.iltJ StreamCert.uzShiftHi (StreamCert.selectShiftNat sh q)) true
                    (StreamCert.iltJ (StreamCert.selectShiftNat sh q) StreamCert.uzShiftLo)) : Nat) : ℤ) = _
                rw [selectShiftNat_eq sh q, hShiftLo, hShiftHi, iltJ_eq, iltJ_eq, hA]
                dsimp only; rw [hB]; dsimp only; rw [hbleX]; dsimp only; rw [hbleY]; dsimp only
                exact heyuEq hNe0
        · rw [hB] at hNe0; cases hNe0
      · rw [hA] at hNe0; cases hNe0
    · try rw [hsh0] at hNe0
      dsimp only at hNe0
      change Nat.beq (Bool.rec 0 (Bool.rec 0 (StreamCert.evalExcessZeroNat eyN q uY)
        (Nat.ble (Nat.add (StreamCert.evalExcessZeroNat eyN q uY) 1) n2tu))
        (Nat.ble (Nat.add (StreamCert.evalExcessZeroNat exN q uX) 1) n2tu)) 0 = false at hNe0
      cases hbleX : Nat.ble (Nat.add (StreamCert.evalExcessZeroNat exN q uX) 1) n2tu
      · rw [hbleX] at hNe0; cases hNe0
      · rw [hbleX] at hNe0; dsimp only at hNe0
        cases hbleY : Nat.ble (Nat.add (StreamCert.evalExcessZeroNat eyN q uY) 1) n2tu
        · rw [hbleY] at hNe0; cases hNe0
        · rw [hbleY] at hNe0; dsimp only at hNe0
          obtain ⟨ux, hux, hltX, _⟩ := evalExcessZeroNat_lt_sound hqChk hSupX hn2t_chk hn2tu hbleX
          obtain ⟨uy, huy, hltY, heyuEq⟩ := evalExcessZeroNat_lt_sound hqChk hSupY hn2t_chk hn2tu hbleY
          obtain ⟨tgtX, htgtX, hrotX⟩ := resolveSupTarget_of_evalRotSupW hux
          obtain ⟨tgtY, htgtY, hrotY⟩ := resolveSupTarget_of_evalRotSupW huy
          have hshEq0 : sh = 0 := Nat.eq_of_beq_eq_true hsh0
          refine ⟨tgtX, tgtY,
            evalExcessZeroW (mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b) q.c0Lo q.c0Hi q.c1Lo q.c1Hi q.c2Lo q.c2Hi q.offLo uy,
            htgtX, htgtY, ?_, ?_, ?_⟩
          · unfold stepWarpFullTgt
            rw [hsh0]; simp only [↓reduceIte]
            rw [sideGetB_ch0_ite, hscEq]; dsimp only
            rw [hrotX, hrotY]; dsimp only
            rw [hltX, strictIntW_eq, hltY]; simp [hshEq0]; rfl
          · unfold stepWarpFull
            dsimp only; rw [hsh0]; simp only [↓reduceIte]
            rw [sideGetB_ch0_ite, hscEq]; dsimp only
            rw [hux, huy]; dsimp only
            rw [hltX, strictIntW_eq, hltY]; simp [hshEq0]; rfl
          · unfold StreamCert.stepFLPsNat
            rw [hsh0]; dsimp only
            change ((Bool.rec 0 (Bool.rec 0 (StreamCert.evalExcessZeroNat eyN q uY)
              (Nat.ble (Nat.add (StreamCert.evalExcessZeroNat eyN q uY) 1) n2tu))
              (Nat.ble (Nat.add (StreamCert.evalExcessZeroNat exN q uX) 1) n2tu) : Nat) : ℤ) = _
            rw [hbleX]; dsimp only; rw [hbleY]; dsimp only
            exact heyuEq hNe0

private theorem stepSY_sound
    {epsNat : StreamCert.EndPtsNat} {epsW : EndPts8} (hEps : EndPtsRel epsNat epsW)
    {cpNat : StreamCert.Pool32 StreamCert.ConeValNat} {cpW : ConePoolWide} (hCp : ConePoolRel cpNat cpW)
    {rfYNat : StreamCert.RotFrameNat} {rfYW : RotFrame} (hRfY : RotFrameRel rfYNat rfYW)
    {n2tu : Nat} {n2t : ℤ} (hn2t_chk : StreamCert.checkN2tNat n2tu = true)
    (hn2tu : (n2tu : ℤ) = (StreamCert.B14_2 : ℤ) + n2t)
    {fy0a fy0b fy1a fy1b fy2a fy2b : ℤ}
    {q0 q1 q2 q3 : StreamCert.QuerySpecNat} {sc : SideChoices}
    (h0 : QueryRel q0 sc.ch0) (h1 : QueryRel q1 sc.ch1)
    (h2 : QueryRel q2 sc.ch2) (h3 : QueryRel q3 sc.ch3)
    {pch psh peyu pwy : Nat} {prevEy : ℤ}
    (hpeyu : (peyu : ℤ) = (StreamCert.B14_2 : ℤ) + prevEy)
    (wy : Nat) :
    let eyN := StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b
    let eyW := mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b
    let ty := StreamCert.resolveTargetNat epsNat cpNat wy
    (StreamCert.stepSYBoolNat rfYNat ty n2tu eyN q0 q1 q2 q3 pch psh peyu = true →
      ∃ tgtY : SupTarget,
        resolveSupTarget epsW cpW wy = some tgtY ∧
        stepWarpSameYTgtBool ⟨rfYW, tgtY, n2t, eyW⟩ sc ⟨pch, psh, pwy, prevEy⟩ = true ∧
        stepWarpSameYBool ⟨epsW, cpW, rfYW, n2t, eyW⟩ sc wy ⟨pch, psh, pwy, prevEy⟩ = true) ∧
    (Nat.beq (StreamCert.stepSYPsNat rfYNat ty n2tu eyN q0 q1 q2 q3 pch psh peyu) (nat_lit 0) = false →
      ∃ tgtY : SupTarget, ∃ eyVal : ℤ,
        resolveSupTarget epsW cpW wy = some tgtY ∧
        stepWarpSameYTgt ⟨rfYW, tgtY, n2t, eyW⟩ wy sc ⟨pch, psh, pwy, prevEy⟩ = some ⟨pch, psh, wy, eyVal⟩ ∧
        stepWarpSameY ⟨epsW, cpW, rfYW, n2t, eyW⟩ sc wy ⟨pch, psh, pwy, prevEy⟩ = some ⟨pch, psh, wy, eyVal⟩ ∧
        ((StreamCert.stepSYPsNat rfYNat ty n2tu eyN q0 q1 q2 q3 pch psh peyu : Nat) : ℤ) = (StreamCert.B14_2 : ℤ) + eyVal) := by
  dsimp only
  obtain ⟨hqChk, hscEq⟩ := sidePick_rel h0 h1 h2 h3 pch
  let q := StreamCert.sidePickNat pch q0 q1 q2 q3
  have hSupY : SupResRel (StreamCert.evalRotTargetNat rfYNat (StreamCert.resolveTargetNat epsNat cpNat wy) q.qxu q.qyu q.qsum32)
      (evalRotSupW epsW cpW rfYW q.qx19 q.qy19 wy) := evalRotTargetNat_sound hEps hCp hRfY hqChk wy
  let eyN := StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b
  let uY := StreamCert.evalRotTargetNat rfYNat (StreamCert.resolveTargetNat epsNat cpNat wy) q.qxu q.qyu q.qsum32
  constructor
  · intro hStep
    unfold StreamCert.stepSYBoolNat at hStep
    cases hprevBle : Nat.ble (Nat.add peyu (nat_lit 1)) n2tu
    · rw [hprevBle] at hStep; cases hStep
    · rw [hprevBle] at hStep; dsimp only at hStep
      have hprevLt : ilt prevEy n2t = true := by
        have := Nat.ble_eq.mp hprevBle
        rw [ilt_iff]; change peyu + 1 ≤ n2tu at this; omega
      cases hsh0 : Nat.beq psh (nat_lit 0)
      · rw [hsh0] at hStep; dsimp only at hStep
        change Nat.ble (Nat.add (StreamCert.evalExcessShiftNat eyN (StreamCert.selectShiftNat psh q) q uY) 1) n2tu = true at hStep
        rw [selectShiftNat_eq psh q] at hStep
        obtain ⟨uy, huy, hltY, _⟩ := evalExcessShiftNat_lt_sound hSupY hn2t_chk hn2tu hStep
        obtain ⟨tgtY, htgtY, hrotY⟩ := resolveSupTarget_of_evalRotSupW huy
        have hTgt : stepWarpSameYTgtBool ⟨rfYW, tgtY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ sc ⟨pch, psh, pwy, prevEy⟩ = true := by
          unfold stepWarpSameYTgtBool
          dsimp only; rw [hprevLt, Bool.true_and, hsh0]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hscEq]; dsimp only; rw [strictIntW_eq, hrotY]; dsimp only
          exact hltY
        refine ⟨tgtY, htgtY, hTgt, ?_⟩
        unfold stepWarpSameYBool; dsimp only; rw [htgtY]; exact hTgt
      · rw [hsh0] at hStep; dsimp only at hStep
        change Nat.ble (Nat.add (StreamCert.evalExcessZeroNat eyN q uY) 1) n2tu = true at hStep
        obtain ⟨uy, huy, hltY, _⟩ := evalExcessZeroNat_lt_sound hqChk hSupY hn2t_chk hn2tu hStep
        obtain ⟨tgtY, htgtY, hrotY⟩ := resolveSupTarget_of_evalRotSupW huy
        have hTgt : stepWarpSameYTgtBool ⟨rfYW, tgtY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ sc ⟨pch, psh, pwy, prevEy⟩ = true := by
          unfold stepWarpSameYTgtBool
          dsimp only; rw [hprevLt, Bool.true_and, hsh0]; simp only [↓reduceIte]
          rw [sideGetB_ch0_ite, hscEq]; dsimp only; rw [hrotY]; dsimp only
          exact hltY
        refine ⟨tgtY, htgtY, hTgt, ?_⟩
        unfold stepWarpSameYBool; dsimp only; rw [htgtY]; exact hTgt
  · intro hNe0
    unfold StreamCert.stepSYPsNat at hNe0
    cases hprevBle : Nat.ble (Nat.add peyu (nat_lit 1)) n2tu
    · try rw [hprevBle] at hNe0
      cases hNe0
    · try rw [hprevBle] at hNe0
      dsimp only at hNe0
      have hprevLt : ilt prevEy n2t = true := by
        have := Nat.ble_eq.mp hprevBle
        rw [ilt_iff]; change peyu + 1 ≤ n2tu at this; omega
      cases hsh0 : Nat.beq psh (nat_lit 0)
      · try rw [hsh0] at hNe0
        dsimp only at hNe0
        change Nat.beq (Bool.rec 0 (StreamCert.evalExcessShiftNat eyN (StreamCert.selectShiftNat psh q) q uY)
          (Nat.ble (Nat.add (StreamCert.evalExcessShiftNat eyN (StreamCert.selectShiftNat psh q) q uY) 1) n2tu)) 0 = false at hNe0
        rw [selectShiftNat_eq psh q] at hNe0
        cases hbleY : Nat.ble (Nat.add (StreamCert.evalExcessShiftNat eyN (selectShiftRaw psh q.c0Lo q.c1Lo q.c2Lo) q uY) 1) n2tu
        · rw [hbleY] at hNe0; cases hNe0
        · rw [hbleY] at hNe0; dsimp only at hNe0
          obtain ⟨uy, huy, hltY, heyuEq⟩ := evalExcessShiftNat_lt_sound hSupY hn2t_chk hn2tu hbleY
          obtain ⟨tgtY, htgtY, hrotY⟩ := resolveSupTarget_of_evalRotSupW huy
          have hTgt : stepWarpSameYTgt ⟨rfYW, tgtY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ wy sc ⟨pch, psh, pwy, prevEy⟩ =
              some ⟨pch, psh, wy, evalExcessShiftW (mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b) (selectShiftRaw psh q.c0Lo q.c1Lo q.c2Lo) q.c0Lo q.c0Hi q.c1Lo q.c1Hi q.c2Lo q.c2Hi q.offLo uy⟩ := by
            unfold stepWarpSameYTgt
            dsimp only; rw [hprevLt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [hsh0]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hscEq]; dsimp only; rw [strictIntW_eq, hrotY]; dsimp only
            rw [strictIntW_eq, hltY]; rfl
          refine ⟨tgtY, _, htgtY, hTgt, ?_, ?_⟩
          · unfold stepWarpSameY; dsimp only; rw [htgtY]; exact hTgt
          · unfold StreamCert.stepSYPsNat
            rw [hprevBle]; dsimp only; rw [hsh0]; dsimp only
            change ((Bool.rec 0 (StreamCert.evalExcessShiftNat eyN (StreamCert.selectShiftNat psh q) q uY)
              (Nat.ble (Nat.add (StreamCert.evalExcessShiftNat eyN (StreamCert.selectShiftNat psh q) q uY) 1) n2tu) : Nat) : ℤ) = _
            rw [selectShiftNat_eq psh q, hbleY]; dsimp only
            exact heyuEq hNe0
      · try rw [hsh0] at hNe0
        dsimp only at hNe0
        change Nat.beq (Bool.rec 0 (StreamCert.evalExcessZeroNat eyN q uY)
          (Nat.ble (Nat.add (StreamCert.evalExcessZeroNat eyN q uY) 1) n2tu)) 0 = false at hNe0
        cases hbleY : Nat.ble (Nat.add (StreamCert.evalExcessZeroNat eyN q uY) 1) n2tu
        · rw [hbleY] at hNe0; cases hNe0
        · rw [hbleY] at hNe0; dsimp only at hNe0
          obtain ⟨uy, huy, hltY, heyuEq⟩ := evalExcessZeroNat_lt_sound hqChk hSupY hn2t_chk hn2tu hbleY
          obtain ⟨tgtY, htgtY, hrotY⟩ := resolveSupTarget_of_evalRotSupW huy
          have hshEq0 : psh = 0 := Nat.eq_of_beq_eq_true hsh0
          have hTgt : stepWarpSameYTgt ⟨rfYW, tgtY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ wy sc ⟨pch, psh, pwy, prevEy⟩ =
              some ⟨pch, psh, wy, evalExcessZeroW (mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b) q.c0Lo q.c0Hi q.c1Lo q.c1Hi q.c2Lo q.c2Hi q.offLo uy⟩ := by
            unfold stepWarpSameYTgt
            dsimp only; rw [hprevLt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [hsh0]; simp only [↓reduceIte]
            rw [sideGetB_ch0_ite, hscEq]; dsimp only; rw [hrotY]; dsimp only
            rw [strictIntW_eq, hltY]; simp [hshEq0]; rfl
          refine ⟨tgtY, _, htgtY, hTgt, ?_, ?_⟩
          · unfold stepWarpSameY; dsimp only; rw [htgtY]; exact hTgt
          · unfold StreamCert.stepSYPsNat
            rw [hprevBle]; dsimp only; rw [hsh0]; dsimp only
            change ((Bool.rec 0 (StreamCert.evalExcessZeroNat eyN q uY)
              (Nat.ble (Nat.add (StreamCert.evalExcessZeroNat eyN q uY) 1) n2tu) : Nat) : ℤ) = _
            rw [hbleY]; dsimp only
            exact heyuEq hNe0

private theorem resolveTarget_beq_ite (epsNat : StreamCert.EndPtsNat)
    (cpNat : StreamCert.Pool32 StreamCert.ConeValNat) (wx wy : Nat) :
    Bool.rec (StreamCert.resolveTargetNat epsNat cpNat wy)
      (StreamCert.resolveTargetNat epsNat cpNat wx) (Nat.beq wx wy) =
    StreamCert.resolveTargetNat epsNat cpNat wy := by
  rw [bool_rec_ite]
  cases h : Nat.beq wx wy
  · rfl
  · rw [Nat.eq_of_beq_eq_true h]; simp

private theorem verifyJSideBoolNoPv_fz1 (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (wx wy : Nat) (tl : StreamCert.JSide) (q0 q1 q2 q3 : StreamCert.QuerySpecNat) (sdTl : StreamCert.SideDeckNat) :
    StreamCert.verifyJSideBoolNoPv eps cp rfX rfY n2tu ex ey (.fz1 wx wy tl) (.cons q0 q1 q2 q3 sdTl) =
    Bool.rec false (StreamCert.verifyJSideBoolNoPv eps cp rfX rfY n2tu ex ey tl sdTl)
      (StreamCert.stepFZBoolNat rfX rfY (StreamCert.resolveTargetNat eps cp wx)
        (Bool.rec (StreamCert.resolveTargetNat eps cp wy) (StreamCert.resolveTargetNat eps cp wx) (Nat.beq wx wy)) n2tu ex ey q0) := rfl

private theorem verifyJSideBoolNoPv_fl1 (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (ch sh wx wy : Nat) (tl : StreamCert.JSide) (q0 q1 q2 q3 : StreamCert.QuerySpecNat) (sdTl : StreamCert.SideDeckNat) :
    StreamCert.verifyJSideBoolNoPv eps cp rfX rfY n2tu ex ey (.fl1 ch sh wx wy tl) (.cons q0 q1 q2 q3 sdTl) =
    Bool.rec false (StreamCert.verifyJSideBoolNoPv eps cp rfX rfY n2tu ex ey tl sdTl)
      (StreamCert.stepFLBoolNat rfX rfY (StreamCert.resolveTargetNat eps cp wx)
        (Bool.rec (StreamCert.resolveTargetNat eps cp wy) (StreamCert.resolveTargetNat eps cp wx) (Nat.beq wx wy)) n2tu ex ey ch sh q0 q1 q2 q3) := rfl

private theorem verifyJSideBoolNoPv_fz (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (cnt wx wy : Nat) (tl : StreamCert.JSide) (sd : StreamCert.SideDeckNat) :
    StreamCert.verifyJSideBoolNoPv eps cp rfX rfY n2tu ex ey (.fz cnt wx wy tl) sd =
    Nat.rec (motive := fun _ => StreamCert.SideDeckNat → Bool)
      (StreamCert.verifyJSideBoolNoPv eps cp rfX rfY n2tu ex ey tl)
      (StreamCert.fzLoopBNoPvStep rfX rfY (StreamCert.resolveTargetNat eps cp wx)
        (Bool.rec (StreamCert.resolveTargetNat eps cp wy) (StreamCert.resolveTargetNat eps cp wx) (Nat.beq wx wy)) n2tu ex ey) cnt sd := rfl

private theorem verifyJSideBoolNoPv_fl (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (cnt ch sh wx wy : Nat) (tl : StreamCert.JSide) (sd : StreamCert.SideDeckNat) :
    StreamCert.verifyJSideBoolNoPv eps cp rfX rfY n2tu ex ey (.fl cnt ch sh wx wy tl) sd =
    Nat.rec (motive := fun _ => StreamCert.SideDeckNat → Bool)
      (StreamCert.verifyJSideBoolNoPv eps cp rfX rfY n2tu ex ey tl)
      (StreamCert.flLoopBNoPvStep rfX rfY (StreamCert.resolveTargetNat eps cp wx)
        (Bool.rec (StreamCert.resolveTargetNat eps cp wy) (StreamCert.resolveTargetNat eps cp wx) (Nat.beq wx wy)) n2tu ex ey ch sh) cnt sd := rfl

private theorem verifyJSideBoolNat_fz1 (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (wx wy : Nat) (tl : StreamCert.JSide) (q0 q1 q2 q3 : StreamCert.QuerySpecNat) (sdTl : StreamCert.SideDeckNat) (pv : StreamCert.PrevListNat) :
    StreamCert.verifyJSideBoolNat eps cp rfX rfY n2tu ex ey (.fz1 wx wy tl) (.cons q0 q1 q2 q3 sdTl) pv =
    Bool.rec false (StreamCert.verifyJSideBoolNat eps cp rfX rfY n2tu ex ey tl sdTl (StreamCert.prevTailNat pv))
      (StreamCert.stepFZBoolNat rfX rfY (StreamCert.resolveTargetNat eps cp wx)
        (Bool.rec (StreamCert.resolveTargetNat eps cp wy) (StreamCert.resolveTargetNat eps cp wx) (Nat.beq wx wy)) n2tu ex ey q0) := rfl

private theorem verifyJSideBoolNat_fl1 (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (ch sh wx wy : Nat) (tl : StreamCert.JSide) (q0 q1 q2 q3 : StreamCert.QuerySpecNat) (sdTl : StreamCert.SideDeckNat) (pv : StreamCert.PrevListNat) :
    StreamCert.verifyJSideBoolNat eps cp rfX rfY n2tu ex ey (.fl1 ch sh wx wy tl) (.cons q0 q1 q2 q3 sdTl) pv =
    Bool.rec false (StreamCert.verifyJSideBoolNat eps cp rfX rfY n2tu ex ey tl sdTl (StreamCert.prevTailNat pv))
      (StreamCert.stepFLBoolNat rfX rfY (StreamCert.resolveTargetNat eps cp wx)
        (Bool.rec (StreamCert.resolveTargetNat eps cp wy) (StreamCert.resolveTargetNat eps cp wx) (Nat.beq wx wy)) n2tu ex ey ch sh q0 q1 q2 q3) := rfl

private theorem verifyJSideBoolNat_sy1 (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (wy : Nat) (tl : StreamCert.JSide) (q0 q1 q2 q3 : StreamCert.QuerySpecNat) (sdTl : StreamCert.SideDeckNat)
    (pch psh peyu : Nat) (pvTl : StreamCert.PrevListNat) :
    StreamCert.verifyJSideBoolNat eps cp rfX rfY n2tu ex ey (.sy1 wy tl) (.cons q0 q1 q2 q3 sdTl) (.cons pch psh peyu pvTl) =
    Bool.rec false (StreamCert.verifyJSideBoolNat eps cp rfX rfY n2tu ex ey tl sdTl pvTl)
      (StreamCert.stepSYBoolNat rfY (StreamCert.resolveTargetNat eps cp wy) n2tu ey q0 q1 q2 q3 pch psh peyu) := rfl

private theorem verifyJSideBoolNat_fz (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (cnt wx wy : Nat) (tl : StreamCert.JSide) (sd : StreamCert.SideDeckNat) (pv : StreamCert.PrevListNat) :
    StreamCert.verifyJSideBoolNat eps cp rfX rfY n2tu ex ey (.fz cnt wx wy tl) sd pv =
    Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Bool)
      (StreamCert.verifyJSideBoolNat eps cp rfX rfY n2tu ex ey tl)
      (StreamCert.fzLoopBStep rfX rfY (StreamCert.resolveTargetNat eps cp wx)
        (Bool.rec (StreamCert.resolveTargetNat eps cp wy) (StreamCert.resolveTargetNat eps cp wx) (Nat.beq wx wy)) n2tu ex ey) cnt sd pv := rfl

private theorem verifyJSideBoolNat_fl (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (cnt ch sh wx wy : Nat) (tl : StreamCert.JSide) (sd : StreamCert.SideDeckNat) (pv : StreamCert.PrevListNat) :
    StreamCert.verifyJSideBoolNat eps cp rfX rfY n2tu ex ey (.fl cnt ch sh wx wy tl) sd pv =
    Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Bool)
      (StreamCert.verifyJSideBoolNat eps cp rfX rfY n2tu ex ey tl)
      (StreamCert.flLoopBStep rfX rfY (StreamCert.resolveTargetNat eps cp wx)
        (Bool.rec (StreamCert.resolveTargetNat eps cp wy) (StreamCert.resolveTargetNat eps cp wx) (Nat.beq wx wy)) n2tu ex ey ch sh) cnt sd pv := rfl

private theorem verifyJSideBoolNat_sy (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (cnt wy : Nat) (tl : StreamCert.JSide) (sd : StreamCert.SideDeckNat) (pv : StreamCert.PrevListNat) :
    StreamCert.verifyJSideBoolNat eps cp rfX rfY n2tu ex ey (.sy cnt wy tl) sd pv =
    Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Bool)
      (StreamCert.verifyJSideBoolNat eps cp rfX rfY n2tu ex ey tl)
      (StreamCert.syLoopBStep rfY (StreamCert.resolveTargetNat eps cp wy) n2tu ey) cnt sd pv := rfl

private theorem verifyJSidePsNat_fz1 (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (wx wy : Nat) (tl : StreamCert.JSide) (q0 q1 q2 q3 : StreamCert.QuerySpecNat) (sdTl : StreamCert.SideDeckNat) (pv : StreamCert.PrevListNat) :
    StreamCert.verifyJSidePsNat eps cp rfX rfY n2tu ex ey (.fz1 wx wy tl) (.cons q0 q1 q2 q3 sdTl) pv =
    let tx := StreamCert.resolveTargetNat eps cp wx
    let ty : StreamCert.SupTargetNat := Bool.rec (StreamCert.resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
    let eyu := StreamCert.stepFZPsNat rfX rfY tx ty n2tu ex ey q0
    Bool.rec
      (Option.casesOn (StreamCert.verifyJSidePsNat eps cp rfX rfY n2tu ex ey tl sdTl (StreamCert.prevTailNat pv)) none
        fun rest => some (.cons (nat_lit 0) (nat_lit 0) eyu rest))
      none (Nat.beq eyu (nat_lit 0)) := rfl

private theorem verifyJSidePsNat_fl1 (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (ch sh wx wy : Nat) (tl : StreamCert.JSide) (q0 q1 q2 q3 : StreamCert.QuerySpecNat) (sdTl : StreamCert.SideDeckNat) (pv : StreamCert.PrevListNat) :
    StreamCert.verifyJSidePsNat eps cp rfX rfY n2tu ex ey (.fl1 ch sh wx wy tl) (.cons q0 q1 q2 q3 sdTl) pv =
    let tx := StreamCert.resolveTargetNat eps cp wx
    let ty : StreamCert.SupTargetNat := Bool.rec (StreamCert.resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
    let eyu := StreamCert.stepFLPsNat rfX rfY tx ty n2tu ex ey ch sh q0 q1 q2 q3
    Bool.rec
      (Option.casesOn (StreamCert.verifyJSidePsNat eps cp rfX rfY n2tu ex ey tl sdTl (StreamCert.prevTailNat pv)) none
        fun rest => some (.cons ch sh eyu rest))
      none (Nat.beq eyu (nat_lit 0)) := rfl

private theorem verifyJSidePsNat_sy1 (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (wy : Nat) (tl : StreamCert.JSide) (q0 q1 q2 q3 : StreamCert.QuerySpecNat) (sdTl : StreamCert.SideDeckNat)
    (pch psh peyu : Nat) (pvTl : StreamCert.PrevListNat) :
    StreamCert.verifyJSidePsNat eps cp rfX rfY n2tu ex ey (.sy1 wy tl) (.cons q0 q1 q2 q3 sdTl) (.cons pch psh peyu pvTl) =
    let eyu := StreamCert.stepSYPsNat rfY (StreamCert.resolveTargetNat eps cp wy) n2tu ey q0 q1 q2 q3 pch psh peyu
    Bool.rec
      (Option.casesOn (StreamCert.verifyJSidePsNat eps cp rfX rfY n2tu ex ey tl sdTl pvTl) none
        fun rest => some (.cons pch psh eyu rest))
      none (Nat.beq eyu (nat_lit 0)) := rfl

private theorem verifyJSidePsNat_fz (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (cnt wx wy : Nat) (tl : StreamCert.JSide) (sd : StreamCert.SideDeckNat) (pv : StreamCert.PrevListNat) :
    StreamCert.verifyJSidePsNat eps cp rfX rfY n2tu ex ey (.fz cnt wx wy tl) sd pv =
    Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Option StreamCert.PrevListNat)
      (StreamCert.verifyJSidePsNat eps cp rfX rfY n2tu ex ey tl)
      (StreamCert.fzLoopPStep rfX rfY (StreamCert.resolveTargetNat eps cp wx)
        (Bool.rec (StreamCert.resolveTargetNat eps cp wy) (StreamCert.resolveTargetNat eps cp wx) (Nat.beq wx wy)) n2tu ex ey) cnt sd pv := rfl

private theorem verifyJSidePsNat_fl (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (cnt ch sh wx wy : Nat) (tl : StreamCert.JSide) (sd : StreamCert.SideDeckNat) (pv : StreamCert.PrevListNat) :
    StreamCert.verifyJSidePsNat eps cp rfX rfY n2tu ex ey (.fl cnt ch sh wx wy tl) sd pv =
    Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Option StreamCert.PrevListNat)
      (StreamCert.verifyJSidePsNat eps cp rfX rfY n2tu ex ey tl)
      (StreamCert.flLoopPStep rfX rfY (StreamCert.resolveTargetNat eps cp wx)
        (Bool.rec (StreamCert.resolveTargetNat eps cp wy) (StreamCert.resolveTargetNat eps cp wx) (Nat.beq wx wy)) n2tu ex ey ch sh) cnt sd pv := rfl

private theorem verifyJSidePsNat_sy (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat)
    (cnt wy : Nat) (tl : StreamCert.JSide) (sd : StreamCert.SideDeckNat) (pv : StreamCert.PrevListNat) :
    StreamCert.verifyJSidePsNat eps cp rfX rfY n2tu ex ey (.sy cnt wy tl) sd pv =
    Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Option StreamCert.PrevListNat)
      (StreamCert.verifyJSidePsNat eps cp rfX rfY n2tu ex ey tl)
      (StreamCert.syLoopPStep rfY (StreamCert.resolveTargetNat eps cp wy) n2tu ey) cnt sd pv := rfl

private theorem verifyJSideBoolNoPv_eq_BoolNat
    (eps : StreamCert.EndPtsNat) (cp : StreamCert.Pool32 StreamCert.ConeValNat)
    (rfX rfY : StreamCert.RotFrameNat) (n2tu : Nat) (ex ey : StreamCert.ExcessEnvNat) :
    ∀ (sides : StreamCert.JSide) (sd : StreamCert.SideDeckNat),
      StreamCert.verifyJSideBoolNoPv eps cp rfX rfY n2tu ex ey sides sd = true →
      StreamCert.verifyJSideBoolNat eps cp rfX rfY n2tu ex ey sides sd .nil = true
  | .nil, _, h => h
  | .fz1 _ _ _, .nil, h => by cases h
  | .fz1 wx wy tl, .cons q0 q1 q2 q3 sdTl, h => by
    rw [verifyJSideBoolNoPv_fz1] at h
    rw [verifyJSideBoolNat_fz1]
    cases hS : StreamCert.stepFZBoolNat rfX rfY (StreamCert.resolveTargetNat eps cp wx)
      (Bool.rec (StreamCert.resolveTargetNat eps cp wy) (StreamCert.resolveTargetNat eps cp wx) (Nat.beq wx wy)) n2tu ex ey q0
    · rw [hS] at h; cases h
    · rw [hS] at h; exact verifyJSideBoolNoPv_eq_BoolNat eps cp rfX rfY n2tu ex ey tl sdTl h
  | .fl1 _ _ _ _ _, .nil, h => by cases h
  | .fl1 ch sh wx wy tl, .cons q0 q1 q2 q3 sdTl, h => by
    rw [verifyJSideBoolNoPv_fl1] at h
    rw [verifyJSideBoolNat_fl1]
    cases hS : StreamCert.stepFLBoolNat rfX rfY (StreamCert.resolveTargetNat eps cp wx)
      (Bool.rec (StreamCert.resolveTargetNat eps cp wy) (StreamCert.resolveTargetNat eps cp wx) (Nat.beq wx wy)) n2tu ex ey ch sh q0 q1 q2 q3
    · rw [hS] at h; cases h
    · rw [hS] at h; exact verifyJSideBoolNoPv_eq_BoolNat eps cp rfX rfY n2tu ex ey tl sdTl h
  | .sy1 _ _, _, h => by cases h
  | .fz cnt wx wy tl, sd, h => by
    rw [verifyJSideBoolNoPv_fz] at h
    rw [verifyJSideBoolNat_fz]
    let tx := StreamCert.resolveTargetNat eps cp wx
    let ty : StreamCert.SupTargetNat := Bool.rec (StreamCert.resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
    have hLoop : ∀ (c : Nat) (s : StreamCert.SideDeckNat) (pv : StreamCert.PrevListNat),
        pv = .nil →
        Nat.rec (motive := fun _ => StreamCert.SideDeckNat → Bool)
          (StreamCert.verifyJSideBoolNoPv eps cp rfX rfY n2tu ex ey tl)
          (StreamCert.fzLoopBNoPvStep rfX rfY tx ty n2tu ex ey) c s = true →
        Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Bool)
          (StreamCert.verifyJSideBoolNat eps cp rfX rfY n2tu ex ey tl)
          (StreamCert.fzLoopBStep rfX rfY tx ty n2tu ex ey) c s pv = true := by
      intro c; induction c with
      | zero =>
        intro s pv hpv h0; subst hpv
        exact verifyJSideBoolNoPv_eq_BoolNat eps cp rfX rfY n2tu ex ey tl s h0
      | succ k ih =>
        intro s pv hpv hk; subst hpv
        cases s with
        | nil => cases hk
        | cons q0 q1 q2 q3 sTl =>
          dsimp only [StreamCert.fzLoopBNoPvStep, StreamCert.fzLoopBStep] at hk ⊢
          cases hS : StreamCert.stepFZBoolNat rfX rfY tx ty n2tu ex ey q0
          · rw [hS] at hk; cases hk
          · rw [hS] at hk; exact ih sTl .nil rfl hk
    exact hLoop cnt sd .nil rfl h
  | .fl cnt ch sh wx wy tl, sd, h => by
    rw [verifyJSideBoolNoPv_fl] at h
    rw [verifyJSideBoolNat_fl]
    let tx := StreamCert.resolveTargetNat eps cp wx
    let ty : StreamCert.SupTargetNat := Bool.rec (StreamCert.resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
    have hLoop : ∀ (c : Nat) (s : StreamCert.SideDeckNat) (pv : StreamCert.PrevListNat),
        pv = .nil →
        Nat.rec (motive := fun _ => StreamCert.SideDeckNat → Bool)
          (StreamCert.verifyJSideBoolNoPv eps cp rfX rfY n2tu ex ey tl)
          (StreamCert.flLoopBNoPvStep rfX rfY tx ty n2tu ex ey ch sh) c s = true →
        Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Bool)
          (StreamCert.verifyJSideBoolNat eps cp rfX rfY n2tu ex ey tl)
          (StreamCert.flLoopBStep rfX rfY tx ty n2tu ex ey ch sh) c s pv = true := by
      intro c; induction c with
      | zero =>
        intro s pv hpv h0; subst hpv
        exact verifyJSideBoolNoPv_eq_BoolNat eps cp rfX rfY n2tu ex ey tl s h0
      | succ k ih =>
        intro s pv hpv hk; subst hpv
        cases s with
        | nil => cases hk
        | cons q0 q1 q2 q3 sTl =>
          dsimp only [StreamCert.flLoopBNoPvStep, StreamCert.flLoopBStep] at hk ⊢
          cases hS : StreamCert.stepFLBoolNat rfX rfY tx ty n2tu ex ey ch sh q0 q1 q2 q3
          · rw [hS] at hk; cases hk
          · rw [hS] at hk; exact ih sTl .nil rfl hk
    exact hLoop cnt sd .nil rfl h
  | .sy _ _ _, _, h => by cases h

private theorem verifyJSideBoolNat_sound
    {epsNat : StreamCert.EndPtsNat} {epsW : EndPts8} (hEps : EndPtsRel epsNat epsW)
    {cpNat : StreamCert.Pool32 StreamCert.ConeValNat} {cpW : ConePoolWide} (hCp : ConePoolRel cpNat cpW)
    {rfXNat rfYNat : StreamCert.RotFrameNat} {rfXW rfYW : RotFrame}
    (hRfX : RotFrameRel rfXNat rfXW) (hRfY : RotFrameRel rfYNat rfYW)
    {n2tu : Nat} {n2t : ℤ} (hn2t_chk : StreamCert.checkN2tNat n2tu = true)
    (hn2tu : (n2tu : ℤ) = (StreamCert.B14_2 : ℤ) + n2t)
    {fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ} :
    ∀ (sides : StreamCert.JSide) (sd : StreamCert.SideDeckNat) (st : List SideChoices)
      (pv : StreamCert.PrevListNat) (ps : List PrevSide),
      SideDeckRel sd st → PrevListRel pv ps →
      StreamCert.verifyJSideBoolNat epsNat cpNat rfXNat rfYNat n2tu
        (StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b)
        (StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b) sides sd pv = true →
      verifyWarpSidesBool ⟨rfXW, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
        ⟨epsW, cpW, rfYW, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩
        (jSideToBlitz sides) st ps = true
  | .nil, _, _, _, _, .nil, _, _ => rfl
  | .nil, _, _, _, _, .cons _ _ _ _ _, _, h => by cases h
  | .fz1 _ _ _, _, _, _, _, .nil, _, h => by cases h
  | .fz1 wx wy tl, _, _, pv, ps, @SideDeckRel.cons q0 q1 q2 q3 sdTl sc scTl hq0 hq1 hq2 hq3 hSdTl, hPv, h => by
    rw [verifyJSideBoolNat_fz1, resolveTarget_beq_ite] at h
    dsimp only [jSideToBlitz, verifyWarpSidesBool]
    cases hS : StreamCert.stepFZBoolNat rfXNat rfYNat (StreamCert.resolveTargetNat epsNat cpNat wx)
      (StreamCert.resolveTargetNat epsNat cpNat wy) n2tu _ _ q0
    · rw [hS] at h; cases h
    · rw [hS] at h; dsimp only at h
      obtain ⟨_, _, _, _, _, hFull⟩ := (stepFZ_sound hEps hCp hRfX hRfY hn2t_chk hn2tu hq0 wx wy).1 hS
      have hRest := verifyJSideBoolNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl sdTl scTl
        (StreamCert.prevTailNat pv) (psTail ps) hSdTl (prevTail_rel hPv) h
      have h0 : (nat_lit 0) = 0 := rfl
      rw [h0, hFull, Bool.true_and]; exact hRest
  | .fl1 _ _ _ _ _, _, _, _, _, .nil, _, h => by cases h
  | .fl1 ch sh wx wy tl, _, _, pv, ps, @SideDeckRel.cons q0 q1 q2 q3 sdTl sc scTl hq0 hq1 hq2 hq3 hSdTl, hPv, h => by
    rw [verifyJSideBoolNat_fl1, resolveTarget_beq_ite] at h
    dsimp only [jSideToBlitz, verifyWarpSidesBool]
    cases hS : StreamCert.stepFLBoolNat rfXNat rfYNat (StreamCert.resolveTargetNat epsNat cpNat wx)
      (StreamCert.resolveTargetNat epsNat cpNat wy) n2tu _ _ ch sh q0 q1 q2 q3
    · rw [hS] at h; cases h
    · rw [hS] at h; dsimp only at h
      obtain ⟨_, _, _, _, _, hFull⟩ := (stepFL_sound hEps hCp hRfX hRfY hn2t_chk hn2tu hq0 hq1 hq2 hq3 ch sh wx wy).1 hS
      have hRest := verifyJSideBoolNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl sdTl scTl
        (StreamCert.prevTailNat pv) (psTail ps) hSdTl (prevTail_rel hPv) h
      rw [hFull, Bool.true_and]; exact hRest
  | .sy1 _ _, _, _, _, _, .nil, _, h => by cases h
  | .sy1 _ _, _, _, _, _, .cons _ _ _ _ _, .nil, h => by cases h
  | .sy1 wy tl, _, _, _, _, @SideDeckRel.cons q0 q1 q2 q3 sdTl sc scTl hq0 hq1 hq2 hq3 hSdTl,
      @PrevListRel.cons pch psh peyu pvTl pwy prevEy psTl hpeyu hPvTl, h => by
    rw [verifyJSideBoolNat_sy1] at h
    dsimp only [jSideToBlitz, verifyWarpSidesBool]
    cases hS : StreamCert.stepSYBoolNat rfYNat (StreamCert.resolveTargetNat epsNat cpNat wy) n2tu _ q0 q1 q2 q3 pch psh peyu
    · rw [hS] at h; cases h
    · rw [hS] at h; dsimp only at h
      obtain ⟨_, _, _, hSame⟩ := (stepSY_sound (pwy := pwy) hEps hCp hRfY hn2t_chk hn2tu hq0 hq1 hq2 hq3 hpeyu wy).1 hS
      have hRest := verifyJSideBoolNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl sdTl scTl pvTl psTl hSdTl hPvTl h
      rw [hSame, Bool.true_and]; exact hRest
  | .fz cnt wx wy tl, sd, st, pv, ps, hSd, hPv, h => by
    rw [verifyJSideBoolNat_fz, resolveTarget_beq_ite] at h
    dsimp only [jSideToBlitz, verifyWarpSidesBool]
    cases cnt with
    | zero =>
      exact verifyJSideBoolNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl sd st pv ps hSd hPv h
    | succ k =>
      cases hSd with
      | nil => cases h
      | @cons q0 q1 q2 q3 sdTl sc scTl hq0 hq1 hq2 hq3 hSdTl =>
        dsimp only [StreamCert.fzLoopBStep] at h
        cases hS : StreamCert.stepFZBoolNat rfXNat rfYNat (StreamCert.resolveTargetNat epsNat cpNat wx)
          (StreamCert.resolveTargetNat epsNat cpNat wy) n2tu _ _ q0
        · rw [hS] at h; cases h
        · rw [hS] at h; dsimp only at h
          obtain ⟨tgtX, tgtY, htgtX, htgtY, hTgt0, _⟩ := (stepFZ_sound hEps hCp hRfX hRfY hn2t_chk hn2tu hq0 wx wy).1 hS
          dsimp only [loopFullZeroBoolW]
          rw [htgtX, htgtY]
          dsimp only [loopFullZeroTgtBoolW]
          rw [hTgt0, Bool.true_and]
          have hLoop : ∀ (m : Nat) (s : StreamCert.SideDeckNat) (scs : List SideChoices)
              (p : StreamCert.PrevListNat) (ps' : List PrevSide),
              SideDeckRel s scs → PrevListRel p ps' →
              Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Bool)
                (StreamCert.verifyJSideBoolNat epsNat cpNat rfXNat rfYNat n2tu
                  (StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b)
                  (StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b) tl)
                (StreamCert.fzLoopBStep rfXNat rfYNat (StreamCert.resolveTargetNat epsNat cpNat wx)
                  (StreamCert.resolveTargetNat epsNat cpNat wy) n2tu
                  (StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b)
                  (StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b)) m s p = true →
              loopFullZeroTgtBoolW ⟨rfXW, rfYW, tgtX, tgtY, n2t,
                mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
                mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩
                (verifyWarpSidesBool ⟨rfXW, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
                  ⟨epsW, cpW, rfYW, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩ (jSideToBlitz tl)) m scs ps' = true := by
            intro m; induction m with
            | zero =>
              intro s scs p ps' hs hp hm
              exact verifyJSideBoolNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl s scs p ps' hs hp hm
            | succ m' ihm =>
              intro s scs p ps' hs hp hm
              cases hs with
              | nil => cases hm
              | @cons q0' _ _ _ sTl' sc' scsTl' hq0' _ _ _ hsTl =>
                dsimp only [StreamCert.fzLoopBStep, loopFullZeroTgtBoolW] at hm ⊢
                cases hS' : StreamCert.stepFZBoolNat rfXNat rfYNat _ _ n2tu _ _ q0'
                · rw [hS'] at hm; cases hm
                · rw [hS'] at hm; dsimp only at hm
                  obtain ⟨tgtX', tgtY', htgtX', htgtY', hTgt', _⟩ := (stepFZ_sound hEps hCp hRfX hRfY hn2t_chk hn2tu hq0' wx wy).1 hS'
                  have hxEq : tgtX' = tgtX := Option.some.inj (htgtX'.symm.trans htgtX)
                  have hyEq : tgtY' = tgtY := Option.some.inj (htgtY'.symm.trans htgtY)
                  subst hxEq hyEq
                  rw [hTgt', Bool.true_and]
                  exact ihm sTl' scsTl' (StreamCert.prevTailNat p) (psTail ps') hsTl (prevTail_rel hp) hm
          exact hLoop k sdTl scTl (StreamCert.prevTailNat pv) (psTail ps) hSdTl (prevTail_rel hPv) h
  | .fl cnt ch sh wx wy tl, sd, st, pv, ps, hSd, hPv, h => by
    rw [verifyJSideBoolNat_fl, resolveTarget_beq_ite] at h
    dsimp only [jSideToBlitz, verifyWarpSidesBool]
    cases cnt with
    | zero =>
      exact verifyJSideBoolNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl sd st pv ps hSd hPv h
    | succ k =>
      cases hSd with
      | nil => cases h
      | @cons q0 q1 q2 q3 sdTl sc scTl hq0 hq1 hq2 hq3 hSdTl =>
        dsimp only [StreamCert.flLoopBStep] at h
        cases hS : StreamCert.stepFLBoolNat rfXNat rfYNat _ _ n2tu _ _ ch sh q0 q1 q2 q3
        · rw [hS] at h; cases h
        · rw [hS] at h; dsimp only at h
          obtain ⟨tgtX, tgtY, htgtX, htgtY, hTgt0, _⟩ := (stepFL_sound hEps hCp hRfX hRfY hn2t_chk hn2tu hq0 hq1 hq2 hq3 ch sh wx wy).1 hS
          dsimp only [loopFullBoolW]
          rw [htgtX, htgtY]
          dsimp only [loopFullTgtBoolW]
          rw [hTgt0, Bool.true_and]
          have hLoop : ∀ (m : Nat) (s : StreamCert.SideDeckNat) (scs : List SideChoices)
              (p : StreamCert.PrevListNat) (ps' : List PrevSide),
              SideDeckRel s scs → PrevListRel p ps' →
              Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Bool)
                (StreamCert.verifyJSideBoolNat epsNat cpNat rfXNat rfYNat n2tu
                  (StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b)
                  (StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b) tl)
                (StreamCert.flLoopBStep rfXNat rfYNat (StreamCert.resolveTargetNat epsNat cpNat wx)
                  (StreamCert.resolveTargetNat epsNat cpNat wy) n2tu
                  (StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b)
                  (StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b) ch sh) m s p = true →
              loopFullTgtBoolW ⟨rfXW, rfYW, tgtX, tgtY, n2t,
                mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
                mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ ch sh
                (verifyWarpSidesBool ⟨rfXW, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
                  ⟨epsW, cpW, rfYW, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩ (jSideToBlitz tl)) m scs ps' = true := by
            intro m; induction m with
            | zero =>
              intro s scs p ps' hs hp hm
              exact verifyJSideBoolNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl s scs p ps' hs hp hm
            | succ m' ihm =>
              intro s scs p ps' hs hp hm
              cases hs with
              | nil => cases hm
              | @cons q0' q1' q2' q3' sTl' sc' scsTl' hq0' hq1' hq2' hq3' hsTl =>
                dsimp only [StreamCert.flLoopBStep, loopFullTgtBoolW] at hm ⊢
                cases hS' : StreamCert.stepFLBoolNat rfXNat rfYNat _ _ n2tu _ _ ch sh q0' q1' q2' q3'
                · rw [hS'] at hm; cases hm
                · rw [hS'] at hm; dsimp only at hm
                  obtain ⟨tgtX', tgtY', htgtX', htgtY', hTgt', _⟩ := (stepFL_sound hEps hCp hRfX hRfY hn2t_chk hn2tu hq0' hq1' hq2' hq3' ch sh wx wy).1 hS'
                  have hxEq : tgtX' = tgtX := Option.some.inj (htgtX'.symm.trans htgtX)
                  have hyEq : tgtY' = tgtY := Option.some.inj (htgtY'.symm.trans htgtY)
                  subst hxEq hyEq
                  rw [hTgt', Bool.true_and]
                  exact ihm sTl' scsTl' (StreamCert.prevTailNat p) (psTail ps') hsTl (prevTail_rel hp) hm
          exact hLoop k sdTl scTl (StreamCert.prevTailNat pv) (psTail ps) hSdTl (prevTail_rel hPv) h
  | .sy cnt wy tl, sd, st, pv, ps, hSd, hPv, h => by
    rw [verifyJSideBoolNat_sy] at h
    dsimp only [jSideToBlitz, verifyWarpSidesBool]
    cases cnt with
    | zero =>
      exact verifyJSideBoolNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl sd st pv ps hSd hPv h
    | succ k =>
      cases hSd with
      | nil => cases h
      | @cons q0 q1 q2 q3 sdTl sc scTl hq0 hq1 hq2 hq3 hSdTl =>
        cases hPv with
        | nil => cases h
        | @cons pch psh peyu pvTl pwy prevEy psTl hpeyu hPvTl =>
          dsimp only [StreamCert.syLoopBStep] at h
          cases hS : StreamCert.stepSYBoolNat rfYNat _ n2tu _ q0 q1 q2 q3 pch psh peyu
          · rw [hS] at h; cases h
          · rw [hS] at h; dsimp only at h
            obtain ⟨tgtY, htgtY, hTgt0, _⟩ := (stepSY_sound (pwy := pwy) hEps hCp hRfY hn2t_chk hn2tu hq0 hq1 hq2 hq3 hpeyu wy).1 hS
            dsimp only [loopSameYBoolW]
            rw [htgtY]
            dsimp only [loopSameYTgtBoolW]
            rw [hTgt0, Bool.true_and]
            have hLoop : ∀ (m : Nat) (s : StreamCert.SideDeckNat) (scs : List SideChoices)
                (p : StreamCert.PrevListNat) (ps' : List PrevSide),
                SideDeckRel s scs → PrevListRel p ps' →
                Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Bool)
                  (StreamCert.verifyJSideBoolNat epsNat cpNat rfXNat rfYNat n2tu
                    (StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b)
                    (StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b) tl)
                  (StreamCert.syLoopBStep rfYNat (StreamCert.resolveTargetNat epsNat cpNat wy) n2tu
                    (StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b)) m s p = true →
                loopSameYTgtBoolW ⟨rfYW, tgtY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩
                  (verifyWarpSidesBool ⟨rfXW, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
                    ⟨epsW, cpW, rfYW, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩ (jSideToBlitz tl)) m scs ps' = true := by
              intro m; induction m with
              | zero =>
                intro s scs p ps' hs hp hm
                exact verifyJSideBoolNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl s scs p ps' hs hp hm
              | succ m' ihm =>
                intro s scs p ps' hs hp hm
                cases hs with
                | nil => cases hm
                | @cons q0' q1' q2' q3' sTl' sc' scsTl' hq0' hq1' hq2' hq3' hsTl =>
                  cases hp with
                  | nil => cases hm
                  | @cons pch' psh' peyu' pTl' pwy' prevEy' psTl' hpeyu' hpTl =>
                    dsimp only [StreamCert.syLoopBStep, loopSameYTgtBoolW] at hm ⊢
                    cases hS' : StreamCert.stepSYBoolNat rfYNat _ n2tu _ q0' q1' q2' q3' pch' psh' peyu'
                    · rw [hS'] at hm; cases hm
                    · rw [hS'] at hm; dsimp only at hm
                      obtain ⟨tgtY', htgtY', hTgt', _⟩ := (stepSY_sound (pwy := pwy') hEps hCp hRfY hn2t_chk hn2tu hq0' hq1' hq2' hq3' hpeyu' wy).1 hS'
                      have hyEq : tgtY' = tgtY := Option.some.inj (htgtY'.symm.trans htgtY)
                      subst hyEq
                      rw [hTgt', Bool.true_and]
                      exact ihm sTl' scsTl' pTl' psTl' hsTl hpTl hm
            exact hLoop k sdTl scTl pvTl psTl hSdTl hPvTl h

private theorem verifyJSidePsNat_sound
    {epsNat : StreamCert.EndPtsNat} {epsW : EndPts8} (hEps : EndPtsRel epsNat epsW)
    {cpNat : StreamCert.Pool32 StreamCert.ConeValNat} {cpW : ConePoolWide} (hCp : ConePoolRel cpNat cpW)
    {rfXNat rfYNat : StreamCert.RotFrameNat} {rfXW rfYW : RotFrame}
    (hRfX : RotFrameRel rfXNat rfXW) (hRfY : RotFrameRel rfYNat rfYW)
    {n2tu : Nat} {n2t : ℤ} (hn2t_chk : StreamCert.checkN2tNat n2tu = true)
    (hn2tu : (n2tu : ℤ) = (StreamCert.B14_2 : ℤ) + n2t)
    {fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ} :
    ∀ (sides : StreamCert.JSide) (sd : StreamCert.SideDeckNat) (st : List SideChoices)
      (pv : StreamCert.PrevListNat) (ps : List PrevSide) (pvOut : StreamCert.PrevListNat),
      SideDeckRel sd st → PrevListRel pv ps →
      StreamCert.verifyJSidePsNat epsNat cpNat rfXNat rfYNat n2tu
        (StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b)
        (StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b) sides sd pv = some pvOut →
      ∃ psOut : List PrevSide,
        verifyWarpSides ⟨rfXW, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
          ⟨epsW, cpW, rfYW, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩
          (jSideToBlitz sides) st ps = some psOut ∧
        PrevListRel pvOut psOut
  | .nil, _, _, _, _, pvOut, .nil, _, h => by
    injection h with hEq; subst hEq; exact ⟨[], rfl, .nil⟩
  | .nil, _, _, _, _, _, .cons _ _ _ _ _, _, h => by cases h
  | .fz1 _ _ _, _, _, _, _, _, .nil, _, h => by cases h
  | .fz1 wx wy tl, _, _, pv, ps, pvOut, @SideDeckRel.cons q0 q1 q2 q3 sdTl sc scTl hq0 hq1 hq2 hq3 hSdTl, hPv, h => by
    rw [verifyJSidePsNat_fz1] at h; dsimp only at h
    rw [resolveTarget_beq_ite] at h
    dsimp only [jSideToBlitz, verifyWarpSides]
    cases hNe : Nat.beq (StreamCert.stepFZPsNat rfXNat rfYNat (StreamCert.resolveTargetNat epsNat cpNat wx)
      (StreamCert.resolveTargetNat epsNat cpNat wy) n2tu _ _ q0) (nat_lit 0)
    · rw [hNe] at h; dsimp only at h
      cases hRec : StreamCert.verifyJSidePsNat epsNat cpNat rfXNat rfYNat n2tu
        (StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b)
        (StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b)
        tl sdTl (StreamCert.prevTailNat pv) with
      | none => rw [hRec] at h; cases h
      | some restN =>
        rw [hRec] at h; dsimp only at h; injection h with hOut; subst hOut
        obtain ⟨_, _, eyVal, _, _, _, hFull, heyuEq⟩ := (stepFZ_sound hEps hCp hRfX hRfY hn2t_chk hn2tu hq0 wx wy).2 hNe
        obtain ⟨psRest, hWarpRest, hRelRest⟩ := verifyJSidePsNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl sdTl scTl
          (StreamCert.prevTailNat pv) (psTail ps) restN hSdTl (prevTail_rel hPv) hRec
        have h0 : (nat_lit 0) = 0 := rfl
        cases ps <;> (dsimp only [psTail] at hWarpRest ⊢; rw [h0, hFull, hWarpRest]; exact ⟨_, rfl, .cons heyuEq hRelRest⟩)
    · rw [hNe] at h; cases h
  | .fl1 _ _ _ _ _, _, _, _, _, _, .nil, _, h => by cases h
  | .fl1 ch sh wx wy tl, _, _, pv, ps, pvOut, @SideDeckRel.cons q0 q1 q2 q3 sdTl sc scTl hq0 hq1 hq2 hq3 hSdTl, hPv, h => by
    rw [verifyJSidePsNat_fl1] at h; dsimp only at h
    rw [resolveTarget_beq_ite] at h
    dsimp only [jSideToBlitz, verifyWarpSides]
    cases hNe : Nat.beq (StreamCert.stepFLPsNat rfXNat rfYNat (StreamCert.resolveTargetNat epsNat cpNat wx)
      (StreamCert.resolveTargetNat epsNat cpNat wy) n2tu _ _ ch sh q0 q1 q2 q3) (nat_lit 0)
    · rw [hNe] at h; dsimp only at h
      cases hRec : StreamCert.verifyJSidePsNat epsNat cpNat rfXNat rfYNat n2tu
        (StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b)
        (StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b)
        tl sdTl (StreamCert.prevTailNat pv) with
      | none => rw [hRec] at h; cases h
      | some restN =>
        rw [hRec] at h; dsimp only at h; injection h with hOut; subst hOut
        obtain ⟨_, _, eyVal, _, _, _, hFull, heyuEq⟩ := (stepFL_sound hEps hCp hRfX hRfY hn2t_chk hn2tu hq0 hq1 hq2 hq3 ch sh wx wy).2 hNe
        obtain ⟨psRest, hWarpRest, hRelRest⟩ := verifyJSidePsNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl sdTl scTl
          (StreamCert.prevTailNat pv) (psTail ps) restN hSdTl (prevTail_rel hPv) hRec
        cases ps <;> (dsimp only [psTail] at hWarpRest ⊢; rw [hFull, hWarpRest]; exact ⟨_, rfl, .cons heyuEq hRelRest⟩)
    · rw [hNe] at h; cases h
  | .sy1 _ _, _, _, _, _, _, .nil, _, h => by cases h
  | .sy1 _ _, _, _, _, _, _, .cons _ _ _ _ _, .nil, h => by cases h
  | .sy1 wy tl, _, _, _, _, pvOut, @SideDeckRel.cons q0 q1 q2 q3 sdTl sc scTl hq0 hq1 hq2 hq3 hSdTl,
      @PrevListRel.cons pch psh peyu pvTl pwy prevEy psTl hpeyu hPvTl, h => by
    rw [verifyJSidePsNat_sy1] at h; dsimp only at h
    dsimp only [jSideToBlitz, verifyWarpSides]
    cases hNe : Nat.beq (StreamCert.stepSYPsNat rfYNat (StreamCert.resolveTargetNat epsNat cpNat wy) n2tu _ q0 q1 q2 q3 pch psh peyu) (nat_lit 0)
    · rw [hNe] at h; dsimp only at h
      cases hRec : StreamCert.verifyJSidePsNat epsNat cpNat rfXNat rfYNat n2tu
        (StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b)
        (StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b)
        tl sdTl pvTl with
      | none => rw [hRec] at h; cases h
      | some restN =>
        rw [hRec] at h; dsimp only at h; injection h with hOut; subst hOut
        obtain ⟨_, eyVal, _, _, hSame, heyuEq⟩ := (stepSY_sound (pwy := pwy) hEps hCp hRfY hn2t_chk hn2tu hq0 hq1 hq2 hq3 hpeyu wy).2 hNe
        obtain ⟨psRest, hWarpRest, hRelRest⟩ := verifyJSidePsNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl sdTl scTl pvTl psTl restN hSdTl hPvTl hRec
        rw [hSame, hWarpRest]
        exact ⟨_, rfl, .cons heyuEq hRelRest⟩
    · rw [hNe] at h; cases h
  | .fz cnt wx wy tl, sd, st, pv, ps, pvOut, hSd, hPv, h => by
    rw [verifyJSidePsNat_fz, resolveTarget_beq_ite] at h
    dsimp only [jSideToBlitz, verifyWarpSides]
    let exN := StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b
    let eyN := StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b
    let tx := StreamCert.resolveTargetNat epsNat cpNat wx
    let ty := StreamCert.resolveTargetNat epsNat cpNat wy
    cases cnt with
    | zero =>
      exact verifyJSidePsNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl sd st pv ps pvOut hSd hPv h
    | succ k =>
      cases hSd with
      | nil => cases h
      | @cons q0 q1 q2 q3 sdTl sc scTl hq0 hq1 hq2 hq3 hSdTl =>
        dsimp only [StreamCert.fzLoopPStep] at h
        cases hNe : Nat.beq (StreamCert.stepFZPsNat rfXNat rfYNat tx ty n2tu exN eyN q0) (nat_lit 0)
        · rw [hNe] at h; dsimp only at h
          cases hRec : Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Option StreamCert.PrevListNat)
            (StreamCert.verifyJSidePsNat epsNat cpNat rfXNat rfYNat n2tu exN eyN tl)
            (StreamCert.fzLoopPStep rfXNat rfYNat tx ty n2tu exN eyN) k sdTl (StreamCert.prevTailNat pv) with
          | none => rw [hRec] at h; cases h
          | some restN =>
            rw [hRec] at h; dsimp only at h; injection h with hOut; subst hOut
            obtain ⟨tgtX, tgtY, eyVal, htgtX, htgtY, hTgt0, _, heyuEq⟩ := (stepFZ_sound hEps hCp hRfX hRfY hn2t_chk hn2tu hq0 wx wy).2 hNe
            dsimp only [loopFullZeroW]; rw [htgtX, htgtY]
            dsimp only [loopFullZeroTgtW]; rw [hTgt0]
            have hLoop : ∀ (m : Nat) (s : StreamCert.SideDeckNat) (scs : List SideChoices)
                (p : StreamCert.PrevListNat) (ps' : List PrevSide) (rN : StreamCert.PrevListNat),
                SideDeckRel s scs → PrevListRel p ps' →
                Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Option StreamCert.PrevListNat)
                  (StreamCert.verifyJSidePsNat epsNat cpNat rfXNat rfYNat n2tu exN eyN tl)
                  (StreamCert.fzLoopPStep rfXNat rfYNat tx ty n2tu exN eyN) m s p = some rN →
                ∃ psR : List PrevSide,
                  loopFullZeroTgtW ⟨rfXW, rfYW, tgtX, tgtY, n2t,
                    mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
                    mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ wy
                    (verifyWarpSides ⟨rfXW, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b, ⟨epsW, cpW, rfYW, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩ (jSideToBlitz tl)) m scs ps' = some psR ∧
                  PrevListRel rN psR := by
              intro m; induction m with
              | zero =>
                intro s scs p ps' rN hs hp hm
                exact verifyJSidePsNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl s scs p ps' rN hs hp hm
              | succ m' ihm =>
                intro s scs p ps' rN hs hp hm
                cases hs with
                | nil => cases hm
                | @cons q0' _ _ _ sTl' sc' scsTl' hq0' _ _ _ hsTl =>
                  dsimp only [StreamCert.fzLoopPStep, loopFullZeroTgtW] at hm ⊢
                  cases hNe' : Nat.beq (StreamCert.stepFZPsNat rfXNat rfYNat tx ty n2tu exN eyN q0') (nat_lit 0)
                  · rw [hNe'] at hm; dsimp only at hm
                    cases hRec' : Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Option StreamCert.PrevListNat)
                      (StreamCert.verifyJSidePsNat epsNat cpNat rfXNat rfYNat n2tu exN eyN tl)
                      (StreamCert.fzLoopPStep rfXNat rfYNat tx ty n2tu exN eyN) m' sTl' (StreamCert.prevTailNat p) with
                    | none => rw [hRec'] at hm; cases hm
                    | some rN' =>
                      rw [hRec'] at hm; dsimp only at hm; injection hm with hEq'; subst hEq'
                      obtain ⟨tgtX', tgtY', eyVal', htgtX', htgtY', hTgt', _, heyuEq'⟩ :=
                        (stepFZ_sound hEps hCp hRfX hRfY hn2t_chk hn2tu hq0' wx wy).2 hNe'
                      have hxEq : tgtX' = tgtX := Option.some.inj (htgtX'.symm.trans htgtX)
                      have hyEq : tgtY' = tgtY := Option.some.inj (htgtY'.symm.trans htgtY)
                      subst hxEq hyEq
                      obtain ⟨psR', hWR', hRel'⟩ := ihm sTl' scsTl' (StreamCert.prevTailNat p) (psTail ps') rN' hsTl (prevTail_rel hp) hRec'
                      cases ps' <;> (dsimp only [psTail] at hWR' ⊢; rw [hTgt', hWR']; exact ⟨_, rfl, .cons heyuEq' hRel'⟩)
                  · rw [hNe'] at hm; cases hm
            obtain ⟨psRest, hWRest, hRelRest⟩ := hLoop k sdTl scTl (StreamCert.prevTailNat pv) (psTail ps) restN hSdTl (prevTail_rel hPv) hRec
            cases ps <;> (dsimp only [psTail] at hWRest ⊢; rw [hWRest]; exact ⟨_, rfl, .cons heyuEq hRelRest⟩)
        · rw [hNe] at h; cases h
  | .fl cnt ch sh wx wy tl, sd, st, pv, ps, pvOut, hSd, hPv, h => by
    rw [verifyJSidePsNat_fl, resolveTarget_beq_ite] at h
    dsimp only [jSideToBlitz, verifyWarpSides]
    let exN := StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b
    let eyN := StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b
    let tx := StreamCert.resolveTargetNat epsNat cpNat wx
    let ty := StreamCert.resolveTargetNat epsNat cpNat wy
    cases cnt with
    | zero =>
      exact verifyJSidePsNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl sd st pv ps pvOut hSd hPv h
    | succ k =>
      cases hSd with
      | nil => cases h
      | @cons q0 q1 q2 q3 sdTl sc scTl hq0 hq1 hq2 hq3 hSdTl =>
        dsimp only [StreamCert.flLoopPStep] at h
        cases hNe : Nat.beq (StreamCert.stepFLPsNat rfXNat rfYNat tx ty n2tu exN eyN ch sh q0 q1 q2 q3) (nat_lit 0)
        · rw [hNe] at h; dsimp only at h
          cases hRec : Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Option StreamCert.PrevListNat)
            (StreamCert.verifyJSidePsNat epsNat cpNat rfXNat rfYNat n2tu exN eyN tl)
            (StreamCert.flLoopPStep rfXNat rfYNat tx ty n2tu exN eyN ch sh) k sdTl (StreamCert.prevTailNat pv) with
          | none => rw [hRec] at h; cases h
          | some restN =>
            rw [hRec] at h; dsimp only at h; injection h with hOut; subst hOut
            obtain ⟨tgtX, tgtY, eyVal, htgtX, htgtY, hTgt0, _, heyuEq⟩ := (stepFL_sound hEps hCp hRfX hRfY hn2t_chk hn2tu hq0 hq1 hq2 hq3 ch sh wx wy).2 hNe
            dsimp only [loopFullW]; rw [htgtX, htgtY]
            dsimp only [loopFullTgtW]; rw [hTgt0]
            have hLoop : ∀ (m : Nat) (s : StreamCert.SideDeckNat) (scs : List SideChoices)
                (p : StreamCert.PrevListNat) (ps' : List PrevSide) (rN : StreamCert.PrevListNat),
                SideDeckRel s scs → PrevListRel p ps' →
                Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Option StreamCert.PrevListNat)
                  (StreamCert.verifyJSidePsNat epsNat cpNat rfXNat rfYNat n2tu exN eyN tl)
                  (StreamCert.flLoopPStep rfXNat rfYNat tx ty n2tu exN eyN ch sh) m s p = some rN →
                ∃ psR : List PrevSide,
                  loopFullTgtW ⟨rfXW, rfYW, tgtX, tgtY, n2t,
                    mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b,
                    mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ ch sh wy
                    (verifyWarpSides ⟨rfXW, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b, ⟨epsW, cpW, rfYW, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩ (jSideToBlitz tl)) m scs ps' = some psR ∧
                  PrevListRel rN psR := by
              intro m; induction m with
              | zero =>
                intro s scs p ps' rN hs hp hm
                exact verifyJSidePsNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl s scs p ps' rN hs hp hm
              | succ m' ihm =>
                intro s scs p ps' rN hs hp hm
                cases hs with
                | nil => cases hm
                | @cons q0' q1' q2' q3' sTl' sc' scsTl' hq0' hq1' hq2' hq3' hsTl =>
                  dsimp only [StreamCert.flLoopPStep, loopFullTgtW] at hm ⊢
                  cases hNe' : Nat.beq (StreamCert.stepFLPsNat rfXNat rfYNat tx ty n2tu exN eyN ch sh q0' q1' q2' q3') (nat_lit 0)
                  · rw [hNe'] at hm; dsimp only at hm
                    cases hRec' : Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Option StreamCert.PrevListNat)
                      (StreamCert.verifyJSidePsNat epsNat cpNat rfXNat rfYNat n2tu exN eyN tl)
                      (StreamCert.flLoopPStep rfXNat rfYNat tx ty n2tu exN eyN ch sh) m' sTl' (StreamCert.prevTailNat p) with
                    | none => rw [hRec'] at hm; cases hm
                    | some rN' =>
                      rw [hRec'] at hm; dsimp only at hm; injection hm with hEq'; subst hEq'
                      obtain ⟨tgtX', tgtY', eyVal', htgtX', htgtY', hTgt', _, heyuEq'⟩ :=
                        (stepFL_sound hEps hCp hRfX hRfY hn2t_chk hn2tu hq0' hq1' hq2' hq3' ch sh wx wy).2 hNe'
                      have hxEq : tgtX' = tgtX := Option.some.inj (htgtX'.symm.trans htgtX)
                      have hyEq : tgtY' = tgtY := Option.some.inj (htgtY'.symm.trans htgtY)
                      subst hxEq hyEq
                      obtain ⟨psR', hWR', hRel'⟩ := ihm sTl' scsTl' (StreamCert.prevTailNat p) (psTail ps') rN' hsTl (prevTail_rel hp) hRec'
                      cases ps' <;> (dsimp only [psTail] at hWR' ⊢; rw [hTgt', hWR']; exact ⟨_, rfl, .cons heyuEq' hRel'⟩)
                  · rw [hNe'] at hm; cases hm
            obtain ⟨psRest, hWRest, hRelRest⟩ := hLoop k sdTl scTl (StreamCert.prevTailNat pv) (psTail ps) restN hSdTl (prevTail_rel hPv) hRec
            cases ps <;> (dsimp only [psTail] at hWRest ⊢; rw [hWRest]; exact ⟨_, rfl, .cons heyuEq hRelRest⟩)
        · rw [hNe] at h; cases h
  | .sy cnt wy tl, sd, st, pv, ps, pvOut, hSd, hPv, h => by
    rw [verifyJSidePsNat_sy] at h
    dsimp only [jSideToBlitz, verifyWarpSides]
    let exN := StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b
    let eyN := StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b
    let ty := StreamCert.resolveTargetNat epsNat cpNat wy
    cases cnt with
    | zero =>
      exact verifyJSidePsNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl sd st pv ps pvOut hSd hPv h
    | succ k =>
      cases hSd with
      | nil => cases h
      | @cons q0 q1 q2 q3 sdTl sc scTl hq0 hq1 hq2 hq3 hSdTl =>
        cases hPv with
        | nil => cases h
        | @cons pch psh peyu pvTl pwy prevEy psTl hpeyu hPvTl =>
          dsimp only [StreamCert.syLoopPStep] at h
          cases hNe : Nat.beq (StreamCert.stepSYPsNat rfYNat ty n2tu eyN q0 q1 q2 q3 pch psh peyu) (nat_lit 0)
          · rw [hNe] at h; dsimp only at h
            cases hRec : Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Option StreamCert.PrevListNat)
              (StreamCert.verifyJSidePsNat epsNat cpNat rfXNat rfYNat n2tu exN eyN tl)
              (StreamCert.syLoopPStep rfYNat ty n2tu eyN) k sdTl pvTl with
            | none => rw [hRec] at h; cases h
            | some restN =>
              rw [hRec] at h; dsimp only at h; injection h with hOut; subst hOut
              obtain ⟨tgtY, eyVal, htgtY, hTgt0, _, heyuEq⟩ := (stepSY_sound (pwy := pwy) hEps hCp hRfY hn2t_chk hn2tu hq0 hq1 hq2 hq3 hpeyu wy).2 hNe
              dsimp only [loopSameYW]; rw [htgtY]
              dsimp only [loopSameYTgtW]; rw [hTgt0]
              have hLoop : ∀ (m : Nat) (s : StreamCert.SideDeckNat) (scs : List SideChoices)
                  (p : StreamCert.PrevListNat) (ps' : List PrevSide) (rN : StreamCert.PrevListNat),
                  SideDeckRel s scs → PrevListRel p ps' →
                  Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Option StreamCert.PrevListNat)
                    (StreamCert.verifyJSidePsNat epsNat cpNat rfXNat rfYNat n2tu exN eyN tl)
                    (StreamCert.syLoopPStep rfYNat ty n2tu eyN) m s p = some rN →
                  ∃ psR : List PrevSide,
                    loopSameYTgtW ⟨rfYW, tgtY, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩ wy
                      (verifyWarpSides ⟨rfXW, mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b, ⟨epsW, cpW, rfYW, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩⟩ (jSideToBlitz tl)) m scs ps' = some psR ∧
                    PrevListRel rN psR := by
                intro m; induction m with
                | zero =>
                  intro s scs p ps' rN hs hp hm
                  exact verifyJSidePsNat_sound hEps hCp hRfX hRfY hn2t_chk hn2tu tl s scs p ps' rN hs hp hm
                | succ m' ihm =>
                  intro s scs p ps' rN hs hp hm
                  cases hs with
                  | nil => cases hm
                  | @cons q0' q1' q2' q3' sTl' sc' scsTl' hq0' hq1' hq2' hq3' hsTl =>
                    cases hp with
                    | nil => cases hm
                    | @cons pch' psh' peyu' pTl' pwy' prevEy' psTl' hpeyu' hpTl =>
                      dsimp only [StreamCert.syLoopPStep, loopSameYTgtW] at hm ⊢
                      cases hNe' : Nat.beq (StreamCert.stepSYPsNat rfYNat ty n2tu eyN q0' q1' q2' q3' pch' psh' peyu') (nat_lit 0)
                      · rw [hNe'] at hm; dsimp only at hm
                        cases hRec' : Nat.rec (motive := fun _ => StreamCert.SideDeckNat → StreamCert.PrevListNat → Option StreamCert.PrevListNat)
                          (StreamCert.verifyJSidePsNat epsNat cpNat rfXNat rfYNat n2tu exN eyN tl)
                          (StreamCert.syLoopPStep rfYNat ty n2tu eyN) m' sTl' pTl' with
                        | none => rw [hRec'] at hm; cases hm
                        | some rN' =>
                          rw [hRec'] at hm; dsimp only at hm; injection hm with hEq'; subst hEq'
                          obtain ⟨tgtY', eyVal', htgtY', hTgt', _, heyuEq'⟩ :=
                            (stepSY_sound (pwy := pwy') hEps hCp hRfY hn2t_chk hn2tu hq0' hq1' hq2' hq3' hpeyu' wy).2 hNe'
                          have hyEq : tgtY' = tgtY := Option.some.inj (htgtY'.symm.trans htgtY)
                          subst hyEq
                          obtain ⟨psR', hWR', hRel'⟩ := ihm sTl' scsTl' pTl' psTl' rN' hsTl hpTl hRec'
                          rw [hTgt', hWR']
                          exact ⟨_, rfl, .cons heyuEq' hRel'⟩
                      · rw [hNe'] at hm; cases hm
              obtain ⟨psRest, hWRest, hRelRest⟩ := hLoop k sdTl scTl pvTl psTl restN hSdTl hPvTl hRec
              rw [hWRest]
              exact ⟨_, rfl, .cons heyuEq hRelRest⟩
          · rw [hNe] at h; cases h

/-! ## Mode Dispatch & Bracket Cell Soundness -/

private theorem jcellToBlitz_nonempty (c : StreamCert.JCell) :
    ∃ hd tl, jCellToBlitz c = hd :: tl := by
  cases c <;> exact ⟨_, _, rfl⟩

private theorem jcellNextUsesPrev_eq (mode : Nat) (c : StreamCert.JCell) :
    StreamCert.jcellNextUsesPrev mode c = nextUsesPrev mode (jCellToBlitz c) := by
  cases c <;> rfl

private theorem mismLoJ_eq (hr : StreamCert.HexRowJ) :
    StreamCert.mismLoJ hr = mismLoW (hexRowJToW hr) := by
  cases hr; unfold StreamCert.mismLoJ mismLoW hexRowJToW
  simp only [iaddJ_eq]

private theorem mismHiJ_eq (hr : StreamCert.HexRowJ) :
    StreamCert.mismHiJ hr = mismHiW (hexRowJToW hr) := by
  cases hr; unfold StreamCert.mismHiJ mismHiW hexRowJToW
  simp only [iaddJ_eq]

private theorem checkN2tNat_eq_biased {n2t : ℤ}
    (hChk : StreamCert.checkN2tNat (StreamCert.intToBiased n2t StreamCert.B14_2) = true) :
    ((StreamCert.intToBiased n2t StreamCert.B14_2 : Nat) : ℤ) = (StreamCert.B14_2 : ℤ) + n2t := by
  unfold StreamCert.checkN2tNat at hChk
  rw [bandJ_eq, Bool.and_eq_true, Nat.ble_eq] at hChk
  have h1 : 1 ≤ StreamCert.intToBiased n2t StreamCert.B14_2 := hChk.1
  have hB : (StreamCert.B14_2 : ℤ) = 200000000000000 := rfl
  apply intToBiased_eq
  cases hN : n2t with
  | ofNat m => simp only [Int.ofNat_eq_natCast]; omega
  | negSucc k =>
    rw [hN] at h1
    change 1 ≤ StreamCert.B14_2 - (k + 1) at h1
    omega

private inductive PrevCellRel : Option StreamCert.PrevCellNat → Option (Nat × RotFrame × List PrevSide) → Prop
  | none : PrevCellRel none none
  | some {mode rfNat rfW pv ps} :
      RotFrameRel rfNat rfW →
      PrevListRel pv ps →
      PrevCellRel (some ⟨mode, rfNat, pv⟩) (some (mode, rfW, ps))

private theorem modeInfo_c2_s2_bounds (mode : Nat) (hrX hrY : StreamCert.HexRowJ) :
    let mi := StreamCert.mkModeInfo mode hrX hrY
    (-(20000000000000000000 : ℤ) ≤ mi.c2 ∧ mi.c2 ≤ 20000000000000000000) ∧
    (-(20000000000000000000 : ℤ) ≤ mi.s2 ∧ mi.s2 ≤ 20000000000000000000) := by
  dsimp only
  match mode with
  | 0 =>
    have hc : (StreamCert.mkModeInfo 0 hrX hrY).c2 = StreamCert.uz19 := rfl
    have hs : (StreamCert.mkModeInfo 0 hrX hrY).s2 = StreamCert.uzs3 := rfl
    rw [hc, hs]; constructor <;> constructor <;> decide
  | 1 =>
    have hc : (StreamCert.mkModeInfo 1 hrX hrY).c2 = StreamCert.uzn2_19 := rfl
    have hs : (StreamCert.mkModeInfo 1 hrX hrY).s2 = StreamCert.uz0 := rfl
    rw [hc, hs]; constructor <;> constructor <;> decide
  | 2 =>
    have hc : (StreamCert.mkModeInfo 2 hrX hrY).c2 = StreamCert.uz2_19 := rfl
    have hs : (StreamCert.mkModeInfo 2 hrX hrY).s2 = StreamCert.uz0 := rfl
    rw [hc, hs]; constructor <;> constructor <;> decide
  | 3 =>
    have hc : (StreamCert.mkModeInfo 3 hrX hrY).c2 = StreamCert.uzn2_19 := rfl
    have hs : (StreamCert.mkModeInfo 3 hrX hrY).s2 = StreamCert.uz0 := rfl
    rw [hc, hs]; constructor <;> constructor <;> decide
  | 4 =>
    have hc : (StreamCert.mkModeInfo 4 hrX hrY).c2 = StreamCert.uz19 := rfl
    have hs : (StreamCert.mkModeInfo 4 hrX hrY).s2 = StreamCert.uzs3 := rfl
    rw [hc, hs]; constructor <;> constructor <;> decide
  | 5 =>
    have hc : (StreamCert.mkModeInfo 5 hrX hrY).c2 = StreamCert.uzn19 := rfl
    have hs : (StreamCert.mkModeInfo 5 hrX hrY).s2 = StreamCert.uzns3 := rfl
    rw [hc, hs]; constructor <;> constructor <;> decide
  | 6 =>
    have hc : (StreamCert.mkModeInfo 6 hrX hrY).c2 = StreamCert.uzn19 := rfl
    have hs : (StreamCert.mkModeInfo 6 hrX hrY).s2 = StreamCert.uzns3 := rfl
    rw [hc, hs]; constructor <;> constructor <;> decide
  | 7 =>
    have hc : (StreamCert.mkModeInfo 7 hrX hrY).c2 = StreamCert.uzn19 := rfl
    have hs : (StreamCert.mkModeInfo 7 hrX hrY).s2 = StreamCert.uzs3 := rfl
    rw [hc, hs]; constructor <;> constructor <;> decide
  | 8 =>
    have hc : (StreamCert.mkModeInfo 8 hrX hrY).c2 = StreamCert.uzn19 := rfl
    have hs : (StreamCert.mkModeInfo 8 hrX hrY).s2 = StreamCert.uzs3 := rfl
    rw [hc, hs]; constructor <;> constructor <;> decide
  | 9 =>
    have hc : (StreamCert.mkModeInfo 9 hrX hrY).c2 = StreamCert.uz2_19 := rfl
    have hs : (StreamCert.mkModeInfo 9 hrX hrY).s2 = StreamCert.uz0 := rfl
    rw [hc, hs]; constructor <;> constructor <;> decide
  | 10 =>
    have hc : (StreamCert.mkModeInfo 10 hrX hrY).c2 = StreamCert.uz19 := rfl
    have hs : (StreamCert.mkModeInfo 10 hrX hrY).s2 = StreamCert.uzns3 := rfl
    rw [hc, hs]; constructor <;> constructor <;> decide
  | 11 =>
    have hc : (StreamCert.mkModeInfo 11 hrX hrY).c2 = StreamCert.uz19 := rfl
    have hs : (StreamCert.mkModeInfo 11 hrX hrY).s2 = StreamCert.uzns3 := rfl
    rw [hc, hs]; constructor <;> constructor <;> decide
  | n + 12 =>
    have hc : (StreamCert.mkModeInfo (n + 12) hrX hrY).c2 = StreamCert.uz19 := rfl
    have hs : (StreamCert.mkModeInfo (n + 12) hrX hrY).s2 = StreamCert.uzns3 := rfl
    rw [hc, hs]; constructor <;> constructor <;> decide

private theorem withModeHexH_mkModeInfo {α : Type} (mode : Nat) (hmode : Nat.ble mode (nat_lit 11) = true)
    (hrX hrY : StreamCert.HexRowJ)
    (k : ℤ → ℤ → Bool → StreamCert.ExcessEnvNat → StreamCert.ExcessEnvNat → ExcessEnv → ExcessEnv → α)
    (g : ℤ → ℤ → Bool → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → α)
    (hkg : ∀ c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b,
      k c2 s2 fn
        (StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b)
        (StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b)
        (mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b)
        (mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b) =
      g c2 s2 fn fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b) :
    ∃ fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ,
      let mi := StreamCert.mkModeInfo mode hrX hrY
      mi.ex = StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b ∧
      mi.ey = StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b ∧
      withModeHexH mode (hexRowJToW hrX) (hexRowJToW hrY) g =
      k mi.c2 mi.s2 mi.fn mi.ex mi.ey
        (mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b)
        (mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b) := by
  have hm : mode ≤ 11 := Nat.ble_eq.mp hmode
  rcases hrX with ⟨xa0, xb0, xa1, xb1, xa2, xb2, xa3, xb3, xa4, xb4, xa5, xb5⟩
  rcases hrY with ⟨ya0, yb0, ya1, yb1, ya2, yb2, ya3, yb3, ya4, yb4, ya5, yb5⟩
  match mode with
  | 0 => refine ⟨xa1, xb1, xa3, xb3, xa5, xb5, ya1, yb1, ya3, yb3, ya5, yb5, rfl, rfl, (hkg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  | 1 => refine ⟨xa3, xb3, xa1, xb1, xa5, xb5, ya3, yb3, ya1, yb1, ya5, yb5, rfl, rfl, (hkg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  | 2 => refine ⟨xa0, xb0, xa4, xb4, xa2, xb2, ya0, yb0, ya4, yb4, ya2, yb2, rfl, rfl, (hkg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  | 3 => refine ⟨xa3, xb3, xa5, xb5, xa1, xb1, ya3, yb3, ya5, yb5, ya1, yb1, rfl, rfl, (hkg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  | 4 => refine ⟨xa1, xb1, xa5, xb5, xa3, xb3, ya1, yb1, ya5, yb5, ya3, yb3, rfl, rfl, (hkg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  | 5 => refine ⟨xa4, xb4, xa0, xb0, xa2, xb2, ya4, yb4, ya0, yb0, ya2, yb2, rfl, rfl, (hkg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  | 6 => refine ⟨xa4, xb4, xa2, xb2, xa0, xb0, ya4, yb4, ya2, yb2, ya0, yb0, rfl, rfl, (hkg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  | 7 => refine ⟨xa2, xb2, xa4, xb4, xa0, xb0, ya2, yb2, ya4, yb4, ya0, yb0, rfl, rfl, (hkg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  | 8 => refine ⟨xa2, xb2, xa0, xb0, xa4, xb4, ya2, yb2, ya0, yb0, ya4, yb4, rfl, rfl, (hkg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  | 9 => refine ⟨xa0, xb0, xa2, xb2, xa4, xb4, ya0, yb0, ya2, yb2, ya4, yb4, rfl, rfl, (hkg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  | 10 => refine ⟨xa5, xb5, xa1, xb1, xa3, xb3, ya5, yb5, ya1, yb1, ya3, yb3, rfl, rfl, (hkg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  | 11 => refine ⟨xa5, xb5, xa3, xb3, xa1, xb1, ya5, yb5, ya3, yb3, ya1, yb1, rfl, rfl, (hkg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  | _ + 12 => omega

private theorem evalCellBoolNat_sound
    {epsNat : StreamCert.EndPtsNat} {epsW : EndPts8} (hEps : EndPtsRel epsNat epsW)
    {cpNat : StreamCert.Pool32 StreamCert.ConeValNat} {cpW : ConePoolWide} (hCp : ConePoolRel cpNat cpW)
    {sd : StreamCert.SideDeckNat} {st : List SideChoices} (hSd : SideDeckRel sd st)
    {rtXNat : StreamCert.RotTickNat} {rtXW : RotTick} (hRtX : RotTickRel rtXNat rtXW)
    {rfYNat : StreamCert.RotFrameNat} {rfYW : RotFrame} (hRfY : RotFrameRel rfYNat rfYW)
    {n2tu : Nat} {n2t : ℤ} (hn2t_chk : StreamCert.checkN2tNat n2tu = true)
    (hn2tu : (n2tu : ℤ) = (StreamCert.B14_2 : ℤ) + n2t)
    {hrX hrY : StreamCert.HexRowJ} {mode : Nat} (hmode : Nat.ble mode (nat_lit 11) = true)
    {sides : StreamCert.JSide}
    {prevN : Option StreamCert.PrevCellNat} {prevW : Option (Nat × RotFrame × List PrevSide)}
    (hPrev : PrevCellRel prevN prevW)
    (hEval : StreamCert.evalCellBoolNat epsNat cpNat sd rtXNat rfYNat n2tu
      (StreamCert.mkModeInfo mode hrX hrY) mode sides prevN = true) :
    let mi := StreamCert.mkModeInfo mode hrX hrY
    ∃ fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ,
      mi.ex = StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b ∧
      mi.ey = StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b ∧
      evalWarpSidesStepBool st rtXW mi.c2 mi.s2 mi.fn
        (mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b)
        ⟨epsW, cpW, rfYW, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩
        mode (jSideToBlitz sides) prevW = true := by
  obtain ⟨fx0a, fx0b, fx1a, fx1b, fx2a, fx2b, fy0a, fy0b, fy1a, fy1b, fy2a, fy2b, hexEq, heyEq, _⟩ :=
    withModeHexH_mkModeInfo mode hmode hrX hrY
      (fun _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
  set mi := StreamCert.mkModeInfo mode hrX hrY
  obtain ⟨hc2, hs2⟩ := modeInfo_c2_s2_bounds mode hrX hrY
  have hRfXNew := mkRotFrameNat_rel hRtX mi.c2 mi.s2 mi.fn hc2 hs2
  have hMkId : ∀ (f : RotFrame → Bool), withMkRotFrameW rtXW mi.c2 mi.s2 mi.fn f =
      f (withMkRotFrameW rtXW mi.c2 mi.s2 mi.fn id) := by
    intro f; cases rtXW; unfold withMkRotFrameW
    cases mi.fn <;> simp only [strictIntW_eq, ↓reduceIte, Bool.false_eq_true, id]
  refine ⟨fx0a, fx0b, fx1a, fx1b, fx2a, fx2b, fy0a, fy0b, fy1a, fy1b, fy2a, fy2b, hexEq, heyEq, ?_⟩
  cases hPrev with
  | none =>
    unfold StreamCert.evalCellBoolNat at hEval
    dsimp only at hEval
    rw [hexEq, heyEq] at hEval
    have hBN := verifyJSideBoolNoPv_eq_BoolNat _ _ _ _ _ _ _ _ _ hEval
    unfold evalWarpSidesStepBool; dsimp only; rw [hMkId]
    exact verifyJSideBoolNat_sound hEps hCp hRfXNew hRfY hn2t_chk hn2tu sides sd st .nil [] hSd .nil hBN
  | some hRfPrev hPvRel =>
    unfold StreamCert.evalCellBoolNat at hEval
    dsimp only at hEval
    rw [bool_rec_ite, hexEq, heyEq] at hEval
    unfold evalWarpSidesStepBool; dsimp only
    cases hEqM : Nat.beq _ mode
    · rw [hEqM] at hEval; simp only [Bool.false_eq_true, ↓reduceIte] at hEval ⊢
      rw [hMkId]
      have hBN := verifyJSideBoolNoPv_eq_BoolNat _ _ _ _ _ _ _ _ _ hEval
      exact verifyJSideBoolNat_sound hEps hCp hRfXNew hRfY hn2t_chk hn2tu sides sd st .nil [] hSd .nil hBN
    · rw [hEqM] at hEval; simp only [↓reduceIte] at hEval ⊢
      exact verifyJSideBoolNat_sound hEps hCp hRfPrev hRfY hn2t_chk hn2tu sides sd st _ _ hSd hPvRel hEval

private theorem evalCellPsNat_sound
    {epsNat : StreamCert.EndPtsNat} {epsW : EndPts8} (hEps : EndPtsRel epsNat epsW)
    {cpNat : StreamCert.Pool32 StreamCert.ConeValNat} {cpW : ConePoolWide} (hCp : ConePoolRel cpNat cpW)
    {sd : StreamCert.SideDeckNat} {st : List SideChoices} (hSd : SideDeckRel sd st)
    {rtXNat : StreamCert.RotTickNat} {rtXW : RotTick} (hRtX : RotTickRel rtXNat rtXW)
    {rfYNat : StreamCert.RotFrameNat} {rfYW : RotFrame} (hRfY : RotFrameRel rfYNat rfYW)
    {n2tu : Nat} {n2t : ℤ} (hn2t_chk : StreamCert.checkN2tNat n2tu = true)
    (hn2tu : (n2tu : ℤ) = (StreamCert.B14_2 : ℤ) + n2t)
    {hrX hrY : StreamCert.HexRowJ} {mode : Nat} (hmode : Nat.ble mode (nat_lit 11) = true)
    {sides : StreamCert.JSide}
    {prevN : Option StreamCert.PrevCellNat} {prevW : Option (Nat × RotFrame × List PrevSide)}
    (hPrev : PrevCellRel prevN prevW) {pvOut : StreamCert.PrevListNat}
    (hEval : StreamCert.evalCellPsNat epsNat cpNat sd rtXNat rfYNat n2tu
      (StreamCert.mkModeInfo mode hrX hrY) mode sides prevN = some pvOut) :
    let mi := StreamCert.mkModeInfo mode hrX hrY
    ∃ fx0a fx0b fx1a fx1b fx2a fx2b fy0a fy0b fy1a fy1b fy2a fy2b : ℤ,
      ∃ psOut : List PrevSide,
        mi.ex = StreamCert.mkExcessEnvNat fx0a fx0b fx1a fx1b fx2a fx2b ∧
        mi.ey = StreamCert.mkExcessEnvNat fy0a fy0b fy1a fy1b fy2a fy2b ∧
        evalWarpSidesStep st rtXW mi.c2 mi.s2 mi.fn
          (mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b)
          ⟨epsW, cpW, rfYW, n2t, mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b⟩
          mode (jSideToBlitz sides) prevW = some psOut ∧
        PrevListRel pvOut psOut := by
  obtain ⟨fx0a, fx0b, fx1a, fx1b, fx2a, fx2b, fy0a, fy0b, fy1a, fy1b, fy2a, fy2b, hexEq, heyEq, _⟩ :=
    withModeHexH_mkModeInfo mode hmode hrX hrY
      (fun _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
  set mi := StreamCert.mkModeInfo mode hrX hrY
  obtain ⟨hc2, hs2⟩ := modeInfo_c2_s2_bounds mode hrX hrY
  have hRfXNew := mkRotFrameNat_rel hRtX mi.c2 mi.s2 mi.fn hc2 hs2
  have hMkId : ∀ (f : RotFrame → Option (List PrevSide)), withMkRotFrameW rtXW mi.c2 mi.s2 mi.fn f =
      f (withMkRotFrameW rtXW mi.c2 mi.s2 mi.fn id) := by
    intro f; cases rtXW; unfold withMkRotFrameW
    cases mi.fn <;> simp only [strictIntW_eq, ↓reduceIte, Bool.false_eq_true, id]
  refine ⟨fx0a, fx0b, fx1a, fx1b, fx2a, fx2b, fy0a, fy0b, fy1a, fy1b, fy2a, fy2b, ?_⟩
  cases hPrev with
  | none =>
    unfold StreamCert.evalCellPsNat at hEval; dsimp only at hEval
    rw [hexEq, heyEq] at hEval
    obtain ⟨psOut, hW, hRel⟩ := verifyJSidePsNat_sound hEps hCp hRfXNew hRfY hn2t_chk hn2tu sides sd st .nil [] pvOut hSd .nil hEval
    refine ⟨psOut, hexEq, heyEq, ?_, hRel⟩
    unfold evalWarpSidesStep; dsimp only; rw [hMkId]; exact hW
  | some hRfPrev hPvRel =>
    unfold StreamCert.evalCellPsNat at hEval; dsimp only at hEval
    rw [bool_rec_ite, hexEq, heyEq] at hEval
    unfold evalWarpSidesStep; dsimp only
    cases hEqM : Nat.beq _ mode
    · rw [hEqM] at hEval; simp only [Bool.false_eq_true, ↓reduceIte] at hEval ⊢
      obtain ⟨psOut, hW, hRel⟩ := verifyJSidePsNat_sound hEps hCp hRfXNew hRfY hn2t_chk hn2tu sides sd st .nil [] pvOut hSd .nil hEval
      refine ⟨psOut, hexEq, heyEq, ?_, hRel⟩
      rw [hMkId]; exact hW
    · rw [hEqM] at hEval; simp only [↓reduceIte] at hEval ⊢
      obtain ⟨psOut, hW, hRel⟩ := verifyJSidePsNat_sound hEps hCp hRfPrev hRfY hn2t_chk hn2tu sides sd st _ _ pvOut hSd hPvRel hEval
      exact ⟨psOut, hexEq, heyEq, hW, hRel⟩

private theorem withRotTickW_id {α : Type} (y : ℤ) (k : RotTick → α) :
    withRotTickW y k = k (withRotTickW y id) := by
  unfold withRotTickW; simp only [strictIntW_eq, id]

private theorem withMkRotFrameW_id {α : Type} (rt : RotTick) (c2 s2 : ℤ) (fn : Bool) (k : RotFrame → α) :
    withMkRotFrameW rt c2 s2 fn k = k (withMkRotFrameW rt c2 s2 fn id) := by
  cases rt; unfold withMkRotFrameW; cases fn <;> simp only [strictIntW_eq, ↓reduceIte, Bool.false_eq_true, id]

private theorem withExcessEnv_id {α : Type} (a0 b0 a1 b1 a2 b2 : ℤ) (k : ExcessEnv → α) :
    withExcessEnv a0 b0 a1 b1 a2 b2 k = k (mkExcessEnv a0 b0 a1 b1 a2 b2) := by
  unfold withExcessEnv mkExcessEnv
  cases (ile a0 uz0 && (ile uz0 b0 && (ile a1 uz0 && (ile uz0 b1 && (ile a2 uz0 && ile uz0 b2))))) <;> rfl

private noncomputable def runJCell (epsNat : StreamCert.EndPtsNat)
    (sd : StreamCert.SideDeckNat) (cpNat : StreamCert.Pool32 StreamCert.ConeValNat)
    (startPos : Bool) (cells : StreamCert.JCell) :
    ℤ → StreamCert.RotTickNat → StreamCert.HexRowJ → Option StreamCert.PrevCellNat → Bool :=
  StreamCert.JCell.rec
    (StreamCert.cellLastNrStep epsNat cpNat startPos)
    (StreamCert.cellLastPlStep epsNat sd cpNat startPos)
    (StreamCert.cellNrStep epsNat cpNat)
    (StreamCert.cellPlBStep epsNat sd cpNat)
    (StreamCert.cellPlPStep epsNat sd cpNat)
    cells

private theorem runJCell_lastNr (epsNat : StreamCert.EndPtsNat) (sd : StreamCert.SideDeckNat)
    (cpNat : StreamCert.Pool32 StreamCert.ConeValNat) (startPos : Bool)
    (y : ℤ) (w0 w1 w2 w3 w4 w5 : Nat) :
    runJCell epsNat sd cpNat startPos (.lastNr y w0 w1 w2 w3 w4 w5) =
      StreamCert.cellLastNrStep epsNat cpNat startPos y w0 w1 w2 w3 w4 w5 := rfl

private theorem runJCell_lastPl (epsNat : StreamCert.EndPtsNat) (sd : StreamCert.SideDeckNat)
    (cpNat : StreamCert.Pool32 StreamCert.ConeValNat) (startPos : Bool)
    (y : ℤ) (w0 w1 w2 w3 w4 w5 mode : Nat) (sides : StreamCert.JSide) :
    runJCell epsNat sd cpNat startPos (.lastPl y w0 w1 w2 w3 w4 w5 mode sides) =
      StreamCert.cellLastPlStep epsNat sd cpNat startPos y w0 w1 w2 w3 w4 w5 mode sides := rfl

private theorem runJCell_nr (epsNat : StreamCert.EndPtsNat) (sd : StreamCert.SideDeckNat)
    (cpNat : StreamCert.Pool32 StreamCert.ConeValNat) (startPos : Bool)
    (y : ℤ) (w0 w1 w2 w3 w4 w5 : Nat) (rest : StreamCert.JCell) :
    runJCell epsNat sd cpNat startPos (.nr y w0 w1 w2 w3 w4 w5 rest) =
      StreamCert.cellNrStep epsNat cpNat y w0 w1 w2 w3 w4 w5 rest
        (runJCell epsNat sd cpNat startPos rest) := rfl

private theorem runJCell_plB (epsNat : StreamCert.EndPtsNat) (sd : StreamCert.SideDeckNat)
    (cpNat : StreamCert.Pool32 StreamCert.ConeValNat) (startPos : Bool)
    (y : ℤ) (w0 w1 w2 w3 w4 w5 mode : Nat) (sides : StreamCert.JSide) (rest : StreamCert.JCell) :
    runJCell epsNat sd cpNat startPos (.plB y w0 w1 w2 w3 w4 w5 mode sides rest) =
      StreamCert.cellPlBStep epsNat sd cpNat y w0 w1 w2 w3 w4 w5 mode sides rest
        (runJCell epsNat sd cpNat startPos rest) := rfl

private theorem runJCell_plP (epsNat : StreamCert.EndPtsNat) (sd : StreamCert.SideDeckNat)
    (cpNat : StreamCert.Pool32 StreamCert.ConeValNat) (startPos : Bool)
    (y : ℤ) (w0 w1 w2 w3 w4 w5 mode : Nat) (sides : StreamCert.JSide) (rest : StreamCert.JCell) :
    runJCell epsNat sd cpNat startPos (.plP y w0 w1 w2 w3 w4 w5 mode sides rest) =
      StreamCert.cellPlPStep epsNat sd cpNat y w0 w1 w2 w3 w4 w5 mode sides rest
        (runJCell epsNat sd cpNat startPos rest) := rfl

private theorem verifyJCellRec_sound
    {epsNat : StreamCert.EndPtsNat} {epsW : EndPts8} (hEps : EndPtsRel epsNat epsW)
    {cpNat : StreamCert.Pool32 StreamCert.ConeValNat} {cpW : ConePoolWide} (hCp : ConePoolRel cpNat cpW)
    {sd : StreamCert.SideDeckNat} {st : List SideChoices} (hSd : SideDeckRel sd st)
    (startPos : Bool) :
    ∀ (cells : StreamCert.JCell) (x : ℤ)
      (rtXNat : StreamCert.RotTickNat) (rtXW : RotTick) (hrX : StreamCert.HexRowJ)
      (prevN : Option StreamCert.PrevCellNat) (prevW : Option (Nat × RotFrame × List PrevSide)),
      RotTickRel rtXNat rtXW → PrevCellRel prevN prevW →
      runJCell epsNat sd cpNat startPos cells x rtXNat hrX prevN = true →
      verifyWarpCells epsW st cpW startPos x rtXW (hexRowJToW hrX) prevW (jCellToBlitz cells) = true
  | .lastNr y w0 w1 w2 w3 w4 w5, x, rtXNat, rtXW, hrX, prevN, prevW, _, _, h => by
    rw [runJCell_lastNr] at h
    dsimp only [jCellToBlitz, verifyWarpCells]
    unfold StreamCert.cellLastNrStep at h
    rw [bool_rec_ite, bool_rec_ite, ileJ_eq] at h
    cases hle : ile y x
    · rw [hle] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hTick : StreamCert.checkTickJ y
      · rw [hTick] at h; simp at h
      · rw [hTick] at h; simp only [↓reduceIte] at h
        have hRtY := mkRotTickNat_rel y hTick
        rw [strictIntW_eq, withRotTickW_id]
        cases hHrY : StreamCert.evalHexRowOptNat epsNat cpNat (StreamCert.mkRotTickNat y) w0 w1 w2 w3 w4 w5 with
        | none => rw [hHrY] at h; cases h
        | some hrY =>
          rw [hHrY] at h; dsimp only at h
          rw [evalHexRowOptNat_sound hEps hCp hRtY _ _ _ _ _ _ hHrY]; dsimp only
          rw [bool_rec_ite, bool_rec_ite, bool_rec_ite] at h
          have hz0 : StreamCert.uz0 = uz0 := rfl
          have hzS : StreamCert.uzS = uzS := rfl
          have hzT2 : StreamCert.uzT2 = uzT2 := rfl
          simp only [hz0, hzS, hzT2, iltJ_eq, isubJ_eq, imulJ_eq, cdivPosZJ_eq, inegJ_eq,
                     iminJ_eq, imaxJ_eq, mismLoJ_eq, mismHiJ_eq, strictIntW_eq] at h ⊢
          cases hEnd : (if startPos then ilt (mismHiW (hexRowJToW hrY)) uz0 else ilt uz0 (mismLoW (hexRowJToW hrY)))
          · rw [hEnd] at h; simp at h
          · rw [hEnd] at h; simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
            cases hIlt : ilt (cdivPosZW (imulW uzS (imulW (isubW y x) (isubW y x))) uzT2) (imin (mismLoW (hexRowJToW hrX)) (mismLoW (hexRowJToW hrY)))
            · rw [hIlt] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢; exact h
            · simp only [Bool.true_or]
    · rw [hle] at h; simp at h
  | .lastPl y w0 w1 w2 w3 w4 w5 mode sides, x, rtXNat, rtXW, hrX, prevN, prevW, hRtX, hPrev, h => by
    rw [runJCell_lastPl] at h
    dsimp only [jCellToBlitz, verifyWarpCells]
    unfold StreamCert.cellLastPlStep at h
    rw [bool_rec_ite, bool_rec_ite, ileJ_eq] at h
    cases hle : ile y x
    · rw [hle] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [bandJ_eq] at h
      cases hTM : (StreamCert.checkTickJ y && Nat.ble mode (nat_lit 11))
      · rw [hTM] at h; simp at h
      · rw [hTM] at h; simp only [↓reduceIte] at h
        rw [Bool.and_eq_true] at hTM; rcases hTM with ⟨hTick, hmode⟩
        have hRtY := mkRotTickNat_rel y hTick
        simp only [strictIntW_eq, Bool.false_eq_true, ↓reduceIte]
        rw [withRotTickW_id]
        cases hHrY : StreamCert.evalHexRowOptNat epsNat cpNat (StreamCert.mkRotTickNat y) w0 w1 w2 w3 w4 w5 with
        | none => rw [hHrY] at h; cases h
        | some hrY =>
          rw [hHrY] at h; dsimp only at h
          rw [evalHexRowOptNat_sound hEps hCp hRtY _ _ _ _ _ _ hHrY]; dsimp only
          rw [bool_rec_ite, bool_rec_ite, bool_rec_ite] at h
          have hz0 : StreamCert.uz0 = uz0 := rfl
          have hz2 : StreamCert.uz2 = uz2 := rfl
          have hzS : StreamCert.uzS = uzS := rfl
          have hzT2 : StreamCert.uzT2 = uzT2 := rfl
          simp only [hz0, iltJ_eq, mismLoJ_eq, mismHiJ_eq] at h
          cases hEnd : (if startPos then ilt (mismHiW (hexRowJToW hrY)) uz0 else ilt uz0 (mismLoW (hexRowJToW hrY)))
          · rw [hEnd] at h; simp at h
          · rw [hEnd] at h; simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
            set n2t := inegW (imulW uz2 (cdivPosZW (imulW uzS (imulW (isubW y x) (isubW y x))) uzT2))
            have hn2tEq : StreamCert.inegJ (StreamCert.imulJ StreamCert.uz2 (StreamCert.cdivPosZJ (StreamCert.imulJ StreamCert.uzS (StreamCert.imulJ (StreamCert.isubJ y x) (StreamCert.isubJ y x))) StreamCert.uzT2)) = n2t := by
              simp only [hz2, hzS, hzT2, inegJ_eq, imulJ_eq, cdivPosZJ_eq, isubJ_eq]; rfl
            rw [hn2tEq] at h
            cases hn2tChk : StreamCert.checkN2tNat (StreamCert.intToBiased n2t StreamCert.B14_2)
            · rw [hn2tChk] at h; simp at h
            · rw [hn2tChk] at h; simp only [↓reduceIte] at h
              obtain ⟨hc2, hs2⟩ := modeInfo_c2_s2_bounds mode hrX hrY
              have hRfY := mkRotFrameNat_rel hRtY (StreamCert.mkModeInfo mode hrX hrY).c2 (StreamCert.mkModeInfo mode hrX hrY).s2 (StreamCert.mkModeInfo mode hrX hrY).fn hc2 hs2
              have hn2tu := checkN2tNat_eq_biased hn2tChk
              obtain ⟨fx0a, fx0b, fx1a, fx1b, fx2a, fx2b, fy0a, fy0b, fy1a, fy1b, fy2a, fy2b, hexEq, heyEq, hStepW⟩ :=
                evalCellBoolNat_sound hEps hCp hSd hRtX hRfY hn2tChk hn2tu hmode hPrev h
              obtain ⟨fx0a', fx0b', fx1a', fx1b', fx2a', fx2b', fy0a', fy0b', fy1a', fy1b', fy2a', fy2b', hexEq', heyEq', hModeW⟩ :=
                withModeHexH_mkModeInfo mode hmode hrX hrY
                  (fun c2 s2 fn _ _ exW eyW =>
                    evalWarpSidesStepBool st rtXW c2 s2 fn exW
                      ⟨epsW, cpW, withMkRotFrameW (withRotTickW y id) c2 s2 fn id, n2t, eyW⟩
                      mode (jSideToBlitz sides) prevW)
                  (fun c2 s2 fn a0 b0 a1 b1 a2 b2 d0 e0 d1 e1 d2 e2 =>
                    withMkRotFrameW (withRotTickW y id) c2 s2 fn fun rfY =>
                    withExcessEnv a0 b0 a1 b1 a2 b2 fun ex =>
                    withExcessEnv d0 e0 d1 e1 d2 e2 fun ey =>
                      evalWarpSidesStepBool st rtXW c2 s2 fn ex ⟨epsW, cpW, rfY, n2t, ey⟩ mode (jSideToBlitz sides) prevW)
                  (fun c2 s2 fn a0 b0 a1 b1 a2 b2 d0 e0 d1 e1 d2 e2 => by
                    symm; rw [withMkRotFrameW_id, withExcessEnv_id, withExcessEnv_id])
              rw [hModeW]
              have hExW : mkExcessEnv fx0a' fx0b' fx1a' fx1b' fx2a' fx2b' = mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b := by
                have h1 := hexEq'.symm.trans hexEq
                injection h1 with hs _ _ _ _ _ _ ha0 hb0 ha1 hb1 ha2 hb2
                subst ha0 hb0 ha1 hb1 ha2 hb2; rfl
              have hEyW : mkExcessEnv fy0a' fy0b' fy1a' fy1b' fy2a' fy2b' = mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b := by
                have h1 := heyEq'.symm.trans heyEq
                injection h1 with hs _ _ _ _ _ _ ha0 hb0 ha1 hb1 ha2 hb2
                subst ha0 hb0 ha1 hb1 ha2 hb2; rfl
              rw [hExW, hEyW]; exact hStepW
    · rw [hle] at h; simp at h
  | .nr y w0 w1 w2 w3 w4 w5 rest, x, rtXNat, rtXW, hrX, prevN, prevW, _, _, h => by
    rw [runJCell_nr] at h
    obtain ⟨hdR, tlR, hRestEq⟩ := jcellToBlitz_nonempty rest
    dsimp only [jCellToBlitz]
    rw [hRestEq]
    dsimp only [verifyWarpCells]
    unfold StreamCert.cellNrStep at h
    rw [bool_rec_ite, bool_rec_ite, ileJ_eq] at h
    cases hle : ile y x
    · rw [hle] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hTick : StreamCert.checkTickJ y
      · rw [hTick] at h; simp at h
      · rw [hTick] at h; simp only [↓reduceIte] at h
        have hRtY := mkRotTickNat_rel y hTick
        simp only [strictIntW_eq, Bool.false_eq_true, ↓reduceIte]
        rw [withRotTickW_id]
        cases hHrY : StreamCert.evalHexRowOptNat epsNat cpNat (StreamCert.mkRotTickNat y) w0 w1 w2 w3 w4 w5 with
        | none => rw [hHrY] at h; cases h
        | some hrY =>
          rw [hHrY] at h; dsimp only at h
          rw [evalHexRowOptNat_sound hEps hCp hRtY _ _ _ _ _ _ hHrY]; dsimp only
          rw [bool_rec_ite, bool_rec_ite] at h
          have hzS : StreamCert.uzS = uzS := rfl
          have hzT2 : StreamCert.uzT2 = uzT2 := rfl
          simp only [hzS, hzT2, iltJ_eq, isubJ_eq, imulJ_eq, cdivPosZJ_eq, inegJ_eq,
                     iminJ_eq, imaxJ_eq, mismLoJ_eq, mismHiJ_eq] at h ⊢
          set ok := (ilt (cdivPosZW (imulW uzS (imulW (isubW y x) (isubW y x))) uzT2)
                       (imin (mismLoW (hexRowJToW hrX)) (mismLoW (hexRowJToW hrY))) ||
                     ilt (imax (mismHiW (hexRowJToW hrX)) (mismHiW (hexRowJToW hrY)))
                       (inegW (cdivPosZW (imulW uzS (imulW (isubW y x) (isubW y x))) uzT2)))
          have hokIte : (if ilt (cdivPosZW (imulW uzS (imulW (isubW y x) (isubW y x))) uzT2)
              (imin (mismLoW (hexRowJToW hrX)) (mismLoW (hexRowJToW hrY))) then true
            else ilt (imax (mismHiW (hexRowJToW hrX)) (mismHiW (hexRowJToW hrY)))
              (inegW (cdivPosZW (imulW uzS (imulW (isubW y x) (isubW y x))) uzT2))) = ok := by
            dsimp [ok]; cases ilt _ _ <;> rfl
          rw [hokIte] at h
          cases hok : ok
          · rw [hok] at h; simp at h
          · rw [hok] at h; simp only [↓reduceIte, Bool.true_and] at h ⊢
            rw [← hRestEq]
            exact verifyJCellRec_sound hEps hCp hSd startPos rest y _ _ hrY none none hRtY .none h
    · rw [hle] at h; simp at h
  | .plB y w0 w1 w2 w3 w4 w5 mode sides rest, x, rtXNat, rtXW, hrX, prevN, prevW, hRtX, hPrev, h => by
    rw [runJCell_plB] at h
    obtain ⟨hdR, tlR, hRestEq⟩ := jcellToBlitz_nonempty rest
    dsimp only [jCellToBlitz]
    rw [hRestEq]; dsimp only [verifyWarpCells]
    unfold StreamCert.cellPlBStep at h
    rw [bool_rec_ite, bool_rec_ite, ileJ_eq] at h
    cases hle : ile y x
    · rw [hle] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [bandJ_eq, bandJ_eq, bool_rec_ite] at h
      cases hGuard : (StreamCert.checkTickJ y && (Nat.ble mode (nat_lit 11) && if StreamCert.jcellNextUsesPrev mode rest then false else true))
      · rw [hGuard] at h; simp at h
      · rw [hGuard] at h; simp only [↓reduceIte] at h
        simp only [Bool.and_eq_true] at hGuard
        rcases hGuard with ⟨hTick, hmode, hNotNext⟩
        have hNextFalse : nextUsesPrev mode (hdR :: tlR) = false := by
          rw [← hRestEq, ← jcellNextUsesPrev_eq]
          cases hU : StreamCert.jcellNextUsesPrev mode rest
          · rfl
          · rw [hU] at hNotNext; simp at hNotNext
        have hRtY := mkRotTickNat_rel y hTick
        simp only [strictIntW_eq, Bool.false_eq_true, ↓reduceIte]
        rw [withRotTickW_id]
        cases hHrY : StreamCert.evalHexRowOptNat epsNat cpNat (StreamCert.mkRotTickNat y) w0 w1 w2 w3 w4 w5 with
        | none => rw [hHrY] at h; cases h
        | some hrY =>
          rw [hHrY] at h; dsimp only at h
          rw [evalHexRowOptNat_sound hEps hCp hRtY _ _ _ _ _ _ hHrY]; dsimp only
          rw [bool_rec_ite, bool_rec_ite] at h
          have hz2 : StreamCert.uz2 = uz2 := rfl
          have hzS : StreamCert.uzS = uzS := rfl
          have hzT2 : StreamCert.uzT2 = uzT2 := rfl
          set n2t := inegW (imulW uz2 (cdivPosZW (imulW uzS (imulW (isubW y x) (isubW y x))) uzT2))
          have hn2tEq : StreamCert.inegJ (StreamCert.imulJ StreamCert.uz2 (StreamCert.cdivPosZJ (StreamCert.imulJ StreamCert.uzS (StreamCert.imulJ (StreamCert.isubJ y x) (StreamCert.isubJ y x))) StreamCert.uzT2)) = n2t := by
            simp only [hz2, hzS, hzT2, inegJ_eq, imulJ_eq, cdivPosZJ_eq, isubJ_eq]; rfl
          rw [hn2tEq] at h
          cases hn2tChk : StreamCert.checkN2tNat (StreamCert.intToBiased n2t StreamCert.B14_2)
          · rw [hn2tChk] at h; simp at h
          · rw [hn2tChk] at h; simp only [↓reduceIte] at h
            cases hEv : StreamCert.evalCellBoolNat epsNat cpNat sd rtXNat _ (StreamCert.intToBiased n2t StreamCert.B14_2) _ mode sides prevN
            · rw [hEv] at h; simp at h
            · rw [hEv] at h; simp only [↓reduceIte] at h
              obtain ⟨hc2, hs2⟩ := modeInfo_c2_s2_bounds mode hrX hrY
              have hRfY := mkRotFrameNat_rel hRtY (StreamCert.mkModeInfo mode hrX hrY).c2 (StreamCert.mkModeInfo mode hrX hrY).s2 (StreamCert.mkModeInfo mode hrX hrY).fn hc2 hs2
              have hn2tu := checkN2tNat_eq_biased hn2tChk
              obtain ⟨fx0a, fx0b, fx1a, fx1b, fx2a, fx2b, fy0a, fy0b, fy1a, fy1b, fy2a, fy2b, hexEq, heyEq, hStepW⟩ :=
                evalCellBoolNat_sound hEps hCp hSd hRtX hRfY hn2tChk hn2tu hmode hPrev hEv
              have hTailW := verifyJCellRec_sound hEps hCp hSd startPos rest y _ _ hrY none none hRtY .none h
              rw [hRestEq] at hTailW
              obtain ⟨fx0a', fx0b', fx1a', fx1b', fx2a', fx2b', fy0a', fy0b', fy1a', fy1b', fy2a', fy2b', hexEq', heyEq', hModeW⟩ :=
                withModeHexH_mkModeInfo mode hmode hrX hrY
                  (fun c2 s2 fn _ _ exW eyW =>
                    evalWarpSidesStepBool st rtXW c2 s2 fn exW
                      ⟨epsW, cpW, withMkRotFrameW (withRotTickW y id) c2 s2 fn id, n2t, eyW⟩
                      mode (jSideToBlitz sides) prevW &&
                    verifyWarpCells epsW st cpW startPos y (withRotTickW y id) (hexRowJToW hrY) none (hdR :: tlR))
                  (fun c2 s2 fn a0 b0 a1 b1 a2 b2 d0 e0 d1 e1 d2 e2 =>
                    withMkRotFrameW (withRotTickW y id) c2 s2 fn fun rfY =>
                    withExcessEnv a0 b0 a1 b1 a2 b2 fun ex =>
                    withExcessEnv d0 e0 d1 e1 d2 e2 fun ey =>
                      if nextUsesPrev mode (hdR :: tlR) then
                        match evalWarpSidesStep st rtXW c2 s2 fn ex ⟨epsW, cpW, rfY, n2t, ey⟩ mode (jSideToBlitz sides) prevW with
                        | none => false
                        | some nextPs =>
                          verifyWarpCells epsW st cpW startPos y (withRotTickW y id) (hexRowJToW hrY) (some (mode, rfY, nextPs)) (hdR :: tlR)
                      else
                        evalWarpSidesStepBool st rtXW c2 s2 fn ex ⟨epsW, cpW, rfY, n2t, ey⟩ mode (jSideToBlitz sides) prevW &&
                        verifyWarpCells epsW st cpW startPos y (withRotTickW y id) (hexRowJToW hrY) none (hdR :: tlR))
                  (fun c2 s2 fn a0 b0 a1 b1 a2 b2 d0 e0 d1 e1 d2 e2 => by
                    symm
                    rw [withMkRotFrameW_id, withExcessEnv_id, withExcessEnv_id, hNextFalse]
                    simp only [Bool.false_eq_true, ↓reduceIte])
              refine Eq.trans hModeW ?_
              have hExW : mkExcessEnv fx0a' fx0b' fx1a' fx1b' fx2a' fx2b' = mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b := by
                have h1 := hexEq'.symm.trans hexEq
                injection h1 with _ _ _ _ _ _ _ ha0 hb0 ha1 hb1 ha2 hb2
                subst ha0 hb0 ha1 hb1 ha2 hb2; rfl
              have hEyW : mkExcessEnv fy0a' fy0b' fy1a' fy1b' fy2a' fy2b' = mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b := by
                have h1 := heyEq'.symm.trans heyEq
                injection h1 with _ _ _ _ _ _ _ ha0 hb0 ha1 hb1 ha2 hb2
                subst ha0 hb0 ha1 hb1 ha2 hb2; rfl
              rw [hExW, hEyW, hStepW, hTailW]; rfl
    · rw [hle] at h; simp at h
  | .plP y w0 w1 w2 w3 w4 w5 mode sides rest, x, rtXNat, rtXW, hrX, prevN, prevW, hRtX, hPrev, h => by
    rw [runJCell_plP] at h
    obtain ⟨hdR, tlR, hRestEq⟩ := jcellToBlitz_nonempty rest
    dsimp only [jCellToBlitz]
    rw [hRestEq]; dsimp only [verifyWarpCells]
    unfold StreamCert.cellPlPStep at h
    rw [bool_rec_ite, bool_rec_ite, ileJ_eq] at h
    cases hle : ile y x
    · rw [hle] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [bandJ_eq, bandJ_eq] at h
      cases hGuard : (StreamCert.checkTickJ y && (Nat.ble mode (nat_lit 11) && StreamCert.jcellNextUsesPrev mode rest))
      · rw [hGuard] at h; simp at h
      · rw [hGuard] at h; simp only [↓reduceIte] at h
        simp only [Bool.and_eq_true] at hGuard
        rcases hGuard with ⟨hTick, hmode, hNext⟩
        have hNextTrue : nextUsesPrev mode (hdR :: tlR) = true := by
          rw [← hRestEq, ← jcellNextUsesPrev_eq]; exact hNext
        have hRtY := mkRotTickNat_rel y hTick
        simp only [strictIntW_eq, Bool.false_eq_true, ↓reduceIte]
        rw [withRotTickW_id]
        cases hHrY : StreamCert.evalHexRowOptNat epsNat cpNat (StreamCert.mkRotTickNat y) w0 w1 w2 w3 w4 w5 with
        | none => rw [hHrY] at h; cases h
        | some hrY =>
          rw [hHrY] at h; dsimp only at h
          rw [evalHexRowOptNat_sound hEps hCp hRtY _ _ _ _ _ _ hHrY]; dsimp only
          rw [bool_rec_ite] at h
          have hz2 : StreamCert.uz2 = uz2 := rfl
          have hzS : StreamCert.uzS = uzS := rfl
          have hzT2 : StreamCert.uzT2 = uzT2 := rfl
          set n2t := inegW (imulW uz2 (cdivPosZW (imulW uzS (imulW (isubW y x) (isubW y x))) uzT2))
          have hn2tEq : StreamCert.inegJ (StreamCert.imulJ StreamCert.uz2 (StreamCert.cdivPosZJ (StreamCert.imulJ StreamCert.uzS (StreamCert.imulJ (StreamCert.isubJ y x) (StreamCert.isubJ y x))) StreamCert.uzT2)) = n2t := by
            simp only [hz2, hzS, hzT2, inegJ_eq, imulJ_eq, cdivPosZJ_eq, isubJ_eq]; rfl
          rw [hn2tEq] at h
          cases hn2tChk : StreamCert.checkN2tNat (StreamCert.intToBiased n2t StreamCert.B14_2)
          · rw [hn2tChk] at h; simp at h
          · rw [hn2tChk] at h; simp only [↓reduceIte] at h
            cases hEv : StreamCert.evalCellPsNat epsNat cpNat sd rtXNat _ (StreamCert.intToBiased n2t StreamCert.B14_2) _ mode sides prevN with
            | none => rw [hEv] at h; cases h
            | some pvOut =>
              rw [hEv] at h; dsimp only at h
              obtain ⟨hc2, hs2⟩ := modeInfo_c2_s2_bounds mode hrX hrY
              have hRfY := mkRotFrameNat_rel hRtY (StreamCert.mkModeInfo mode hrX hrY).c2 (StreamCert.mkModeInfo mode hrX hrY).s2 (StreamCert.mkModeInfo mode hrX hrY).fn hc2 hs2
              have hn2tu := checkN2tNat_eq_biased hn2tChk
              obtain ⟨fx0a, fx0b, fx1a, fx1b, fx2a, fx2b, fy0a, fy0b, fy1a, fy1b, fy2a, fy2b, psOut, hexEq, heyEq, hStepW, hPvOutRel⟩ :=
                evalCellPsNat_sound hEps hCp hSd hRtX hRfY hn2tChk hn2tu hmode hPrev hEv
              have hTailW := verifyJCellRec_sound hEps hCp hSd startPos rest y _ _ hrY
                (some ⟨mode, _, pvOut⟩) (some (mode, _, psOut)) hRtY (.some hRfY hPvOutRel) h
              rw [hRestEq] at hTailW
              obtain ⟨fx0a', fx0b', fx1a', fx1b', fx2a', fx2b', fy0a', fy0b', fy1a', fy1b', fy2a', fy2b', hexEq', heyEq', hModeW⟩ :=
                withModeHexH_mkModeInfo mode hmode hrX hrY
                  (fun c2 s2 fn _ _ exW eyW =>
                    match evalWarpSidesStep st rtXW c2 s2 fn exW
                      ⟨epsW, cpW, withMkRotFrameW (withRotTickW y id) c2 s2 fn id, n2t, eyW⟩
                      mode (jSideToBlitz sides) prevW with
                    | none => false
                    | some nextPs =>
                      verifyWarpCells epsW st cpW startPos y (withRotTickW y id) (hexRowJToW hrY)
                        (some (mode, withMkRotFrameW (withRotTickW y id) c2 s2 fn id, nextPs)) (hdR :: tlR))
                  (fun c2 s2 fn a0 b0 a1 b1 a2 b2 d0 e0 d1 e1 d2 e2 =>
                    withMkRotFrameW (withRotTickW y id) c2 s2 fn fun rfY =>
                    withExcessEnv a0 b0 a1 b1 a2 b2 fun ex =>
                    withExcessEnv d0 e0 d1 e1 d2 e2 fun ey =>
                      if nextUsesPrev mode (hdR :: tlR) then
                        match evalWarpSidesStep st rtXW c2 s2 fn ex ⟨epsW, cpW, rfY, n2t, ey⟩ mode (jSideToBlitz sides) prevW with
                        | none => false
                        | some nextPs =>
                          verifyWarpCells epsW st cpW startPos y (withRotTickW y id) (hexRowJToW hrY) (some (mode, rfY, nextPs)) (hdR :: tlR)
                      else
                        evalWarpSidesStepBool st rtXW c2 s2 fn ex ⟨epsW, cpW, rfY, n2t, ey⟩ mode (jSideToBlitz sides) prevW &&
                        verifyWarpCells epsW st cpW startPos y (withRotTickW y id) (hexRowJToW hrY) none (hdR :: tlR))
                  (fun c2 s2 fn a0 b0 a1 b1 a2 b2 d0 e0 d1 e1 d2 e2 => by
                    symm
                    rw [withMkRotFrameW_id, withExcessEnv_id, withExcessEnv_id, hNextTrue]
                    simp only [↓reduceIte])
              refine Eq.trans hModeW ?_
              have hExW : mkExcessEnv fx0a' fx0b' fx1a' fx1b' fx2a' fx2b' = mkExcessEnv fx0a fx0b fx1a fx1b fx2a fx2b := by
                have h1 := hexEq'.symm.trans hexEq
                injection h1 with _ _ _ _ _ _ _ ha0 hb0 ha1 hb1 ha2 hb2
                subst ha0 hb0 ha1 hb1 ha2 hb2; rfl
              have hEyW : mkExcessEnv fy0a' fy0b' fy1a' fy1b' fy2a' fy2b' = mkExcessEnv fy0a fy0b fy1a fy1b fy2a fy2b := by
                have h1 := heyEq'.symm.trans heyEq
                injection h1 with _ _ _ _ _ _ _ ha0 hb0 ha1 hb1 ha2 hb2
                subst ha0 hb0 ha1 hb1 ha2 hb2; rfl
              rw [hExW, hEyW, hStepW]; exact hTailW
    · rw [hle] at h; simp at h

/-! ## Source Pool, Cone Pool, Fixed Leaf, Bracket Leaf, and Node Soundness -/

private theorem projEPSigned_eq {epNat : StreamCert.SegEPNat} {epW : SegEP}
    (hRel : SegEPRel epNat epW) (ux uy : ℤ) :
    StreamCert.projEPSigned epNat ux uy = projEPW epW ux uy := by
  rcases hRel with ⟨rfl, _⟩
  unfold StreamCert.projEPSigned projEPW
  simp only [strictIntW_eq, iaddJ_eq, imulJ_eq, imaxJ_eq, natAbsJ_eq]
  unfold imax; rfl

private theorem withPTreeInsertU_id {α β : Type} (t : PTree α) (idx : Nat) (v : α) (k : PTree α → β) :
    withPTreeInsertU t idx v k = k (ptreeInsertU t idx v) := by
  have h : ∀ (f : Nat) (tr : PTree α) (n : Nat),
      withPTreeInsRaw f tr n v k = k (ptreeInsRaw f tr n v) := by
    intro f; induction f generalizing k with
    | zero => intros; rfl
    | succ f' ih =>
      intro tr n
      cases tr <;> dsimp only [withPTreeInsRaw, ptreeInsRaw] <;>
        (cases Nat.beq n 0
         · simp only [Bool.false_eq_true, ↓reduceIte]
           cases Nat.beq (Nat.mod n 2) 0 <;> simp only [↓reduceIte, Bool.false_eq_true, ih]
         · rfl)
  exact h 12 t idx

private noncomputable def runJSrc (epsNat : StreamCert.EndPtsNat) (bpJ : StreamCert.BasePool128)
    (actJ : StreamCert.Pool32 StreamCert.PlaneJ) (s : StreamCert.JSrc) :
    Nat → StreamCert.Pool32 StreamCert.PlaneJ → Option (StreamCert.Pool32 StreamCert.PlaneJ) :=
  StreamCert.JSrc.rec
    (fun _ acc => some acc)
    (fun bIdx _ ih idx' acc =>
      Bool.rec
        (Option.casesOn (StreamCert.basePoolGet bpJ bIdx) none fun pl =>
          ih (Nat.add idx' 1) (StreamCert.pool32Set acc idx' pl))
        none (Nat.ble (nat_lit 4095) idx'))
    (fun aIdx _ ih idx' acc =>
      Bool.rec
        (Option.casesOn (StreamCert.pool32Get actJ aIdx) none fun pl =>
          ih (Nat.add idx' 1) (StreamCert.pool32Set acc idx' pl))
        none (Nat.ble (nat_lit 4095) idx'))
    (fun m ux uy N _ ih idx' acc =>
      Bool.rec
        (let okNorm := Bool.rec false (StreamCert.ileJ (StreamCert.iaddJ (StreamCert.imulJ ux ux) (StreamCert.imulJ uy uy)) (StreamCert.imulJ N N)) (StreamCert.ileJ StreamCert.uz0 N)
         Bool.rec none
           (let h := StreamCert.iaddJ (StreamCert.imulJ N StreamCert.uzS) (StreamCert.projEPSigned (StreamCert.epsGetNat epsNat m) ux uy)
            ih (Nat.add idx' 1) (StreamCert.pool32Set acc idx' ⟨ux, uy, h⟩))
           okNorm)
        none (Nat.ble (nat_lit 4095) idx'))
    s

private theorem runJSrc_nil (epsNat : StreamCert.EndPtsNat) (bpJ : StreamCert.BasePool128)
    (actJ : StreamCert.Pool32 StreamCert.PlaneJ) (idx : Nat) (acc : StreamCert.Pool32 StreamCert.PlaneJ) :
    runJSrc epsNat bpJ actJ .nil idx acc = some acc := rfl

private theorem runJSrc_bs (epsNat : StreamCert.EndPtsNat) (bpJ : StreamCert.BasePool128)
    (actJ : StreamCert.Pool32 StreamCert.PlaneJ) (bIdx : Nat) (tl : StreamCert.JSrc)
    (idx : Nat) (acc : StreamCert.Pool32 StreamCert.PlaneJ) :
    runJSrc epsNat bpJ actJ (.bs bIdx tl) idx acc =
      Bool.rec
        (Option.casesOn (StreamCert.basePoolGet bpJ bIdx) none fun pl =>
          runJSrc epsNat bpJ actJ tl (Nat.add idx 1) (StreamCert.pool32Set acc idx pl))
        none (Nat.ble (nat_lit 4095) idx) := rfl

private theorem runJSrc_ac (epsNat : StreamCert.EndPtsNat) (bpJ : StreamCert.BasePool128)
    (actJ : StreamCert.Pool32 StreamCert.PlaneJ) (aIdx : Nat) (tl : StreamCert.JSrc)
    (idx : Nat) (acc : StreamCert.Pool32 StreamCert.PlaneJ) :
    runJSrc epsNat bpJ actJ (.ac aIdx tl) idx acc =
      Bool.rec
        (Option.casesOn (StreamCert.pool32Get actJ aIdx) none fun pl =>
          runJSrc epsNat bpJ actJ tl (Nat.add idx 1) (StreamCert.pool32Set acc idx pl))
        none (Nat.ble (nat_lit 4095) idx) := rfl

private theorem runJSrc_dk (epsNat : StreamCert.EndPtsNat) (bpJ : StreamCert.BasePool128)
    (actJ : StreamCert.Pool32 StreamCert.PlaneJ) (m : Nat) (ux uy N : ℤ) (tl : StreamCert.JSrc)
    (idx : Nat) (acc : StreamCert.Pool32 StreamCert.PlaneJ) :
    runJSrc epsNat bpJ actJ (.dk m ux uy N tl) idx acc =
      Bool.rec
        (let okNorm := Bool.rec false (StreamCert.ileJ (StreamCert.iaddJ (StreamCert.imulJ ux ux) (StreamCert.imulJ uy uy)) (StreamCert.imulJ N N)) (StreamCert.ileJ StreamCert.uz0 N)
         Bool.rec none
           (let h := StreamCert.iaddJ (StreamCert.imulJ N StreamCert.uzS) (StreamCert.projEPSigned (StreamCert.epsGetNat epsNat m) ux uy)
            runJSrc epsNat bpJ actJ tl (Nat.add idx 1) (StreamCert.pool32Set acc idx ⟨ux, uy, h⟩))
           okNorm)
        none (Nat.ble (nat_lit 4095) idx) := rfl

private theorem buildJSrcNat_sound
    {epsNat : StreamCert.EndPtsNat} {epsW : EndPts8} (hEps : EndPtsRel epsNat epsW)
    (bp act : PTree (ℤ × ℤ × ℤ))
    {actJ : StreamCert.Pool32 StreamCert.PlaneJ} (hAct : PlanePoolRel actJ act)
    (srcs : StreamCert.JSrc) {spJ : StreamCert.Pool32 StreamCert.PlaneJ}
    (hSome : StreamCert.buildJSrcNat epsNat (toBasePool128 bp) actJ srcs = some spJ) :
    ∃ stTree : PTree (ℤ × ℤ × ℤ),
      buildSrcTreeW epsW bp act (jSrcToFast srcs) (nat_lit 0) .empty = some stTree ∧
      PlanePoolRel spJ stTree := by
  have hLoop : ∀ (s : StreamCert.JSrc) (idx : Nat)
      (accJ : StreamCert.Pool32 StreamCert.PlaneJ) (accW : PTree (ℤ × ℤ × ℤ))
      (outJ : StreamCert.Pool32 StreamCert.PlaneJ),
      PlanePoolRel accJ accW →
      runJSrc epsNat (toBasePool128 bp) actJ s idx accJ = some outJ →
      ∃ outW : PTree (ℤ × ℤ × ℤ),
        buildSrcTreeW epsW bp act (jSrcToFast s) idx accW = some outW ∧
        PlanePoolRel outJ outW := by
    intro s; induction s with
    | nil =>
      intro idx accJ accW outJ hRel h0
      rw [runJSrc_nil] at h0
      injection h0 with hEq; subst hEq
      exact ⟨accW, rfl, hRel⟩
    | bs bIdx tl ih =>
      intro idx accJ accW outJ hRel hs
      rw [runJSrc_bs] at hs
      dsimp only [jSrcToFast, buildSrcTreeW]
      rw [bool_rec_ite] at hs
      cases h4095 : Nat.ble (nat_lit 4095) idx
      · rw [h4095] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
        have hidx : idx ≤ 4094 := by
          have : ¬ 4095 ≤ idx := fun h => by rw [Nat.ble_eq.mpr h] at h4095; cases h4095
          omega
        rw [basePoolGet_toBasePool128] at hs
        dsimp only [evalWarpPlaneSrc]
        cases hFind : ptreeFindU bp bIdx with
        | none => rw [hFind] at hs; cases hs
        | some pl =>
          rw [hFind] at hs; dsimp only [Option.map] at hs ⊢
          rw [strictNatW_eq, withPTreeInsertU_id]
          exact ih (Nat.add idx 1) _ _ outJ (planePoolRel_insert hRel idx pl hidx) hs
      · rw [h4095] at hs; simp at hs
    | ac aIdx tl ih =>
      intro idx accJ accW outJ hRel hs
      rw [runJSrc_ac] at hs
      dsimp only [jSrcToFast, buildSrcTreeW]
      rw [bool_rec_ite] at hs
      cases h4095 : Nat.ble (nat_lit 4095) idx
      · rw [h4095] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
        have hidx : idx ≤ 4094 := by
          have : ¬ 4095 ≤ idx := fun h => by rw [Nat.ble_eq.mpr h] at h4095; cases h4095
          omega
        rw [hAct aIdx] at hs
        dsimp only [evalWarpPlaneSrc]
        cases hFind : ptreeFindU act aIdx with
        | none => rw [hFind] at hs; cases hs
        | some pl =>
          rw [hFind] at hs; dsimp only [Option.map] at hs ⊢
          rw [strictNatW_eq, withPTreeInsertU_id]
          exact ih (Nat.add idx 1) _ _ outJ (planePoolRel_insert hRel idx pl hidx) hs
      · rw [h4095] at hs; simp at hs
    | dk m ux uy N tl ih =>
      intro idx accJ accW outJ hRel hs
      rw [runJSrc_dk] at hs
      dsimp only [jSrcToFast, buildSrcTreeW, evalWarpPlaneSrc]
      rw [bool_rec_ite] at hs
      cases h4095 : Nat.ble (nat_lit 4095) idx
      · rw [h4095] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
        have hidx : idx ≤ 4094 := by
          have : ¬ 4095 ≤ idx := fun h => by rw [Nat.ble_eq.mpr h] at h4095; cases h4095
          omega
        rw [bool_rec_ite, bool_rec_ite] at hs
        have hz0 : StreamCert.uz0 = uz0 := rfl
        have hzS : StreamCert.uzS = uzS := rfl
        simp only [hz0, hzS, ileJ_eq, iaddJ_eq, imulJ_eq] at hs
        have hNormIte : (if ile uz0 N then ile (iaddW (imulW ux ux) (imulW uy uy)) (imulW N N) else false) =
            (ile uz0 N && ile (iaddW (imulW ux ux) (imulW uy uy)) (imulW N N)) := by
          cases ile uz0 N <;> rfl
        rw [hNormIte] at hs
        cases hNorm : (ile uz0 N && ile (iaddW (imulW ux ux) (imulW uy uy)) (imulW N N))
        · rw [hNorm] at hs; simp at hs
        · rw [hNorm] at hs; simp only [↓reduceIte, strictIntW_eq, strictNatW_eq, withPTreeInsertU_id] at hs ⊢
          have hEpEq : epsGetT epsW m = epsGetB epsW m := by cases epsW; rfl
          rw [projEPSigned_eq (hEps m)] at hs
          rw [hEpEq]
          exact ih (Nat.add idx 1) _ _ outJ (planePoolRel_insert hRel idx (ux, uy, _) hidx) hs
      · rw [h4095] at hs; simp at hs
  exact hLoop srcs 0 StreamCert.pool32Empty .empty spJ planePoolRel_empty hSome

private theorem conePoolGetB_mkConePoolWide (ct : PTree ConeVal) (i : Nat) :
    conePoolGetB (mkConePoolWide ct) (i + 8) = ptreeFindU ct i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7
  | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | k + 16 =>
    unfold conePoolGetB mkConePoolWide
    have hble : Nat.ble (k + 16 + 8) (nat_lit 23) = false :=
      Bool.eq_false_iff.mpr (fun ht => by have hle : k + 16 + 8 ≤ 23 := Nat.ble_eq.mp ht; omega)
    rw [hble]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : Nat.sub (k + 16 + 8) (nat_lit 8) = k + 16 := by change (k + 16 + 8) - 8 = k + 16; omega
    rw [hsub]

private noncomputable def runJCone (spJ : StreamCert.Pool32 StreamCert.PlaneJ) (c : StreamCert.JCone) :
    Nat → StreamCert.Pool32 StreamCert.ConeValNat → Option (StreamCert.Pool32 StreamCert.ConeValNat) :=
  StreamCert.JCone.rec
    (fun _ acc => some acc)
    (fun ia ib _ ih idx' acc =>
      Bool.rec
        (Option.casesOn (StreamCert.pool32Get spJ ia) none fun pa =>
         Option.casesOn (StreamCert.pool32Get spJ ib) none fun pb =>
           let d := StreamCert.isubJ (StreamCert.imulJ pa.ux pb.uy) (StreamCert.imulJ pa.uy pb.ux)
           let okC := StreamCert.bandJ (StreamCert.iltJ StreamCert.uz0 d)
             (StreamCert.bandJ (StreamCert.checkConePlaneJ pa) (StreamCert.checkConePlaneJ pb))
           Bool.rec none
             (let dzSNat := Nat.mul (StreamCert.natAbsJ d) StreamCert.S10
              ih (Nat.add idx' 1) (StreamCert.pool32Set acc idx' (StreamCert.mkConeValNat pa pb dzSNat)))
             okC)
        none (Nat.ble (nat_lit 4095) idx'))
    c

private theorem runJCone_nil (spJ : StreamCert.Pool32 StreamCert.PlaneJ)
    (idx : Nat) (acc : StreamCert.Pool32 StreamCert.ConeValNat) :
    runJCone spJ .nil idx acc = some acc := rfl

private theorem runJCone_mk (spJ : StreamCert.Pool32 StreamCert.PlaneJ)
    (ia ib : Nat) (tl : StreamCert.JCone)
    (idx : Nat) (acc : StreamCert.Pool32 StreamCert.ConeValNat) :
    runJCone spJ (.mk ia ib tl) idx acc =
      Bool.rec
        (Option.casesOn (StreamCert.pool32Get spJ ia) none fun pa =>
         Option.casesOn (StreamCert.pool32Get spJ ib) none fun pb =>
           let d := StreamCert.isubJ (StreamCert.imulJ pa.ux pb.uy) (StreamCert.imulJ pa.uy pb.ux)
           let okC := StreamCert.bandJ (StreamCert.iltJ StreamCert.uz0 d)
             (StreamCert.bandJ (StreamCert.checkConePlaneJ pa) (StreamCert.checkConePlaneJ pb))
           Bool.rec none
             (let dzSNat := Nat.mul (StreamCert.natAbsJ d) StreamCert.S10
              runJCone spJ tl (Nat.add idx 1) (StreamCert.pool32Set acc idx (StreamCert.mkConeValNat pa pb dzSNat)))
             okC)
        none (Nat.ble (nat_lit 4095) idx) := rfl

private theorem buildJConeNat_sound
    {spJ : StreamCert.Pool32 StreamCert.PlaneJ} {stTree : PTree (ℤ × ℤ × ℤ)}
    (hSp : PlanePoolRel spJ stTree)
    (cones : StreamCert.JCone) {cpNat : StreamCert.Pool32 StreamCert.ConeValNat}
    (hSome : StreamCert.buildJConeNat spJ cones = some cpNat) :
    ∃ ct : PTree ConeVal,
      buildConeTreeW stTree (jConeToList cones) (nat_lit 0) .empty = some ct ∧
      ConePoolRel cpNat (mkConePoolWide ct) := by
  have hLoop : ∀ (c : StreamCert.JCone) (idx : Nat)
      (accJ : StreamCert.Pool32 StreamCert.ConeValNat) (accW : PTree ConeVal)
      (outJ : StreamCert.Pool32 StreamCert.ConeValNat),
      (∀ i cvN, StreamCert.pool32Get accJ i = some cvN → ∃ cvW, ptreeFindU accW i = some cvW ∧ ConeValRel cvN cvW) →
      runJCone spJ c idx accJ = some outJ →
      ∃ outW : PTree ConeVal,
        buildConeTreeW stTree (jConeToList c) idx accW = some outW ∧
        (∀ i cvN, StreamCert.pool32Get outJ i = some cvN → ∃ cvW, ptreeFindU outW i = some cvW ∧ ConeValRel cvN cvW) := by
    intro c; induction c with
    | nil =>
      intro idx accJ accW outJ hRel h0
      rw [runJCone_nil] at h0
      injection h0 with hEq; subst hEq
      exact ⟨accW, rfl, hRel⟩
    | mk ia ib tl ih =>
      intro idx accJ accW outJ hRel hc
      rw [runJCone_mk] at hc
      dsimp only [jConeToList, buildConeTreeW]
      rw [bool_rec_ite] at hc
      cases h4095 : Nat.ble (nat_lit 4095) idx
      · rw [h4095] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
        have hidx : idx ≤ 4094 := by
          have : ¬ 4095 ≤ idx := fun h => by rw [Nat.ble_eq.mpr h] at h4095; cases h4095
          omega
        rw [hSp ia, hSp ib] at hc
        cases hFa : ptreeFindU stTree ia with
        | none => rw [hFa] at hc; cases hc
        | some pa =>
          rcases pa with ⟨ax, ay, ha⟩
          rw [hFa] at hc
          cases hFb : ptreeFindU stTree ib with
          | none => rw [hFb] at hc; cases hc
          | some pb =>
            rcases pb with ⟨bx, by_, hb⟩
            rw [hFb] at hc; dsimp only [Option.map, toPlaneJ] at hc ⊢
            generalize hcv_def : StreamCert.mkConeValNat ⟨ax, ay, ha⟩ ⟨bx, by_, hb⟩
              (Nat.mul (StreamCert.natAbsJ (StreamCert.isubJ (StreamCert.imulJ ax by_) (StreamCert.imulJ ay bx))) StreamCert.S10) = cvNew at hc
            rw [bool_rec_ite, bandJ_eq, bandJ_eq] at hc
            have hz0 : StreamCert.uz0 = uz0 := rfl
            simp only [hz0, isubJ_eq, imulJ_eq, iltJ_eq, strictIntW_eq] at hc hcv_def ⊢
            set d := isubW (imulW ax by_) (imulW ay bx)
            set dzSNat := Nat.mul (StreamCert.natAbsJ d) StreamCert.S10
            cases hOk : (ilt uz0 d && (StreamCert.checkConePlaneJ ⟨ax, ay, ha⟩ && StreamCert.checkConePlaneJ ⟨bx, by_, hb⟩))
            · rw [hOk] at hc; simp at hc
            · rw [hOk] at hc; simp only [↓reduceIte] at hc
              simp only [Bool.and_eq_true] at hOk
              rcases hOk with ⟨hdPosB, hPa, hPb⟩
              rw [hdPosB]; simp only [↓reduceIte, strictNatW_eq, withPTreeInsertU_id]
              have hdPos : 0 < d := (ilt_iff uz0 d).mp hdPosB
              unfold StreamCert.checkConePlaneJ at hPa hPb
              simp only [bandJ_eq, Bool.and_eq_true, checkInB11_iff, ileJ_eq, ile_iff] at hPa hPb
              rcases hPa with ⟨⟨⟨haxa, haxb⟩, ⟨haya, hayb⟩⟩, ⟨hha0, _⟩⟩
              rcases hPb with ⟨⟨⟨hbxa, hbxb⟩, ⟨hbya, hbyb⟩⟩, ⟨hhb0, _⟩⟩
              change 0 ≤ ha at hha0
              change 0 ≤ hb at hhb0
              have hB14 : (StreamCert.B14 : ℤ) = 100000000000000 := rfl
              have hB28 : (StreamCert.B28 : ℤ) = 10000000000000000000000000000 := rfl
              have hdzPos : 0 < dzSNat := by
                change 0 < StreamCert.natAbsJ d * StreamCert.S10
                rw [natAbsJ_eq]
                have hdAbs : 0 < natAbsW d := by rw [natAbsW_eq_natAbs]; omega
                exact Nat.mul_pos hdAbs (by decide)
              have hdzEq : (dzSNat : ℤ) = imulW d uzS := by
                change ((StreamCert.natAbsJ d * StreamCert.S10 : Nat) : ℤ) = _
                rw [natAbsJ_eq, imulW_int]
                have hdAbs : (natAbsW d : ℤ) = d := by rw [natAbsW_eq_natAbs]; omega
                push_cast; rw [hdAbs]; rfl
              have hCvRel : ConeValRel cvNew ⟨ax, ay, ha, bx, by_, hb, imulW d uzS⟩ := by
                rw [← hcv_def]
                unfold ConeValRel StreamCert.mkConeValNat; dsimp only
                have haxu := intToBiased_eq (bias := StreamCert.B14) (x := ax) (by omega)
                have hayu := intToBiased_eq (bias := StreamCert.B14) (x := ay) (by omega)
                have hbxu := intToBiased_eq (bias := StreamCert.B14) (x := bx) (by omega)
                have hbyu := intToBiased_eq (bias := StreamCert.B14) (x := by_) (by omega)
                have hhaN : (StreamCert.natAbsJ ha : ℤ) = ha := by rw [natAbsJ_eq, natAbsW_eq_natAbs]; omega
                have hhbN : (StreamCert.natAbsJ hb : ℤ) = hb := by rw [natAbsJ_eq, natAbsW_eq_natAbs]; omega
                refine ⟨haxa, haxb, haya, hayb, hbxa, hbxb, hbya, hbyb,
                  hha0, hhaN, hhb0, hhbN, hdzPos, hdzEq, haxu, hayu, hbxu, hbyu, ?_, ?_, ?_⟩
                · set t1 : Nat := StreamCert.B28 + StreamCert.B14 * StreamCert.intToBiased bx StreamCert.B14
                  set t2 : Nat := StreamCert.B14 * StreamCert.intToBiased by_ StreamCert.B14
                  have ht1 : (t1 : ℤ) = (StreamCert.B28 : ℤ) + (StreamCert.B14 : ℤ) * (StreamCert.intToBiased bx StreamCert.B14 : ℤ) := by
                    dsimp only [t1]; push_cast; ring
                  have ht2 : (t2 : ℤ) = (StreamCert.B14 : ℤ) * (StreamCert.intToBiased by_ StreamCert.B14 : ℤ) := by
                    dsimp only [t2]; push_cast; ring
                  have hle1 : t2 ≤ t1 := by
                    apply Int.ofNat_le.mp
                    rw [ht1, ht2, hbxu, hbyu, hB14, hB28]; omega
                  change ((t1 - t2 : Nat) : ℤ) = _
                  rw [Int.ofNat_sub hle1, ht1, ht2, hbxu, hbyu, hB28, hB14]; ring
                · set t1 : Nat := StreamCert.B28 + StreamCert.B14 * StreamCert.intToBiased ay StreamCert.B14
                  set t2 : Nat := StreamCert.B14 * StreamCert.intToBiased ax StreamCert.B14
                  have ht1 : (t1 : ℤ) = (StreamCert.B28 : ℤ) + (StreamCert.B14 : ℤ) * (StreamCert.intToBiased ay StreamCert.B14 : ℤ) := by
                    dsimp only [t1]; push_cast; ring
                  have ht2 : (t2 : ℤ) = (StreamCert.B14 : ℤ) * (StreamCert.intToBiased ax StreamCert.B14 : ℤ) := by
                    dsimp only [t2]; push_cast; ring
                  have hle1 : t2 ≤ t1 := by
                    apply Int.ofNat_le.mp
                    rw [ht1, ht2, hayu, haxu, hB14, hB28]; omega
                  change ((t1 - t2 : Nat) : ℤ) = _
                  rw [Int.ofNat_sub hle1, ht1, ht2, hayu, haxu, hB28, hB14]; ring
                · change (StreamCert.B14 + 7) * dzSNat - 1 = (StreamCert.B14 + 6) * dzSNat + (dzSNat - 1)
                  have : (StreamCert.B14 + 7) * dzSNat = (StreamCert.B14 + 6) * dzSNat + dzSNat := by ring
                  omega
              have hRel' : ∀ i cvN, StreamCert.pool32Get (StreamCert.pool32Set accJ idx cvNew) i = some cvN →
                  ∃ cvW, ptreeFindU (ptreeInsertU accW idx ⟨ax, ay, ha, bx, by_, hb, imulW d uzS⟩) i = some cvW ∧ ConeValRel cvN cvW := by
                intro i cvN hgi
                rw [pool32Get_set _ idx i _ hidx] at hgi
                rw [ptreeInsertU_find _ idx i _ hidx]
                by_cases hij : i = idx
                · simp only [hij, ↓reduceIte] at hgi ⊢; injection hgi with hEq; subst hEq; exact ⟨_, rfl, hCvRel⟩
                · simp only [hij, ↓reduceIte] at hgi ⊢; exact hRel i cvN hgi
              exact ih (Nat.add idx 1) (StreamCert.pool32Set accJ idx cvNew)
                (ptreeInsertU accW idx ⟨ax, ay, ha, bx, by_, hb, imulW d uzS⟩) outJ hRel' hc
      · rw [h4095] at hc; simp at hc
  obtain ⟨ct, hCt, hRel⟩ := hLoop cones 0 StreamCert.pool32Empty .empty cpNat
    (fun i _ hg => by rw [pool32Get_empty] at hg; cases hg) hSome
  refine ⟨ct, hCt, fun i cvN hg => ?_⟩
  obtain ⟨cvW, hFind, hCv⟩ := hRel i cvN hg
  rw [conePoolGetB_mkConePoolWide]; exact ⟨cvW, hFind, hCv⟩

private theorem withModeSpecJ_eq {α : Type} (mode : Nat) (k : ℤ → ℤ → Bool → α) :
    StreamCert.withModeSpecJ mode k = withModeSpecH mode k := by
  match mode with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl

private theorem verifyJWitNat_sound
    {epsNat : StreamCert.EndPtsNat} {epsW : EndPts8} (hEps : EndPtsRel epsNat epsW)
    {cpNat : StreamCert.Pool32 StreamCert.ConeValNat} {cpW : ConePoolWide} (hCp : ConePoolRel cpNat cpW)
    {rf0Nat : StreamCert.RotFrameNat} {rf0W : RotFrame} (hRf0 : RotFrameRel rf0Nat rf0W) :
    ∀ (wits : StreamCert.JWit) (sd : StreamCert.SideDeckNat) (st : List SideChoices),
      SideDeckRel sd st →
      StreamCert.verifyJWitNat epsNat cpNat rf0Nat wits sd = true →
      verifyWarpFixed epsW cpW rf0W st (jWitToList wits) = true
  | .nil, _, _, .nil, _ => rfl
  | .nil, _, _, .cons _ _ _ _ _, h => by cases h
  | .mk wId tl, _, _, .nil, h => by cases h
  | .mk wId tl, _, _, @SideDeckRel.cons q0 q1 q2 q3 sdTl sc scTl hq0 _ _ _ hSdTl, h => by
    unfold StreamCert.verifyJWitNat at h
    rcases sc with ⟨ch0, ch1, ch2, ch3⟩
    rcases hq0 with ⟨hq0Chk, hsc0⟩
    dsimp only at hsc0
    subst hsc0
    dsimp only [jWitToList, verifyWarpFixed] at h ⊢
    rw [bool_rec_ite] at h
    cases hBle : Nat.ble (StreamCert.evalRotTargetNat rf0Nat (StreamCert.resolveTargetNat epsNat cpNat wId) _ _ _) _
    · rw [hBle] at h; simp at h
    · rw [hBle] at h; simp only [↓reduceIte] at h
      have hle := Nat.ble_eq.mp hBle
      have hqOrig := hq0Chk
      unfold StreamCert.checkQuerySpecNat at hq0Chk
      simp only [bandJ_eq, Bool.and_eq_true, ileJ_eq, ile_iff, Nat.beq_eq] at hq0Chk
      rcases hq0Chk with ⟨⟨_, ⟨⟨hoffa, hoffb⟩, hoffEq⟩⟩, _⟩
      have hB13Lo : StreamCert.uzB13Lo = -10000000000000 := rfl
      have hB13Hi : StreamCert.uzB13Hi = 10000000000000 := rfl
      rw [hB13Lo] at hoffa; rw [hB13Hi] at hoffb
      have hB14 : (StreamCert.B14 : ℤ) = 100000000000000 := rfl
      have hFAIL : StreamCert.FAIL_U = 100000000000000000000 := rfl
      have hoffLou : (q0.offLou : ℤ) = (StreamCert.B14 : ℤ) + q0.offLo := by
        rw [hoffEq]; exact intToBiased_eq (by omega)
      have hSup := evalRotTargetNat_sound hEps hCp hRf0 hqOrig wId
      obtain ⟨uVal, huW, huEq⟩ := hSup (by omega)
      rw [huW]; dsimp only
      have hIle : ile uVal q0.offLo = true := (ile_iff _ _).mpr (by omega)
      rw [hIle, Bool.true_and]
      exact verifyJWitNat_sound hEps hCp hRf0 tl _ _ hSdTl h

private theorem verifyJLeafNat_sound
    {segs : SegsT} {sd : StreamCert.SideDeckNat} {st : List SideChoices}
    (hSd : SideDeckRel sd st)
    (bp act : PTree (ℤ × ℤ × ℤ))
    {actJ : StreamCert.Pool32 StreamCert.PlaneJ} (hAct : PlanePoolRel actJ act)
    (b : BoxT) (lf : StreamCert.JLeaf)
    (h : StreamCert.verifyJLeafNat (toSegsJ segs) sd (toBasePool128 bp) actJ (toBoxJ b) lf = true) :
    verifyWarpLeaf (toSegsTurbo segs) st bp act b (jLeafToBlitz lf) = true := by
  unfold StreamCert.verifyJLeafNat at h
  rw [bool_rec_ite] at h
  cases hEpsChk : StreamCert.checkEndPtsNat (StreamCert.mkEndPtsNat (toSegsJ segs) (toBoxJ b))
  · rw [hEpsChk] at h; simp at h
  · rw [hEpsChk] at h; simp only [↓reduceIte] at h
    have hEps := mkEndPtsNat_rel segs b hEpsChk
    unfold verifyWarpLeaf
    have hEndId : ∀ (f : EndPts8 → Bool),
        withEndPtsWarp (toSegsTurbo segs) b f = f (withEndPtsWarp (toSegsTurbo segs) b id) := by
      intro f; rcases segs with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
      unfold withEndPtsWarp toSegsTurbo withSegEPW
      simp only [strictIntW_eq, id]
    rw [hEndId]
    have hConeId : ∀ (ct : PTree ConeVal) (f : ConePoolWide → Bool),
        withConePoolWide ct f = f (mkConePoolWide ct) := by
      intro ct f; unfold withConePoolWide mkConePoolWide
      have hs : ∀ (o : Option ConeVal) (g : Option ConeVal → Bool), strictOpt o g = g o := by
        intro o g; cases o <;> rfl
      simp only [hs]
    cases lf with
    | fx srcs cones mode wits =>
      dsimp only [jLeafToBlitz] at h ⊢
      rw [bool_rec_ite] at h
      cases hMode : Nat.ble mode (nat_lit 11)
      · rw [hMode] at h; simp at h
      · rw [hMode] at h; simp only [↓reduceIte] at h
        cases hSrc : StreamCert.buildJSrcNat _ _ actJ srcs with
        | none => rw [hSrc] at h; cases h
        | some spJ =>
          rw [hSrc] at h; dsimp only at h
          obtain ⟨stTree, hSrcW, hSpRel⟩ := buildJSrcNat_sound hEps bp act hAct srcs hSrc
          rw [hSrcW]; dsimp only
          cases hCone : StreamCert.buildJConeNat spJ cones with
          | none => rw [hCone] at h; cases h
          | some cpNat =>
            rw [hCone] at h; dsimp only at h
            obtain ⟨ct, hConeW, hCpRel⟩ := buildJConeNat_sound hSpRel cones hCone
            rw [hConeW]; dsimp only; rw [hConeId]
            rw [withModeSpecJ_eq] at h
            have hRt0 : RotTickRel (StreamCert.mkRotTickNat StreamCert.uz0) (withRotTickW uz0 id) :=
              mkRotTickNat_rel uz0 (by decide)
            have hMode : ∃ c2 s2 fn,
                (-(20000000000000000000 : ℤ) ≤ c2 ∧ c2 ≤ 20000000000000000000) ∧
                (-(20000000000000000000 : ℤ) ≤ s2 ∧ s2 ≤ 20000000000000000000) ∧
                (∀ {α : Type} (k : ℤ → ℤ → Bool → α), withModeSpecH mode k = k c2 s2 fn) := by
              match mode with
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 =>
                exact ⟨_, _, _, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, fun _ => rfl⟩
            obtain ⟨c2, s2, fn, hc2, hs2, hMS⟩ := hMode
            rw [hMS] at h ⊢
            rw [withRotTickW_id, withMkRotFrameW_id]
            exact verifyJWitNat_sound hEps hCpRel (mkRotFrameNat_rel hRt0 c2 s2 fn hc2 hs2) wits sd st hSd h
    | br srcs cones ts spFlag w0 w1 w2 w3 w4 w5 cells =>
      dsimp only [jLeafToBlitz] at h ⊢
      rw [bool_rec_ite] at h
      cases hTick : StreamCert.checkTickJ ts
      · rw [hTick] at h; simp at h
      · rw [hTick] at h; simp only [↓reduceIte] at h
        cases hSrc : StreamCert.buildJSrcNat _ _ actJ srcs with
        | none => rw [hSrc] at h; cases h
        | some spJ =>
          rw [hSrc] at h; dsimp only at h
          obtain ⟨stTree, hSrcW, hSpRel⟩ := buildJSrcNat_sound hEps bp act hAct srcs hSrc
          rw [hSrcW]; dsimp only
          cases hCone : StreamCert.buildJConeNat spJ cones with
          | none => rw [hCone] at h; cases h
          | some cpNat =>
            rw [hCone] at h; dsimp only at h
            obtain ⟨ct, hConeW, hCpRel⟩ := buildJConeNat_sound hSpRel cones hCone
            rw [hConeW]; dsimp only; rw [hConeId, withRotTickW_id]
            have hRtS := mkRotTickNat_rel ts hTick
            cases hHrS : StreamCert.evalHexRowOptNat _ cpNat (StreamCert.mkRotTickNat ts) w0 w1 w2 w3 w4 w5 with
            | none => rw [hHrS] at h; cases h
            | some hrS =>
              rw [hHrS] at h; dsimp only at h
              rw [evalHexRowOptNat_sound hEps hCpRel hRtS _ _ _ _ _ _ hHrS]; dsimp only
              rw [bool_rec_ite, bool_rec_ite] at h
              have hz0 : StreamCert.uz0 = uz0 := rfl
              simp only [hz0, iltJ_eq, mismLoJ_eq, mismHiJ_eq] at h
              cases hSOk : (if spFlag then ilt uz0 (mismLoW (hexRowJToW hrS)) else ilt (mismHiW (hexRowJToW hrS)) uz0)
              · rw [hSOk] at h; simp at h
              · rw [hSOk] at h; simp only [↓reduceIte, Bool.true_and] at h ⊢
                exact verifyJCellRec_sound hEps hCpRel hSd spFlag cells ts _ _ hrS none none hRtS .none h

private theorem verifyJNodeRec_sound
    {useSym : Bool} {segs : SegsT} {sd : StreamCert.SideDeckNat} {st : List SideChoices}
    (hSd : SideDeckRel sd st)
    (bp : PTree (ℤ × ℤ × ℤ)) :
    ∀ (node : StreamCert.JNode) (b : BoxT)
      (actJ : StreamCert.Pool32 StreamCert.PlaneJ) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat),
      PlanePoolRel actJ act →
      StreamCert.verifyJNode useSym (toSegsJ segs) sd (toBasePool128 bp) node (toBoxJ b) actJ actLen = true →
      verifyWarpNodeCore useSym (toSegsTurbo segs) st bp b act actLen (jNodeToBlitz node) = true
  | .em rules, b, actJ, act, _, hAct, h => by
    unfold StreamCert.verifyJNode StreamCert.nodeEmStep at h
    dsimp only [jNodeToBlitz, verifyWarpNodeCore] at h ⊢
    rw [evalContractJ_eq useSym segs bp act actJ hAct b rules] at h
    cases hC : evalTurboContractSym useSym (toSegsTurbo segs) bp act b (jRuleToFast rules)
    · rfl
    · rw [hC] at h; cases h
  | .lf rules lf, b, actJ, act, _, hAct, h => by
    unfold StreamCert.verifyJNode StreamCert.nodeLfStep at h
    dsimp only [jNodeToBlitz, verifyWarpNodeCore] at h ⊢
    rw [evalContractJ_eq useSym segs bp act actJ hAct b rules] at h
    cases hC : evalTurboContractSym useSym (toSegsTurbo segs) bp act b (jRuleToFast rules) with
    | none => rfl
    | some b' =>
      rw [hC] at h; dsimp only [Option.map] at h
      exact verifyJLeafNat_sound hSd bp act hAct b' lf h
  | .sv rules j left right, b, actJ, act, actLen, hAct, h => by
    change StreamCert.nodeSvStep useSym (toSegsJ segs) (toBasePool128 bp) rules j left right
      (StreamCert.verifyJNode useSym (toSegsJ segs) sd (toBasePool128 bp) left)
      (StreamCert.verifyJNode useSym (toSegsJ segs) sd (toBasePool128 bp) right)
      (toBoxJ b) actJ actLen = true at h
    unfold StreamCert.nodeSvStep at h
    dsimp only [jNodeToBlitz, verifyWarpNodeCore]
    rw [evalContractJ_eq useSym segs bp act actJ hAct b rules] at h
    cases hC : evalTurboContractSym useSym (toSegsTurbo segs) bp act b (jRuleToFast rules) with
    | none => rfl
    | some b' =>
      rw [hC] at h; dsimp only [Option.map] at h ⊢
      rw [boxGetJ_eq] at h
      cases hBj : boxGetT b' j with
      | mk lo hi =>
        rw [hBj] at h; dsimp only at h ⊢
        rw [bool_rec_ite, bool_rec_ite, bool_rec_ite] at h
        have hz2 : StreamCert.uz2 = uz2 := rfl
        simp only [hz2, fdivPosZJ_eq, iaddJ_eq, iltJ_eq, strictIntW_eq] at h ⊢
        set mid := fdivPosZW (iaddW lo hi) uz2
        cases hLo : ilt lo mid
        · rw [hLo] at h; simp at h
        · rw [hLo] at h; simp only [↓reduceIte, Bool.true_and] at h ⊢
          cases hHi : ilt mid hi
          · rw [hHi] at h; simp at h
          · rw [hHi] at h; simp only [↓reduceIte, Bool.true_and] at h ⊢
            rw [boxSetJ_eq, boxSetJ_eq] at h
            cases hL : StreamCert.verifyJNode useSym (toSegsJ segs) sd (toBasePool128 bp) left (toBoxJ (boxSetT b' j lo mid)) actJ actLen
            · rw [hL] at h; simp at h
            · rw [hL] at h; simp only [↓reduceIte] at h
              have hws : ∀ (a c : ℤ) (k : BoxT → Bool), boxWithSetW b' j a c k = k (boxSetT b' j a c) := by
                intro a c k; cases b'; unfold boxWithSetW boxSetT boxWithSetT
                simp only [strictIntW_eq, strictInt_eq, id]
                cases Nat.ble j 1 <;> cases Nat.beq j 0 <;> cases Nat.ble j 3 <;> cases Nat.beq j 2 <;> rfl
              rw [hws, hws]
              rw [verifyJNodeRec_sound hSd bp left (boxSetT b' j lo mid) actJ act actLen hAct hL,
                  verifyJNodeRec_sound hSd bp right (boxSetT b' j mid hi) actJ act actLen hAct h]
              rfl
  | .sp rules ux uy N M left right, b, actJ, act, actLen, hAct, h => by
    change StreamCert.nodeSpStep useSym (toSegsJ segs) (toBasePool128 bp) rules ux uy N M left right
      (StreamCert.verifyJNode useSym (toSegsJ segs) sd (toBasePool128 bp) left)
      (StreamCert.verifyJNode useSym (toSegsJ segs) sd (toBasePool128 bp) right)
      (toBoxJ b) actJ actLen = true at h
    unfold StreamCert.nodeSpStep at h
    dsimp only [jNodeToBlitz, verifyWarpNodeCore]
    rw [evalContractJ_eq useSym segs bp act actJ hAct b rules] at h
    cases hC : evalTurboContractSym useSym (toSegsTurbo segs) bp act b (jRuleToFast rules) with
    | none => rfl
    | some b' =>
      rw [hC] at h; dsimp only [Option.map] at h ⊢
      repeat rw [bool_rec_ite] at h
      have hz0 : StreamCert.uz0 = uz0 := rfl
      have hzS : StreamCert.uzS = uzS := rfl
      simp only [hz0, hzS, imulJ_eq, ileJ_eq, iaddJ_eq, iltJ_eq, isubJ_eq, inegJ_eq,
                 strictIntW_eq, strictNatW_eq, withPTreeInsertU_id] at h ⊢
      cases h1 : Nat.ble actLen (nat_lit 4000)
      · rw [h1] at h; simp at h
      · rw [h1] at h; simp only [↓reduceIte, Bool.true_and] at h ⊢
        have hidx : actLen ≤ 4094 := by have hle : actLen ≤ 4000 := Nat.ble_eq.mp h1; omega
        cases h2 : ile uz0 N
        · rw [h2] at h; simp at h
        · rw [h2] at h; simp only [↓reduceIte, Bool.true_and] at h ⊢
          cases h3 : ile (iaddW (imulW ux ux) (imulW uy uy)) (imulW N N)
          · rw [h3] at h; simp at h
          · rw [h3] at h; simp only [↓reduceIte, Bool.true_and] at h ⊢
            cases h4 : ilt uz0 M
            · rw [h4] at h; simp at h
            · rw [h4] at h; simp only [↓reduceIte, Bool.true_and] at h ⊢
              cases h5 : ilt M (imulW uzS N)
              · rw [h5] at h; simp at h
              · rw [h5] at h; simp only [↓reduceIte, Bool.true_and] at h ⊢
                cases hL : StreamCert.verifyJNode useSym (toSegsJ segs) sd (toBasePool128 bp) left (toBoxJ b')
                    (StreamCert.pool32Set actJ actLen ⟨ux, uy, M⟩) (Nat.add actLen 1)
                · rw [hL] at h; simp at h
                · rw [hL] at h; simp only [↓reduceIte] at h
                  have hActL := planePoolRel_insert hAct actLen (ux, uy, M) hidx
                  have hActR := planePoolRel_insert hAct actLen (inegW ux, inegW uy, isubW (imulW uzS N) M) hidx
                  rw [verifyJNodeRec_sound hSd bp left b' _ _ (Nat.add actLen 1) hActL hL,
                      verifyJNodeRec_sound hSd bp right b' _ _ (Nat.add actLen 1) hActR h]
                  rfl

private theorem verifyWarpNode_unfold (useSym : Bool) (segs : SegsT) (st : List SideChoices)
    (bp : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ))
    (actLen : Nat) (bn : BlitzNode) :
    verifyWarpNode useSym segs st bp b act actLen bn =
    verifyWarpNodeCore useSym (toSegsTurbo segs) st bp b act actLen bn := by
  unfold verifyWarpNode
  have hSegs : ∀ {α : Type} (k : SegsTurbo → α), withStrictSegsW segs k = k (toSegsTurbo segs) := by
    intro α k
    rcases segs with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
    unfold withStrictSegsW withStrictSegW toSegsTurbo toSegSpecTurbo
    simp only [strictNatW_eq, strictIntW_eq]
  have hList : ∀ {α β : Type} (xs : List α) (k : List α → β), withStrictList xs k = k xs := by
    intro α β xs; induction xs with
    | nil => intro _; rfl
    | cons x tl ih => intro k; exact ih (fun tl' => k (x :: tl'))
  have hRoot : ∀ {α β : Type} (t : PTree α) (k : PTree α → β), withStrictPTreeRoot t k = k t := by
    intro α β t k; cases t <;> rfl
  have hBox : ∀ {α : Type} (k : BoxT → α), withStrictBoxW b k = k b := by
    intro α k; rcases b with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
    unfold withStrictBoxW withStrictPairZW
    simp only [strictIntW_eq]
  rw [hSegs, hList, hRoot, hBox]

/-! ## Public Top-Level Streaming Soundness Theorems -/

theorem streamTree_sound
    {useSym : Bool} {segs : SegsT} {st : List SideChoices}
    {bp act : PTree (ℤ × ℤ × ℤ)} {b : BoxT} {actLen : Nat}
    {actList : List (ℤ × ℤ × ℤ)}
    {segsJ : StreamCert.SegsJ} {sdJ : StreamCert.SideDeckNat} {bpJ : StreamCert.BasePool128}
    {bJ : StreamCert.BoxJ} {actJ : StreamCert.Pool32 StreamCert.PlaneJ}
    {dict : StreamCert.PTreeJ StreamCert.PlaneJ} {ws : List Nat}
    (hSegs : toSegsJ segs = segsJ)
    (hSd : toSideDeckNat st = sdJ)
    (hBp : toBasePool128 bp = bpJ)
    (hBox : toBoxJ b = bJ)
    (hActW : actPTreeOfList actList = act)
    (hActJ : StreamCert.mkActPool32 (actList.map toPlaneJ) = actJ)
    (hActLen : decide (actList.length ≤ 4095) = true)
    (h : StreamCert.verifyStreamTree useSym segsJ sdJ bpJ bJ actJ actLen dict ws = true) :
    verifyWarpNode useSym segs st bp b act actLen (decodeBlitzTree dict ws) = true := by
  subst hSegs hSd hBp hBox hActW hActJ
  unfold StreamCert.verifyStreamTree at h
  simp only [bandJ_eq, Bool.and_eq_true] at h
  rcases h with ⟨⟨_, hSdChk⟩, hNode⟩
  rw [verifyWarpNode_unfold]
  exact verifyJNodeRec_sound (sideDeckRel_of_eq st (toSideDeckNat st) rfl hSdChk) bp
    (StreamCert.decodeJNode dict ws) b _ _ actLen
    (planePoolRel_actList actList (of_decide_eq_true hActLen)) hNode

theorem streamTree_root_sound
    {useSym : Bool} {segs : SegsT} {st : List SideChoices}
    {bp : PTree (ℤ × ℤ × ℤ)}
    {segsJ : StreamCert.SegsJ} {sdJ : StreamCert.SideDeckNat} {bpJ : StreamCert.BasePool128}
    {bJ : StreamCert.BoxJ}
    {dict : StreamCert.PTreeJ StreamCert.PlaneJ} {ws : List Nat}
    (hSegs : toSegsJ segs = segsJ)
    (hSd : toSideDeckNat st = sdJ)
    (hBp : toBasePool128 bp = bpJ)
    (hBox : toBoxJ initBoxT = bJ)
    (h : StreamCert.verifyStreamTree useSym segsJ sdJ bpJ bJ StreamCert.pool32Empty (nat_lit 0) dict ws = true) :
    verifyWarpNode useSym segs st bp initBoxT .empty (nat_lit 0) (decodeBlitzTree dict ws) = true :=
  streamTree_sound (actList := []) hSegs hSd hBp hBox rfl rfl rfl h

theorem streamJNode_sound
    {useSym : Bool} {segs : SegsT} {st : List SideChoices}
    {bp act : PTree (ℤ × ℤ × ℤ)} {b : BoxT} {actLen : Nat}
    {actList : List (ℤ × ℤ × ℤ)}
    {segsJ : StreamCert.SegsJ} {sdJ : StreamCert.SideDeckNat} {bpJ : StreamCert.BasePool128}
    {bJ : StreamCert.BoxJ} {actJ : StreamCert.Pool32 StreamCert.PlaneJ}
    {nd : StreamCert.JNode}
    (hSegs : toSegsJ segs = segsJ)
    (hSd : toSideDeckNat st = sdJ)
    (hBp : toBasePool128 bp = bpJ)
    (hBox : toBoxJ b = bJ)
    (hActW : actPTreeOfList actList = act)
    (hActJ : StreamCert.mkActPool32 (actList.map toPlaneJ) = actJ)
    (hActLen : decide (actList.length ≤ 4095) = true)
    (h : StreamCert.verifyStreamJNode useSym segsJ sdJ bpJ bJ actJ actLen nd = true) :
    verifyWarpNode useSym segs st bp b act actLen (jNodeToBlitz nd) = true := by
  subst hSegs hSd hBp hBox hActW hActJ
  unfold StreamCert.verifyStreamJNode at h
  simp only [bandJ_eq, Bool.and_eq_true] at h
  rcases h with ⟨⟨_, hSdChk⟩, hNode⟩
  rw [verifyWarpNode_unfold]
  exact verifyJNodeRec_sound (sideDeckRel_of_eq st (toSideDeckNat st) rfl hSdChk) bp
    nd b _ _ actLen
    (planePoolRel_actList actList (of_decide_eq_true hActLen)) hNode

theorem streamJNode_root_sound
    {useSym : Bool} {segs : SegsT} {st : List SideChoices}
    {bp : PTree (ℤ × ℤ × ℤ)}
    {segsJ : StreamCert.SegsJ} {sdJ : StreamCert.SideDeckNat} {bpJ : StreamCert.BasePool128}
    {bJ : StreamCert.BoxJ}
    {nd : StreamCert.JNode}
    (hSegs : toSegsJ segs = segsJ)
    (hSd : toSideDeckNat st = sdJ)
    (hBp : toBasePool128 bp = bpJ)
    (hBox : toBoxJ initBoxT = bJ)
    (h : StreamCert.verifyStreamJNode useSym segsJ sdJ bpJ bJ StreamCert.pool32Empty (nat_lit 0) nd = true) :
    verifyWarpNode useSym segs st bp initBoxT .empty (nat_lit 0) (jNodeToBlitz nd) = true :=
  streamJNode_sound (actList := []) hSegs hSd hBp hBox rfl rfl rfl h

end TruthMines.LebesgueUniversalCovering
