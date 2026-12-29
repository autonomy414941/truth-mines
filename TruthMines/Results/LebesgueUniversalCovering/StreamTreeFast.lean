module

public import TruthMines.Results.LebesgueUniversalCovering.StreamTreeCert

/-!
# Strict Call-By-Value Pure-`Init` Streaming Evaluator (`StreamTreeFast`)

Eliminates cross-cell and per-side lazy WHNF expression-DAG retention in `StreamTreeCert` by
forcing all intermediate records (`BoxJ`, `SegEPNat`, `EndPtsNat`, `ConeValNat`, `RotTickNat`,
`HexRowJ`, `ExcessEnvNat`, `ModeInfo`, `RotFrameNat`, `SupTargetNat`, and `PrevListNat` payloads)
to closed constructor literals before entering inner 196-side loops or advancing across cells.

Proves `verifyStreamTreeFast_ok : verifyStreamTreeFast ... = true → verifyStreamTree ... = true`
using only `Init` (`0` Mathlib imports).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering.StreamCert
noncomputable section

/-! ## Zero-Duplication Strict Forcing Combinators -/

def forceNat {α : Type} (d : α) (n : Nat) (f : Nat → α) : α :=
  Nat.casesOn (Nat.add n (nat_lit 1)) d f

theorem forceNat_eq {α : Type} (d : α) (n : Nat) (f : Nat → α) :
    forceNat d n f = f n := rfl

private theorem forceNat_fn (α : Type) : @forceNat α = fun _ n f => f n := rfl

def forceInt {α : Type} (d : α) (x : Int) (f : Int → α) : α :=
  Int.rec
    (fun n => forceNat d n (fun n' => f (.ofNat n')))
    (fun n => forceNat d n (fun n' => f (.negSucc n')))
    x

theorem forceInt_eq {α : Type} (d : α) (x : Int) (f : Int → α) :
    forceInt d x f = f x :=
  Int.casesOn x (fun _ => rfl) (fun _ => rfl)

private theorem forceInt_fn (α : Type) : @forceInt α = fun _ x f => f x := by
  funext d x f; exact forceInt_eq d x f

def forceBool {α : Type} (b : Bool) (f : Bool → α) : α :=
  Bool.rec (f false) (f true) b

theorem forceBool_eq {α : Type} (b : Bool) (f : Bool → α) :
    forceBool b f = f b :=
  Bool.casesOn b rfl rfl

private theorem forceBool_fn (α : Type) : @forceBool α = fun b f => f b := by
  funext b f; exact forceBool_eq b f

def withPairZ {α : Type} (p : PairZ) (k : PairZ → α) : α :=
  PairZ.casesOn p fun lo hi => k ⟨lo, hi⟩

theorem withPairZ_eq {α : Type} (p : PairZ) (k : PairZ → α) :
    withPairZ p k = k p :=
  PairZ.casesOn p (fun _ _ => rfl)

def withBoxJ {α : Type} (b : BoxJ) (k : BoxJ → α) : α :=
  BoxJ.casesOn b fun b0 b1 b2 b3 b4 =>
    withPairZ b0 fun b0' =>
    withPairZ b1 fun b1' =>
    withPairZ b2 fun b2' =>
    withPairZ b3 fun b3' =>
    withPairZ b4 fun b4' =>
      k ⟨b0', b1', b2', b3', b4'⟩

theorem withBoxJ_eq {α : Type} (b : BoxJ) (k : BoxJ → α) :
    withBoxJ b k = k b := by
  cases b with
  | mk b0 b1 b2 b3 b4 =>
    cases b0; cases b1; cases b2; cases b3; cases b4; rfl

private theorem withBoxJ_fn (α : Type) : @withBoxJ α = fun b k => k b := by
  funext b k; exact withBoxJ_eq b k

def withDeck4 {α β : Type} (d : Deck4 α) (k : Deck4 α → β) : β :=
  Deck4.casesOn d fun d0 d1 d2 d3 => k ⟨d0, d1, d2, d3⟩

theorem withDeck4_eq {α β : Type} (d : Deck4 α) (k : Deck4 α → β) :
    withDeck4 d k = k d := by
  cases d; rfl

private theorem withDeck4_fn (α β : Type) : @withDeck4 α β = fun d k => k d := by
  funext d k; exact withDeck4_eq d k

def withPTreeJ {α β : Type} (t : PTreeJ α) (k : PTreeJ α → β) : β :=
  PTreeJ.casesOn t (k .empty) (fun v l r => k (.node v l r))

theorem withPTreeJ_eq {α β : Type} (t : PTreeJ α) (k : PTreeJ α → β) :
    withPTreeJ t k = k t := by
  cases t <;> rfl

private theorem withPTreeJ_fn (α β : Type) : @withPTreeJ α β = fun t k => k t := by
  funext t k; exact withPTreeJ_eq t k

def withPool32 {α β : Type} (p : Pool32 α) (k : Pool32 α → β) : β :=
  Pool32.casesOn p fun lo hi more =>
    withDeck4 lo fun lo' =>
    withDeck4 hi fun hi' =>
    withPTreeJ more fun more' =>
      k ⟨lo', hi', more'⟩

theorem withPool32_eq {α β : Type} (p : Pool32 α) (k : Pool32 α → β) :
    withPool32 p k = k p := by
  cases p with
  | mk lo hi more =>
    cases lo; cases hi; cases more <;> rfl

private theorem withPool32_fn (α β : Type) : @withPool32 α β = fun p k => k p := by
  funext p k; exact withPool32_eq p k

def withSegEPNat {α : Type} (ep : SegEPNat) (k : SegEPNat → α) : α :=
  SegEPNat.casesOn ep fun p0 p1 q0 q1 p0u p1u offP q0u q1u offQ =>
    k ⟨p0, p1, q0, q1, p0u, p1u, offP, q0u, q1u, offQ⟩

theorem withSegEPNat_eq {α : Type} (ep : SegEPNat) (k : SegEPNat → α) :
    withSegEPNat ep k = k ep := by
  cases ep; rfl

private theorem withSegEPNat_fn (α : Type) : @withSegEPNat α = fun ep k => k ep := by
  funext ep k; exact withSegEPNat_eq ep k

def withEndPtsNat {α : Type} (e : EndPtsNat) (k : EndPtsNat → α) : α :=
  EndPtsNat.casesOn e fun lo4 hi4 =>
    Deck4.casesOn lo4 fun e0 e1 e2 e3 =>
    Deck4.casesOn hi4 fun e4 e5 e6 e7 =>
      withSegEPNat e0 fun e0' =>
      withSegEPNat e1 fun e1' =>
      withSegEPNat e2 fun e2' =>
      withSegEPNat e3 fun e3' =>
      withSegEPNat e4 fun e4' =>
      withSegEPNat e5 fun e5' =>
      withSegEPNat e6 fun e6' =>
      withSegEPNat e7 fun e7' =>
        k ⟨⟨e0', e1', e2', e3'⟩, ⟨e4', e5', e6', e7'⟩⟩

theorem withEndPtsNat_eq {α : Type} (e : EndPtsNat) (k : EndPtsNat → α) :
    withEndPtsNat e k = k e := by
  cases e with
  | mk lo4 hi4 =>
    cases lo4 with
    | mk e0 e1 e2 e3 =>
      cases hi4 with
      | mk e4 e5 e6 e7 =>
        cases e0; cases e1; cases e2; cases e3
        cases e4; cases e5; cases e6; cases e7
        rfl

private theorem withEndPtsNat_fn (α : Type) : @withEndPtsNat α = fun e k => k e := by
  funext e k; exact withEndPtsNat_eq e k

def withConeValNat {α : Type} (cv : ConeValNat) (k : ConeValNat → α) : α :=
  ConeValNat.casesOn cv fun axu ayu ha bxu byu hb dzS offA offB dzCeil =>
    k ⟨axu, ayu, ha, bxu, byu, hb, dzS, offA, offB, dzCeil⟩

theorem withConeValNat_eq {α : Type} (cv : ConeValNat) (k : ConeValNat → α) :
    withConeValNat cv k = k cv := by
  cases cv; rfl

private theorem withConeValNat_fn (α : Type) : @withConeValNat α = fun cv k => k cv := by
  funext cv k; exact withConeValNat_eq cv k

def withRotTickNat {α : Type} (rt : RotTickNat) (k : RotTickNat → α) : α :=
  RotTickNat.casesOn rt fun ct st den ctu stu nstu addBase subX subY =>
    k ⟨ct, st, den, ctu, stu, nstu, addBase, subX, subY⟩

theorem withRotTickNat_eq {α : Type} (rt : RotTickNat) (k : RotTickNat → α) :
    withRotTickNat rt k = k rt := by
  cases rt; rfl

private theorem withRotTickNat_fn (α : Type) : @withRotTickNat α = fun rt k => k rt := by
  funext rt k; exact withRotTickNat_eq rt k

def withRotFrameNat {α : Type} (rf : RotFrameNat) (k : RotFrameNat → α) : α :=
  RotFrameNat.casesOn rf fun mcu msu mcsu mssu den addBase subX subY =>
    k ⟨mcu, msu, mcsu, mssu, den, addBase, subX, subY⟩

theorem withRotFrameNat_eq {α : Type} (rf : RotFrameNat) (k : RotFrameNat → α) :
    withRotFrameNat rf k = k rf := by
  cases rf; rfl

private theorem withRotFrameNat_fn (α : Type) : @withRotFrameNat α = fun rf k => k rf := by
  funext rf k; exact withRotFrameNat_eq rf k

def withHexRowJ {α : Type} (hr : HexRowJ) (k : HexRowJ → α) : α :=
  HexRowJ.casesOn hr fun a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 =>
    k ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5⟩

theorem withHexRowJ_eq {α : Type} (hr : HexRowJ) (k : HexRowJ → α) :
    withHexRowJ hr k = k hr := by
  cases hr; rfl

private theorem withHexRowJ_fn (α : Type) : @withHexRowJ α = fun hr k => k hr := by
  funext hr k; exact withHexRowJ_eq hr k

def withExcessEnvNat {α : Type} (ee : ExcessEnvNat) (k : ExcessEnvNat → α) : α :=
  ExcessEnvNat.casesOn ee fun s n0 p0 n1 p1 n2 p2 a0 b0 a1 b1 a2 b2 =>
    k ⟨s, n0, p0, n1, p1, n2, p2, a0, b0, a1, b1, a2, b2⟩

theorem withExcessEnvNat_eq {α : Type} (ee : ExcessEnvNat) (k : ExcessEnvNat → α) :
    withExcessEnvNat ee k = k ee := by
  cases ee; rfl

def withModeInfo {α : Type} (mi : ModeInfo) (k : ModeInfo → α) : α :=
  ModeInfo.casesOn mi fun c2 s2 fn ex ey =>
    withExcessEnvNat ex fun ex' =>
    withExcessEnvNat ey fun ey' =>
      k ⟨c2, s2, fn, ex', ey'⟩

theorem withModeInfo_eq {α : Type} (mi : ModeInfo) (k : ModeInfo → α) :
    withModeInfo mi k = k mi := by
  cases mi with
  | mk c2 s2 fn ex ey =>
    cases ex; cases ey; rfl

private theorem withModeInfo_fn (α : Type) : @withModeInfo α = fun mi k => k mi := by
  funext mi k; exact withModeInfo_eq mi k

def withTargetNat {α : Type} (t : SupTargetNat) (k : SupTargetNat → α) : α :=
  SupTargetNat.casesOn t (k .none) (fun ep => k (.seg ep)) (fun cv => k (.cone cv))

theorem withTargetNat_eq {α : Type} (t : SupTargetNat) (k : SupTargetNat → α) :
    withTargetNat t k = k t := by
  cases t <;> rfl

private theorem withTargetNat_fn (α : Type) : @withTargetNat α = fun t k => k t := by
  funext t k; exact withTargetNat_eq t k

/-! ## Strict Pool, Box, Endpoint, Cone, Rotation, and Hex-Row Constructors -/

def deck4SetF {α : Type} (d : Deck4 α) (i : Nat) (x : α) : Deck4 α :=
  Deck4.casesOn d fun d0 d1 d2 d3 =>
    Bool.rec
      (Bool.rec ⟨d0, d1, d2, x⟩ ⟨d0, d1, x, d3⟩ (Nat.beq i (nat_lit 2)))
      (Bool.rec ⟨d0, x, d2, d3⟩ ⟨x, d1, d2, d3⟩ (Nat.beq i (nat_lit 0)))
      (Nat.ble i (nat_lit 1))

theorem deck4SetF_eq {α : Type} (d : Deck4 α) (i : Nat) (x : α) :
    deck4SetF d i x = deck4Set d i x := by
  cases d; rfl

private theorem deck4SetF_fn (α : Type) : @deck4SetF α = @deck4Set α := by
  funext d i x; exact deck4SetF_eq d i x

def block16SetF {α : Type} (b : Deck4 (Deck4 (Option α))) (i : Nat) (x : α) :
    Deck4 (Deck4 (Option α)) :=
  let r := Nat.div i (nat_lit 4)
  let c := Nat.mod i (nat_lit 4)
  withDeck4 (deck4SetF (deck4Get b r) c (some x)) fun row' =>
    deck4SetF b r row'

theorem block16SetF_eq {α : Type} (b : Deck4 (Deck4 (Option α))) (i : Nat) (x : α) :
    block16SetF b i x = block16Set b i x := by
  unfold block16SetF block16Set
  rw [withDeck4_fn, deck4SetF_fn, deck4SetF_fn]

private theorem block16SetF_fn (α : Type) : @block16SetF α = @block16Set α := by
  funext b i x; exact block16SetF_eq b i x

def ptreeInsStepF {α : Type} (v : α) (_ : Nat) (ih : PTreeJ α → Nat → PTreeJ α)
    (t : PTreeJ α) (n : Nat) : PTreeJ α :=
  PTreeJ.casesOn t
    (Bool.rec
      (Bool.rec
        (withPTreeJ (ih .empty (Nat.div n (nat_lit 2))) fun r' => .node none .empty r')
        (withPTreeJ (ih .empty (Nat.sub (Nat.div n (nat_lit 2)) (nat_lit 1))) fun l' => .node none l' .empty)
        (Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0)))
      (.node (some v) .empty .empty) (Nat.beq n (nat_lit 0)))
    (fun cur l r =>
      Bool.rec
        (Bool.rec
          (withPTreeJ (ih r (Nat.div n (nat_lit 2))) fun r' => .node cur l r')
          (withPTreeJ (ih l (Nat.sub (Nat.div n (nat_lit 2)) (nat_lit 1))) fun l' => .node cur l' r)
          (Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0)))
        (.node (some v) l r) (Nat.beq n (nat_lit 0)))

def ptreeInsJF {α : Type} (t : PTreeJ α) (n : Nat) (v : α) : PTreeJ α :=
  Nat.rec (fun t' _ => t') (ptreeInsStepF v) (nat_lit 12) t n

private theorem ptreeInsStepF_eq {α : Type} (v : α) :
    ptreeInsStepF v = ptreeInsStep v := by
  funext k ih t n
  unfold ptreeInsStepF ptreeInsStep
  rw [withPTreeJ_fn]

theorem ptreeInsJF_eq {α : Type} (t : PTreeJ α) (n : Nat) (v : α) :
    ptreeInsJF t n v = ptreeInsJ t n v := by
  unfold ptreeInsJF ptreeInsJ
  rw [ptreeInsStepF_eq]

private theorem ptreeInsJF_fn (α : Type) : @ptreeInsJF α = @ptreeInsJ α := by
  funext t n v; exact ptreeInsJF_eq t n v

def pool32SetF {α : Type} (p : Pool32 α) (i : Nat) (x : α) : Pool32 α :=
  Pool32.casesOn p fun lo hi more =>
    Bool.rec
      (withPTreeJ (ptreeInsJF more (Nat.sub i (nat_lit 32)) x) fun more' => ⟨lo, hi, more'⟩)
      (Bool.rec
        (withDeck4 (block16SetF hi (Nat.sub i (nat_lit 16)) x) fun hi' => ⟨lo, hi', more⟩)
        (withDeck4 (block16SetF lo i x) fun lo' => ⟨lo', hi, more⟩)
        (Nat.ble i (nat_lit 15)))
      (Nat.ble i (nat_lit 31))

theorem pool32SetF_eq {α : Type} (p : Pool32 α) (i : Nat) (x : α) :
    pool32SetF p i x = pool32Set p i x := by
  cases p
  unfold pool32SetF pool32Set
  rw [withPTreeJ_fn, withDeck4_fn, ptreeInsJF_fn, block16SetF_fn]

private theorem pool32SetF_fn (α : Type) : @pool32SetF α = @pool32Set α := by
  funext p i x; exact pool32SetF_eq p i x

def boxSetJF (b : BoxJ) (i : Nat) (lo hi : Int) : BoxJ :=
  BoxJ.casesOn b fun b0 b1 b2 b3 b4 =>
    forceInt b lo fun lo' =>
    forceInt b hi fun hi' =>
      let p : PairZ := ⟨lo', hi'⟩
      Bool.rec
        (Bool.rec ⟨b0, b1, b2, b3, p⟩
          (Bool.rec ⟨b0, b1, b2, p, b4⟩ ⟨b0, b1, p, b3, b4⟩ (Nat.beq i (nat_lit 2)))
          (Nat.ble i (nat_lit 3)))
        (Bool.rec ⟨b0, p, b2, b3, b4⟩ ⟨p, b1, b2, b3, b4⟩ (Nat.beq i (nat_lit 0)))
        (Nat.ble i (nat_lit 1))

private theorem strictIntJ_eq {α : Type} (x : Int) (f : Int → α) :
    strictIntJ x f = f x :=
  Int.casesOn x (fun _ => rfl) (fun _ => rfl)

private theorem strictIntJ_fn (α : Type) : @strictIntJ α = fun x f => f x := by
  funext x f; exact strictIntJ_eq x f

theorem boxSetJF_eq (b : BoxJ) (i : Nat) (lo hi : Int) :
    boxSetJF b i lo hi = boxSetJ b i lo hi := by
  cases b
  unfold boxSetJF boxSetJ
  rw [forceInt_fn, strictIntJ_fn]

private theorem boxSetJF_fn : boxSetJF = boxSetJ := by
  funext b i lo hi; exact boxSetJF_eq b i lo hi

def dummySegEPNat : SegEPNat :=
  ⟨uz0, uz0, uz0, uz0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0⟩

def mkSegEPNatF (sm : SegSpecJ) (iv : PairZ) : SegEPNat :=
  let B28_2 := Nat.add B28 (Nat.mul (nat_lit 2) (Nat.mul B14 B14))
  forceInt dummySegEPNat (iaddJ sm.x (fdivPosZJ (imulJ sm.dx iv.lo) uzS)) fun p0 =>
  forceInt dummySegEPNat (iaddJ sm.y (fdivPosZJ (imulJ sm.dy iv.lo) uzS)) fun p1 =>
  forceInt dummySegEPNat (iaddJ sm.x (fdivPosZJ (imulJ sm.dx iv.hi) uzS)) fun q0 =>
  forceInt dummySegEPNat (iaddJ sm.y (fdivPosZJ (imulJ sm.dy iv.hi) uzS)) fun q1 =>
  forceNat dummySegEPNat (intToBiased p0 B14) fun p0u =>
  forceNat dummySegEPNat (intToBiased p1 B14) fun p1u =>
  forceNat dummySegEPNat (Nat.sub B28_2 (Nat.mul B14 (Nat.add p0u p1u))) fun offP =>
  forceNat dummySegEPNat (intToBiased q0 B14) fun q0u =>
  forceNat dummySegEPNat (intToBiased q1 B14) fun q1u =>
  forceNat dummySegEPNat (Nat.sub B28_2 (Nat.mul B14 (Nat.add q0u q1u))) fun offQ =>
    ⟨p0, p1, q0, q1, p0u, p1u, offP, q0u, q1u, offQ⟩

theorem mkSegEPNatF_eq (sm : SegSpecJ) (iv : PairZ) :
    mkSegEPNatF sm iv = mkSegEPNat sm iv := by
  unfold mkSegEPNatF mkSegEPNat
  rw [forceInt_fn, strictIntJ_fn, forceNat_fn]

private theorem mkSegEPNatF_fn : mkSegEPNatF = mkSegEPNat := by
  funext sm iv; exact mkSegEPNatF_eq sm iv

def mkEndPtsNatF (s : SegsJ) (b : BoxJ) : EndPtsNat :=
  SegsJ.casesOn s fun lo4 hi4 =>
    Deck4.casesOn lo4 fun s0 s1 s2 s3 =>
    Deck4.casesOn hi4 fun s4 s5 s6 s7 =>
      withSegEPNat (mkSegEPNatF s0 (boxGetJ b s0.v)) fun e0 =>
      withSegEPNat (mkSegEPNatF s1 (boxGetJ b s1.v)) fun e1 =>
      withSegEPNat (mkSegEPNatF s2 (boxGetJ b s2.v)) fun e2 =>
      withSegEPNat (mkSegEPNatF s3 (boxGetJ b s3.v)) fun e3 =>
      withSegEPNat (mkSegEPNatF s4 (boxGetJ b s4.v)) fun e4 =>
      withSegEPNat (mkSegEPNatF s5 (boxGetJ b s5.v)) fun e5 =>
      withSegEPNat (mkSegEPNatF s6 (boxGetJ b s6.v)) fun e6 =>
      withSegEPNat (mkSegEPNatF s7 (boxGetJ b s7.v)) fun e7 =>
        ⟨⟨e0, e1, e2, e3⟩, ⟨e4, e5, e6, e7⟩⟩

theorem mkEndPtsNatF_eq (s : SegsJ) (b : BoxJ) :
    mkEndPtsNatF s b = mkEndPtsNat s b := by
  cases s with
  | mk lo4 hi4 =>
    cases lo4; cases hi4
    unfold mkEndPtsNatF mkEndPtsNat
    rw [withSegEPNat_fn, mkSegEPNatF_fn]

private theorem mkEndPtsNatF_fn : mkEndPtsNatF = mkEndPtsNat := by
  funext s b; exact mkEndPtsNatF_eq s b

def dummyConeValNat : ConeValNat :=
  ⟨nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
   nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0⟩

def mkConeValNatF (pa pb : PlaneJ) (dzSNat : Nat) : ConeValNat :=
  forceNat dummyConeValNat (intToBiased pa.ux B14) fun axu =>
  forceNat dummyConeValNat (intToBiased pa.uy B14) fun ayu =>
  forceNat dummyConeValNat (natAbsJ pa.h) fun haNat =>
  forceNat dummyConeValNat (intToBiased pb.ux B14) fun bxu =>
  forceNat dummyConeValNat (intToBiased pb.uy B14) fun byu =>
  forceNat dummyConeValNat (natAbsJ pb.h) fun hbNat =>
  forceNat dummyConeValNat (Nat.sub (Nat.add B28 (Nat.mul B14 bxu)) (Nat.mul B14 byu)) fun offA =>
  forceNat dummyConeValNat (Nat.sub (Nat.add B28 (Nat.mul B14 ayu)) (Nat.mul B14 axu)) fun offB =>
  forceNat dummyConeValNat (Nat.sub (Nat.mul (Nat.add B14 (nat_lit 7)) dzSNat) (nat_lit 1)) fun dzCeil =>
    ⟨axu, ayu, haNat, bxu, byu, hbNat, dzSNat, offA, offB, dzCeil⟩

theorem mkConeValNatF_eq (pa pb : PlaneJ) (dzSNat : Nat) :
    mkConeValNatF pa pb dzSNat = mkConeValNat pa pb dzSNat := by
  unfold mkConeValNatF mkConeValNat
  rw [forceNat_fn]

private theorem mkConeValNatF_fn : mkConeValNatF = mkConeValNat := by
  funext pa pb dzSNat; rfl

def dummyRotTickNat : RotTickNat :=
  ⟨uz0, uz0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0⟩

def mkRotTickNatF (tick : Int) : RotTickNat :=
  forceInt dummyRotTickNat (imulJ tick tick) fun t2 =>
  forceInt dummyRotTickNat (isubJ uzT2 t2) fun ct =>
  forceInt dummyRotTickNat (imulJ uz2T tick) fun st =>
  forceNat dummyRotTickNat (natAbsJ (imulJ uzDenBase (iaddJ uzT2 t2))) fun den =>
  forceNat dummyRotTickNat (intToBiased ct B32) fun ctu =>
  forceNat dummyRotTickNat (intToBiased st B32) fun stu =>
  forceNat dummyRotTickNat (intToBiased (inegJ st) B32) fun nstu =>
  forceNat dummyRotTickNat (Nat.add (Nat.mul B14 den) (Nat.mul (nat_lit 2) (Nat.mul B32 B40))) fun addBase =>
  forceNat dummyRotTickNat (Nat.mul B40 (Nat.add ctu nstu)) fun subX =>
  forceNat dummyRotTickNat (Nat.mul B40 (Nat.add stu ctu)) fun subY =>
    ⟨ct, st, den, ctu, stu, nstu, addBase, subX, subY⟩

theorem mkRotTickNatF_eq (tick : Int) :
    mkRotTickNatF tick = mkRotTickNat tick := by
  unfold mkRotTickNatF mkRotTickNat
  rw [forceInt_fn, forceNat_fn]

private theorem mkRotTickNatF_fn : mkRotTickNatF = mkRotTickNat := by
  funext tick; exact mkRotTickNatF_eq tick

def dummyRotFrameNat : RotFrameNat :=
  ⟨nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0⟩

def mkRotFrameNatF (rt : RotTickNat) (c2 s2 : Int) (flipNeg : Bool) : RotFrameNat :=
  forceInt dummyRotFrameNat (isubJ (imulJ rt.ct c2) (imulJ rt.st s2)) fun mc =>
  forceInt dummyRotFrameNat (iaddJ (imulJ rt.st c2) (imulJ rt.ct s2)) fun ms =>
  forceNat dummyRotFrameNat (intToBiased mc B32) fun mcu =>
  forceNat dummyRotFrameNat (intToBiased ms B32) fun msu =>
  forceNat dummyRotFrameNat (intToBiased (Bool.rec mc (inegJ mc) flipNeg) B32) fun mcsu =>
  forceNat dummyRotFrameNat (intToBiased (Bool.rec (inegJ ms) ms flipNeg) B32) fun mssu =>
  forceNat dummyRotFrameNat rt.den fun den =>
  forceNat dummyRotFrameNat rt.addBase fun addBase =>
  forceNat dummyRotFrameNat (Nat.mul B40 (Nat.add mcu mssu)) fun subX =>
  forceNat dummyRotFrameNat (Nat.mul B40 (Nat.add msu mcsu)) fun subY =>
    ⟨mcu, msu, mcsu, mssu, den, addBase, subX, subY⟩

theorem mkRotFrameNatF_eq (rt : RotTickNat) (c2 s2 : Int) (flipNeg : Bool) :
    mkRotFrameNatF rt c2 s2 flipNeg = mkRotFrameNat rt c2 s2 flipNeg := by
  unfold mkRotFrameNatF mkRotFrameNat
  rw [forceInt_fn, forceNat_fn]

private theorem mkRotFrameNatF_fn : mkRotFrameNatF = mkRotFrameNat := by
  funext rt c2 s2 fn; exact mkRotFrameNatF_eq rt c2 s2 fn

def evalHexRowOptNatF (eps : EndPtsNat) (cp : Pool32 ConeValNat) (rt : RotTickNat)
    (w0 w1 w2 w3 w4 w5 : Nat) : Option HexRowJ :=
  forceNat none (evalHexSupNat eps cp rt uhexBx0_u uhexBy0_u w0) fun u0u =>
  forceNat none (evalHexSupNat eps cp rt uhexBx1_u uhexBy1_u w1) fun u1u =>
  forceNat none (evalHexSupNat eps cp rt uhexBx2_u uhexBy2_u w2) fun u2u =>
  forceNat none (evalHexSupNat eps cp rt uhexBx3_u uhexBy3_u w3) fun u3u =>
  forceNat none (evalHexSupNat eps cp rt uhexBx4_u uhexBy4_u w4) fun u4u =>
  forceNat none (evalHexSupNat eps cp rt uhexBx5_u uhexBy5_u w5) fun u5u =>
    let m01 := Nat.add u0u (Nat.sub u1u u0u)
    let m23 := Nat.add u2u (Nat.sub u3u u2u)
    let m45 := Nat.add u4u (Nat.sub u5u u4u)
    let m03 := Nat.add m01 (Nat.sub m23 m01)
    let maxU := Nat.add m03 (Nat.sub m45 m03)
    Bool.rec
      (let u0 := biasedToInt u0u B14; let u1 := biasedToInt u1u B14
       let u2 := biasedToInt u2u B14; let u3 := biasedToInt u3u B14
       let u4 := biasedToInt u4u B14; let u5 := biasedToInt u5u B14
       forceInt none (isubJ uzhS u3) fun a0 => forceInt none (isubJ u0 uzhS) fun b0 =>
       forceInt none (isubJ uzhS u4) fun a1 => forceInt none (isubJ u1 uzhS) fun b1 =>
       forceInt none (isubJ uzhS u5) fun a2 => forceInt none (isubJ u2 uzhS) fun b2 =>
       forceInt none (isubJ uzhS u0) fun a3 => forceInt none (isubJ u3 uzhS) fun b3 =>
       forceInt none (isubJ uzhS u1) fun a4 => forceInt none (isubJ u4 uzhS) fun b4 =>
       forceInt none (isubJ uzhS u2) fun a5 => forceInt none (isubJ u5 uzhS) fun b5 =>
       some ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5⟩)
      none (Nat.ble FAIL_U maxU)

theorem evalHexRowOptNatF_eq (eps : EndPtsNat) (cp : Pool32 ConeValNat) (rt : RotTickNat)
    (w0 w1 w2 w3 w4 w5 : Nat) :
    evalHexRowOptNatF eps cp rt w0 w1 w2 w3 w4 w5 =
    evalHexRowOptNat eps cp rt w0 w1 w2 w3 w4 w5 := by
  unfold evalHexRowOptNatF evalHexRowOptNat
  rw [forceInt_fn, forceNat_fn]

private theorem evalHexRowOptNatF_fn : evalHexRowOptNatF = evalHexRowOptNat := by
  funext eps cp rt w0 w1 w2 w3 w4 w5; exact evalHexRowOptNatF_eq eps cp rt w0 w1 w2 w3 w4 w5

def dummyExcessEnvNat : ExcessEnvNat :=
  ⟨false, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
   uz0, uz0, uz0, uz0, uz0, uz0⟩

def mkExcessEnvNatF (f0a f0b f1a f1b f2a f2b : Int) : ExcessEnvNat :=
  let s := Bool.rec false
    (Bool.rec false
      (Bool.rec false
        (Bool.rec false
          (Bool.rec false (ileJ uz0 f2b) (ileJ f2a uz0))
          (ileJ uz0 f1b))
        (ileJ f1a uz0))
      (ileJ uz0 f0b))
    (ileJ f0a uz0)
  forceNat dummyExcessEnvNat (natAbsJ f0a) fun n0 =>
  forceNat dummyExcessEnvNat (natAbsJ f0b) fun p0 =>
  forceNat dummyExcessEnvNat (natAbsJ f1a) fun n1 =>
  forceNat dummyExcessEnvNat (natAbsJ f1b) fun p1 =>
  forceNat dummyExcessEnvNat (natAbsJ f2a) fun n2 =>
  forceNat dummyExcessEnvNat (natAbsJ f2b) fun p2 =>
  forceBool s fun s' =>
    ⟨s', n0, p0, n1, p1, n2, p2, f0a, f0b, f1a, f1b, f2a, f2b⟩

theorem mkExcessEnvNatF_eq (f0a f0b f1a f1b f2a f2b : Int) :
    mkExcessEnvNatF f0a f0b f1a f1b f2a f2b = mkExcessEnvNat f0a f0b f1a f1b f2a f2b := by
  unfold mkExcessEnvNatF mkExcessEnvNat
  rw [forceNat_fn, forceBool_fn]

private theorem mkExcessEnvNatF_fn : mkExcessEnvNatF = mkExcessEnvNat := by
  funext a b c d e f; exact mkExcessEnvNatF_eq a b c d e f

def mkModeInfoF (mode : Nat) (x y : HexRowJ) : ModeInfo :=
  HexRowJ.casesOn x fun xa0 xb0 xa1 xb1 xa2 xb2 xa3 xb3 xa4 xb4 xa5 xb5 =>
  HexRowJ.casesOn y fun ya0 yb0 ya1 yb1 ya2 yb2 ya3 yb3 ya4 yb4 ya5 yb5 =>
    Bool.rec
      (Bool.rec
        (Bool.rec
          (Bool.rec
            ⟨uz19, uzns3, true, mkExcessEnvNatF xa5 xb5 xa3 xb3 xa1 xb1, mkExcessEnvNatF ya5 yb5 ya3 yb3 ya1 yb1⟩
            ⟨uz19, uzns3, false, mkExcessEnvNatF xa5 xb5 xa1 xb1 xa3 xb3, mkExcessEnvNatF ya5 yb5 ya1 yb1 ya3 yb3⟩
            (Nat.beq mode (nat_lit 10)))
          ⟨uz2_19, uz0, false, mkExcessEnvNatF xa0 xb0 xa2 xb2 xa4 xb4, mkExcessEnvNatF ya0 yb0 ya2 yb2 ya4 yb4⟩
          (Nat.beq mode (nat_lit 9)))
        (Bool.rec
          (Bool.rec
            ⟨uzn19, uzs3, true, mkExcessEnvNatF xa2 xb2 xa0 xb0 xa4 xb4, mkExcessEnvNatF ya2 yb2 ya0 yb0 ya4 yb4⟩
            ⟨uzn19, uzs3, false, mkExcessEnvNatF xa2 xb2 xa4 xb4 xa0 xb0, mkExcessEnvNatF ya2 yb2 ya4 yb4 ya0 yb0⟩
            (Nat.beq mode (nat_lit 7)))
          ⟨uzn19, uzns3, true, mkExcessEnvNatF xa4 xb4 xa2 xb2 xa0 xb0, mkExcessEnvNatF ya4 yb4 ya2 yb2 ya0 yb0⟩
          (Nat.beq mode (nat_lit 6)))
        (Nat.ble mode (nat_lit 8)))
      (Bool.rec
        (Bool.rec
          (Bool.rec
            ⟨uzn19, uzns3, false, mkExcessEnvNatF xa4 xb4 xa0 xb0 xa2 xb2, mkExcessEnvNatF ya4 yb4 ya0 yb0 ya2 yb2⟩
            ⟨uz19, uzs3, true, mkExcessEnvNatF xa1 xb1 xa5 xb5 xa3 xb3, mkExcessEnvNatF ya1 yb1 ya5 yb5 ya3 yb3⟩
            (Nat.beq mode (nat_lit 4)))
          ⟨uzn2_19, uz0, false, mkExcessEnvNatF xa3 xb3 xa5 xb5 xa1 xb1, mkExcessEnvNatF ya3 yb3 ya5 yb5 ya1 yb1⟩
          (Nat.beq mode (nat_lit 3)))
        (Bool.rec
          (Bool.rec
            ⟨uz2_19, uz0, true, mkExcessEnvNatF xa0 xb0 xa4 xb4 xa2 xb2, mkExcessEnvNatF ya0 yb0 ya4 yb4 ya2 yb2⟩
            ⟨uzn2_19, uz0, true, mkExcessEnvNatF xa3 xb3 xa1 xb1 xa5 xb5, mkExcessEnvNatF ya3 yb3 ya1 yb1 ya5 yb5⟩
            (Nat.beq mode (nat_lit 1)))
          ⟨uz19, uzs3, false, mkExcessEnvNatF xa1 xb1 xa3 xb3 xa5 xb5, mkExcessEnvNatF ya1 yb1 ya3 yb3 ya5 yb5⟩
          (Nat.beq mode (nat_lit 0)))
        (Nat.ble mode (nat_lit 2)))
      (Nat.ble mode (nat_lit 5))

theorem mkModeInfoF_eq (mode : Nat) (x y : HexRowJ) :
    mkModeInfoF mode x y = mkModeInfo mode x y := by
  cases x; cases y
  unfold mkModeInfoF mkModeInfo
  rw [mkExcessEnvNatF_fn]

private theorem mkModeInfoF_fn : mkModeInfoF = mkModeInfo := by
  funext mode x y; exact mkModeInfoF_eq mode x y

/-! ## Target-Hoisted, Strict-Payload Side-Loop & Cell Evaluators -/

structure LoopXYF where
  rfX : RotFrameNat
  rfY : RotFrameNat
  tx : SupTargetNat
  ty : SupTargetNat
  n2tu : Nat
  ex : ExcessEnvNat
  ey : ExcessEnvNat

structure LoopYF where
  rfY : RotFrameNat
  ty : SupTargetNat
  n2tu : Nat
  ey : ExcessEnvNat

def fzLoopBNoPvStepF (lxy : LoopXYF)
    (_ : Nat) (ihC : SideDeckNat → Bool) (s' : SideDeckNat) : Bool :=
  SideDeckNat.casesOn s' false fun q0 _ _ _ sTl =>
    Bool.rec false (ihC sTl) (stepFZBoolNat lxy.rfX lxy.rfY lxy.tx lxy.ty lxy.n2tu lxy.ex lxy.ey q0)

def fzLoopBStepF (lxy : LoopXYF)
    (_ : Nat) (ihC : SideDeckNat → PrevListNat → Bool) (s' : SideDeckNat) (p' : PrevListNat) : Bool :=
  SideDeckNat.casesOn s' false fun q0 _ _ _ sTl =>
    Bool.rec false (ihC sTl (prevTailNat p'))
      (stepFZBoolNat lxy.rfX lxy.rfY lxy.tx lxy.ty lxy.n2tu lxy.ex lxy.ey q0)

def flLoopBNoPvStepF (lxy : LoopXYF) (ch sh : Nat)
    (_ : Nat) (ihC : SideDeckNat → Bool) (s' : SideDeckNat) : Bool :=
  SideDeckNat.casesOn s' false fun q0 q1 q2 q3 sTl =>
    Bool.rec false (ihC sTl)
      (stepFLBoolNat lxy.rfX lxy.rfY lxy.tx lxy.ty lxy.n2tu lxy.ex lxy.ey ch sh q0 q1 q2 q3)

def flLoopBStepF (lxy : LoopXYF) (ch sh : Nat)
    (_ : Nat) (ihC : SideDeckNat → PrevListNat → Bool) (s' : SideDeckNat) (p' : PrevListNat) : Bool :=
  SideDeckNat.casesOn s' false fun q0 q1 q2 q3 sTl =>
    Bool.rec false (ihC sTl (prevTailNat p'))
      (stepFLBoolNat lxy.rfX lxy.rfY lxy.tx lxy.ty lxy.n2tu lxy.ex lxy.ey ch sh q0 q1 q2 q3)

def syLoopBStepF (ly : LoopYF)
    (_ : Nat) (ihC : SideDeckNat → PrevListNat → Bool) (s' : SideDeckNat) (p' : PrevListNat) : Bool :=
  SideDeckNat.casesOn s' false fun q0 q1 q2 q3 sTl =>
  PrevListNat.casesOn p' false fun pch psh peyu pTl =>
    Bool.rec false (ihC sTl pTl)
      (stepSYBoolNat ly.rfY ly.ty ly.n2tu ly.ey q0 q1 q2 q3 pch psh peyu)

def fzLoopPStepF (lxy : LoopXYF)
    (_ : Nat) (ihC : SideDeckNat → PrevListNat → Option PrevListNat)
    (s' : SideDeckNat) (p' : PrevListNat) : Option PrevListNat :=
  SideDeckNat.casesOn s' none fun q0 _ _ _ sTl =>
    forceNat none (stepFZPsNat lxy.rfX lxy.rfY lxy.tx lxy.ty lxy.n2tu lxy.ex lxy.ey q0) fun eyu =>
      Bool.rec
        (Option.casesOn (ihC sTl (prevTailNat p')) none fun rest =>
          some (.cons (nat_lit 0) (nat_lit 0) eyu rest))
        none (Nat.beq eyu (nat_lit 0))

def flLoopPStepF (lxy : LoopXYF) (ch sh : Nat)
    (_ : Nat) (ihC : SideDeckNat → PrevListNat → Option PrevListNat)
    (s' : SideDeckNat) (p' : PrevListNat) : Option PrevListNat :=
  SideDeckNat.casesOn s' none fun q0 q1 q2 q3 sTl =>
    forceNat none (stepFLPsNat lxy.rfX lxy.rfY lxy.tx lxy.ty lxy.n2tu lxy.ex lxy.ey ch sh q0 q1 q2 q3) fun eyu =>
      Bool.rec
        (Option.casesOn (ihC sTl (prevTailNat p')) none fun rest =>
          some (.cons ch sh eyu rest))
        none (Nat.beq eyu (nat_lit 0))

def syLoopPStepF (ly : LoopYF)
    (_ : Nat) (ihC : SideDeckNat → PrevListNat → Option PrevListNat)
    (s' : SideDeckNat) (p' : PrevListNat) : Option PrevListNat :=
  SideDeckNat.casesOn s' none fun q0 q1 q2 q3 sTl =>
  PrevListNat.casesOn p' none fun pch psh peyu pTl =>
    forceNat none (stepSYPsNat ly.rfY ly.ty ly.n2tu ly.ey q0 q1 q2 q3 pch psh peyu) fun eyu =>
      Bool.rec
        (Option.casesOn (ihC sTl pTl) none fun rest =>
          some (.cons pch psh eyu rest))
        none (Nat.beq eyu (nat_lit 0))

def verifyJSideBoolNoPvF (eps : EndPtsNat) (cp : Pool32 ConeValNat)
    (rfX rfY : RotFrameNat) (n2tu : Nat) (ex ey : ExcessEnvNat)
    (sides : JSide) (sdInit : SideDeckNat) : Bool :=
  JSide.rec
    (fun sd => SideDeckNat.casesOn sd true (fun _ _ _ _ _ => false))
    (fun wx wy _ ih sd =>
      SideDeckNat.casesOn sd false fun q0 _ _ _ sdTl =>
        withTargetNat (resolveTargetNat eps cp wx) fun tx =>
        withTargetNat (Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)) fun ty =>
          Bool.rec false (ih sdTl) (stepFZBoolNat rfX rfY tx ty n2tu ex ey q0))
    (fun ch sh wx wy _ ih sd =>
      SideDeckNat.casesOn sd false fun q0 q1 q2 q3 sdTl =>
        forceNat false ch fun ch' =>
        forceNat false sh fun sh' =>
        withTargetNat (resolveTargetNat eps cp wx) fun tx =>
        withTargetNat (Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)) fun ty =>
          Bool.rec false (ih sdTl) (stepFLBoolNat rfX rfY tx ty n2tu ex ey ch' sh' q0 q1 q2 q3))
    (fun _ _ _ _ => false)
    (fun cnt wx wy _ ih sd =>
      withTargetNat (resolveTargetNat eps cp wx) fun tx =>
      withTargetNat (Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)) fun ty =>
        Nat.rec ih (fzLoopBNoPvStepF ⟨rfX, rfY, tx, ty, n2tu, ex, ey⟩) cnt sd)
    (fun cnt ch sh wx wy _ ih sd =>
      forceNat false ch fun ch' =>
      forceNat false sh fun sh' =>
      withTargetNat (resolveTargetNat eps cp wx) fun tx =>
      withTargetNat (Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)) fun ty =>
        Nat.rec ih (flLoopBNoPvStepF ⟨rfX, rfY, tx, ty, n2tu, ex, ey⟩ ch' sh') cnt sd)
    (fun _ _ _ _ _ => false)
    sides sdInit

theorem verifyJSideBoolNoPvF_eq (eps : EndPtsNat) (cp : Pool32 ConeValNat)
    (rfX rfY : RotFrameNat) (n2tu : Nat) (ex ey : ExcessEnvNat)
    (sides : JSide) (sdInit : SideDeckNat) :
    verifyJSideBoolNoPvF eps cp rfX rfY n2tu ex ey sides sdInit =
    verifyJSideBoolNoPv eps cp rfX rfY n2tu ex ey sides sdInit := by
  unfold verifyJSideBoolNoPvF verifyJSideBoolNoPv
  rw [forceNat_fn, withTargetNat_fn]; rfl

private theorem verifyJSideBoolNoPvF_fn : verifyJSideBoolNoPvF = verifyJSideBoolNoPv := by
  funext eps cp rfX rfY n2tu ex ey sides sdInit
  exact verifyJSideBoolNoPvF_eq eps cp rfX rfY n2tu ex ey sides sdInit

def verifyJSideBoolNatF (eps : EndPtsNat) (cp : Pool32 ConeValNat)
    (rfX rfY : RotFrameNat) (n2tu : Nat) (ex ey : ExcessEnvNat)
    (sides : JSide) (sdInit : SideDeckNat) (pvInit : PrevListNat) : Bool :=
  JSide.rec
    (fun sd _ => SideDeckNat.casesOn sd true (fun _ _ _ _ _ => false))
    (fun wx wy _ ih sd pv =>
      SideDeckNat.casesOn sd false fun q0 _ _ _ sdTl =>
        withTargetNat (resolveTargetNat eps cp wx) fun tx =>
        withTargetNat (Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)) fun ty =>
          Bool.rec false (ih sdTl (prevTailNat pv)) (stepFZBoolNat rfX rfY tx ty n2tu ex ey q0))
    (fun ch sh wx wy _ ih sd pv =>
      SideDeckNat.casesOn sd false fun q0 q1 q2 q3 sdTl =>
        forceNat false ch fun ch' =>
        forceNat false sh fun sh' =>
        withTargetNat (resolveTargetNat eps cp wx) fun tx =>
        withTargetNat (Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)) fun ty =>
          Bool.rec false (ih sdTl (prevTailNat pv)) (stepFLBoolNat rfX rfY tx ty n2tu ex ey ch' sh' q0 q1 q2 q3))
    (fun wy _ ih sd pv =>
      SideDeckNat.casesOn sd false fun q0 q1 q2 q3 sdTl =>
      PrevListNat.casesOn pv false fun pch psh peyu pvTl =>
        withTargetNat (resolveTargetNat eps cp wy) fun ty =>
          Bool.rec false (ih sdTl pvTl) (stepSYBoolNat rfY ty n2tu ey q0 q1 q2 q3 pch psh peyu))
    (fun cnt wx wy _ ih sd pv =>
      withTargetNat (resolveTargetNat eps cp wx) fun tx =>
      withTargetNat (Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)) fun ty =>
        Nat.rec ih (fzLoopBStepF ⟨rfX, rfY, tx, ty, n2tu, ex, ey⟩) cnt sd pv)
    (fun cnt ch sh wx wy _ ih sd pv =>
      forceNat false ch fun ch' =>
      forceNat false sh fun sh' =>
      withTargetNat (resolveTargetNat eps cp wx) fun tx =>
      withTargetNat (Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)) fun ty =>
        Nat.rec ih (flLoopBStepF ⟨rfX, rfY, tx, ty, n2tu, ex, ey⟩ ch' sh') cnt sd pv)
    (fun cnt wy _ ih sd pv =>
      withTargetNat (resolveTargetNat eps cp wy) fun ty =>
        Nat.rec ih (syLoopBStepF ⟨rfY, ty, n2tu, ey⟩) cnt sd pv)
    sides sdInit pvInit

theorem verifyJSideBoolNatF_eq (eps : EndPtsNat) (cp : Pool32 ConeValNat)
    (rfX rfY : RotFrameNat) (n2tu : Nat) (ex ey : ExcessEnvNat)
    (sides : JSide) (sdInit : SideDeckNat) (pvInit : PrevListNat) :
    verifyJSideBoolNatF eps cp rfX rfY n2tu ex ey sides sdInit pvInit =
    verifyJSideBoolNat eps cp rfX rfY n2tu ex ey sides sdInit pvInit := by
  unfold verifyJSideBoolNatF verifyJSideBoolNat
  rw [forceNat_fn, withTargetNat_fn]; rfl

private theorem verifyJSideBoolNatF_fn : verifyJSideBoolNatF = verifyJSideBoolNat := by
  funext eps cp rfX rfY n2tu ex ey sides sdInit pvInit
  exact verifyJSideBoolNatF_eq eps cp rfX rfY n2tu ex ey sides sdInit pvInit

def verifyJSidePsNatF (eps : EndPtsNat) (cp : Pool32 ConeValNat)
    (rfX rfY : RotFrameNat) (n2tu : Nat) (ex ey : ExcessEnvNat)
    (sides : JSide) (sdInit : SideDeckNat) (pvInit : PrevListNat) : Option PrevListNat :=
  JSide.rec
    (fun sd _ => SideDeckNat.casesOn sd (some .nil) (fun _ _ _ _ _ => none))
    (fun wx wy _ ih sd pv =>
      SideDeckNat.casesOn sd none fun q0 _ _ _ sdTl =>
        withTargetNat (resolveTargetNat eps cp wx) fun tx =>
        withTargetNat (Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)) fun ty =>
        forceNat none (stepFZPsNat rfX rfY tx ty n2tu ex ey q0) fun eyu =>
          Bool.rec
            (Option.casesOn (ih sdTl (prevTailNat pv)) none fun rest =>
              some (.cons (nat_lit 0) (nat_lit 0) eyu rest))
            none (Nat.beq eyu (nat_lit 0)))
    (fun ch sh wx wy _ ih sd pv =>
      SideDeckNat.casesOn sd none fun q0 q1 q2 q3 sdTl =>
        forceNat none ch fun ch' =>
        forceNat none sh fun sh' =>
        withTargetNat (resolveTargetNat eps cp wx) fun tx =>
        withTargetNat (Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)) fun ty =>
        forceNat none (stepFLPsNat rfX rfY tx ty n2tu ex ey ch' sh' q0 q1 q2 q3) fun eyu =>
          Bool.rec
            (Option.casesOn (ih sdTl (prevTailNat pv)) none fun rest =>
              some (.cons ch' sh' eyu rest))
            none (Nat.beq eyu (nat_lit 0)))
    (fun wy _ ih sd pv =>
      SideDeckNat.casesOn sd none fun q0 q1 q2 q3 sdTl =>
      PrevListNat.casesOn pv none fun pch psh peyu pvTl =>
        withTargetNat (resolveTargetNat eps cp wy) fun ty =>
        forceNat none (stepSYPsNat rfY ty n2tu ey q0 q1 q2 q3 pch psh peyu) fun eyu =>
          Bool.rec
            (Option.casesOn (ih sdTl pvTl) none fun rest =>
              some (.cons pch psh eyu rest))
            none (Nat.beq eyu (nat_lit 0)))
    (fun cnt wx wy _ ih sd pv =>
      withTargetNat (resolveTargetNat eps cp wx) fun tx =>
      withTargetNat (Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)) fun ty =>
        Nat.rec ih (fzLoopPStepF ⟨rfX, rfY, tx, ty, n2tu, ex, ey⟩) cnt sd pv)
    (fun cnt ch sh wx wy _ ih sd pv =>
      forceNat none ch fun ch' =>
      forceNat none sh fun sh' =>
      withTargetNat (resolveTargetNat eps cp wx) fun tx =>
      withTargetNat (Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)) fun ty =>
        Nat.rec ih (flLoopPStepF ⟨rfX, rfY, tx, ty, n2tu, ex, ey⟩ ch' sh') cnt sd pv)
    (fun cnt wy _ ih sd pv =>
      withTargetNat (resolveTargetNat eps cp wy) fun ty =>
        Nat.rec ih (syLoopPStepF ⟨rfY, ty, n2tu, ey⟩) cnt sd pv)
    sides sdInit pvInit

theorem verifyJSidePsNatF_eq (eps : EndPtsNat) (cp : Pool32 ConeValNat)
    (rfX rfY : RotFrameNat) (n2tu : Nat) (ex ey : ExcessEnvNat)
    (sides : JSide) (sdInit : SideDeckNat) (pvInit : PrevListNat) :
    verifyJSidePsNatF eps cp rfX rfY n2tu ex ey sides sdInit pvInit =
    verifyJSidePsNat eps cp rfX rfY n2tu ex ey sides sdInit pvInit := by
  unfold verifyJSidePsNatF verifyJSidePsNat
  rw [forceNat_fn, withTargetNat_fn]; rfl

private theorem verifyJSidePsNatF_fn : verifyJSidePsNatF = verifyJSidePsNat := by
  funext eps cp rfX rfY n2tu ex ey sides sdInit pvInit
  exact verifyJSidePsNatF_eq eps cp rfX rfY n2tu ex ey sides sdInit pvInit

def evalCellBoolNatF (eps : EndPtsNat) (cp : Pool32 ConeValNat) (sd : SideDeckNat)
    (rtX : RotTickNat) (rfY : RotFrameNat) (n2tu : Nat) (mi : ModeInfo)
    (mode : Nat) (sides : JSide) (prev : Option PrevCellNat) : Bool :=
  Option.casesOn prev
    (withRotFrameNat (mkRotFrameNatF rtX mi.c2 mi.s2 mi.fn) fun rfX =>
      verifyJSideBoolNoPvF eps cp rfX rfY n2tu mi.ex mi.ey sides sd)
    (fun pc =>
      Bool.rec
        (withRotFrameNat (mkRotFrameNatF rtX mi.c2 mi.s2 mi.fn) fun rfX =>
          verifyJSideBoolNoPvF eps cp rfX rfY n2tu mi.ex mi.ey sides sd)
        (verifyJSideBoolNatF eps cp pc.rf rfY n2tu mi.ex mi.ey sides sd pc.ps)
        (Nat.beq pc.mode mode))

theorem evalCellBoolNatF_eq (eps : EndPtsNat) (cp : Pool32 ConeValNat) (sd : SideDeckNat)
    (rtX : RotTickNat) (rfY : RotFrameNat) (n2tu : Nat) (mi : ModeInfo)
    (mode : Nat) (sides : JSide) (prev : Option PrevCellNat) :
    evalCellBoolNatF eps cp sd rtX rfY n2tu mi mode sides prev =
    evalCellBoolNat eps cp sd rtX rfY n2tu mi mode sides prev := by
  unfold evalCellBoolNatF evalCellBoolNat
  rw [withRotFrameNat_fn, mkRotFrameNatF_fn, verifyJSideBoolNoPvF_fn, verifyJSideBoolNatF_fn]

private theorem evalCellBoolNatF_fn : evalCellBoolNatF = evalCellBoolNat := by
  funext eps cp sd rtX rfY n2tu mi mode sides prev
  exact evalCellBoolNatF_eq eps cp sd rtX rfY n2tu mi mode sides prev

def evalCellPsNatF (eps : EndPtsNat) (cp : Pool32 ConeValNat) (sd : SideDeckNat)
    (rtX : RotTickNat) (rfY : RotFrameNat) (n2tu : Nat) (mi : ModeInfo)
    (mode : Nat) (sides : JSide) (prev : Option PrevCellNat) : Option PrevListNat :=
  Option.casesOn prev
    (withRotFrameNat (mkRotFrameNatF rtX mi.c2 mi.s2 mi.fn) fun rfX =>
      verifyJSidePsNatF eps cp rfX rfY n2tu mi.ex mi.ey sides sd .nil)
    (fun pc =>
      Bool.rec
        (withRotFrameNat (mkRotFrameNatF rtX mi.c2 mi.s2 mi.fn) fun rfX =>
          verifyJSidePsNatF eps cp rfX rfY n2tu mi.ex mi.ey sides sd .nil)
        (verifyJSidePsNatF eps cp pc.rf rfY n2tu mi.ex mi.ey sides sd pc.ps)
        (Nat.beq pc.mode mode))

theorem evalCellPsNatF_eq (eps : EndPtsNat) (cp : Pool32 ConeValNat) (sd : SideDeckNat)
    (rtX : RotTickNat) (rfY : RotFrameNat) (n2tu : Nat) (mi : ModeInfo)
    (mode : Nat) (sides : JSide) (prev : Option PrevCellNat) :
    evalCellPsNatF eps cp sd rtX rfY n2tu mi mode sides prev =
    evalCellPsNat eps cp sd rtX rfY n2tu mi mode sides prev := by
  unfold evalCellPsNatF evalCellPsNat
  rw [withRotFrameNat_fn, mkRotFrameNatF_fn, verifyJSidePsNatF_fn]

private theorem evalCellPsNatF_fn : evalCellPsNatF = evalCellPsNat := by
  funext eps cp sd rtX rfY n2tu mi mode sides prev
  exact evalCellPsNatF_eq eps cp sd rtX rfY n2tu mi mode sides prev

def cellLastNrStepF (eps : EndPtsNat) (cp : Pool32 ConeValNat) (startPos : Bool)
    (y : Int) (w0 w1 w2 w3 w4 w5 : Nat) (x : Int) (_ : RotTickNat) (hrX : HexRowJ) (_ : Option PrevCellNat) : Bool :=
  Bool.rec
    (Bool.rec false
      (forceInt false (isubJ y x) fun dx =>
       withRotTickNat (mkRotTickNatF y) fun rtY =>
       Option.casesOn (evalHexRowOptNatF eps cp rtY w0 w1 w2 w3 w4 w5) false fun hrY =>
       withHexRowJ hrY fun hrY' =>
         Bool.rec false
           (forceInt false (cdivPosZJ (imulJ uzS (imulJ dx dx)) uzT2) fun tol =>
            Bool.rec (iltJ (imaxJ (mismHiJ hrX) (mismHiJ hrY')) (inegJ tol)) true
              (iltJ tol (iminJ (mismLoJ hrX) (mismLoJ hrY'))))
           (Bool.rec (iltJ uz0 (mismLoJ hrY')) (iltJ (mismHiJ hrY') uz0) startPos))
      (checkTickJ y))
    false (ileJ y x)

def cellLastPlStepF (eps : EndPtsNat) (sd : SideDeckNat) (cp : Pool32 ConeValNat) (startPos : Bool)
    (y : Int) (w0 w1 w2 w3 w4 w5 mode : Nat) (sides : JSide)
    (x : Int) (rtX : RotTickNat) (hrX : HexRowJ) (prev : Option PrevCellNat) : Bool :=
  Bool.rec
    (Bool.rec false
      (forceInt false (isubJ y x) fun dx =>
       withRotTickNat (mkRotTickNatF y) fun rtY =>
       Option.casesOn (evalHexRowOptNatF eps cp rtY w0 w1 w2 w3 w4 w5) false fun hrY =>
       withHexRowJ hrY fun hrY' =>
         Bool.rec false
           (withModeInfo (mkModeInfoF mode hrX hrY') fun mi =>
            withRotFrameNat (mkRotFrameNatF rtY mi.c2 mi.s2 mi.fn) fun rfY =>
            forceNat false (intToBiased (inegJ (imulJ uz2 (cdivPosZJ (imulJ uzS (imulJ dx dx)) uzT2))) B14_2) fun n2tu =>
            Bool.rec false
              (evalCellBoolNatF eps cp sd rtX rfY n2tu mi mode sides prev)
              (checkN2tNat n2tu))
           (Bool.rec (iltJ uz0 (mismLoJ hrY')) (iltJ (mismHiJ hrY') uz0) startPos))
      (bandJ (checkTickJ y) (Nat.ble mode (nat_lit 11))))
    false (ileJ y x)

def cellNrStepF (eps : EndPtsNat) (cp : Pool32 ConeValNat)
    (y : Int) (w0 w1 w2 w3 w4 w5 : Nat) (_ : JCell)
    (ih : Int → RotTickNat → HexRowJ → Option PrevCellNat → Bool)
    (x : Int) (_ : RotTickNat) (hrX : HexRowJ) (_ : Option PrevCellNat) : Bool :=
  Bool.rec
    (Bool.rec false
      (forceInt false (isubJ y x) fun dx =>
       withRotTickNat (mkRotTickNatF y) fun rtY =>
       Option.casesOn (evalHexRowOptNatF eps cp rtY w0 w1 w2 w3 w4 w5) false fun hrY =>
       withHexRowJ hrY fun hrY' =>
         forceInt false (cdivPosZJ (imulJ uzS (imulJ dx dx)) uzT2) fun tol =>
         Bool.rec false (ih y rtY hrY' none)
           (Bool.rec (iltJ (imaxJ (mismHiJ hrX) (mismHiJ hrY')) (inegJ tol)) true
             (iltJ tol (iminJ (mismLoJ hrX) (mismLoJ hrY')))))
      (checkTickJ y))
    false (ileJ y x)

def cellPlBStepF (eps : EndPtsNat) (sd : SideDeckNat) (cp : Pool32 ConeValNat)
    (y : Int) (w0 w1 w2 w3 w4 w5 mode : Nat) (sides : JSide) (rest : JCell)
    (ih : Int → RotTickNat → HexRowJ → Option PrevCellNat → Bool)
    (x : Int) (rtX : RotTickNat) (hrX : HexRowJ) (prev : Option PrevCellNat) : Bool :=
  Bool.rec
    (Bool.rec false
      (forceInt false (isubJ y x) fun dx =>
       withRotTickNat (mkRotTickNatF y) fun rtY =>
       Option.casesOn (evalHexRowOptNatF eps cp rtY w0 w1 w2 w3 w4 w5) false fun hrY =>
       withHexRowJ hrY fun hrY' =>
         withModeInfo (mkModeInfoF mode hrX hrY') fun mi =>
         withRotFrameNat (mkRotFrameNatF rtY mi.c2 mi.s2 mi.fn) fun rfY =>
         forceNat false (intToBiased (inegJ (imulJ uz2 (cdivPosZJ (imulJ uzS (imulJ dx dx)) uzT2))) B14_2) fun n2tu =>
         Bool.rec false
           (Bool.rec false (ih y rtY hrY' none)
             (evalCellBoolNatF eps cp sd rtX rfY n2tu mi mode sides prev))
           (checkN2tNat n2tu))
      (bandJ (checkTickJ y) (bandJ (Nat.ble mode (nat_lit 11)) (Bool.rec true false (jcellNextUsesPrev mode rest)))))
    false (ileJ y x)

def cellPlPStepF (eps : EndPtsNat) (sd : SideDeckNat) (cp : Pool32 ConeValNat)
    (y : Int) (w0 w1 w2 w3 w4 w5 mode : Nat) (sides : JSide) (rest : JCell)
    (ih : Int → RotTickNat → HexRowJ → Option PrevCellNat → Bool)
    (x : Int) (rtX : RotTickNat) (hrX : HexRowJ) (prev : Option PrevCellNat) : Bool :=
  Bool.rec
    (Bool.rec false
      (forceInt false (isubJ y x) fun dx =>
       withRotTickNat (mkRotTickNatF y) fun rtY =>
       Option.casesOn (evalHexRowOptNatF eps cp rtY w0 w1 w2 w3 w4 w5) false fun hrY =>
       withHexRowJ hrY fun hrY' =>
         withModeInfo (mkModeInfoF mode hrX hrY') fun mi =>
         withRotFrameNat (mkRotFrameNatF rtY mi.c2 mi.s2 mi.fn) fun rfY =>
         forceNat false (intToBiased (inegJ (imulJ uz2 (cdivPosZJ (imulJ uzS (imulJ dx dx)) uzT2))) B14_2) fun n2tu =>
         Bool.rec false
           (Option.casesOn (evalCellPsNatF eps cp sd rtX rfY n2tu mi mode sides prev)
             false (fun psOut => ih y rtY hrY' (some ⟨mode, rfY, psOut⟩)))
           (checkN2tNat n2tu))
      (bandJ (checkTickJ y) (bandJ (Nat.ble mode (nat_lit 11)) (jcellNextUsesPrev mode rest))))
    false (ileJ y x)

def verifyJCellNatF (eps : EndPtsNat) (sd : SideDeckNat) (cp : Pool32 ConeValNat) (startPos : Bool)
    (cells : JCell) (xInit : Int) (rtXInit : RotTickNat) (hrXInit : HexRowJ) : Bool :=
  JCell.rec
    (cellLastNrStepF eps cp startPos)
    (cellLastPlStepF eps sd cp startPos)
    (cellNrStepF eps cp)
    (cellPlBStepF eps sd cp)
    (cellPlPStepF eps sd cp)
    cells xInit rtXInit hrXInit none

private theorem cellLastNrStepF_eq (eps : EndPtsNat) (cp : Pool32 ConeValNat) (startPos : Bool) :
    cellLastNrStepF eps cp startPos = cellLastNrStep eps cp startPos := by
  funext y w0 w1 w2 w3 w4 w5 x rtX hrX prev
  unfold cellLastNrStepF cellLastNrStep
  rw [forceInt_fn, withRotTickNat_fn, mkRotTickNatF_fn, evalHexRowOptNatF_fn, withHexRowJ_fn]

private theorem cellLastPlStepF_eq (eps : EndPtsNat) (sd : SideDeckNat) (cp : Pool32 ConeValNat)
    (startPos : Bool) :
    cellLastPlStepF eps sd cp startPos = cellLastPlStep eps sd cp startPos := by
  funext y w0 w1 w2 w3 w4 w5 mode sides x rtX hrX prev
  unfold cellLastPlStepF cellLastPlStep
  rw [forceInt_fn, forceNat_fn, withRotTickNat_fn, mkRotTickNatF_fn, evalHexRowOptNatF_fn, withHexRowJ_fn,
      withModeInfo_fn, mkModeInfoF_fn, withRotFrameNat_fn, mkRotFrameNatF_fn, evalCellBoolNatF_fn]

private theorem cellNrStepF_eq (eps : EndPtsNat) (cp : Pool32 ConeValNat) :
    cellNrStepF eps cp = cellNrStep eps cp := by
  funext y w0 w1 w2 w3 w4 w5 rest ih x rtX hrX prev
  unfold cellNrStepF cellNrStep
  rw [forceInt_fn, withRotTickNat_fn, mkRotTickNatF_fn, evalHexRowOptNatF_fn, withHexRowJ_fn]

private theorem cellPlBStepF_eq (eps : EndPtsNat) (sd : SideDeckNat) (cp : Pool32 ConeValNat) :
    cellPlBStepF eps sd cp = cellPlBStep eps sd cp := by
  funext y w0 w1 w2 w3 w4 w5 mode sides rest ih x rtX hrX prev
  unfold cellPlBStepF cellPlBStep
  rw [forceInt_fn, forceNat_fn, withRotTickNat_fn, mkRotTickNatF_fn, evalHexRowOptNatF_fn, withHexRowJ_fn,
      withModeInfo_fn, mkModeInfoF_fn, withRotFrameNat_fn, mkRotFrameNatF_fn, evalCellBoolNatF_fn]

private theorem cellPlPStepF_eq (eps : EndPtsNat) (sd : SideDeckNat) (cp : Pool32 ConeValNat) :
    cellPlPStepF eps sd cp = cellPlPStep eps sd cp := by
  funext y w0 w1 w2 w3 w4 w5 mode sides rest ih x rtX hrX prev
  unfold cellPlPStepF cellPlPStep
  rw [forceInt_fn, forceNat_fn, withRotTickNat_fn, mkRotTickNatF_fn, evalHexRowOptNatF_fn, withHexRowJ_fn,
      withModeInfo_fn, mkModeInfoF_fn, withRotFrameNat_fn, mkRotFrameNatF_fn, evalCellPsNatF_fn]

theorem verifyJCellNatF_eq (eps : EndPtsNat) (sd : SideDeckNat) (cp : Pool32 ConeValNat)
    (startPos : Bool) (cells : JCell) (xInit : Int) (rtXInit : RotTickNat) (hrXInit : HexRowJ) :
    verifyJCellNatF eps sd cp startPos cells xInit rtXInit hrXInit =
    verifyJCellNat eps sd cp startPos cells xInit rtXInit hrXInit := by
  unfold verifyJCellNatF verifyJCellNat
  rw [cellLastNrStepF_eq, cellLastPlStepF_eq, cellNrStepF_eq, cellPlBStepF_eq, cellPlPStepF_eq]

private theorem verifyJCellNatF_fn : verifyJCellNatF = verifyJCellNat := by
  funext eps sd cp startPos cells xInit rtXInit hrXInit
  exact verifyJCellNatF_eq eps sd cp startPos cells xInit rtXInit hrXInit

/-! ## Strict Leaf, Box Contraction, Tree, and Top-Level Entry Point -/

def buildJSrcNatF (eps : EndPtsNat) (bp : BasePool128) (act : Pool32 PlaneJ)
    (srcs : JSrc) : Option (Pool32 PlaneJ) :=
  JSrc.rec
    (fun _ acc => some acc)
    (fun bIdx _ ih idx acc =>
      Bool.rec
        (Option.casesOn (basePoolGet bp bIdx) none fun pl =>
          forceNat none (Nat.add idx (nat_lit 1)) fun idx' =>
          strictPlaneJ pl fun pl' =>
          withPool32 (pool32SetF acc idx pl') fun acc' =>
            ih idx' acc')
        none (Nat.ble (nat_lit 4095) idx))
    (fun aIdx _ ih idx acc =>
      Bool.rec
        (Option.casesOn (pool32Get act aIdx) none fun pl =>
          forceNat none (Nat.add idx (nat_lit 1)) fun idx' =>
          strictPlaneJ pl fun pl' =>
          withPool32 (pool32SetF acc idx pl') fun acc' =>
            ih idx' acc')
        none (Nat.ble (nat_lit 4095) idx))
    (fun m ux uy N _ ih idx acc =>
      Bool.rec
        (let okNorm := Bool.rec false (ileJ (iaddJ (imulJ ux ux) (imulJ uy uy)) (imulJ N N)) (ileJ uz0 N)
         Bool.rec none
           (forceInt none (iaddJ (imulJ N uzS) (projEPSigned (epsGetNat eps m) ux uy)) fun h' =>
            forceNat none (Nat.add idx (nat_lit 1)) fun idx' =>
            strictPlaneJ ⟨ux, uy, h'⟩ fun pl' =>
            withPool32 (pool32SetF acc idx pl') fun acc' =>
              ih idx' acc')
           okNorm)
        none (Nat.ble (nat_lit 4095) idx))
    srcs (nat_lit 0) pool32Empty

private theorem strictPlaneJ_eq {α : Type} (p : PlaneJ) (k : PlaneJ → α) :
    strictPlaneJ p k = k p := by
  cases p; unfold strictPlaneJ; rw [strictIntJ_fn]

private theorem strictPlaneJ_fn (α : Type) : @strictPlaneJ α = fun p k => k p := by
  funext p k; exact strictPlaneJ_eq p k

theorem buildJSrcNatF_eq (eps : EndPtsNat) (bp : BasePool128) (act : Pool32 PlaneJ)
    (srcs : JSrc) :
    buildJSrcNatF eps bp act srcs = buildJSrcNat eps bp act srcs := by
  unfold buildJSrcNatF buildJSrcNat
  rw [forceInt_fn, forceNat_fn, strictPlaneJ_fn, withPool32_fn, pool32SetF_fn]

private theorem buildJSrcNatF_fn : buildJSrcNatF = buildJSrcNat := by
  funext eps bp act srcs; exact buildJSrcNatF_eq eps bp act srcs

def buildJConeNatF (sp : Pool32 PlaneJ) (cones : JCone) : Option (Pool32 ConeValNat) :=
  JCone.rec
    (fun _ acc => some acc)
    (fun ia ib _ ih idx acc =>
      Bool.rec
        (Option.casesOn (pool32Get sp ia) none fun pa =>
         Option.casesOn (pool32Get sp ib) none fun pb =>
           let d := isubJ (imulJ pa.ux pb.uy) (imulJ pa.uy pb.ux)
           let okC := bandJ (iltJ uz0 d) (bandJ (checkConePlaneJ pa) (checkConePlaneJ pb))
           Bool.rec none
             (let dzSNat := Nat.mul (natAbsJ d) S10
              forceNat none (Nat.add idx (nat_lit 1)) fun idx' =>
              withConeValNat (mkConeValNatF pa pb dzSNat) fun cv' =>
              withPool32 (pool32SetF acc idx cv') fun acc' =>
                ih idx' acc')
             okC)
        none (Nat.ble (nat_lit 4095) idx))
    cones (nat_lit 0) pool32Empty

theorem buildJConeNatF_eq (sp : Pool32 PlaneJ) (cones : JCone) :
    buildJConeNatF sp cones = buildJConeNat sp cones := by
  unfold buildJConeNatF buildJConeNat
  rw [forceNat_fn, withConeValNat_fn, mkConeValNatF_fn, withPool32_fn, pool32SetF_fn]

private theorem buildJConeNatF_fn : buildJConeNatF = buildJConeNat := by
  funext sp cones; exact buildJConeNatF_eq sp cones

def verifyJWitNatF (eps : EndPtsNat) (cp : Pool32 ConeValNat) (rf0 : RotFrameNat)
    (wits : JWit) (sdInit : SideDeckNat) : Bool :=
  JWit.rec
    (fun sd => SideDeckNat.casesOn sd true (fun _ _ _ _ _ => false))
    (fun wId _ ih sd =>
      SideDeckNat.casesOn sd false fun q0 _ _ _ sdTl =>
        withTargetNat (resolveTargetNat eps cp wId) fun tgt =>
          Bool.rec false (ih sdTl) (Nat.ble (evalRotTargetNat rf0 tgt q0.qxu q0.qyu q0.qsum32) q0.offLou))
    wits sdInit

theorem verifyJWitNatF_eq (eps : EndPtsNat) (cp : Pool32 ConeValNat) (rf0 : RotFrameNat)
    (wits : JWit) (sdInit : SideDeckNat) :
    verifyJWitNatF eps cp rf0 wits sdInit = verifyJWitNat eps cp rf0 wits sdInit := by
  unfold verifyJWitNatF verifyJWitNat
  rw [withTargetNat_fn]

private theorem verifyJWitNatF_fn : verifyJWitNatF = verifyJWitNat := by
  funext eps cp rf0 wits sdInit; exact verifyJWitNatF_eq eps cp rf0 wits sdInit

def verifyJLeafNatF (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128) (act : Pool32 PlaneJ)
    (b : BoxJ) (lf : JLeaf) : Bool :=
  withEndPtsNat (mkEndPtsNatF segs b) fun eps =>
    Bool.rec false
      (JLeaf.casesOn lf
        (fun srcs cones mode wits =>
          Bool.rec false
            (Option.casesOn (buildJSrcNatF eps bp act srcs) false fun sp =>
             Option.casesOn (buildJConeNatF sp cones) false fun cp =>
             withModeSpecJ mode fun c2 s2 fn =>
             withRotTickNat (mkRotTickNatF uz0) fun rt0 =>
             withRotFrameNat (mkRotFrameNatF rt0 c2 s2 fn) fun rf0 =>
               verifyJWitNatF eps cp rf0 wits sd)
            (Nat.ble mode (nat_lit 11)))
        (fun srcs cones ts spFlag w0 w1 w2 w3 w4 w5 cells =>
          Bool.rec false
            (Option.casesOn (buildJSrcNatF eps bp act srcs) false fun sp =>
             Option.casesOn (buildJConeNatF sp cones) false fun cp =>
             withRotTickNat (mkRotTickNatF ts) fun rtS =>
             Option.casesOn (evalHexRowOptNatF eps cp rtS w0 w1 w2 w3 w4 w5) false fun hrS =>
             withHexRowJ hrS fun hrS' =>
               Bool.rec false
                 (verifyJCellNatF eps sd cp spFlag cells ts rtS hrS')
                 (Bool.rec (iltJ (mismHiJ hrS') uz0) (iltJ uz0 (mismLoJ hrS')) spFlag))
            (checkTickJ ts)))
      (checkEndPtsNat eps)

theorem verifyJLeafNatF_eq (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128) (act : Pool32 PlaneJ)
    (b : BoxJ) (lf : JLeaf) :
    verifyJLeafNatF segs sd bp act b lf = verifyJLeafNat segs sd bp act b lf := by
  unfold verifyJLeafNatF verifyJLeafNat
  rw [withEndPtsNat_fn, mkEndPtsNatF_fn, buildJSrcNatF_fn, buildJConeNatF_fn,
      withRotTickNat_fn, mkRotTickNatF_fn, withRotFrameNat_fn, mkRotFrameNatF_fn,
      verifyJWitNatF_fn, evalHexRowOptNatF_fn, withHexRowJ_fn, verifyJCellNatF_fn]

private theorem verifyJLeafNatF_fn : verifyJLeafNatF = verifyJLeafNat := by
  funext segs sd bp act b lf; exact verifyJLeafNatF_eq segs sd bp act b lf

def applyAxisJF (b : BoxJ) (i : Nat) (e A : Int) : Option BoxJ :=
  let bi := boxGetJ b i
  Bool.rec
    (Bool.rec
      (Bool.rec none (some b) (ileJ uz0 A))
      (forceInt none (imaxJ bi.lo (fdivUJ A e)) fun nlo =>
       Bool.rec none (withBoxJ (boxSetJF b i nlo bi.hi) some) (ileJ nlo bi.hi))
      (iltJ e uz0))
    (forceInt none (iminJ bi.hi (cdivUJ A e)) fun nhi =>
     Bool.rec none (withBoxJ (boxSetJF b i bi.lo nhi) some) (ileJ bi.lo nhi))
    (iltJ uz0 e)

theorem applyAxisJF_eq (b : BoxJ) (i : Nat) (e A : Int) :
    applyAxisJF b i e A = applyAxisJ b i e A := by
  unfold applyAxisJF applyAxisJ
  rw [forceInt_fn, withBoxJ_fn, boxSetJF_fn]

private theorem applyAxisJF_fn : applyAxisJF = applyAxisJ := by
  funext b i e A; exact applyAxisJF_eq b i e A

def applyRuleJF (b : BoxJ) (i j : Nat) (e f c : Int) : Option BoxJ :=
  let bj := boxGetJ b j
  let A := isubJ c (imulJ f (Bool.rec bj.hi bj.lo (ileJ uz0 f)))
  Option.casesOn (applyAxisJF b i e A) none fun b1 =>
    let bi' := boxGetJ b1 i
    let B := isubJ c (imulJ e (Bool.rec bi'.hi bi'.lo (ileJ uz0 e)))
    applyAxisJF b1 j f B

theorem applyRuleJF_eq (b : BoxJ) (i j : Nat) (e f c : Int) :
    applyRuleJF b i j e f c = applyRuleJ b i j e f c := by
  unfold applyRuleJF applyRuleJ
  rw [applyAxisJF_fn]

private theorem applyRuleJF_fn : applyRuleJF = applyRuleJ := by
  funext b i j e f c; exact applyRuleJF_eq b i j e f c

def applySymRuleJF (b : BoxJ) : Option BoxJ :=
  applyRuleJF b (nat_lit 3) (nat_lit 0) uz1 uzn1 uz0

theorem applySymRuleJF_eq (b : BoxJ) : applySymRuleJF b = applySymRuleJ b :=
  applyRuleJF_eq b (nat_lit 3) (nat_lit 0) uz1 uzn1 uz0

private theorem applySymRuleJF_fn : applySymRuleJF = applySymRuleJ := by
  funext b; exact applySymRuleJF_eq b

def contractJRuleF (segs : SegsJ) (bp : BasePool128) (act : Pool32 PlaneJ)
    (rules : JRule) (obInit : Option BoxJ) : Option BoxJ :=
  JRule.rec
    (fun ob => ob)
    (fun idx m _ ih ob =>
      Option.casesOn ob none fun b =>
      Option.casesOn (basePoolGet bp idx) (ih (some b)) fun pl =>
        let sm := segsGetJ segs m
        let e := iaddJ (imulJ pl.ux sm.dx) (imulJ pl.uy sm.dy)
        let absSum := .ofNat (Nat.mul (nat_lit 2) (Nat.add (natAbsJ pl.ux) (natAbsJ pl.uy)))
        let c := imulJ (iaddJ (isubJ (isubJ pl.h (imulJ sm.x pl.ux)) (imulJ sm.y pl.uy)) absSum) uzS
        ih (applyRuleJF b sm.v sm.v e uz0 c))
    (fun idx m _ ih ob =>
      Option.casesOn ob none fun b =>
      Option.casesOn (pool32Get act idx) (ih (some b)) fun pl =>
        let sm := segsGetJ segs m
        let e := iaddJ (imulJ pl.ux sm.dx) (imulJ pl.uy sm.dy)
        let absSum := .ofNat (Nat.mul (nat_lit 2) (Nat.add (natAbsJ pl.ux) (natAbsJ pl.uy)))
        let c := imulJ (iaddJ (isubJ (isubJ pl.h (imulJ sm.x pl.ux)) (imulJ sm.y pl.uy)) absSum) uzS
        ih (applyRuleJF b sm.v sm.v e uz0 c))
    (fun m k ux uy N _ ih ob =>
      Option.casesOn ob none fun b =>
        let okNorm := Bool.rec false (ileJ (iaddJ (imulJ ux ux) (imulJ uy uy)) (imulJ N N)) (ileJ uz0 N)
        Bool.rec (ih (some b))
          (let sm := segsGetJ segs m
           let sk := segsGetJ segs k
           let e := iaddJ (imulJ ux sm.dx) (imulJ uy sm.dy)
           let f := isubJ (inegJ (imulJ ux sk.dx)) (imulJ uy sk.dy)
           let abs4 := .ofNat (Nat.mul (nat_lit 4) (Nat.add (natAbsJ ux) (natAbsJ uy)))
           let c := imulJ (iaddJ (isubJ (isubJ (imulJ uzS N) (imulJ ux (isubJ sm.x sk.x)))
                         (imulJ uy (isubJ sm.y sk.y))) abs4) uzS
           ih (applyRuleJF b sm.v sk.v e f c))
          okNorm)
    rules obInit

theorem contractJRuleF_eq (segs : SegsJ) (bp : BasePool128) (act : Pool32 PlaneJ)
    (rules : JRule) (obInit : Option BoxJ) :
    contractJRuleF segs bp act rules obInit = contractJRule segs bp act rules obInit := by
  unfold contractJRuleF contractJRule
  rw [applyRuleJF_fn]

private theorem contractJRuleF_fn : contractJRuleF = contractJRule := by
  funext segs bp act rules obInit; exact contractJRuleF_eq segs bp act rules obInit

def evalContractJF (useSym : Bool) (segs : SegsJ) (bp : BasePool128) (act : Pool32 PlaneJ)
    (b : BoxJ) (rules : JRule) : Option BoxJ :=
  let ob0 := Bool.rec (some b) (applySymRuleJF b) useSym
  Option.casesOn (contractJRuleF segs bp act rules ob0) none fun b2 =>
    Option.casesOn (Bool.rec (some b2) (applySymRuleJF b2) useSym) none fun b3 =>
      withBoxJ b3 some

private theorem option_box_eta (o : Option BoxJ) :
    Option.casesOn o none (fun b3 => (fun b (k : BoxJ → Option BoxJ) => k b) b3 some) = o := by
  cases o <;> rfl

theorem evalContractJF_eq (useSym : Bool) (segs : SegsJ) (bp : BasePool128) (act : Pool32 PlaneJ)
    (b : BoxJ) (rules : JRule) :
    evalContractJF useSym segs bp act b rules = evalContractJ useSym segs bp act b rules := by
  unfold evalContractJF evalContractJ
  rw [applySymRuleJF_fn, contractJRuleF_fn, withBoxJ_fn]
  have hfn : (fun b2 : BoxJ =>
      Option.casesOn (motive := fun _ => Option BoxJ)
        (Bool.rec (motive := fun _ => Option BoxJ) (some b2) (applySymRuleJ b2) useSym) none
        (fun b3 => (fun b (k : BoxJ → Option BoxJ) => k b) b3 some)) =
      (fun b2 : BoxJ => Bool.rec (motive := fun _ => Option BoxJ) (some b2) (applySymRuleJ b2) useSym) := by
    funext b2
    exact option_box_eta (Bool.rec (motive := fun _ => Option BoxJ) (some b2) (applySymRuleJ b2) useSym)
  exact congrArg (fun (k : BoxJ → Option BoxJ) =>
    Option.casesOn (motive := fun _ => Option BoxJ)
      (contractJRule segs bp act rules
        (Bool.rec (motive := fun _ => Option BoxJ) (some b) (applySymRuleJ b) useSym)) none k) hfn

private theorem evalContractJF_fn : evalContractJF = evalContractJ := by
  funext useSym segs bp act b rules; exact evalContractJF_eq useSym segs bp act b rules

def nodeEmStepF (useSym : Bool) (segs : SegsJ) (bp : BasePool128)
    (rules : JRule) (b : BoxJ) (act : Pool32 PlaneJ) (_ : Nat) : Bool :=
  Option.casesOn (evalContractJF useSym segs bp act b rules) true (fun _ => false)

def nodeLfStepF (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (rules : JRule) (lf : JLeaf) (b : BoxJ) (act : Pool32 PlaneJ) (_ : Nat) : Bool :=
  Option.casesOn (evalContractJF useSym segs bp act b rules) false fun b' =>
    verifyJLeafNatF segs sd bp act b' lf

def nodeSvStepF (useSym : Bool) (segs : SegsJ) (bp : BasePool128)
    (rules : JRule) (j : Nat) (_ _ : JNode)
    (ihL ihR : BoxJ → Pool32 PlaneJ → Nat → Bool)
    (b : BoxJ) (act : Pool32 PlaneJ) (actLen : Nat) : Bool :=
  Option.casesOn (evalContractJF useSym segs bp act b rules) false fun b' =>
    let iv := boxGetJ b' j
    forceInt false (fdivPosZJ (iaddJ iv.lo iv.hi) uz2) fun mid =>
      Bool.rec false
        (withBoxJ (boxSetJF b' j iv.lo mid) fun bL =>
          Bool.rec false
            (withBoxJ (boxSetJF b' j mid iv.hi) fun bR => ihR bR act actLen)
            (ihL bL act actLen))
        (Bool.rec false (iltJ mid iv.hi) (iltJ iv.lo mid))

def nodeSpStepF (useSym : Bool) (segs : SegsJ) (bp : BasePool128)
    (rules : JRule) (ux uy N M : Int) (_ _ : JNode)
    (ihL ihR : BoxJ → Pool32 PlaneJ → Nat → Bool)
    (b : BoxJ) (act : Pool32 PlaneJ) (actLen : Nat) : Bool :=
  Option.casesOn (evalContractJF useSym segs bp act b rules) false fun b' =>
    forceInt false (imulJ uzS N) fun lim =>
      let okPl := Bool.rec false
        (Bool.rec false
          (Bool.rec false
            (Bool.rec false (iltJ M lim) (iltJ uz0 M))
            (ileJ (iaddJ (imulJ ux ux) (imulJ uy uy)) (imulJ N N)))
          (ileJ uz0 N))
        (Nat.ble actLen (nat_lit 4000))
      Bool.rec false
        (forceNat false (Nat.add actLen (nat_lit 1)) fun nextLen =>
         strictPlaneJ ⟨ux, uy, M⟩ fun plL =>
         withPool32 (pool32SetF act actLen plL) fun actL =>
           Bool.rec false
             (strictPlaneJ ⟨inegJ ux, inegJ uy, isubJ lim M⟩ fun plR =>
              withPool32 (pool32SetF act actLen plR) fun actR =>
                ihR b' actR nextLen)
             (ihL b' actL nextLen))
        okPl

private theorem nodeEmStepF_eq (useSym : Bool) (segs : SegsJ) (bp : BasePool128) :
    nodeEmStepF useSym segs bp = nodeEmStep useSym segs bp := by
  funext rules b act len
  unfold nodeEmStepF nodeEmStep
  rw [evalContractJF_fn]

private theorem nodeLfStepF_eq (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128) :
    nodeLfStepF useSym segs sd bp = nodeLfStep useSym segs sd bp := by
  funext rules lf b act len
  unfold nodeLfStepF nodeLfStep
  rw [evalContractJF_fn, verifyJLeafNatF_fn]

private theorem nodeSvStepF_eq (useSym : Bool) (segs : SegsJ) (bp : BasePool128) :
    nodeSvStepF useSym segs bp = nodeSvStep useSym segs bp := by
  funext rules j l r ihL ihR b act actLen
  unfold nodeSvStepF nodeSvStep
  rw [evalContractJF_fn, forceInt_fn, withBoxJ_fn, boxSetJF_fn]

private theorem nodeSpStepF_eq (useSym : Bool) (segs : SegsJ) (bp : BasePool128) :
    nodeSpStepF useSym segs bp = nodeSpStep useSym segs bp := by
  funext rules ux uy N M l r ihL ihR b act actLen
  unfold nodeSpStepF nodeSpStep
  rw [evalContractJF_fn, forceInt_fn, forceNat_fn, strictPlaneJ_fn, withPool32_fn, pool32SetF_fn]

def verifyJNodeF (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (node : JNode) (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat) : Bool :=
  JNode.rec
    (nodeEmStepF useSym segs bp)
    (nodeLfStepF useSym segs sd bp)
    (nodeSvStepF useSym segs bp)
    (nodeSpStepF useSym segs bp)
    node bInit actInit actLenInit

theorem verifyJNodeF_eq (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (node : JNode) (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat) :
    verifyJNodeF useSym segs sd bp node bInit actInit actLenInit =
    verifyJNode useSym segs sd bp node bInit actInit actLenInit := by
  unfold verifyJNodeF verifyJNode
  rw [nodeEmStepF_eq, nodeLfStepF_eq, nodeSvStepF_eq, nodeSpStepF_eq]


/-! ## Strict Zero-Retention Byte-Stream Decoder (`decodeJNodeF`) -/

def decodeRuleStepF (dict : PTreeJ PlaneJ) (_ : Nat) (ih : RuleRes → RuleRes) (st : RuleRes) : RuleRes :=
  let rt := rU8 st.c
  forceNat st rt.v fun t =>
  strictBCurJ rt.c fun c1 =>
  Bool.rec
    (Bool.rec
      (forceNat st (Nat.sub t (nat_lit 72)) fun m =>
       let ri := rU8 c1
       forceNat st ri.v fun idx =>
       strictBCurJ ri.c fun c2 =>
         ih ⟨.ac idx m st.v, c2⟩)
      (forceNat st (Nat.sub t (nat_lit 64)) fun m =>
       let ri := rU8 c1
       forceNat st ri.v fun idx =>
       strictBCurJ ri.c fun c2 =>
         ih ⟨.bs idx m st.v, c2⟩)
      (Nat.ble t (nat_lit 71)))
    (forceNat st (Nat.div t (nat_lit 8)) fun m =>
     forceNat st (Nat.mod t (nat_lit 8)) fun k =>
     let rd := rU16 c1
     forceNat st rd.v fun dIdx =>
     strictBCurJ rd.c fun c2 =>
     strictPlaneJ (dictLookupPlane dict dIdx) fun pl =>
       ih ⟨.dm m k pl.ux pl.uy pl.h st.v, c2⟩)
    (Nat.ble t (nat_lit 63))

private theorem strictBCurJ_eq {α : Type} (c : BCur) (k : BCur → α) :
    strictBCurJ c k = k c := by
  cases c with
  | mk rem w ws =>
    unfold strictBCurJ strictNatJ
    cases ws <;> rfl

private theorem strictBCurJ_fn (α : Type) : @strictBCurJ α = fun c k => k c := by
  funext c k; exact strictBCurJ_eq c k

private theorem strictNatJ_fn (α : Type) : @strictNatJ α = fun n k => k n := rfl

private theorem decodeRuleStepF_eq (dict : PTreeJ PlaneJ) :
    decodeRuleStepF dict = decodeRuleStep dict := by
  funext k ih st
  unfold decodeRuleStepF decodeRuleStep
  rw [forceNat_fn, strictBCurJ_fn, strictPlaneJ_fn]

def decodeJRuleF (dict : PTreeJ PlaneJ) (c : BCur) : RuleRes :=
  let rLen := rU8 c
  forceNat ⟨.nil, c⟩ rLen.v fun len =>
  strictBCurJ rLen.c fun c1 =>
    Nat.rec (fun st => st) (decodeRuleStepF dict) len ⟨.nil, c1⟩

theorem decodeJRuleF_eq (dict : PTreeJ PlaneJ) (c : BCur) :
    decodeJRuleF dict c = decodeJRule dict c := by
  unfold decodeJRuleF decodeJRule
  rw [forceNat_fn, strictBCurJ_fn, decodeRuleStepF_eq]

private theorem decodeJRuleF_fn : decodeJRuleF = decodeJRule := by
  funext dict c; exact decodeJRuleF_eq dict c

def decodeSrcStepF (dict : PTreeJ PlaneJ) (_ : Nat) (ih : SrcRes → SrcRes) (st : SrcRes) : SrcRes :=
  let rt := rU8 st.c
  forceNat st rt.v fun t =>
  strictBCurJ rt.c fun c1 =>
  Bool.rec
    (Bool.rec
      (forceNat st (Nat.sub t (nat_lit 160)) fun m =>
       let rd := rU16 c1
       forceNat st rd.v fun dIdx =>
       strictBCurJ rd.c fun c2 =>
       strictPlaneJ (dictLookupPlane dict dIdx) fun pl =>
         ih ⟨.dk m pl.ux pl.uy pl.h st.v, c2⟩)
      (forceNat st (Nat.sub t (nat_lit 128)) fun aIdx =>
         ih ⟨.ac aIdx st.v, c1⟩)
      (Nat.ble t (nat_lit 159)))
    (ih ⟨.bs t st.v, c1⟩)
    (Nat.ble t (nat_lit 127))

private theorem decodeSrcStepF_eq (dict : PTreeJ PlaneJ) :
    decodeSrcStepF dict = decodeSrcStep dict := by
  funext k ih st
  unfold decodeSrcStepF decodeSrcStep
  rw [forceNat_fn, strictBCurJ_fn, strictPlaneJ_fn]

def decodeJSrcF (dict : PTreeJ PlaneJ) (c : BCur) : SrcRes :=
  let rLen := rU8 c
  forceNat ⟨.nil, c⟩ rLen.v fun len =>
  strictBCurJ rLen.c fun c1 =>
    Nat.rec (fun st => st) (decodeSrcStepF dict) len ⟨.nil, c1⟩

theorem decodeJSrcF_eq (dict : PTreeJ PlaneJ) (c : BCur) :
    decodeJSrcF dict c = decodeJSrc dict c := by
  unfold decodeJSrcF decodeJSrc
  rw [forceNat_fn, strictBCurJ_fn, decodeSrcStepF_eq]

private theorem decodeJSrcF_fn : decodeJSrcF = decodeJSrc := by
  funext dict c; exact decodeJSrcF_eq dict c

def decodeConeStepF (_ : Nat) (ih : ConeRes → ConeRes) (st : ConeRes) : ConeRes :=
  let ra := rU8 st.c
  let rb := rU8 ra.c
  forceNat st ra.v fun ia =>
  forceNat st rb.v fun ib =>
  strictBCurJ rb.c fun c2 =>
    ih ⟨.mk ia ib st.v, c2⟩

private theorem decodeConeStepF_eq : decodeConeStepF = decodeConeStep := by
  funext k ih st
  unfold decodeConeStepF decodeConeStep
  rw [forceNat_fn, strictBCurJ_fn]

def decodeJConeF (c : BCur) : ConeRes :=
  let rLen := rU8 c
  forceNat ⟨.nil, c⟩ rLen.v fun len =>
  strictBCurJ rLen.c fun c1 =>
    Nat.rec (fun st => st) decodeConeStepF len ⟨.nil, c1⟩

theorem decodeJConeF_eq (c : BCur) : decodeJConeF c = decodeJCone c := by
  unfold decodeJConeF decodeJCone
  rw [forceNat_fn, strictBCurJ_fn, decodeConeStepF_eq]

private theorem decodeJConeF_fn : decodeJConeF = decodeJCone := by
  funext c; exact decodeJConeF_eq c

def decodeWitStepF (_ : Nat) (ih : WitRes → WitRes) (st : WitRes) : WitRes :=
  let rw := rU8 st.c
  forceNat st rw.v fun wId =>
  strictBCurJ rw.c fun c1 =>
    ih ⟨.mk wId st.v, c1⟩

private theorem decodeWitStepF_eq : decodeWitStepF = decodeWitStep := by
  funext k ih st
  unfold decodeWitStepF decodeWitStep
  rw [forceNat_fn, strictBCurJ_fn]

def decodeJWitF (c : BCur) : WitRes :=
  let rLen := rU8 c
  forceNat ⟨.nil, c⟩ rLen.v fun len =>
  strictBCurJ rLen.c fun c1 =>
    Nat.rec (fun st => st) decodeWitStepF len ⟨.nil, c1⟩

theorem decodeJWitF_eq (c : BCur) : decodeJWitF c = decodeJWit c := by
  unfold decodeJWitF decodeJWit
  rw [forceNat_fn, strictBCurJ_fn, decodeWitStepF_eq]

private theorem decodeJWitF_fn : decodeJWitF = decodeJWit := by
  funext c; exact decodeJWitF_eq c

def decodeSideStepF (_ : Nat) (ih : SideRes → SideRes) (st : SideRes) : SideRes :=
  let rt := rU8 st.c
  forceNat st rt.v fun t =>
  strictBCurJ rt.c fun c1 =>
  Bool.rec
    (Bool.rec
      (let cs := Nat.sub t (nat_lit 192)
       forceNat st (Nat.div cs (nat_lit 4)) fun ch =>
       forceNat st (Nat.mod cs (nat_lit 4)) fun sh =>
       let rwx := rU8 c1
       let rwy := rU8 rwx.c
       let rcnt := rU8 rwy.c
       forceNat st rwx.v fun wx =>
       forceNat st rwy.v fun wy =>
       forceNat st rcnt.v fun cnt =>
       strictBCurJ rcnt.c fun c4 =>
         ih ⟨.fl cnt ch sh wx wy st.v, c4⟩)
      (let cs := Nat.sub t (nat_lit 128)
       forceNat st (Nat.div cs (nat_lit 4)) fun ch =>
       forceNat st (Nat.mod cs (nat_lit 4)) fun sh =>
       let rwx := rU8 c1
       let rwy := rU8 rwx.c
       forceNat st rwx.v fun wx =>
       forceNat st rwy.v fun wy =>
       strictBCurJ rwy.c fun c3 =>
         ih ⟨.fl1 ch sh wx wy st.v, c3⟩)
      (Nat.ble t (nat_lit 191)))
    (Bool.rec
      (Bool.rec
        (forceNat st (Nat.sub t (nat_lit 96)) fun wx =>
         let rwy := rU8 c1
         let rcnt := rU8 rwy.c
         forceNat st rwy.v fun wy =>
         forceNat st rcnt.v fun cnt =>
         strictBCurJ rcnt.c fun c3 =>
           ih ⟨.fz cnt wx wy st.v, c3⟩)
        (forceNat st (Nat.sub t (nat_lit 64)) fun wx =>
         let rwy := rU8 c1
         forceNat st rwy.v fun wy =>
         strictBCurJ rwy.c fun c2 =>
           ih ⟨.fz1 wx wy st.v, c2⟩)
        (Nat.ble t (nat_lit 95)))
      (Bool.rec
        (forceNat st (Nat.sub t (nat_lit 32)) fun wy =>
         let rcnt := rU8 c1
         forceNat st rcnt.v fun cnt =>
         strictBCurJ rcnt.c fun c2 =>
           ih ⟨.sy cnt wy st.v, c2⟩)
        (ih ⟨.sy1 t st.v, c1⟩)
        (Nat.ble t (nat_lit 31)))
      (Nat.ble t (nat_lit 63)))
    (Nat.ble t (nat_lit 127))

private theorem decodeSideStepF_eq : decodeSideStepF = decodeSideStep := by
  funext k ih st
  unfold decodeSideStepF decodeSideStep
  rw [forceNat_fn, strictBCurJ_fn]

def decodeJSideF (c : BCur) : SideRes :=
  let rLen := rU8 c
  forceNat ⟨.nil, c⟩ rLen.v fun len =>
  strictBCurJ rLen.c fun c1 =>
    Nat.rec (fun st => st) decodeSideStepF len ⟨.nil, c1⟩

theorem decodeJSideF_eq (c : BCur) : decodeJSideF c = decodeJSide c := by
  unfold decodeJSideF decodeJSide
  rw [forceNat_fn, strictBCurJ_fn, decodeSideStepF_eq]

private theorem decodeJSideF_fn : decodeJSideF = decodeJSide := by
  funext c; exact decodeJSideF_eq c

def dummyCellRes (c : BCur) : CellRes :=
  ⟨.lastNr uz0 (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0), c⟩

def decodeLastCellF (c : BCur) : CellRes :=
  let d := dummyCellRes c
  let rt := rU8 c
  let ry := rI16 rt.c
  let rw0 := rU8 ry.c; let rw1 := rU8 rw0.c; let rw2 := rU8 rw1.c
  let rw3 := rU8 rw2.c; let rw4 := rU8 rw3.c; let rw5 := rU8 rw4.c
  forceNat d rt.v fun t =>
  forceInt d ry.v fun y' =>
  forceNat d rw0.v fun w0 => forceNat d rw1.v fun w1 => forceNat d rw2.v fun w2 =>
  forceNat d rw3.v fun w3 => forceNat d rw4.v fun w4 => forceNat d rw5.v fun w5 =>
  strictBCurJ rw5.c fun c5 =>
  Bool.rec
    (forceNat d (Nat.sub t (nat_lit 1)) fun m' =>
     let rs := decodeJSideF c5
     strictBCurJ rs.c fun c' =>
       ⟨.lastPl y' w0 w1 w2 w3 w4 w5 m' rs.v, c'⟩)
    (⟨.lastNr y' w0 w1 w2 w3 w4 w5, c5⟩)
    (Nat.beq t (nat_lit 0))

theorem decodeLastCellF_eq (c : BCur) : decodeLastCellF c = decodeLastCell c := by
  unfold decodeLastCellF decodeLastCell
  rw [forceNat_fn, forceInt_fn, strictBCurJ_fn, decodeJSideF_fn, strictIntJ_fn, strictNatJ_fn]

private theorem decodeLastCellF_fn : decodeLastCellF = decodeLastCell := by
  funext c; exact decodeLastCellF_eq c

def decodeCellStepF (_ : Nat) (ih : CellRes → CellRes) (st : CellRes) : CellRes :=
  let rt := rU8 st.c
  let ry := rI16 rt.c
  let rw0 := rU8 ry.c; let rw1 := rU8 rw0.c; let rw2 := rU8 rw1.c
  let rw3 := rU8 rw2.c; let rw4 := rU8 rw3.c; let rw5 := rU8 rw4.c
  forceNat st rt.v fun t =>
  forceInt st ry.v fun y' =>
  forceNat st rw0.v fun w0 => forceNat st rw1.v fun w1 => forceNat st rw2.v fun w2 =>
  forceNat st rw3.v fun w3 => forceNat st rw4.v fun w4 => forceNat st rw5.v fun w5 =>
  strictBCurJ rw5.c fun c5 =>
  Bool.rec
    (let rs := decodeJSideF c5
     strictBCurJ rs.c fun c' =>
       Bool.rec
         (forceNat st (Nat.sub t (nat_lit 17)) fun mode =>
            ih ⟨.plP y' w0 w1 w2 w3 w4 w5 mode rs.v st.v, c'⟩)
         (forceNat st (Nat.sub t (nat_lit 1)) fun mode =>
            ih ⟨.plB y' w0 w1 w2 w3 w4 w5 mode rs.v st.v, c'⟩)
         (Nat.ble t (nat_lit 16)))
    (ih ⟨.nr y' w0 w1 w2 w3 w4 w5 st.v, c5⟩)
    (Nat.beq t (nat_lit 0))

private theorem decodeCellStepF_eq : decodeCellStepF = decodeCellStep := by
  funext k ih st
  unfold decodeCellStepF decodeCellStep
  rw [forceNat_fn, forceInt_fn, strictBCurJ_fn, decodeJSideF_fn, strictIntJ_fn, strictNatJ_fn]

def decodeJCellF (c : BCur) : CellRes :=
  let rCnt := rU16 c
  forceNat (dummyCellRes c) (Nat.sub rCnt.v (nat_lit 1)) fun rem =>
  strictBCurJ rCnt.c fun c1 =>
    let rLast := decodeLastCellF c1
    Nat.rec (fun st => st) decodeCellStepF rem rLast

theorem decodeJCellF_eq (c : BCur) : decodeJCellF c = decodeJCell c := by
  unfold decodeJCellF decodeJCell
  rw [forceNat_fn, strictBCurJ_fn, decodeLastCellF_fn, decodeCellStepF_eq]

private theorem decodeJCellF_fn : decodeJCellF = decodeJCell := by
  funext c; exact decodeJCellF_eq c

def dummyLeafRes (c : BCur) : LeafRes :=
  ⟨.fx .nil .nil (nat_lit 0) .nil, c⟩

def decodeJLeafF (dict : PTreeJ PlaneJ) (c : BCur) : LeafRes :=
  let d := dummyLeafRes c
  let rKind := rU8 c
  forceNat d rKind.v fun kind =>
  strictBCurJ rKind.c fun ck =>
  let rSrc := decodeJSrcF dict ck
  strictBCurJ rSrc.c fun cs =>
  let rCone := decodeJConeF cs
  strictBCurJ rCone.c fun cc =>
  Bool.rec
    (let rts := rI16 cc
     let rw0 := rU8 rts.c; let rw1 := rU8 rw0.c; let rw2 := rU8 rw1.c
     let rw3 := rU8 rw2.c; let rw4 := rU8 rw3.c; let rw5 := rU8 rw4.c
     forceInt d rts.v fun ts' =>
     forceNat d rw0.v fun w0 => forceNat d rw1.v fun w1 => forceNat d rw2.v fun w2 =>
     forceNat d rw3.v fun w3 => forceNat d rw4.v fun w4 => forceNat d rw5.v fun w5 =>
     strictBCurJ rw5.c fun c5 =>
     forceBool (Nat.beq kind (nat_lit 2)) fun spFlag =>
     let rCell := decodeJCellF c5
     strictBCurJ rCell.c fun c' =>
       ⟨.br rSrc.v rCone.v ts' spFlag w0 w1 w2 w3 w4 w5 rCell.v, c'⟩)
    (let rm := rU8 cc
     forceNat d rm.v fun m' =>
     strictBCurJ rm.c fun cm =>
     let rw := decodeJWitF cm
     strictBCurJ rw.c fun c' =>
       ⟨.fx rSrc.v rCone.v m' rw.v, c'⟩)
    (Nat.beq kind (nat_lit 0))

theorem decodeJLeafF_eq (dict : PTreeJ PlaneJ) (c : BCur) :
    decodeJLeafF dict c = decodeJLeaf dict c := by
  unfold decodeJLeafF decodeJLeaf
  rw [forceNat_fn, forceInt_fn, forceBool_fn, strictBCurJ_fn,
      decodeJSrcF_fn, decodeJConeF_fn, decodeJCellF_fn, decodeJWitF_fn,
      strictIntJ_fn, strictNatJ_fn]

private theorem decodeJLeafF_fn : decodeJLeafF = decodeJLeaf := by
  funext dict c; exact decodeJLeafF_eq dict c

def decodeNodeStepF (dict : PTreeJ PlaneJ) (_ : Nat) (ih : NodeStk → NodeStk) (st : NodeStk) : NodeStk :=
  let rt := rU8 st.c
  forceNat st rt.v fun t =>
  strictBCurJ rt.c fun ct =>
  let rr := decodeJRuleF dict ct
  strictBCurJ rr.c fun cr =>
  Bool.rec
    (Bool.rec
      (let rux := rI40 cr
       let ruy := rI40 rux.c
       let rN := rI40 ruy.c
       let rM := rI72 rN.c
       forceInt st rux.v fun ux' =>
       forceInt st ruy.v fun uy' =>
       forceInt st rN.v fun N' =>
       forceInt st rM.v fun M' =>
       strictBCurJ rM.c fun c' =>
         pop2PushStrict st.stk (.sp rr.v ux' uy' N' M') fun stk' =>
           ih ⟨stk', c'⟩)
      (forceNat st (Nat.sub t (nat_lit 2)) fun j =>
         pop2PushStrict st.stk (.sv rr.v j) fun stk' =>
           ih ⟨stk', cr⟩)
      (Nat.ble t (nat_lit 6)))
    (Bool.rec
      (let rlf := decodeJLeafF dict cr
       strictBCurJ rlf.c fun c' =>
         JLeaf.casesOn rlf.v
           (fun s cn m w => ih ⟨.lf rr.v (.fx s cn m w) :: st.stk, c'⟩)
           (fun s cn ts sp w0 w1 w2 w3 w4 w5 cl =>
             ih ⟨.lf rr.v (.br s cn ts sp w0 w1 w2 w3 w4 w5 cl) :: st.stk, c'⟩))
      (ih ⟨.em rr.v :: st.stk, cr⟩)
      (Nat.beq t (nat_lit 0)))
    (Nat.ble t (nat_lit 1))

private theorem decodeNodeStepF_eq (dict : PTreeJ PlaneJ) :
    decodeNodeStepF dict = decodeNodeStep dict := by
  funext k ih st
  unfold decodeNodeStepF decodeNodeStep
  rw [forceNat_fn, forceInt_fn, strictBCurJ_fn, decodeJRuleF_fn, decodeJLeafF_fn,
      strictIntJ_fn, strictNatJ_fn]

def decodeJNodeF (dict : PTreeJ PlaneJ) (ws : List Nat) : JNode :=
  let c0 := initBCur ws
  let rCnt := rU16 c0
  forceNat (.em .nil) rCnt.v fun cnt =>
  strictBCurJ rCnt.c fun c1 =>
    let res : NodeStk := Nat.rec (motive := fun _ => NodeStk → NodeStk) (fun st => st) (decodeNodeStepF dict) cnt ⟨[], c1⟩
    List.casesOn res.stk (.em .nil) (fun hd _ => hd)

theorem decodeJNodeF_eq (dict : PTreeJ PlaneJ) (ws : List Nat) :
    decodeJNodeF dict ws = decodeJNode dict ws := by
  unfold decodeJNodeF decodeJNode
  rw [forceNat_fn, strictBCurJ_fn, decodeNodeStepF_eq]

def verifyStreamTreeFast (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat)
    (dict : PTreeJ PlaneJ) (ws : List Nat) : Bool :=
  bandJ
    (bandJ (checkSegsJ segs) (checkSideDeckNat sd))
    (verifyJNodeF useSym segs sd bp (decodeJNodeF dict ws) bInit actInit actLenInit)

theorem verifyStreamTreeFast_eq (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat)
    (dict : PTreeJ PlaneJ) (ws : List Nat) :
    verifyStreamTreeFast useSym segs sd bp bInit actInit actLenInit dict ws =
    verifyStreamTree useSym segs sd bp bInit actInit actLenInit dict ws := by
  unfold verifyStreamTreeFast verifyStreamTree
  rw [verifyJNodeF_eq, decodeJNodeF_eq]

theorem verifyStreamTreeFast_ok (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat)
    (dict : PTreeJ PlaneJ) (ws : List Nat)
    (h : verifyStreamTreeFast useSym segs sd bp bInit actInit actLenInit dict ws = true) :
    verifyStreamTree useSym segs sd bp bInit actInit actLenInit dict ws = true :=
  Eq.mp (congrArg (fun b => b = true)
    (verifyStreamTreeFast_eq useSym segs sd bp bInit actInit actLenInit dict ws)) h


/-! ## Bounded-RSS Subtree Path Splitting & Shared `SideDeckNat` Check -/

private theorem bool_rec_false_true {b c : Bool} (h : Bool.rec false c b = true) :
    b = true ∧ c = true := by
  cases b
  · exact False.elim (Bool.noConfusion h)
  · exact ⟨rfl, h⟩

private theorem option_cases_false_true {α : Type} {o : Option α} {f : α → Bool}
    (h : Option.casesOn o false f = true) : ∃ a, o = some a ∧ f a = true := by
  cases o with
  | none => exact False.elim (Bool.noConfusion h)
  | some a => exact ⟨a, rfl, h⟩

def stepNodeDirF (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (dir : Bool) (ih : JNode → BoxJ → Pool32 PlaneJ → Nat → Bool)
    (nd : JNode) (b : BoxJ) (act : Pool32 PlaneJ) (actLen : Nat) : Bool :=
  JNode.casesOn nd
    (fun rules => nodeEmStepF useSym segs bp rules b act actLen)
    (fun rules lf => nodeLfStepF useSym segs sd bp rules lf b act actLen)
    (fun rules j l r =>
      Option.casesOn (evalContractJF useSym segs bp act b rules) false fun b' =>
        let iv := boxGetJ b' j
        forceInt false (fdivPosZJ (iaddJ iv.lo iv.hi) uz2) fun mid =>
          Bool.rec false
            (Bool.rec
              (withBoxJ (boxSetJF b' j iv.lo mid) fun bL => ih l bL act actLen)
              (withBoxJ (boxSetJF b' j mid iv.hi) fun bR => ih r bR act actLen)
              dir)
            (Bool.rec false (iltJ mid iv.hi) (iltJ iv.lo mid)))
    (fun rules ux uy N M l r =>
      Option.casesOn (evalContractJF useSym segs bp act b rules) false fun b' =>
        forceInt false (imulJ uzS N) fun lim =>
          let okPl := Bool.rec false
            (Bool.rec false
              (Bool.rec false
                (Bool.rec false (iltJ M lim) (iltJ uz0 M))
                (ileJ (iaddJ (imulJ ux ux) (imulJ uy uy)) (imulJ N N)))
              (ileJ uz0 N))
            (Nat.ble actLen (nat_lit 4000))
          Bool.rec false
            (forceNat false (Nat.add actLen (nat_lit 1)) fun nextLen =>
             Bool.rec
               (strictPlaneJ ⟨ux, uy, M⟩ fun plL =>
                withPool32 (pool32SetF act actLen plL) fun actL => ih l b' actL nextLen)
               (strictPlaneJ ⟨inegJ ux, inegJ uy, isubJ lim M⟩ fun plR =>
                withPool32 (pool32SetF act actLen plR) fun actR => ih r b' actR nextLen)
               dir)
            okPl)

def verifyJNodePathF (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128) :
    List Bool → JNode → BoxJ → Pool32 PlaneJ → Nat → Bool
  | [], nd, b, act, actLen => verifyJNodeF useSym segs sd bp nd b act actLen
  | dir :: rest, nd, b, act, actLen =>
      stepNodeDirF useSym segs sd bp dir (verifyJNodePathF useSym segs sd bp rest) nd b act actLen

private theorem stepNodeDirF_base (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (nd : JNode) (b : BoxJ) (act : Pool32 PlaneJ) (actLen : Nat)
    (hF : stepNodeDirF useSym segs sd bp false (verifyJNodeF useSym segs sd bp) nd b act actLen = true)
    (hT : stepNodeDirF useSym segs sd bp true (verifyJNodeF useSym segs sd bp) nd b act actLen = true) :
    verifyJNodeF useSym segs sd bp nd b act actLen = true := by
  cases nd with
  | em rules => exact hF
  | lf rules lf => exact hF
  | sv rules j l r =>
    unfold stepNodeDirF at hF hT
    change nodeSvStepF useSym segs bp rules j l r
      (verifyJNodeF useSym segs sd bp l) (verifyJNodeF useSym segs sd bp r) b act actLen = true
    unfold nodeSvStepF
    dsimp only at hF hT
    rcases option_cases_false_true hF with ⟨b', hb', hF1⟩
    rw [hb'] at hT ⊢
    dsimp only at hF1 hT ⊢
    rw [forceInt_eq] at hF1 hT ⊢
    rcases bool_rec_false_true hF1 with ⟨hCond, hL⟩
    rcases bool_rec_false_true hT with ⟨_, hR⟩
    rw [hCond]
    dsimp only at hL hR ⊢
    rw [withBoxJ_eq] at hL hR ⊢
    rw [hL]
    dsimp only
    rw [withBoxJ_eq]
    exact hR
  | sp rules ux uy N M l r =>
    unfold stepNodeDirF at hF hT
    change nodeSpStepF useSym segs bp rules ux uy N M l r
      (verifyJNodeF useSym segs sd bp l) (verifyJNodeF useSym segs sd bp r) b act actLen = true
    unfold nodeSpStepF
    dsimp only at hF hT
    rcases option_cases_false_true hF with ⟨b', hb', hF1⟩
    rw [hb'] at hT ⊢
    dsimp only at hF1 hT ⊢
    rw [forceInt_eq] at hF1 hT ⊢
    rcases bool_rec_false_true hF1 with ⟨hCond, hL⟩
    rcases bool_rec_false_true hT with ⟨_, hR⟩
    rw [hCond]
    dsimp only at hL hR ⊢
    rw [forceNat_eq] at hL hR ⊢
    rw [strictPlaneJ_eq, withPool32_eq] at hL hR
    rw [strictPlaneJ_eq, withPool32_eq, hL]
    dsimp only
    rw [strictPlaneJ_eq, withPool32_eq]
    exact hR

theorem verifyJNodePathF_pair (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128) :
    ∀ (pfx : List Bool) (nd : JNode) (b : BoxJ) (act : Pool32 PlaneJ) (actLen : Nat),
      verifyJNodePathF useSym segs sd bp (pfx ++ [false]) nd b act actLen = true →
      verifyJNodePathF useSym segs sd bp (pfx ++ [true]) nd b act actLen = true →
      verifyJNodePathF useSym segs sd bp pfx nd b act actLen = true
  | [], nd, b, act, actLen, hF, hT =>
      stepNodeDirF_base useSym segs sd bp nd b act actLen hF hT
  | dir :: rest, nd, b, act, actLen, hF, hT => by
      cases nd with
      | em rules => exact hF
      | lf rules lf => exact hF
      | sv rules j l r =>
        change stepNodeDirF useSym segs sd bp dir _ (.sv rules j l r) b act actLen = true at hF hT ⊢
        unfold stepNodeDirF at hF hT ⊢
        dsimp only at hF hT ⊢
        rcases option_cases_false_true hF with ⟨b', hb', hF1⟩
        rw [hb'] at hT ⊢
        dsimp only at hF1 hT ⊢
        rw [forceInt_eq] at hF1 hT ⊢
        rcases bool_rec_false_true hF1 with ⟨hCond, hSubF⟩
        rcases bool_rec_false_true hT with ⟨_, hSubT⟩
        rw [hCond]
        cases dir
        · dsimp only at hSubF hSubT ⊢
          rw [withBoxJ_eq] at hSubF hSubT ⊢
          exact verifyJNodePathF_pair useSym segs sd bp rest l _ act actLen hSubF hSubT
        · dsimp only at hSubF hSubT ⊢
          rw [withBoxJ_eq] at hSubF hSubT ⊢
          exact verifyJNodePathF_pair useSym segs sd bp rest r _ act actLen hSubF hSubT
      | sp rules ux uy N M l r =>
        change stepNodeDirF useSym segs sd bp dir _ (.sp rules ux uy N M l r) b act actLen = true at hF hT ⊢
        unfold stepNodeDirF at hF hT ⊢
        dsimp only at hF hT ⊢
        rcases option_cases_false_true hF with ⟨b', hb', hF1⟩
        rw [hb'] at hT ⊢
        dsimp only at hF1 hT ⊢
        rw [forceInt_eq] at hF1 hT ⊢
        rcases bool_rec_false_true hF1 with ⟨hCond, hSubF⟩
        rcases bool_rec_false_true hT with ⟨_, hSubT⟩
        rw [hCond]
        cases dir
        · dsimp only at hSubF hSubT ⊢
          rw [forceNat_eq, strictPlaneJ_eq, withPool32_eq] at hSubF hSubT ⊢
          exact verifyJNodePathF_pair useSym segs sd bp rest l b' _ _ hSubF hSubT
        · dsimp only at hSubF hSubT ⊢
          rw [forceNat_eq, strictPlaneJ_eq, withPool32_eq] at hSubF hSubT ⊢
          exact verifyJNodePathF_pair useSym segs sd bp rest r b' _ _ hSubF hSubT

def verifyStreamFastNoSd (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat)
    (dict : PTreeJ PlaneJ) (ws : List Nat) : Bool :=
  bandJ (checkSegsJ segs)
    (verifyJNodeF useSym segs sd bp (decodeJNodeF dict ws) bInit actInit actLenInit)

def verifyStreamPathFastNoSd (path : List Bool)
    (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat)
    (dict : PTreeJ PlaneJ) (ws : List Nat) : Bool :=
  bandJ (checkSegsJ segs)
    (verifyJNodePathF useSym segs sd bp path (decodeJNodeF dict ws) bInit actInit actLenInit)

def verifyJNodePathFastNoSd (path : List Bool)
    (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat)
    (nd : JNode) : Bool :=
  bandJ (checkSegsJ segs)
    (verifyJNodePathF useSym segs sd bp path nd bInit actInit actLenInit)

theorem verifyJNodePathF_join (pfx : List Bool)
    (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (b : BoxJ) (act : Pool32 PlaneJ) (actLen : Nat) (nd : JNode)
    (hF : verifyJNodePathF useSym segs sd bp (pfx ++ [false]) nd b act actLen = true)
    (hT : verifyJNodePathF useSym segs sd bp (pfx ++ [true]) nd b act actLen = true) :
    verifyJNodePathF useSym segs sd bp pfx nd b act actLen = true :=
  verifyJNodePathF_pair useSym segs sd bp pfx nd b act actLen hF hT

theorem verifyStreamJNodeFast_intro
    (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat) (nd : JNode)
    (hSd : checkSideDeckNat sd = true)
    (hSeg : checkSegsJ segs = true)
    (hNd : verifyJNodePathF useSym segs sd bp [] nd bInit actInit actLenInit = true) :
    verifyStreamJNode useSym segs sd bp bInit actInit actLenInit nd = true := by
  unfold verifyStreamJNode
  rw [hSeg, hSd, ← verifyJNodeF_eq]
  exact hNd

private theorem bandJ_intro {a b : Bool} (ha : a = true) (hb : b = true) : bandJ a b = true := by
  rw [ha, hb]; rfl

theorem verifyStreamFastNoSd_ok (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat)
    (dict : PTreeJ PlaneJ) (ws : List Nat)
    (hSd : checkSideDeckNat sd = true)
    (h : verifyStreamFastNoSd useSym segs sd bp bInit actInit actLenInit dict ws = true) :
    verifyStreamTree useSym segs sd bp bInit actInit actLenInit dict ws = true := by
  apply verifyStreamTreeFast_ok
  unfold verifyStreamTreeFast
  exact bandJ_intro (bandJ_intro (bandJ_left h) hSd) (bandJ_right h)

theorem verifyStreamPath2_ok (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat)
    (dict : PTreeJ PlaneJ) (ws : List Nat)
    (hSd : checkSideDeckNat sd = true)
    (h0 : verifyStreamPathFastNoSd [false] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h1 : verifyStreamPathFastNoSd [true] useSym segs sd bp bInit actInit actLenInit dict ws = true) :
    verifyStreamTree useSym segs sd bp bInit actInit actLenInit dict ws = true := by
  apply verifyStreamFastNoSd_ok useSym segs sd bp bInit actInit actLenInit dict ws hSd
  exact bandJ_intro (bandJ_left h0)
    (verifyJNodePathF_pair useSym segs sd bp [] _ _ _ _ (bandJ_right h0) (bandJ_right h1))

theorem verifyStreamPath4_ok (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat)
    (dict : PTreeJ PlaneJ) (ws : List Nat)
    (hSd : checkSideDeckNat sd = true)
    (h00 : verifyStreamPathFastNoSd [false, false] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h01 : verifyStreamPathFastNoSd [false, true] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h10 : verifyStreamPathFastNoSd [true, false] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h11 : verifyStreamPathFastNoSd [true, true] useSym segs sd bp bInit actInit actLenInit dict ws = true) :
    verifyStreamTree useSym segs sd bp bInit actInit actLenInit dict ws = true := by
  apply verifyStreamFastNoSd_ok useSym segs sd bp bInit actInit actLenInit dict ws hSd
  have h0 := verifyJNodePathF_pair useSym segs sd bp [false] _ _ _ _ (bandJ_right h00) (bandJ_right h01)
  have h1 := verifyJNodePathF_pair useSym segs sd bp [true] _ _ _ _ (bandJ_right h10) (bandJ_right h11)
  exact bandJ_intro (bandJ_left h00) (verifyJNodePathF_pair useSym segs sd bp [] _ _ _ _ h0 h1)

theorem verifyStreamPath8_ok (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat)
    (dict : PTreeJ PlaneJ) (ws : List Nat)
    (hSd : checkSideDeckNat sd = true)
    (h000 : verifyStreamPathFastNoSd [false, false, false] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h001 : verifyStreamPathFastNoSd [false, false, true] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h010 : verifyStreamPathFastNoSd [false, true, false] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h011 : verifyStreamPathFastNoSd [false, true, true] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h100 : verifyStreamPathFastNoSd [true, false, false] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h101 : verifyStreamPathFastNoSd [true, false, true] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h110 : verifyStreamPathFastNoSd [true, true, false] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h111 : verifyStreamPathFastNoSd [true, true, true] useSym segs sd bp bInit actInit actLenInit dict ws = true) :
    verifyStreamTree useSym segs sd bp bInit actInit actLenInit dict ws = true := by
  apply verifyStreamFastNoSd_ok useSym segs sd bp bInit actInit actLenInit dict ws hSd
  have h00 := verifyJNodePathF_pair useSym segs sd bp [false, false] _ _ _ _ (bandJ_right h000) (bandJ_right h001)
  have h01 := verifyJNodePathF_pair useSym segs sd bp [false, true] _ _ _ _ (bandJ_right h010) (bandJ_right h011)
  have h10 := verifyJNodePathF_pair useSym segs sd bp [true, false] _ _ _ _ (bandJ_right h100) (bandJ_right h101)
  have h11 := verifyJNodePathF_pair useSym segs sd bp [true, true] _ _ _ _ (bandJ_right h110) (bandJ_right h111)
  have h0 := verifyJNodePathF_pair useSym segs sd bp [false] _ _ _ _ h00 h01
  have h1 := verifyJNodePathF_pair useSym segs sd bp [true] _ _ _ _ h10 h11
  exact bandJ_intro (bandJ_left h000) (verifyJNodePathF_pair useSym segs sd bp [] _ _ _ _ h0 h1)

theorem verifyStreamPath16_ok (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat)
    (dict : PTreeJ PlaneJ) (ws : List Nat)
    (hSd : checkSideDeckNat sd = true)
    (h0000 : verifyStreamPathFastNoSd [false, false, false, false] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h0001 : verifyStreamPathFastNoSd [false, false, false, true] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h0010 : verifyStreamPathFastNoSd [false, false, true, false] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h0011 : verifyStreamPathFastNoSd [false, false, true, true] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h0100 : verifyStreamPathFastNoSd [false, true, false, false] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h0101 : verifyStreamPathFastNoSd [false, true, false, true] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h0110 : verifyStreamPathFastNoSd [false, true, true, false] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h0111 : verifyStreamPathFastNoSd [false, true, true, true] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h1000 : verifyStreamPathFastNoSd [true, false, false, false] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h1001 : verifyStreamPathFastNoSd [true, false, false, true] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h1010 : verifyStreamPathFastNoSd [true, false, true, false] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h1011 : verifyStreamPathFastNoSd [true, false, true, true] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h1100 : verifyStreamPathFastNoSd [true, true, false, false] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h1101 : verifyStreamPathFastNoSd [true, true, false, true] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h1110 : verifyStreamPathFastNoSd [true, true, true, false] useSym segs sd bp bInit actInit actLenInit dict ws = true)
    (h1111 : verifyStreamPathFastNoSd [true, true, true, true] useSym segs sd bp bInit actInit actLenInit dict ws = true) :
    verifyStreamTree useSym segs sd bp bInit actInit actLenInit dict ws = true := by
  apply verifyStreamFastNoSd_ok useSym segs sd bp bInit actInit actLenInit dict ws hSd
  have h000 := verifyJNodePathF_pair useSym segs sd bp [false, false, false] _ _ _ _ (bandJ_right h0000) (bandJ_right h0001)
  have h001 := verifyJNodePathF_pair useSym segs sd bp [false, false, true] _ _ _ _ (bandJ_right h0010) (bandJ_right h0011)
  have h010 := verifyJNodePathF_pair useSym segs sd bp [false, true, false] _ _ _ _ (bandJ_right h0100) (bandJ_right h0101)
  have h011 := verifyJNodePathF_pair useSym segs sd bp [false, true, true] _ _ _ _ (bandJ_right h0110) (bandJ_right h0111)
  have h100 := verifyJNodePathF_pair useSym segs sd bp [true, false, false] _ _ _ _ (bandJ_right h1000) (bandJ_right h1001)
  have h101 := verifyJNodePathF_pair useSym segs sd bp [true, false, true] _ _ _ _ (bandJ_right h1010) (bandJ_right h1011)
  have h110 := verifyJNodePathF_pair useSym segs sd bp [true, true, false] _ _ _ _ (bandJ_right h1100) (bandJ_right h1101)
  have h111 := verifyJNodePathF_pair useSym segs sd bp [true, true, true] _ _ _ _ (bandJ_right h1110) (bandJ_right h1111)
  have h00 := verifyJNodePathF_pair useSym segs sd bp [false, false] _ _ _ _ h000 h001
  have h01 := verifyJNodePathF_pair useSym segs sd bp [false, true] _ _ _ _ h010 h011
  have h10 := verifyJNodePathF_pair useSym segs sd bp [true, false] _ _ _ _ h100 h101
  have h11 := verifyJNodePathF_pair useSym segs sd bp [true, true] _ _ _ _ h110 h111
  have h0 := verifyJNodePathF_pair useSym segs sd bp [false] _ _ _ _ h00 h01
  have h1 := verifyJNodePathF_pair useSym segs sd bp [true] _ _ _ _ h10 h11
  exact bandJ_intro (bandJ_left h0000) (verifyJNodePathF_pair useSym segs sd bp [] _ _ _ _ h0 h1)

end
end TruthMines.LebesgueUniversalCovering.StreamCert
