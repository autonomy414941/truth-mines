import TruthMines.UnconditionalPrimeGaps.BitK2Surrogate

/-!
# Pure-`Nat` Sign-Magnitude (`BSInt`) Zero-CPS 2-Probe Surrogate Engine (`BitK2SurrogateFast`)

Pure `Nat`-primitive (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.ble`, `Nat.beq`)
sign-magnitude (`BSInt`) implementation of the 10-stage `K2` Chebyshev surrogate builder using
100% primitive `@Nat.rec` / `@List.rec` structural recursion with zero equation-compiler `brecOn`
or inner-loop CPS closure retention during `decide +kernel`.
-/

set_option autoImplicit false

namespace TruthMines.UnconditionalPrimeGaps

noncomputable section

/-! ## Section 1: Pure-`Nat` Sign-Magnitude `BSInt` & Value Normalization -/

@[inline] def fOptBind {α β : Type} (x : Option α) (d : β) (f : α → β) : β :=
  match x with
  | none => d
  | some v => f v

@[simp] theorem fOptBind_some {α β : Type} (v : α) (d : β) (f : α → β) :
    fOptBind (some v) d f = f v := rfl

def bsForceNatOpt (n : Nat) : Option Nat :=
  match Nat.add n 1 with
  | 0 => some 0
  | v + 1 => some v

@[simp] theorem bsForceNatOpt_eq (n : Nat) : bsForceNatOpt n = some n := rfl

@[inline] def bsBindOpt {α β : Type} (x : Option α) (f : Option α → β) : β :=
  match x with
  | none => f none
  | some v => f (some v)

@[simp] theorem bsBindOpt_eq {α β : Type} (x : Option α) (f : Option α → β) :
    bsBindOpt x f = f x := by
  cases x <;> rfl

def bsWithNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match Nat.add n 1 with
  | 0 => k 0
  | v + 1 => k v

@[simp] theorem bsWithNat_eq {α : Type} (n : Nat) (k : Nat → α) :
    bsWithNat n k = k n := rfl

def bsWithSpine {α β : Type} (xs : List α) (k : List α → β) : β :=
  match xs with
  | [] => k []
  | x :: rest => k (x :: rest)

@[simp] theorem bsWithSpine_eq {α β : Type} (xs : List α) (k : List α → β) :
    bsWithSpine xs k = k xs := by
  cases xs <;> rfl

@[inline] def bsConsStrict {α : Type} (x : α) (xs : List α) : List α :=
  match xs with
  | [] => [x]
  | h :: tl => x :: h :: tl

@[simp] theorem bsConsStrict_eq {α : Type} (x : α) (xs : List α) :
    bsConsStrict x xs = x :: xs := by
  cases xs <;> rfl

def bsP2_44  : Nat := 17592186044416
def bsP2_64  : Nat := 18446744073709551616
def bsP2_88  : Nat := 309485009821345068724781056
def bsP2_89  : Nat := 618970019642690137449562112
def bsP2_112 : Nat := 5192296858534827628530496329220096
def bsP2_208 : Nat := 411376139330301510538742295639337626245683966408394965837152256

def bsFastPow2 (s : Nat) : Nat :=
  if Nat.ble s 256 then Nat.pow 2 s
  else if Nat.blt s 65536 then
    Nat.mul (Nat.pow (Nat.pow 2 256) (Nat.div s 256)) (Nat.pow 2 (Nat.mod s 256))
  else
    let p256 := Nat.pow 2 256
    Nat.mul (Nat.mul (Nat.pow (Nat.pow p256 256) (Nat.div s 65536))
                     (Nat.pow p256 (Nat.mod (Nat.div s 256) 256)))
            (Nat.pow 2 (Nat.mod s 256))

def bsCeilDiv (a b : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.add a b) 1) b

inductive BSInt : Type
  | pos : Nat → BSInt
  | neg : Nat → BSInt

@[inline] def bsNormNeg (n : Nat) : BSInt :=
  if Nat.beq n 0 then .pos 0 else .neg n

def bsMkPos (n : Nat) : BSInt :=
  match Nat.add n 1 with
  | 0 => .pos 0
  | v + 1 => .pos v

@[simp] theorem bsMkPos_eq (n : Nat) : bsMkPos n = .pos n := rfl

def bsMkNeg (n : Nat) : BSInt :=
  if Nat.beq n 0 then .pos 0
  else
    match Nat.add n 1 with
    | 0 => .pos 0
    | v + 1 => .neg v

def bsNorm : BSInt → BSInt
  | .pos n => bsMkPos n
  | .neg n => bsMkNeg n

def bsForce (x : BSInt) : Option BSInt :=
  match x with
  | .pos n =>
      match Nat.add n 1 with
      | 0 => some (.pos 0)
      | v + 1 => some (.pos v)
  | .neg n =>
      if Nat.beq n 0 then some (.pos 0)
      else
        match Nat.add n 1 with
        | 0 => some (.pos 0)
        | v + 1 => some (.neg v)

@[simp] theorem bsForce_eq (x : BSInt) : bsForce x = some (bsNorm x) := by
  cases x with
  | pos n => rfl
  | neg n =>
      dsimp [bsForce, bsNorm, bsMkNeg]
      cases Nat.beq n 0 <;> rfl

def bsIsZero : BSInt → Bool
  | .pos a => Nat.beq a 0
  | .neg a => Nat.beq a 0

def bsMag : BSInt → Nat
  | .pos a => a
  | .neg a => a

def bsNeg : BSInt → BSInt
  | .pos a => bsNormNeg a
  | .neg a => .pos a

def bsAdd : BSInt → BSInt → BSInt
  | .pos a, .pos b => .pos (Nat.add a b)
  | .neg a, .neg b => bsNormNeg (Nat.add a b)
  | .pos a, .neg b => if Nat.ble b a then .pos (Nat.sub a b) else .neg (Nat.sub b a)
  | .neg a, .pos b => if Nat.ble a b then .pos (Nat.sub b a) else .neg (Nat.sub a b)

def bsSub (x y : BSInt) : BSInt :=
  bsAdd x (bsNeg y)

def bsMul : BSInt → BSInt → BSInt
  | .pos a, .pos b => .pos (Nat.mul a b)
  | .neg a, .neg b => .pos (Nat.mul a b)
  | .pos a, .neg b => bsNormNeg (Nat.mul a b)
  | .neg a, .pos b => bsNormNeg (Nat.mul a b)

def bsEdivNat (x : BSInt) (d : Nat) : BSInt :=
  if Nat.beq d 0 then .pos 0
  else
    match x with
    | .pos a => .pos (Nat.div a d)
    | .neg a =>
        if Nat.beq a 0 then .pos 0
        else .neg (Nat.div (Nat.sub (Nat.add a d) 1) d)

def ofIntBS : Int → BSInt
  | .ofNat n => .pos n
  | .negSucc k => .neg (Nat.add k 1)

def toIntBS : BSInt → Int
  | .pos n => Int.ofNat n
  | .neg n =>
      if Nat.beq n 0 then Int.ofNat 0
      else Int.negSucc (Nat.sub n 1)

/-! ### Primitive `@Nat.rec` / `@List.rec` List & Normalization Combinators -/

def bsListDrop {α : Type} (n0 : Nat) (xs0 : List α) : List α :=
  @Nat.rec (fun _ => List α → List α)
    (fun xs => xs)
    (fun _ ih xs => match xs with | [] => [] | _ :: tl => ih tl)
    n0 xs0

def bsListTake {α : Type} (n0 : Nat) (xs0 : List α) : List α :=
  @Nat.rec (fun _ => List α → List α)
    (fun _ => [])
    (fun _ ih xs => match xs with | [] => [] | x :: tl => x :: ih tl)
    n0 xs0

def bsRevPlain {α : Type} (xs0 acc0 : List α) : List α :=
  @List.rec α (fun _ => List α → List α)
    (fun acc => acc)
    (fun x _ ih acc => ih (x :: acc))
    xs0 acc0

def bsAppendPlain {α : Type} (xs0 ys0 : List α) : List α :=
  @List.rec α (fun _ => List α)
    ys0
    (fun x _ ih => x :: ih)
    xs0

def bsZipPlain {α β : Type} (as0 : List α) (bs0 : List β) (acc0 : List (α × β)) : List (α × β) :=
  @List.rec α (fun _ => List β → List (α × β) → List (α × β))
    (fun _ acc => bsRevPlain acc [])
    (fun a _ ih bs acc =>
      match bs with
      | [] => bsRevPlain acc []
      | b :: bs' => ih bs' ((a, b) :: acc))
    as0 bs0 acc0

def bsMapPlain {α β : Type} (f : α → β) (xs0 : List α) (acc0 : List β) : List β :=
  @List.rec α (fun _ => List β → List β)
    (fun acc => bsRevPlain acc [])
    (fun x _ ih acc => ih (f x :: acc))
    xs0 acc0

def bsAllPlain {α : Type} (p : α → Bool) (xs0 : List α) : Bool :=
  @List.rec α (fun _ => Bool)
    true
    (fun x _ ih => if p x then ih else false)
    xs0

def bsSlice {α : Type} (off len : Nat) (xs : List α) : List α :=
  bsListTake len (bsListDrop off xs)

/-- Zero-CPS strict list normalizer: evaluates every `BSInt` element and list spine cell to WHNF. -/
def bsNormList (xs0 : List BSInt) : List BSInt :=
  @List.rec BSInt (fun _ => List BSInt)
    []
    (fun x _ ih =>
      match x with
      | .pos n =>
          match Nat.add n 1 with
          | 0 => bsConsStrict (.pos 0) ih
          | v + 1 => bsConsStrict (.pos v) ih
      | .neg n =>
          match Nat.beq n 0 with
          | true => bsConsStrict (.pos 0) ih
          | false =>
              match Nat.add n 1 with
              | 0 => bsConsStrict (.pos 0) ih
              | v + 1 => bsConsStrict (.neg v) ih)
    xs0

def bsForceListOpt (xs : List BSInt) : Option (List BSInt) :=
  some (bsNormList xs)

def bsNormNatList (ns0 : List Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat)
    []
    (fun n _ ih =>
      match Nat.add n 1 with
      | 0 => bsConsStrict 0 ih
      | v + 1 => bsConsStrict v ih)
    ns0

def bsForceNatListOpt (ns : List Nat) : Option (List Nat) :=
  some (bsNormNatList ns)

def bsNormMat (rs0 : List (List BSInt)) : List (List BSInt) :=
  @List.rec (List BSInt) (fun _ => List (List BSInt))
    []
    (fun r _ ih =>
      let vr := bsNormList r
      match vr with
      | [] => bsConsStrict [] ih
      | h :: tl => bsConsStrict (h :: tl) ih)
    rs0

def bsForceMatOpt (rs : List (List BSInt)) : Option (List (List BSInt)) :=
  some (bsNormMat rs)

def bsForceTube1DOpt (t : List BSInt × Nat) : Option (List BSInt × Nat) :=
  match t with
  | (cs, e) =>
      let cs' := bsNormList cs
      match cs', bsForceNatOpt e with
      | [], some e' => some ([], e')
      | h :: tl, some e' => some (h :: tl, e')
      | _, none => none

def bsForceTube2DOpt (T : List (List BSInt) × Nat) : Option (List (List BSInt) × Nat) :=
  match T with
  | (M, e) =>
      let M' := bsNormMat M
      match M', bsForceNatOpt e with
      | [], some e' => some ([], e')
      | h :: tl, some e' => some (h :: tl, e')
      | _, none => none

def bsForceSpine2DOpt (T : List (List BSInt) × Nat) : Option (List (List BSInt) × Nat) :=
  match T with
  | (M, e) =>
      match M, bsForceNatOpt e with
      | [], some e' => some ([], e')
      | h :: tl, some e' => some (h :: tl, e')
      | _, none => none

def bsNormPairList (xs0 : List (Nat × Nat)) : List (Nat × Nat) :=
  @List.rec (Nat × Nat) (fun _ => List (Nat × Nat))
    []
    (fun p _ ih =>
      match bsForceNatOpt p.1, bsForceNatOpt p.2 with
      | some va, some vb => bsConsStrict (va, vb) ih
      | _, _ => ih)
    xs0

def bsForcePairListOpt (xs : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  some (bsNormPairList xs)

def bsNormQuadList (xs0 : List (Nat × Nat × Nat × Nat)) : List (Nat × Nat × Nat × Nat) :=
  @List.rec (Nat × Nat × Nat × Nat) (fun _ => List (Nat × Nat × Nat × Nat))
    []
    (fun q _ ih =>
      match bsForceNatOpt q.1, bsForceNatOpt q.2.1, bsForceNatOpt q.2.2.1, bsForceNatOpt q.2.2.2 with
      | some va, some vb, some vc, some vd => bsConsStrict (va, vb, vc, vd) ih
      | _, _, _, _ => ih)
    xs0

def bsForceQuadListOpt (xs : List (Nat × Nat × Nat × Nat)) : Option (List (Nat × Nat × Nat × Nat)) :=
  some (bsNormQuadList xs)

def bsListOfInt (zs0 : List Int) : List BSInt :=
  @List.rec Int (fun _ => List BSInt)
    []
    (fun z _ ih =>
      match z with
      | .ofNat n =>
          match Nat.add n 1 with
          | 0 => bsConsStrict (.pos 0) ih
          | v + 1 => bsConsStrict (.pos v) ih
      | .negSucc k =>
          match Nat.add (Nat.add k 1) 1 with
          | 0 => bsConsStrict (.pos 0) ih
          | v + 1 => bsConsStrict (.neg v) ih)
    zs0

def bsListToInt (xs0 : List BSInt) : List Int :=
  @List.rec BSInt (fun _ => List Int)
    []
    (fun x _ ih =>
      match x with
      | .pos n =>
          match Nat.add n 1 with
          | 0 => bsConsStrict (Int.ofNat 0) ih
          | v + 1 => bsConsStrict (Int.ofNat v) ih
      | .neg n =>
          match Nat.beq n 0 with
          | true => bsConsStrict (Int.ofNat 0) ih
          | false =>
              match Nat.add (Nat.sub n 1) 1 with
              | 0 => bsConsStrict (Int.negSucc 0) ih
              | v + 1 => bsConsStrict (Int.negSucc v) ih)
    xs0

def bsListToIntOpt (xs : List BSInt) : Option (List Int) :=
  some (bsListToInt xs)

def bsMatOfInt (M0 : List (List Int)) : List (List BSInt) :=
  @List.rec (List Int) (fun _ => List (List BSInt))
    []
    (fun r _ ih =>
      match bsListOfInt r with
      | [] => bsConsStrict [] ih
      | h :: tl => bsConsStrict (h :: tl) ih)
    M0

def bsMatToInt (M0 : List (List BSInt)) : List (List Int) :=
  @List.rec (List BSInt) (fun _ => List (List Int))
    []
    (fun r _ ih =>
      match bsListToInt r with
      | [] => bsConsStrict [] ih
      | h :: tl => bsConsStrict (h :: tl) ih)
    M0

def bsMatToIntOpt (M : List (List BSInt)) : Option (List (List Int)) :=
  some (bsMatToInt M)

def bsTube1DOfInt (t : List Int × Nat) : List BSInt × Nat :=
  fOptBind (bsForceTube1DOpt (bsListOfInt t.1, t.2)) ([], 0) fun r => r

def bsTube1DToInt (t : List BSInt × Nat) : List Int × Nat :=
  match bsListToInt t.1, bsForceNatOpt t.2 with
  | [], some e => ([], e)
  | h :: tl, some e => (h :: tl, e)
  | _, none => ([], 0)

def bsTube2DOfInt (T : List (List Int) × Nat) : List (List BSInt) × Nat :=
  fOptBind (bsForceTube2DOpt (bsMatOfInt T.1, T.2)) ([], 0) fun r => r

def bsTube2DToInt (T : List (List BSInt) × Nat) : List (List Int) × Nat :=
  match bsMatToInt T.1, bsForceNatOpt T.2 with
  | [], some e => ([], e)
  | h :: tl, some e => (h :: tl, e)
  | _, none => ([], 0)

def bsFoldlNat {β : Type} (f : Nat → β → Nat) (acc0 : Nat) (xs0 : List β) : Nat :=
  @List.rec β (fun _ => Nat → Nat)
    (fun acc => acc)
    (fun x _ ih acc =>
      match bsForceNatOpt (f acc x) with
      | some acc' => ih acc'
      | none => acc)
    xs0 acc0

def bsFoldl1D {β : Type} (f : (List BSInt × Nat) → β → (List BSInt × Nat))
    (acc0 : List BSInt × Nat) (xs0 : List β) : (List BSInt × Nat) :=
  @List.rec β (fun _ => (List BSInt × Nat) → (List BSInt × Nat))
    (fun acc => acc)
    (fun x _ ih acc =>
      match bsForceTube1DOpt (f acc x) with
      | some acc' => ih acc'
      | none => ([], 0))
    xs0 acc0

def bsFoldl1DPready {β : Type} (f : (List BSInt × Nat) → β → (List BSInt × Nat))
    (acc0 : List BSInt × Nat) (xs0 : List β) : (List BSInt × Nat) :=
  @List.rec β (fun _ => (List BSInt × Nat) → (List BSInt × Nat))
    (fun acc => acc)
    (fun x _ ih acc =>
      match bsForceTube1DOpt (f acc x) with
      | some acc' => ih acc'
      | none => ([], 0))
    xs0 acc0

def bsFoldl2_1D {β : Type}
    (f : (List BSInt × Nat) × (List BSInt × Nat) → β → (List BSInt × Nat) × (List BSInt × Nat))
    (acc0 : (List BSInt × Nat) × (List BSInt × Nat)) (xs0 : List β) :
    (List BSInt × Nat) × (List BSInt × Nat) :=
  @List.rec β (fun _ => (List BSInt × Nat) × (List BSInt × Nat) → (List BSInt × Nat) × (List BSInt × Nat))
    (fun acc => acc)
    (fun x _ ih acc =>
      match f acc x with
      | (t1, t2) =>
          match bsForceTube1DOpt t1, bsForceTube1DOpt t2 with
          | some t1', some t2' => ih (t1', t2')
          | _, _ => (([], 0), ([], 0)))
    xs0 acc0

def bsFoldl2D {β : Type} (f : (List (List BSInt) × Nat) → β → (List (List BSInt) × Nat))
    (acc0 : List (List BSInt) × Nat) (xs0 : List β) : (List (List BSInt) × Nat) :=
  @List.rec β (fun _ => (List (List BSInt) × Nat) → (List (List BSInt) × Nat))
    (fun acc => acc)
    (fun x _ ih acc =>
      match bsForceTube2DOpt (f acc x) with
      | some acc' => ih acc'
      | none => ([], 0))
    xs0 acc0

def bsFoldl2_2D {β : Type}
    (f : (List (List BSInt) × Nat) × (List (List BSInt) × Nat) → β →
         (List (List BSInt) × Nat) × (List (List BSInt) × Nat))
    (acc0 : (List (List BSInt) × Nat) × (List (List BSInt) × Nat)) (xs0 : List β) :
    (List (List BSInt) × Nat) × (List (List BSInt) × Nat) :=
  @List.rec β (fun _ => (List (List BSInt) × Nat) × (List (List BSInt) × Nat) →
                        (List (List BSInt) × Nat) × (List (List BSInt) × Nat))
    (fun acc => acc)
    (fun x _ ih acc =>
      match f acc x with
      | (t1, t2) =>
          match bsForceTube2DOpt t1, bsForceTube2DOpt t2 with
          | some t1', some t2' => ih (t1', t2')
          | _, _ => (([], 0), ([], 0)))
    xs0 acc0

def bsFoldl4_2D {β : Type}
    (f : (List (List BSInt) × Nat) × (List (List BSInt) × Nat) ×
         (List (List BSInt) × Nat) × (List (List BSInt) × Nat) → β →
         (List (List BSInt) × Nat) × (List (List BSInt) × Nat) ×
         (List (List BSInt) × Nat) × (List (List BSInt) × Nat))
    (acc0 : (List (List BSInt) × Nat) × (List (List BSInt) × Nat) ×
            (List (List BSInt) × Nat) × (List (List BSInt) × Nat))
    (xs0 : List β) :
    (List (List BSInt) × Nat) × (List (List BSInt) × Nat) ×
    (List (List BSInt) × Nat) × (List (List BSInt) × Nat) :=
  @List.rec β (fun _ => (List (List BSInt) × Nat) × (List (List BSInt) × Nat) ×
                        (List (List BSInt) × Nat) × (List (List BSInt) × Nat) →
                        (List (List BSInt) × Nat) × (List (List BSInt) × Nat) ×
                        (List (List BSInt) × Nat) × (List (List BSInt) × Nat))
    (fun acc => acc)
    (fun x _ ih acc =>
      match f acc x with
      | (t1, t2, t3, t4) =>
          match bsForceTube2DOpt t1, bsForceTube2DOpt t2, bsForceTube2DOpt t3, bsForceTube2DOpt t4 with
          | some t1', some t2', some t3', some t4' => ih (t1', t2', t3', t4')
          | _, _, _, _ => (([], 0), ([], 0), ([], 0), ([], 0)))
    xs0 acc0

def bsMap1D {β : Type} (f : β → (List BSInt × Nat))
    (xs0 : List β) (acc0 : List (List BSInt × Nat)) : List (List BSInt × Nat) :=
  @List.rec β (fun _ => List (List BSInt × Nat) → List (List BSInt × Nat))
    (fun acc => bsRevPlain acc [])
    (fun x _ ih acc =>
      match bsForceTube1DOpt (f x) with
      | some y => ih (y :: acc)
      | none => [])
    xs0 acc0

def bsMap2D {β : Type} (f : β → (List (List BSInt) × Nat))
    (xs0 : List β) (acc0 : List (List (List BSInt) × Nat)) : List (List (List BSInt) × Nat) :=
  @List.rec β (fun _ => List (List (List BSInt) × Nat) → List (List (List BSInt) × Nat))
    (fun acc => bsRevPlain acc [])
    (fun x _ ih acc =>
      match bsForceTube2DOpt (f x) with
      | some y => ih (y :: acc)
      | none => [])
    xs0 acc0

/-! ## Section 2: Pure-`Nat` `BSInt` 1D Chebyshev & Zero-CPS Packed Arithmetic -/

def bsPadTake (m0 : Nat) (xs0 : List BSInt) : List BSInt :=
  @Nat.rec (fun _ => List BSInt → List BSInt)
    (fun _ => [])
    (fun _ ih xs =>
      match xs with
      | [] => .pos 0 :: ih []
      | x :: tl => x :: ih tl)
    m0 xs0

def bsVecAdd (as0 bs0 : List BSInt) : List BSInt :=
  @List.rec BSInt (fun _ => List BSInt → List BSInt)
    (fun bs => bs)
    (fun a as ih bs =>
      match bs with
      | [] => a :: as
      | b :: bs' => bsAdd a b :: ih bs')
    as0 bs0

def bsVecScale (c : BSInt) (xs0 : List BSInt) : List BSInt :=
  @List.rec BSInt (fun _ => List BSInt) [] (fun a _ ih => bsMul c a :: ih) xs0

def bsVecNeg (xs0 : List BSInt) : List BSInt :=
  @List.rec BSInt (fun _ => List BSInt) [] (fun a _ ih => bsNeg a :: ih) xs0

def bsVecSub (as bs : List BSInt) : List BSInt :=
  bsVecAdd as (bsVecNeg bs)

def bsL1 (cs0 : List BSInt) : Nat :=
  @List.rec BSInt (fun _ => Nat → Nat)
    (fun acc => acc)
    (fun c _ ih acc => ih (Nat.add acc (bsMag c)))
    cs0 0

def bsSum (cs0 : List BSInt) : BSInt :=
  @List.rec BSInt (fun _ => BSInt) (.pos 0) (fun c _ ih => bsAdd c ih) cs0

def bsRevAlt (neg0 : Bool) (cs0 : List BSInt) : List BSInt :=
  @List.rec BSInt (fun _ => Bool → List BSInt)
    (fun _ => [])
    (fun c _ ih neg => (match neg with | true => bsNeg c | false => c) :: ih (!neg))
    cs0 neg0

def bsShiftDownErr (eHi sh : Nat) (cHi cLo : List BSInt) : Nat :=
  let scNat := bsFastPow2 sh
  let diff := bsVecSub cHi (bsVecScale (.pos scNat) cLo)
  bsCeilDiv (Nat.add eHi (bsL1 diff)) scNat

def bsDivList (num : BSInt) (den : Nat) (cs0 : List BSInt) : List BSInt :=
  @List.rec BSInt (fun _ => List BSInt) [] (fun c _ ih => bsEdivNat (bsMul num c) den :: ih) cs0

def bsChebAddAt (idx0 : Nat) (v : BSInt) (xs0 : List BSInt) : List BSInt :=
  @Nat.rec (fun _ => List BSInt → List BSInt)
    (fun xs =>
      match xs with
      | [] => [v]
      | a :: as => bsAdd a v :: as)
    (fun _ ih xs =>
      match xs with
      | [] => .pos 0 :: ih []
      | a :: as => a :: ih as)
    idx0 xs0

def bsChebMulRow (m : Nat) (a : BSInt) (n0 : Nat) (bs0 acc0 : List BSInt) : List BSInt :=
  @List.rec BSInt (fun _ => Nat → List BSInt → List BSInt)
    (fun _ acc => acc)
    (fun b _ ih n acc =>
      match bsIsZero b with
      | true => ih (Nat.add n 1) acc
      | false =>
          let p := bsNorm (bsMul a b)
          let acc1 := bsChebAddAt (Nat.add m n) p (bsChebAddAt (bNatDist m n) p acc)
          ih (Nat.add n 1) acc1)
    bs0 n0 acc0

def bsChebMulAux (bs : List BSInt) (m0 : Nat) (as0 acc0 : List BSInt) : List BSInt :=
  @List.rec BSInt (fun _ => Nat → List BSInt → List BSInt)
    (fun _ acc => acc)
    (fun a _ ih m acc =>
      match bsIsZero a with
      | true => ih (Nat.add m 1) acc
      | false =>
          let acc' := bsNormList (bsChebMulRow m a 0 bs acc)
          ih (Nat.add m 1) acc')
    as0 m0 acc0

def bsTrimZerosAux (xs0 : List BSInt) : List BSInt :=
  @List.rec BSInt (fun _ => List BSInt)
    []
    (fun x xs ih =>
      match bsIsZero x with
      | true => ih
      | false => bsRevPlain (x :: xs) [])
    xs0

def bsTrimZeros (xs : List BSInt) : List BSInt :=
  bsTrimZerosAux (bsRevPlain xs [])

def bsSplitPosNegAux (zs0 : List BSInt) (accP0 accN0 : List Nat) (sP0 sN0 : Nat) :
    List Nat × List Nat × Nat × Nat :=
  @List.rec BSInt (fun _ => List Nat → List Nat → Nat → Nat → List Nat × List Nat × Nat × Nat)
    (fun accP accN sP sN => (accP, accN, sP, sN))
    (fun z _ ih accP accN sP sN =>
      match z with
      | .pos n => ih (n :: accP) (0 :: accN) (Nat.add sP n) sN
      | .neg n => ih (0 :: accP) (n :: accN) sP (Nat.add sN n))
    zs0 accP0 accN0 sP0 sN0

def bsSplitPosNegRev (zs : List BSInt) : List Nat × List Nat × Nat × Nat :=
  bsSplitPosNegAux zs [] [] 0 0

def bsUnpackSub1DBase (base k0 nP0 nN0 : Nat) (acc0 : List BSInt) : List BSInt :=
  @Nat.rec (fun _ => Nat → Nat → List BSInt → List BSInt)
    (fun _ _ acc => bsRevPlain acc [])
    (fun _ ih nP nN acc =>
      let hiP := Nat.div nP base
      let loP := Nat.mod nP base
      let hiN := Nat.div nN base
      let loN := Nat.mod nN base
      let v := if Nat.ble loN loP then bsMkPos (Nat.sub loP loN) else bsMkNeg (Nat.sub loN loP)
      ih hiP hiN (v :: acc))
    k0 nP0 nN0 acc0

def bsMixSeed (a b : Nat) : Nat :=
  let pa := Nat.mod a 1073741789
  let pb := Nat.mod b 1073741789
  Nat.add (Nat.mod (Nat.add (Nat.mul pa 742938285) (Nat.mul pb 48271)) 1073741789) 1

def bsMkSaltUnit (base k0 : Nat) : Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat)
    (fun _ acc => acc)
    (fun _ ih idx acc =>
      let sig := Nat.add (Nat.mod (Nat.add (Nat.mul 1103515245 (Nat.add idx 1)) 12345) 1073741789) 1
      match bsForceNatOpt (Nat.add (Nat.mul acc base) sig) with
      | some acc' => ih (Nat.add idx 1) acc'
      | none => 0)
    k0 0 0

def bsRevStrict (xs0 acc0 : List BSInt) : List BSInt :=
  @List.rec BSInt (fun _ => List BSInt → List BSInt)
    (fun acc => acc)
    (fun x _ ih acc => ih (bsConsStrict x acc))
    xs0 acc0

structure BSSplit208 where
  b1      : Nat
  b16     : Nat
  maxSalt : Nat
  salt    : Nat

def bsMkSplitPowCapOpt (b1In maxSaltIn : Nat) : Option BSSplit208 :=
  fOptBind (bsForceNatOpt b1In) none fun b1 =>
  fOptBind (bsForceNatOpt (Nat.pow b1 16)) none fun b16 =>
  fOptBind (bsForceNatOpt maxSaltIn) none fun maxSalt =>
  fOptBind (bsForceNatOpt (bsMkSaltUnit b1 maxSalt)) none fun salt =>
    some (BSSplit208.mk b1 b16 maxSalt salt)

def bsMkSplitPowOpt (b1In : Nat) : Option BSSplit208 :=
  bsMkSplitPowCapOpt b1In 192

def bsWithSplit208 {α : Type} (k : BSSplit208 → α) : α :=
  fOptBind (bsMkSplitPowCapOpt bsP2_208 256) (k (BSSplit208.mk 1 1 0 0)) k

structure BSUnp1DSt where
  pP  : Nat
  pN  : Nat
  acc : List BSInt

def bsUnpack1DFast (base k0 nP0 nN0 : Nat) : List BSInt :=
  match @Nat.rec (fun _ => BSUnp1DSt)
    (BSUnp1DSt.mk nP0 nN0 [])
    (fun _ ih =>
      match ih with
      | BSUnp1DSt.mk nP nN acc =>
          match bsForceNatOpt (Nat.div nP base), bsForceNatOpt (Nat.mod nP base),
                bsForceNatOpt (Nat.div nN base), bsForceNatOpt (Nat.mod nN base) with
          | some hiP, some loP, some hiN, some loN =>
              match Nat.ble loN loP with
              | true =>
                  match bsMkPos (Nat.sub loP loN) with
                  | .pos v => BSUnp1DSt.mk hiP hiN (bsConsStrict (.pos v) acc)
                  | .neg v => BSUnp1DSt.mk hiP hiN (bsConsStrict (.neg v) acc)
              | false =>
                  match bsMkNeg (Nat.sub loN loP) with
                  | .pos v => BSUnp1DSt.mk hiP hiN (bsConsStrict (.pos v) acc)
                  | .neg v => BSUnp1DSt.mk hiP hiN (bsConsStrict (.neg v) acc)
          | _, _, _, _ => BSUnp1DSt.mk 0 0 [])
    k0 with
  | BSUnp1DSt.mk _ _ acc => bsRevPlain acc []

structure BSUnpBlk16St where
  rem : Nat
  pP  : Nat
  pN  : Nat
  acc : List BSInt

def bsUnpack1DBlock16 (b1 b16 k0 nP0 nN0 : Nat) : List BSInt :=
  if Nat.ble k0 16 then
    bsUnpack1DFast b1 k0 nP0 nN0
  else
    let nBlk := bsCeilDiv k0 16
    match @Nat.rec (fun _ => BSUnpBlk16St)
      (BSUnpBlk16St.mk k0 nP0 nN0 [])
      (fun _ ih =>
        match ih with
        | BSUnpBlk16St.mk rem nP nN acc =>
            match Nat.beq rem 0 with
            | true => BSUnpBlk16St.mk 0 0 0 acc
            | false =>
                let take := if Nat.ble rem 16 then rem else 16
                match bsForceNatOpt (Nat.sub rem take),
                      bsForceNatOpt (Nat.div nP b16), bsForceNatOpt (Nat.mod nP b16),
                      bsForceNatOpt (Nat.div nN b16), bsForceNatOpt (Nat.mod nN b16) with
                | some rem', some hiP, some loP, some hiN, some loN =>
                    let chunk := bsUnpack1DFast b1 take loP loN
                    BSUnpBlk16St.mk rem' hiP hiN (bsRevStrict chunk acc)
                | _, _, _, _, _ => BSUnpBlk16St.mk 0 0 0 [])
      nBlk with
    | BSUnpBlk16St.mk _ _ _ acc => bsRevPlain acc []

def bsUnpackPowSalted (s : BSSplit208) (canSalt : Bool) (seed k nP nN : Nat) : List BSInt :=
  fOptBind (bsForceNatOpt s.b1) [] fun b1 =>
  fOptBind (bsForceNatOpt s.b16) [] fun b16 =>
  if canSalt && Nat.ble k s.maxSalt then
    fOptBind (bsForceNatOpt (Nat.mul seed s.salt)) [] fun mask =>
    fOptBind (bsForceNatOpt (Nat.add nP mask)) [] fun sP =>
    fOptBind (bsForceNatOpt (Nat.add nN mask)) [] fun sN =>
      bsUnpack1DBlock16 b1 b16 k sP sN
  else
    bsUnpack1DBlock16 b1 b16 k nP nN

def bsUnpackPow (s : BSSplit208) (k nP nN : Nat) : List BSInt :=
  fOptBind (bsForceNatOpt s.b1) [] fun b1 =>
  fOptBind (bsForceNatOpt s.b16) [] fun b16 =>
    bsUnpack1DBlock16 b1 b16 k nP nN

def bsNextSalt (s : Nat) : Nat :=
  Nat.add (Nat.mod (Nat.add (Nat.mul s 1103515245) 12345) 1073741789) 1

def bsPickDeltaMod4 (a b : Nat) : Nat :=
  let a4 := Nat.mod a 4
  let b4 := Nat.mod b 4
  if !(Nat.beq a4 3) && !(Nat.beq b4 3) then 1
  else if !(Nat.beq a4 2) && !(Nat.beq b4 2) then 2
  else 3

def bsMulAddSalted (acc m p salt : Nat) : Nat :=
  match Nat.beq (Nat.mod m 2) 0 with
  | false =>
      match bsForceNatOpt (Nat.add acc salt), bsForceNatOpt (Nat.mul m p) with
      | some aS, some prod => Nat.add aS prod
      | _, _ => 0
  | true =>
      match bsForceNatOpt (Nat.add acc salt), bsForceNatOpt (Nat.mul (Nat.add m 1) p) with
      | some aS, some prod => Nat.sub (Nat.add aS prod) p
      | _, _ => 0

def bsPack1DPairs (bCur : Nat) (le0 : List Nat) (acc0 : List Nat) : List Nat :=
  @List.rec Nat (fun _ => Option Nat → List Nat → List Nat)
    (fun pend acc =>
      match pend with
      | none => bsRevPlain acc []
      | some lo => bsRevPlain (bsConsStrict lo acc) [])
    (fun x _ ih pend acc =>
      match pend with
      | none => ih (some x) acc
      | some lo =>
          match Nat.beq x 0 with
          | true => ih none (bsConsStrict lo acc)
          | false =>
              match bsForceNatOpt (Nat.add lo (Nat.mul x bCur)) with
              | some v => ih none (bsConsStrict v acc)
              | none => [])
    le0 none acc0

def bsPack1DTreeLoop (fuel0 bCur0 : Nat) (le0 : List Nat) : Nat :=
  @Nat.rec (fun _ => Nat → List Nat → Nat)
    (fun _ le =>
      match le with
      | [] => 0
      | v :: _ => v)
    (fun _ ih bCur le =>
      match le with
      | [] => 0
      | [v] => v
      | _ :: _ :: _ =>
          match bsPack1DPairs bCur le [] with
          | [] => 0
          | [v] => v
          | h1 :: h2 :: tl =>
              match bsForceNatOpt (Nat.mul bCur bCur) with
              | some bNext => ih bNext (h1 :: h2 :: tl)
              | none => 0)
    fuel0 bCur0 le0

def bsPack1DPure (base : Nat) (xs0 : List Nat) (acc0 : Nat) : Nat :=
  let treeVal := bsPack1DTreeLoop xs0.length base (bsRevPlain xs0 [])
  match Nat.beq acc0 0 with
  | true => treeVal
  | false => Nat.add (Nat.mul acc0 (Nat.pow base xs0.length)) treeVal

def bsChebMulWithSplit (s : BSSplit208) (as bs : List BSInt) : List BSInt :=
  match as, bs with
  | [], _ => []
  | _, [] => []
  | [a], _ =>
      match bsIsZero a with
      | true => []
      | false => bsTrimZeros (bsVecScale (bsMul (.pos 2) a) bs)
  | _, [b] =>
      match bsIsZero b with
      | true => []
      | false => bsTrimZeros (bsVecScale (bsMul (.pos 2) b) as)
  | _, _ =>
      let M := as.length
      let N := bs.length
      match Nat.ble M 4 || Nat.ble N 4 with
      | true => bsChebMulAux bs 0 as []
      | false =>
          match bsSplitPosNegRev as, bsSplitPosNegRev bs with
          | (revAP, revAN, sAP, sAN), (revBP, revBN, sBP, sBN) =>
              let sA := Nat.add sAP sAN
              let sB := Nat.add sBP sBN
              match Nat.beq sA 0 || Nat.beq sB 0 with
              | true => []
              | false =>
                  let L := Nat.sub (Nat.add M N) 1
                  let sAB := Nat.mul sA sB
                  match Nat.blt sAB bsP2_208 with
                  | true =>
                      fOptBind (bsForceNatOpt (bsPack1DPure bsP2_208 revAP 0)) [] fun paP =>
                      fOptBind (bsForceNatOpt (bsPack1DPure bsP2_208 revAN 0)) [] fun paN =>
                      fOptBind (bsForceNatOpt (bsPack1DPure bsP2_208 revBP 0)) [] fun pbP =>
                      fOptBind (bsForceNatOpt (bsPack1DPure bsP2_208 revBN 0)) [] fun pbN =>
                      fOptBind (bsForceNatOpt (bsPack1DPure bsP2_208 (bsRevPlain revBP []) 0)) [] fun prP =>
                      fOptBind (bsForceNatOpt (bsPack1DPure bsP2_208 (bsRevPlain revBN []) 0)) [] fun prN =>
                      let canSalt := Nat.blt (Nat.add sAB bsP2_64) bsP2_208
                      let seed1 := bsMixSeed sA sB
                      let seed2 := Nat.add seed1 1
                      let abP := Nat.add (Nat.mul paP pbP) (Nat.mul paN pbN)
                      let abN := Nat.add (Nat.mul paP pbN) (Nat.mul paN pbP)
                      let arP := Nat.add (Nat.mul paP prP) (Nat.mul paN prN)
                      let arN := Nat.add (Nat.mul paP prN) (Nat.mul paN prP)
                      let cCauchy := bsUnpackPowSalted s canSalt seed1 L abP abN
                      let cCross  := bsUnpackPowSalted s canSalt seed2 L arP arN
                      let nSub1 := Nat.sub N 1
                      let cCrossPos := bsListDrop nSub1 cCross
                      let cCrossNeg := BSInt.pos 0 :: bsRevPlain (bsListTake nSub1 cCross) []
                      bsTrimZeros (bsVecAdd cCauchy (bsVecAdd cCrossPos cCrossNeg))
                  | false => bsChebMulAux bs 0 as []

def bsChebMul (as bs : List BSInt) : List BSInt :=
  bsWithSplit208 fun s => bsChebMulWithSplit s as bs

def bsTubeAdd (t1 t2 : List BSInt × Nat) : List BSInt × Nat :=
  match t1, t2 with
  | (c1, e1), (c2, e2) =>
      fOptBind (bsForceTube1DOpt (bsVecAdd c1 c2, Nat.add e1 e2)) ([], 0) fun r => r

def bsTubeScale (k : BSInt) (t : List BSInt × Nat) : List BSInt × Nat :=
  match t with
  | (c, e) =>
      fOptBind (bsForceTube1DOpt (bsVecScale k c, Nat.mul (bsMag k) e)) ([], 0) fun r => r

def bsTubeSub (t1 t2 : List BSInt × Nat) : List BSInt × Nat :=
  bsTubeAdd t1 (bsTubeScale (.neg 1) t2)

def bsTubeDivNat (den : Nat) (t : List BSInt × Nat) : List BSInt × Nat :=
  match t with
  | (cs, e) =>
      fOptBind (bsForceTube1DOpt (bsDivList (.pos 1) den cs, Nat.add (bsCeilDiv e den) cs.length)) ([], 0) fun r => r

def bsTubeTrunc (nKeep : Nat) (t : List BSInt × Nat) : List BSInt × Nat :=
  match t with
  | (cs, e) =>
      let cLo := bsNormList (bsListTake nKeep cs)
      fOptBind (bsForceTube1DOpt (cLo, bsShiftDownErr e 0 cs cLo)) ([], 0) fun r => r

def bsTubeEvalAtEnd (t : List BSInt × Nat) : List BSInt × Nat :=
  match t with
  | (cs, e) =>
      fOptBind (bsForceTube1DOpt ([bsNorm (bsSum cs)], e)) ([], 0) fun r => r

def bsTubeRevExact (t : List BSInt × Nat) : List BSInt × Nat :=
  match t with
  | (cs, e) =>
      fOptBind (bsForceTube1DOpt (bsRevAlt false cs, e)) ([], 0) fun r => r

def bsTakeDivTailL1Gen (shNat k0 : Nat) (cs0 accLo0 : List BSInt) (remAcc0 : Nat) : List BSInt × Nat :=
  @List.rec BSInt (fun _ => Nat → List BSInt → Nat → List BSInt × Nat)
    (fun _ accLo remAcc => (bsRevPlain accLo [], remAcc))
    (fun x cs ih k accLo remAcc =>
      match Nat.beq k 0 with
      | true => (bsRevPlain accLo [], Nat.add remAcc (bsL1 (x :: cs)))
      | false =>
          let k' := Nat.sub k 1
          match x with
          | .pos a =>
              let q := Nat.div a shNat
              match bsMkPos q, bsForceNatOpt (Nat.add remAcc (Nat.mod a shNat)) with
              | .pos v, some rem' => ih k' (bsConsStrict (.pos v) accLo) rem'
              | _, _ => ([], 0)
          | .neg a =>
              match Nat.beq a 0 with
              | true => ih k' (bsConsStrict (.pos 0) accLo) remAcc
              | false =>
                  let q := Nat.div (Nat.sub (Nat.add a shNat) 1) shNat
                  match bsMkNeg q, bsForceNatOpt (Nat.add remAcc (Nat.sub (Nat.mul q shNat) a)) with
                  | .pos v, some rem' => ih k' (bsConsStrict (.pos v) accLo) rem'
                  | .neg v, some rem' => ih k' (bsConsStrict (.neg v) accLo) rem'
                  | _, _ => ([], 0))
    cs0 k0 accLo0 remAcc0

def bsTakeDivTailL1 (k0 : Nat) (cs0 accLo0 : List BSInt) (remAcc0 : Nat) : List BSInt × Nat :=
  bsTakeDivTailL1Gen bsP2_89 k0 cs0 accLo0 remAcc0

def bsTubeMul88 (nKeep : Nat) (t1 t2 : List BSInt × Nat) : List BSInt × Nat :=
  match t1, t2 with
  | (c1, e1), (c2, e2) =>
      let c12 := bsChebMul c1 c2
      let l1_1 := bsL1 c1
      let l1_2 := bsL1 c2
      let e177 := Nat.mul 2 (Nat.add (Nat.mul e1 (Nat.add l1_2 e2)) (Nat.mul l1_1 e2))
      match bsTakeDivTailL1 nKeep c12 [] 0 with
      | (cLo, remL1) =>
          fOptBind (bsForceTube1DOpt (cLo, bsCeilDiv (Nat.add e177 remL1) bsP2_89)) ([], 0) fun r => r

structure BSPacked1D where
  raw  : List BSInt
  eps  : Nat
  len  : Nat
  l1   : Nat
  paP  : Nat
  paN  : Nat
  prP  : Nat
  prN  : Nat

def bsPrepackTube1DFast (needRev : Bool) (t : List BSInt × Nat) : BSPacked1D :=
  match t with
  | (cs, eps) =>
      let M := cs.length
      match bsSplitPosNegRev cs with
      | (revP, revN, sP, sN) =>
          fOptBind (bsForceNatOpt eps) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun epsF =>
          fOptBind (bsForceNatOpt M) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun mF =>
          fOptBind (bsForceNatOpt (Nat.add sP sN)) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun l1F =>
          match Nat.ble mF 4 || Nat.beq l1F 0 with
          | true => BSPacked1D.mk cs epsF mF l1F 0 0 0 0
          | false =>
              fOptBind (bsForceNatOpt (bsPack1DPure bsP2_208 revP 0)) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun paP =>
              fOptBind (bsForceNatOpt (bsPack1DPure bsP2_208 revN 0)) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun paN =>
              match needRev with
              | false => BSPacked1D.mk cs epsF mF l1F paP paN 0 0
              | true =>
                  fOptBind (bsForceNatOpt (bsPack1DPure bsP2_208 (bsRevPlain revP []) 0)) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun prP =>
                  fOptBind (bsForceNatOpt (bsPack1DPure bsP2_208 (bsRevPlain revN []) 0)) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun prN =>
                    BSPacked1D.mk cs epsF mF l1F paP paN prP prN

def bsPrepackListFast (needRev : Bool) (ts0 : List (List BSInt × Nat)) (acc0 : List BSPacked1D) : List BSPacked1D :=
  @List.rec (List BSInt × Nat) (fun _ => List BSPacked1D → List BSPacked1D)
    (fun acc => bsRevPlain acc [])
    (fun t _ ih acc =>
      match bsPrepackTube1DFast needRev t with
      | BSPacked1D.mk r e m l a1 a2 r1 r2 =>
          ih (BSPacked1D.mk r e m l a1 a2 r1 r2 :: acc))
    ts0 acc0

def bsTubeMul88Pre (s : BSSplit208) (nKeep : Nat) (p1 p2 : BSPacked1D) : List BSInt × Nat :=
  let c12 :=
    match Nat.ble p1.len 4 || Nat.ble p2.len 4 with
    | true => bsChebMulWithSplit s p1.raw p2.raw
    | false =>
        match Nat.beq p1.l1 0 || Nat.beq p2.l1 0 with
        | true => []
        | false =>
            let L := Nat.sub (Nat.add p1.len p2.len) 1
            let s12 := Nat.mul p1.l1 p2.l1
            match Nat.blt s12 bsP2_208 with
            | true =>
                let canSalt := Nat.blt (Nat.add s12 bsP2_64) bsP2_208
                let seed1 := bsMixSeed p1.l1 p2.l1
                let seed2 := Nat.add seed1 1
                let abP := Nat.add (Nat.mul p1.paP p2.paP) (Nat.mul p1.paN p2.paN)
                let abN := Nat.add (Nat.mul p1.paP p2.paN) (Nat.mul p1.paN p2.paP)
                let arP := Nat.add (Nat.mul p1.paP p2.prP) (Nat.mul p1.paN p2.prN)
                let arN := Nat.add (Nat.mul p1.paP p2.prN) (Nat.mul p1.paN p2.prP)
                let cCauchy := bsUnpackPowSalted s canSalt seed1 L abP abN
                let cCross  := bsUnpackPowSalted s canSalt seed2 L arP arN
                let nSub1 := Nat.sub p2.len 1
                let cCrossPos := bsListDrop nSub1 cCross
                let cCrossNeg := BSInt.pos 0 :: bsRevPlain (bsListTake nSub1 cCross) []
                bsTrimZeros (bsVecAdd cCauchy (bsVecAdd cCrossPos cCrossNeg))
            | false => bsChebMulAux p2.raw 0 p1.raw []
  let e177 := Nat.mul 2 (Nat.add (Nat.mul p1.eps (Nat.add p2.l1 p2.eps)) (Nat.mul p1.l1 p2.eps))
  match bsTakeDivTailL1 nKeep c12 [] 0 with
  | (cLo, remL1) =>
      fOptBind (bsForceTube1DOpt (cLo, bsCeilDiv (Nat.add e177 remL1) bsP2_89)) ([], 0) fun r => r

def bsWithSplit112 {α : Type} (k : BSSplit208 → α) : α :=
  fOptBind (bsMkSplitPowCapOpt bsP2_112 256) (k (BSSplit208.mk 1 1 0 0)) k

def bsExtractU44_72 (uvs0 : List (List Int × List Int)) : List (List BSInt × Nat) :=
  @List.rec (List Int × List Int) (fun _ => List (List BSInt × Nat) → List (List BSInt × Nat))
    (fun acc => bsRevPlain acc [])
    (fun p _ ih acc =>
      let u44 := bsNormList (bsListOfInt p.1)
      let uLo := bsNormList (bsListTake 72 u44)
      let eTail44 := bsL1 (bsListDrop 72 u44)
      match bsForceTube1DOpt (uLo, eTail44) with
      | some t => ih (bsConsStrict t acc)
      | none => [])
    uvs0 []

def bsExtractV88 (nV : Nat) (uvs0 : List (List Int × List Int)) : List (List BSInt × Nat) :=
  let sh44 : BSInt := .pos bsP2_44
  @List.rec (List Int × List Int) (fun _ => List (List BSInt × Nat) → List (List BSInt × Nat))
    (fun acc => bsRevPlain acc [])
    (fun p _ ih acc =>
      let v88 := bsNormList (bsVecScale sh44 (bsListOfInt p.2))
      match bsForceTube1DOpt (bsTubeTrunc nV (v88, 0)) with
      | some vT => ih (bsConsStrict vT acc)
      | none => [])
    uvs0 []

def bsPrepack44 (needRev : Bool) (t : List BSInt × Nat) : BSPacked1D :=
  match t with
  | (cs, eps44) =>
      let M := cs.length
      match bsSplitPosNegRev cs with
      | (revP, revN, sP, sN) =>
          fOptBind (bsForceNatOpt eps44) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun epsF =>
          fOptBind (bsForceNatOpt M) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun mF =>
          fOptBind (bsForceNatOpt (Nat.add sP sN)) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun l1F =>
          match Nat.ble mF 4 || Nat.beq l1F 0 with
          | true => BSPacked1D.mk cs epsF mF l1F 0 0 0 0
          | false =>
              fOptBind (bsForceNatOpt (bsPack1DPure bsP2_112 revP 0)) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun paP =>
              fOptBind (bsForceNatOpt (bsPack1DPure bsP2_112 revN 0)) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun paN =>
              match needRev with
              | false => BSPacked1D.mk cs epsF mF l1F paP paN 0 0
              | true =>
                  fOptBind (bsForceNatOpt (bsPack1DPure bsP2_112 (bsRevPlain revP []) 0)) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun prP =>
                  fOptBind (bsForceNatOpt (bsPack1DPure bsP2_112 (bsRevPlain revN []) 0)) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun prN =>
                    BSPacked1D.mk cs epsF mF l1F paP paN prP prN

def bsPrepack44List (needRev : Bool) (ts0 : List (List BSInt × Nat)) : List BSPacked1D :=
  @List.rec (List BSInt × Nat) (fun _ => List BSPacked1D → List BSPacked1D)
    (fun acc => bsRevPlain acc [])
    (fun t _ ih acc =>
      match bsPrepack44 needRev t with
      | BSPacked1D.mk r e m l a1 a2 r1 r2 =>
          ih (bsConsStrict (BSPacked1D.mk r e m l a1 a2 r1 r2) acc))
    ts0 []

/-- Bit-exact fast multiplication of two `2^44`-scaled tubes producing a `2^88`-scaled tube
(identical to `bsTubeMul88Pre` on `2^44`-pre-scaled inputs, using `112`-bit lanes). -/
def bsTubeMul44To88Pre (s112 : BSSplit208) (nKeep : Nat) (p1 p2 : BSPacked1D) : List BSInt × Nat :=
  let c12_88 :=
    match Nat.ble p1.len 4 || Nat.ble p2.len 4 with
    | true => bsChebMul p1.raw p2.raw
    | false =>
        match Nat.beq p1.l1 0 || Nat.beq p2.l1 0 with
        | true => []
        | false =>
            let L := Nat.sub (Nat.add p1.len p2.len) 1
            let s12 := Nat.mul p1.l1 p2.l1
            match Nat.blt s12 bsP2_112 with
            | true =>
                let canSalt := Nat.blt (Nat.add s12 bsP2_64) bsP2_112
                let seed1 := bsMixSeed p1.l1 p2.l1
                let seed2 := Nat.add seed1 1
                let abP := Nat.add (Nat.mul p1.paP p2.paP) (Nat.mul p1.paN p2.paN)
                let abN := Nat.add (Nat.mul p1.paP p2.paN) (Nat.mul p1.paN p2.paP)
                let arP := Nat.add (Nat.mul p1.paP p2.prP) (Nat.mul p1.paN p2.prN)
                let arN := Nat.add (Nat.mul p1.paP p2.prN) (Nat.mul p1.paN p2.prP)
                let cCauchy := bsUnpackPowSalted s112 canSalt seed1 L abP abN
                let cCross  := bsUnpackPowSalted s112 canSalt seed2 L arP arN
                let nSub1 := Nat.sub p2.len 1
                let cCrossPos := bsListDrop nSub1 cCross
                let cCrossNeg := BSInt.pos 0 :: bsRevPlain (bsListTake nSub1 cCross) []
                bsTrimZeros (bsVecAdd cCauchy (bsVecAdd cCrossPos cCrossNeg))
            | false => bsChebMulAux p2.raw 0 p1.raw []
  let e88 := Nat.add (Nat.mul p1.eps (Nat.add p2.l1 p2.eps)) (Nat.mul p1.l1 p2.eps)
  match bsTakeDivTailL1Gen 2 nKeep c12_88 [] 0 with
  | (cLo, remL1) =>
      fOptBind (bsForceTube1DOpt (cLo, bsCeilDiv (Nat.add (Nat.mul 2 e88) remL1) 2)) ([], 0) fun r => r

def bsTubeMul88Scalar (nKeep : Nat) (tScalar tVec : List BSInt × Nat) : List BSInt × Nat :=
  match tScalar, tVec with
  | (c1, e1), (c2, e2) =>
      let c12 := match c1 with
        | [] => []
        | [a] =>
            match bsIsZero a with
            | true => []
            | false => bsTrimZeros (bsVecScale (bsMul (.pos 2) a) c2)
        | _ => bsChebMul c1 c2
      let l1_1 := bsL1 c1
      let l1_2 := bsL1 c2
      let e177 := Nat.mul 2 (Nat.add (Nat.mul e1 (Nat.add l1_2 e2)) (Nat.mul l1_1 e2))
      match bsTakeDivTailL1 nKeep c12 [] 0 with
      | (cLo, remL1) =>
          fOptBind (bsForceTube1DOpt (cLo, bsCeilDiv (Nat.add e177 remL1) bsP2_89)) ([], 0) fun r => r

structure BSScalarVec1D where
  cTrim : List BSInt
  eps   : Nat
  l1    : Nat

def bsPrepackVecListFast (ts0 : List (List BSInt × Nat)) (acc0 : List BSScalarVec1D) : List BSScalarVec1D :=
  @List.rec (List BSInt × Nat) (fun _ => List BSScalarVec1D → List BSScalarVec1D)
    (fun acc => bsRevPlain acc [])
    (fun t _ ih acc =>
      match t with
      | (cs, eps) =>
          let cTrim := bsNormList (bsTrimZeros cs)
          fOptBind (bsForceNatOpt eps) [] fun epsF =>
          fOptBind (bsForceNatOpt (bsL1 cTrim)) [] fun l1F =>
            ih (BSScalarVec1D.mk cTrim epsF l1F :: acc))
    ts0 acc0

def bsAddScaleTakeDivTail89 (twoA : BSInt) (k0 : Nat) (cs0 cAcc0 : List BSInt) : List BSInt × Nat :=
  @List.rec BSInt (fun _ => Nat → List BSInt → List BSInt → Nat → List BSInt × Nat)
    (fun _ cAcc accOut remAcc => (bsRevPlain accOut cAcc, remAcc))
    (fun b cs ih k cAcc accOut remAcc =>
      match Nat.beq k 0 with
      | true => (bsRevPlain accOut cAcc, Nat.add remAcc (Nat.mul (bsMag twoA) (bsL1 (b :: cs))))
      | false =>
          let k' := Nat.sub k 1
          match bsMul twoA b with
          | .pos m =>
              let q := Nat.div m bsP2_89
              let rem' := Nat.add remAcc (Nat.mod m bsP2_89)
              match cAcc with
              | [] => ih k' [] (bsMkPos q :: accOut) rem'
              | a :: cAcc' => ih k' cAcc' (bsNorm (bsAdd a (.pos q)) :: accOut) rem'
          | .neg m =>
              match Nat.beq m 0 with
              | true =>
                  match cAcc with
                  | [] => ih k' [] (.pos 0 :: accOut) remAcc
                  | a :: cAcc' => ih k' cAcc' (a :: accOut) remAcc
              | false =>
                  let q := Nat.div (Nat.sub (Nat.add m bsP2_89) 1) bsP2_89
                  let rem' := Nat.add remAcc (Nat.sub (Nat.mul q bsP2_89) m)
                  match cAcc with
                  | [] => ih k' [] (bsMkNeg q :: accOut) rem'
                  | a :: cAcc' => ih k' cAcc' (bsNorm (bsAdd a (.neg q)) :: accOut) rem')
    cs0 k0 cAcc0 [] 0

def bsTubeAddMul88ScalarPre (nKeep : Nat) (wAcc tScalar : List BSInt × Nat) (pv : BSScalarVec1D) :
    List BSInt × Nat :=
  match wAcc, tScalar with
  | (cAcc, eAcc), (c1, e1) =>
      let l1_1 := bsL1 c1
      let e177 := Nat.mul 2 (Nat.add (Nat.mul e1 (Nat.add pv.l1 pv.eps)) (Nat.mul l1_1 pv.eps))
      match c1 with
      | [] =>
          fOptBind (bsForceNatOpt (Nat.add eAcc (bsCeilDiv e177 bsP2_89))) ([], 0) fun eOut => (cAcc, eOut)
      | [a] =>
          match bsIsZero a with
          | true =>
              fOptBind (bsForceNatOpt (Nat.add eAcc (bsCeilDiv e177 bsP2_89))) ([], 0) fun eOut => (cAcc, eOut)
          | false =>
              let twoA := bsNorm (bsMul (.pos 2) a)
              match bsAddScaleTakeDivTail89 twoA nKeep pv.cTrim cAcc with
              | (cOut, remL1) =>
                  fOptBind (bsForceTube1DOpt (cOut, Nat.add eAcc (bsCeilDiv (Nat.add e177 remL1) bsP2_89))) ([], 0) fun r => r
      | _ => bsTubeAdd wAcc (bsTubeMul88Scalar nKeep (c1, e1) (pv.cTrim, pv.eps))

def bsFinishPolyInt (c0 : BSInt) (revHi : List BSInt) : List BSInt :=
  match bsRevPlain revHi [] with
  | [] => [bsNorm c0]
  | a0 :: rest => bsNorm (bsAdd a0 c0) :: rest

def bsPolyIntStep (num : BSInt) (den : Nat) (idx0 : Nat) (cs0 : List BSInt) (c00 : BSInt) (revHi0 : List BSInt) : List BSInt :=
  @List.rec BSInt (fun _ => Nat → BSInt → List BSInt → List BSInt)
    (fun _ c0 revHi => bsFinishPolyInt c0 revHi)
    (fun c _ ih idx c0 revHi =>
      match Nat.beq idx 0 with
      | true =>
          let q := bsNorm (bsEdivNat (bsMul num c) den)
          ih 1 (bsNorm (bsAdd c0 q)) (q :: revHi)
      | false =>
          match Nat.beq idx 1 with
          | true =>
              let q := bsNorm (bsEdivNat (bsMul num c) (Nat.mul 4 den))
              ih 2 (bsNorm (bsSub c0 q)) (q :: revHi)
          | false =>
              let m1 := Nat.sub idx 1
              let m3 := Nat.add idx 1
              let nc := bsMul num c
              let qHi := bsNorm (bsEdivNat nc (Nat.mul (Nat.mul 2 m3) den))
              let qLo := bsEdivNat nc (Nat.mul (Nat.mul 2 m1) den)
              let ncSgn := match Nat.beq (Nat.mod idx 2) 0 with | true => nc | false => bsNeg nc
              let q0 := bsEdivNat ncSgn (Nat.mul (Nat.mul m1 m3) den)
              match revHi with
              | top1 :: top2 :: rest =>
                  ih m3 (bsNorm (bsSub c0 q0)) (qHi :: top1 :: bsNorm (bsSub top2 qLo) :: rest)
              | _ => bsFinishPolyInt c0 revHi)
    cs0 idx0 c00 revHi0

def bsPolyInt (num : BSInt) (den : Nat) (cs : List BSInt) : List BSInt :=
  bsPolyIntStep num den 0 cs (.pos 0) [.pos 0]

def bsPolyIntTube (num : BSInt) (den : Nat) (t : List BSInt × Nat) : List BSInt × Nat :=
  match t with
  | (cs, eps) =>
      let err := Nat.add (bsCeilDiv (Nat.mul (Nat.mul 2 (bsMag num)) eps) den) (Nat.mul 3 cs.length)
      fOptBind (bsForceTube1DOpt (bsPolyInt num den cs, err)) ([], 0) fun r => r

def bsPolyIntEndStep (num : BSInt) (den : Nat) (idx0 : Nat) (cs0 : List BSInt) (tot0 : BSInt) (len0 : Nat) :
    BSInt × Nat :=
  @List.rec BSInt (fun _ => Nat → BSInt → Nat → BSInt × Nat)
    (fun _ tot len => (tot, len))
    (fun c _ ih idx tot len =>
      let len' := Nat.add len 1
      match Nat.beq idx 0 with
      | true =>
          let q := bsEdivNat (bsMul num c) den
          ih 1 (bsNorm (bsAdd tot (bsMul (.pos 2) q))) len'
      | false =>
          match Nat.beq idx 1 with
          | true => ih 2 tot len'
          | false =>
              let m1 := Nat.sub idx 1
              let m3 := Nat.add idx 1
              let nc := bsMul num c
              let qHi := bsEdivNat nc (Nat.mul (Nat.mul 2 m3) den)
              let qLo := bsEdivNat nc (Nat.mul (Nat.mul 2 m1) den)
              let ncSgn := match Nat.beq (Nat.mod idx 2) 0 with | true => nc | false => bsNeg nc
              let q0 := bsEdivNat ncSgn (Nat.mul (Nat.mul m1 m3) den)
              let delta := bsSub (bsSub qHi qLo) q0
              ih m3 (bsNorm (bsAdd tot delta)) len')
    cs0 idx0 tot0 len0

def bsPolyIntEndTube (num : BSInt) (den : Nat) (t : List BSInt × Nat) : List BSInt × Nat :=
  match t with
  | (cs, eps) =>
      match bsPolyIntEndStep num den 0 cs (.pos 0) 0 with
      | (tot, len) =>
          let err := Nat.add (bsCeilDiv (Nat.mul (Nat.mul 2 (bsMag num)) eps) den) (Nat.mul 3 len)
          fOptBind (bsForceTube1DOpt ([bsNorm tot], err)) ([], 0) fun r => r

def bsMkLinT (gNum gDen : Nat) : List BSInt × Nat :=
  let sh88 := bsFastPow2 88
  let num := Nat.mul gNum sh88
  let den2 := Nat.mul 2 gDen
  let cNat := Nat.div num den2
  let rem := Nat.sub num (Nat.mul den2 cNat)
  let err := Nat.mul 2 (bsCeilDiv rem den2)
  fOptBind (bsForceTube1DOpt ([.pos cNat, .pos cNat], err)) ([], 0) fun r => r

/-! ### Fast `O(N)` 1D Affine Composition (`bsAffineTubeDirect`) & Packed `BSAffFastCtx` -/

def bsMul2Z1DStep (xs0 : List BSInt) (prev0 : BSInt) (acc0 : List BSInt) : List BSInt :=
  @List.rec BSInt (fun _ => BSInt → List BSInt → List BSInt)
    (fun prev acc => bsRevPlain (prev :: acc) [])
    (fun cur rest ih prev acc =>
      match rest with
      | [] => bsRevPlain (cur :: prev :: acc) []
      | nxt :: _ => ih cur (bsNorm (bsAdd prev nxt) :: acc))
    xs0 prev0 acc0

def bsMul2Z1D (xs : List BSInt) : List BSInt :=
  match xs with
  | [] => []
  | [a0] => [.pos 0, bsNorm (bsMul (.pos 2) a0)]
  | a0 :: a1 :: rest =>
      match rest with
      | [] => [a1, bsNorm (bsMul (.pos 2) a0), a1]
      | a2 :: _ =>
          a1 :: bsMul2Z1DStep rest a1 [bsNorm (bsAdd (bsMul (.pos 2) a0) a2)]

def bsAffStep1D (twoPB pA negQ2 : BSInt) (qk qkp1 : List BSInt) : List BSInt :=
  bsNormList (bsVecAdd (bsVecAdd (bsVecScale twoPB qkp1) (bsVecScale pA (bsMul2Z1D qkp1)))
                       (bsVecScale negQ2 qk))

def bsAffineTailRec (twoPB pA negQ2 : BSInt) (q : Nat)
    (cs0 qk0 qkp10 acc0 : List BSInt) : List BSInt :=
  @List.rec BSInt (fun _ => List BSInt → List BSInt → List BSInt → List BSInt)
    (fun _ _ acc => acc)
    (fun c cs ih qk qkp1 acc =>
      let qRem := BSInt.pos (Nat.pow q cs.length)
      let acc' := match bsIsZero c with
        | true => acc
        | false => bsNormList (bsVecAdd acc (bsVecScale (bsMul c qRem) qk))
      match cs with
      | [] => acc'
      | _ :: _ =>
          let qkp2 := bsAffStep1D twoPB pA negQ2 qk qkp1
          match qkp2, acc' with
          | [], [] => ih qkp1 [] []
          | [], aH :: aT => ih qkp1 [] (aH :: aT)
          | qH :: qT, [] => ih qkp1 (qH :: qT) []
          | qH :: qT, aH :: aT => ih qkp1 (qH :: qT) (aH :: aT))
    cs0 qk0 qkp10 acc0

def bsAffineTubeDirect (pB pA : BSInt) (q : Nat) (cs : List BSInt) (eps : Nat) : List BSInt × Nat :=
  match cs with
  | [] => ([], eps)
  | c0 :: rest =>
      let u : List BSInt := [pB, pA]
      let L := Nat.add rest.length 1
      let twoPB := bsNorm (bsMul (.pos 2) pB)
      let negQ2 := bsMkNeg (Nat.mul q q)
      let acc := bsPadTake L (bsAffineTailRec twoPB pA negQ2 q (c0 :: rest) [.pos 1] u [])
      let qPow := Nat.pow q rest.length
      fOptBind (bsForceTube1DOpt (bsDivList (.pos 1) qPow acc, Nat.add eps L)) ([], 0) fun r => r

def bsSaltColsMod4 (cols0 : List (Nat × Nat × Nat × Nat))
    (acc0 : List (Nat × Nat × Nat × Nat)) : List (Nat × Nat × Nat × Nat) :=
  @List.rec (Nat × Nat × Nat × Nat)
    (fun _ => List (Nat × Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat))
    (fun acc => bsRevPlain acc [])
    (fun col _ ih acc =>
      match col with
      | (pP, pN, sP, sN) =>
          let d := bsPickDeltaMod4 pP pN
          match bsForceNatOpt (Nat.add pP d), bsForceNatOpt (Nat.add pN d),
                bsForceNatOpt (Nat.add sP d), bsForceNatOpt (Nat.add sN d) with
          | some pP', some pN', some sP', some sN' =>
              ih (bsConsStrict (pP', pN', sP', sN') acc)
          | _, _, _, _ => [])
    cols0 acc0

def bsAccumPacked (cs0 : List BSInt) (pCols0 : List (Nat × Nat × Nat × Nat))
    (accP0 accN0 sP0 sN0 : Nat) : Nat × Nat × Nat × Nat :=
  let saltInit := bsMixSeed cs0.length (Nat.add accP0 7)
  match @List.rec BSInt
    (fun _ => List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat)
    (fun _ accP accN sP sN _ => (accP, accN, sP, sN))
    (fun c _ ih pCols accP accN sP sN salt =>
      match pCols with
      | [] => (accP, accN, sP, sN)
      | (pP, pN, cSP, cSN) :: rest =>
          match c with
          | .pos m =>
              match Nat.beq m 0 with
              | true => ih rest accP accN sP sN salt
              | false =>
                  match bsForceNatOpt (bsMulAddSalted accP m pP salt),
                        bsForceNatOpt (bsMulAddSalted accN m pN salt),
                        bsForceNatOpt (Nat.add (Nat.add sP salt) (Nat.mul m cSP)),
                        bsForceNatOpt (Nat.add (Nat.add sN salt) (Nat.mul m cSN)),
                        bsForceNatOpt (bsNextSalt salt) with
                  | some aP, some aN, some sp1, some sn1, some salt' =>
                      ih rest aP aN sp1 sn1 salt'
                  | _, _, _, _, _ => (0, 0, 0, 0)
          | .neg m =>
              match Nat.beq m 0 with
              | true => ih rest accP accN sP sN salt
              | false =>
                  match bsForceNatOpt (bsMulAddSalted accP m pN salt),
                        bsForceNatOpt (bsMulAddSalted accN m pP salt),
                        bsForceNatOpt (Nat.add (Nat.add sP salt) (Nat.mul m cSN)),
                        bsForceNatOpt (Nat.add (Nat.add sN salt) (Nat.mul m cSP)),
                        bsForceNatOpt (bsNextSalt salt) with
                  | some aP, some aN, some sp1, some sn1, some salt' =>
                      ih rest aP aN sp1 sn1 salt'
                  | _, _, _, _, _ => (0, 0, 0, 0))
    cs0 pCols0 accP0 accN0 sP0 sN0 saltInit with
  | (accP, accN, sP, sN) =>
      let d := bsPickDeltaMod4 accP accN
      match bsForceNatOpt (Nat.add accP d), bsForceNatOpt (Nat.add accN d),
            bsForceNatOpt (Nat.add sP d), bsForceNatOpt (Nat.add sN d) with
      | some aPF, some aNF, some sPF, some sNF => (aPF, aNF, sPF, sNF)
      | _, _, _, _ => (0, 0, 0, 0)

def bsScaleQPowersAux (q : Nat) (cs0 : List BSInt) (qPow0 : Nat) (acc0 : List BSInt) : Nat × List BSInt :=
  @List.rec BSInt (fun _ => Nat → List BSInt → Nat × List BSInt)
    (fun qPow acc => (qPow, acc))
    (fun c cs ih qPow acc =>
      let sc := bsNorm (bsMul c (.pos qPow))
      match cs with
      | [] => (qPow, sc :: acc)
      | _ :: _ => ih (Nat.mul qPow q) (sc :: acc))
    cs0 qPow0 acc0

def bsScaleQPowers (q : Nat) (cs : List BSInt) : Nat × List BSInt :=
  bsScaleQPowersAux q (bsRevPlain cs []) 1 []

structure BSAffFastCtx where
  pB    : BSInt
  pA    : BSInt
  q     : Nat
  nMax  : Nat
  lim   : Nat
  split : BSSplit208
  pCols : List (Nat × Nat × Nat × Nat)

def bsMul2ZPacked (lim v : Nat) : Nat :=
  let v0 := Nat.mod v lim
  Nat.add (Nat.add (Nat.mul v lim) (Nat.div v lim)) (Nat.mul v0 lim)

def bsScaleBSIntPacked (c : BSInt) (pP pN : Nat) : Nat × Nat :=
  match c with
  | .pos m => (Nat.mul m pP, Nat.mul m pN)
  | .neg m => (Nat.mul m pN, Nat.mul m pP)

def bsAffBasisPackedAux (lim : Nat) (pB2 pA : BSInt) (q2 stepS k0 : Nat)
    (pkm1P0 pkm1N0 skm10 pkP0 pkN0 sk0 : Nat) (acc0 : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat))
    (fun _ _ _ _ _ _ acc => bsRevPlain acc [])
    (fun _ ih pkm1P pkm1N skm1 pkP pkN sk acc =>
      match bsScaleBSIntPacked pB2 pkP pkN with
      | (tBP, tBN) =>
          let zP := bsMul2ZPacked lim pkP
          let zN := bsMul2ZPacked lim pkN
          match bsScaleBSIntPacked pA zP zN with
          | (tAP, tAN) =>
              match bsForceNatOpt (Nat.add (Nat.add tBP tAP) (Nat.mul q2 pkm1N)),
                    bsForceNatOpt (Nat.add (Nat.add tBN tAN) (Nat.mul q2 pkm1P)),
                    bsForceNatOpt (Nat.add (Nat.mul stepS sk) (Nat.mul q2 skm1)) with
              | some nxtP, some nxtN, some snxt =>
                  ih pkP pkN sk nxtP nxtN snxt ((nxtP, nxtN, snxt, snxt) :: acc)
              | _, _, _ => [])
    k0 pkm1P0 pkm1N0 skm10 pkP0 pkN0 sk0 acc0

def bsMkAffFastCtxOpt (bBits nMax : Nat) (pB pA : BSInt) (q : Nat) : Option BSAffFastCtx :=
  fOptBind (bsForceNatOpt (bsFastPow2 bBits)) none fun lim =>
  match bsScaleBSIntPacked pB 1 0, bsScaleBSIntPacked pA lim 0 with
  | (u0P, u0N), (u1P, u1N) =>
  fOptBind (bsForceNatOpt (Nat.add u0P u1P)) none fun p1P =>
  fOptBind (bsForceNatOpt (Nat.add u0N u1N)) none fun p1N =>
  fOptBind (bsForceNatOpt (Nat.add (bsMag pB) (bsMag pA))) none fun s1 =>
  let pB2 := bsMul (.pos 2) pB
  let q2 := Nat.mul q q
  let stepS := Nat.add (bsMag pB2) (Nat.mul 2 (bsMag pA))
  let pColsRaw :=
    if Nat.beq nMax 0 then []
    else if Nat.beq nMax 1 then [(1, 0, 1, 1)]
    else bsAffBasisPackedAux lim pB2 pA q2 stepS (Nat.sub nMax 2)
           1 0 1 p1P p1N s1 [(p1P, p1N, s1, s1), (1, 0, 1, 1)]
  fOptBind (bsMkSplitPowOpt lim) none fun split =>
  fOptBind (bsForceQuadListOpt (bsSaltColsMod4 pColsRaw [])) none fun pCols =>
    some { pB := pB, pA := pA, q := q, nMax := nMax, lim := lim, split := split, pCols := pCols }

def bsApplyAffFast (ctxOpt : Option BSAffFastCtx) (pB pA : BSInt) (q : Nat)
    (cs : List BSInt) (eps : Nat) : List BSInt × Nat :=
  match cs with
  | [] => ([], eps)
  | c0 :: rest =>
      let L := Nat.add rest.length 1
      match ctxOpt with
      | none => bsAffineTubeDirect pB pA q (c0 :: rest) eps
      | some ctx =>
          if Nat.ble L ctx.nMax then
            match bsScaleQPowers ctx.q (c0 :: rest) with
            | (qPow, scaledCs) =>
                match bsAccumPacked scaledCs ctx.pCols 0 0 0 0 with
                | (accP, accN, sAccP, sAccN) =>
                    if Nat.blt sAccP ctx.lim && Nat.blt sAccN ctx.lim then
                      let canSalt := Nat.blt (Nat.add sAccP bsP2_64) ctx.lim && Nat.blt (Nat.add sAccN bsP2_64) ctx.lim
                      let seed := bsMixSeed sAccP sAccN
                      let acc := bsUnpackPowSalted ctx.split canSalt seed L accP accN
                      fOptBind (bsForceTube1DOpt (bsDivList (.pos 1) qPow acc, Nat.add eps L)) ([], 0) fun r => r
                    else
                      bsAffineTubeDirect pB pA q (c0 :: rest) eps
          else
            bsAffineTubeDirect pB pA q (c0 :: rest) eps

def bsRestrictListFast (ctxOpt : Option BSAffFastCtx) (pB pA : BSInt) (q nKeep : Nat)
    (xs0 acc0 : List (List BSInt × Nat)) : List (List BSInt × Nat) :=
  @List.rec (List BSInt × Nat) (fun _ => List (List BSInt × Nat) → List (List BSInt × Nat))
    (fun acc => bsRevPlain acc [])
    (fun item _ ih acc =>
      match bsForceTube1DOpt (bsTubeTrunc nKeep (bsApplyAffFast ctxOpt pB pA q item.1 item.2)) with
      | some t => ih (t :: acc)
      | none => [])
    xs0 acc0

/-! ## Section 3: Pure-`Nat` `BSInt` 2D Matrices, Restriction & Half-Sum Engines -/

def bsMkZeroRow (k0 : Nat) (acc0 : List BSInt) : List BSInt :=
  @Nat.rec (fun _ => List BSInt → List BSInt)
    (fun acc => acc)
    (fun _ ih acc => ih (.pos 0 :: acc))
    k0 acc0

def bsMat2DZeroAux (nCols r0 : Nat) (acc0 : List (List BSInt)) : List (List BSInt) :=
  @Nat.rec (fun _ => List (List BSInt) → List (List BSInt))
    (fun acc => acc)
    (fun _ ih acc => ih (bsMkZeroRow nCols [] :: acc))
    r0 acc0

def bsMat2DZero (nRows nCols : Nat) : List (List BSInt) :=
  bsMat2DZeroAux nCols nRows []

def bsTube2DZero (nRows nCols : Nat) : List (List BSInt) × Nat :=
  (bsMat2DZero nRows nCols, 0)

def bsAddStrict (a b : BSInt) : BSInt :=
  match a with
  | .pos 0 =>
      match b with
      | .pos 0 => .pos 0
      | .neg 0 => .pos 0
      | _ => b
  | .neg 0 =>
      match b with
      | .pos 0 => .pos 0
      | .neg 0 => .pos 0
      | _ => b
  | _ =>
      match b with
      | .pos 0 => a
      | .neg 0 => a
      | _ => bsNorm (bsAdd a b)

def bsVecAddStrict (as0 bs0 : List BSInt) : List BSInt :=
  @List.rec BSInt (fun _ => List BSInt → List BSInt)
    (fun bs => bs)
    (fun a as ih bs =>
      match bs with
      | [] => a :: as
      | b :: bs' =>
          match bsAddStrict a b with
          | .pos n => bsConsStrict (.pos n) (ih bs')
          | .neg n => bsConsStrict (.neg n) (ih bs'))
    as0 bs0

def bsMat2DAdd (A0 B0 : List (List BSInt)) : List (List BSInt) :=
  @List.rec (List BSInt) (fun _ => List (List BSInt) → List (List BSInt))
    (fun B => B)
    (fun r rs ih B =>
      match B with
      | [] => r :: rs
      | s :: ss =>
          match bsVecAddStrict r s with
          | [] => bsConsStrict [] (ih ss)
          | h :: tl => bsConsStrict (h :: tl) (ih ss))
    A0 B0

def bsTube2DAdd (A B : List (List BSInt) × Nat) : List (List BSInt) × Nat :=
  match A, B with
  | (MA, eA), (MB, eB) =>
      match bsMat2DAdd MA MB, bsForceNatOpt (Nat.add eA eB) with
      | [], some e => ([], e)
      | h :: tl, some e => (h :: tl, e)
      | _, none => ([], 0)

def bsMat2DEntCount (rs0 : List (List BSInt)) (acc0 : Nat) : Nat :=
  @List.rec (List BSInt) (fun _ => Nat → Nat)
    (fun acc => acc)
    (fun r _ ih acc => ih (Nat.add acc r.length))
    rs0 acc0

def bsMat2DScaleDivAux (num : BSInt) (den : Nat) (rs0 : List (List BSInt)) : List (List BSInt) :=
  @List.rec (List BSInt) (fun _ => List (List BSInt))
    []
    (fun r _ ih =>
      match bsNormList (bsDivList num den r) with
      | [] => bsConsStrict [] ih
      | h :: tl => bsConsStrict (h :: tl) ih)
    rs0

def bsTube2DScaleDiv (num : BSInt) (den : Nat) (T : List (List BSInt) × Nat) :
    List (List BSInt) × Nat :=
  match T with
  | (M, e) =>
      let MOut := bsMat2DScaleDivAux num den M
      let nEnt := bsMat2DEntCount M 0
      let eOut := Nat.add (bsCeilDiv (Nat.mul (bsMag num) e) den) nEnt
      match MOut, bsForceNatOpt eOut with
      | [], some ef => ([], ef)
      | h :: tl, some ef => (h :: tl, ef)
      | _, none => ([], 0)

def bsPeelHeads (rs0 : List (List BSInt)) (accH0 : List BSInt) (accT0 : List (List BSInt)) :
    List BSInt × List (List BSInt) :=
  @List.rec (List BSInt) (fun _ => List BSInt → List (List BSInt) → List BSInt × List (List BSInt))
    (fun accH accT => (bsRevPlain accH [], bsRevPlain accT []))
    (fun r _ ih accH accT =>
      match r with
      | [] => ih (.pos 0 :: accH) ([] :: accT)
      | x :: xs => ih (x :: accH) (xs :: accT))
    rs0 accH0 accT0

def bsMat2DTransposeLoop (k0 : Nat) (M0 acc0 : List (List BSInt)) : List (List BSInt) :=
  @Nat.rec (fun _ => List (List BSInt) → List (List BSInt) → List (List BSInt))
    (fun _ acc => bsRevPlain acc [])
    (fun _ ih M acc =>
      match bsPeelHeads M [] [] with
      | (col, tails) => ih tails (col :: acc))
    k0 M0 acc0

def bsMat2DTranspose (nRows nCols : Nat) (M : List (List BSInt)) : List (List BSInt) :=
  let Mpad := bsAppendPlain (bsListTake nRows M)
                            (bsMat2DZero (Nat.sub nRows (Nat.min nRows M.length)) 0)
  bsMat2DTransposeLoop nCols Mpad []

def bsScaleDivRowStrict (shNat : Nat) (xi : BSInt) (cy0 : List BSInt) : List BSInt × Nat :=
  @List.rec BSInt (fun _ => List BSInt × Nat)
    ([], 0)
    (fun y _ ih =>
      match ih with
      | (restRow, remAcc) =>
          match y with
          | .pos 0 => (.pos 0 :: restRow, remAcc)
          | .neg 0 => (.pos 0 :: restRow, remAcc)
          | _ =>
              match bsMul xi y with
              | .pos a =>
                  let q := Nat.div a shNat
                  let r := Nat.mod a shNat
                  match bsMkPos q, bsForceNatOpt (Nat.add r remAcc) with
                  | .pos v, some rem' => (.pos v :: restRow, rem')
                  | v, _ => (v :: restRow, 0)
              | .neg a =>
                  match Nat.beq a 0 with
                  | true => (.pos 0 :: restRow, remAcc)
                  | false =>
                      let q := Nat.div (Nat.sub (Nat.add a shNat) 1) shNat
                      let r := Nat.sub (Nat.mul q shNat) a
                      match bsMkNeg q, bsForceNatOpt (Nat.add r remAcc) with
                      | .neg v, some rem' => (.neg v :: restRow, rem')
                      | v, _ => (v :: restRow, 0))
    cy0

def bsOuterRowsStrict (shNat : Nat) (zRow : List BSInt) (cy : List BSInt) (xs0 : List BSInt) :
    List (List BSInt) × Nat :=
  @List.rec BSInt (fun _ => List (List BSInt) × Nat)
    ([], 0)
    (fun xi _ ih =>
      match ih with
      | (restM, remAcc) =>
          match bsIsZero xi with
          | true => (zRow :: restM, remAcc)
          | false =>
              match bsScaleDivRowStrict shNat xi cy with
              | (rLo, remRow) =>
                  match bsForceNatOpt (Nat.add remRow remAcc) with
                  | some rem' => (rLo :: restM, rem')
                  | none => (rLo :: restM, 0))
    xs0

def bsTube2DOuterRect (nRows nCols : Nat) (txIn tyIn : List BSInt × Nat) : List (List BSInt) × Nat :=
  match bsTubeTrunc nRows txIn, bsTubeTrunc nCols tyIn with
  | (tx0, ex), (ty0, ey) =>
      let cx := bsNormList (bsPadTake nRows tx0)
      let cy := bsNormList (bsPadTake nCols ty0)
      let zRow := bsMkZeroRow nCols []
      match bsOuterRowsStrict bsP2_88 zRow cy cx with
      | (M, remL1) =>
          let eProd := Nat.add (Nat.mul ex (Nat.add (bsL1 cy) ey)) (Nat.mul (bsL1 cx) ey)
          match bsForceNatOpt (bsCeilDiv (Nat.add eProd remL1) bsP2_88) with
          | some eOut => (M, eOut)
          | none => ([], 0)

def bsTube2DOuter (n : Nat) (txIn tyIn : List BSInt × Nat) : List (List BSInt) × Nat :=
  bsTube2DOuterRect n n txIn tyIn

structure BSRow1P where
  pP  : Nat
  pN  : Nat
  row : List BSInt
  rem : Nat

def bsUnpackRow1Pass (nCols loP0 loN0 rem0 : Nat) : List BSInt × Nat :=
  match @Nat.rec (fun _ => BSRow1P)
    (BSRow1P.mk loP0 loN0 [] rem0)
    (fun _ ih =>
      match ih with
      | BSRow1P.mk pP pN acc rem =>
          match bsForceNatOpt (Nat.div pP bsP2_208), bsForceNatOpt (Nat.mod pP bsP2_208),
                bsForceNatOpt (Nat.div pN bsP2_208), bsForceNatOpt (Nat.mod pN bsP2_208) with
          | some hiP, some vP, some hiN, some vN =>
              match Nat.ble vN vP with
              | true =>
                  let a := Nat.sub vP vN
                  match bsMkPos (Nat.div a bsP2_88),
                        bsForceNatOpt (Nat.add rem (Nat.mod a bsP2_88)) with
                  | .pos q, some rem' => BSRow1P.mk hiP hiN (bsConsStrict (.pos q) acc) rem'
                  | v, _ => BSRow1P.mk hiP hiN (bsConsStrict v acc) 0
              | false =>
                  let a := Nat.sub vN vP
                  let q := Nat.div (Nat.sub (Nat.add a bsP2_88) 1) bsP2_88
                  match bsMkNeg q,
                        bsForceNatOpt (Nat.add rem (Nat.sub (Nat.mul q bsP2_88) a)) with
                  | .pos v, some rem' => BSRow1P.mk hiP hiN (bsConsStrict (.pos v) acc) rem'
                  | .neg v, some rem' => BSRow1P.mk hiP hiN (bsConsStrict (.neg v) acc) rem'
                  | v, _ => BSRow1P.mk hiP hiN (bsConsStrict v acc) 0
          | _, _, _, _ => BSRow1P.mk 0 0 [] 0)
    nCols with
  | BSRow1P.mk _ _ row rem => (bsRevPlain row [], rem)

structure BSUnpRowBlk16St where
  remCols : Nat
  pP      : Nat
  pN      : Nat
  accRev  : List BSInt
  rem     : Nat

def bsUnpackRowBlock16 (b16 nCols loP0 loN0 rem0 : Nat) : List BSInt × Nat :=
  if Nat.ble nCols 16 then
    bsUnpackRow1Pass nCols loP0 loN0 rem0
  else
    let nBlk := bsCeilDiv nCols 16
    match @Nat.rec (fun _ => BSUnpRowBlk16St)
      (BSUnpRowBlk16St.mk nCols loP0 loN0 [] rem0)
      (fun _ ih =>
        match ih with
        | BSUnpRowBlk16St.mk remCols pP pN accRev rem =>
            match Nat.beq remCols 0 with
            | true => BSUnpRowBlk16St.mk 0 0 0 accRev rem
            | false =>
                let take := if Nat.ble remCols 16 then remCols else 16
                match bsForceNatOpt (Nat.sub remCols take),
                      bsForceNatOpt (Nat.div pP b16), bsForceNatOpt (Nat.mod pP b16),
                      bsForceNatOpt (Nat.div pN b16), bsForceNatOpt (Nat.mod pN b16) with
                | some remCols', some hiP, some cLoP, some hiN, some cLoN =>
                    match bsUnpackRow1Pass take cLoP cLoN rem with
                    | (chunk, remF) =>
                        BSUnpRowBlk16St.mk remCols' hiP hiN (bsRevStrict chunk accRev) remF
                | _, _, _, _, _ => BSUnpRowBlk16St.mk 0 0 0 [] 0)
      nBlk with
    | BSUnpRowBlk16St.mk _ _ _ accRev rem => (bsRevPlain accRev [], rem)

structure BSOuter1DItem where
  tx : List BSInt
  yP : Nat
  yN : Nat

structure BSOuter1DPrep where
  items : List BSOuter1DItem
  sCap  : Nat
  eP    : Nat

def bsOuterPeelRow (items0 : List BSOuter1DItem) (loP0 loN0 salt0 : Nat) :
    List BSOuter1DItem × Nat × Nat :=
  @List.rec BSOuter1DItem
    (fun _ => List BSOuter1DItem → Nat → Nat → Nat → List BSOuter1DItem × Nat × Nat)
    (fun accItems loP loN _ => (bsRevPlain accItems [], loP, loN))
    (fun item _ ih accItems loP loN salt =>
      match item with
      | BSOuter1DItem.mk tx yP yN =>
          match tx with
          | [] => ih (bsConsStrict (BSOuter1DItem.mk [] yP yN) accItems) loP loN salt
          | xi :: txRest =>
              let nextItem := BSOuter1DItem.mk txRest yP yN
              match xi with
              | .pos m =>
                  match Nat.beq m 0 with
                  | true => ih (bsConsStrict nextItem accItems) loP loN salt
                  | false =>
                      match bsForceNatOpt (bsMulAddSalted loP m yP salt),
                            bsForceNatOpt (bsMulAddSalted loN m yN salt),
                            bsForceNatOpt (bsNextSalt salt) with
                      | some loP1, some loN1, some salt1 =>
                          ih (bsConsStrict nextItem accItems) loP1 loN1 salt1
                      | _, _, _ => ([], 0, 0)
              | .neg m =>
                  match Nat.beq m 0 with
                  | true => ih (bsConsStrict nextItem accItems) loP loN salt
                  | false =>
                      match bsForceNatOpt (bsMulAddSalted loP m yN salt),
                            bsForceNatOpt (bsMulAddSalted loN m yP salt),
                            bsForceNatOpt (bsNextSalt salt) with
                      | some loP1, some loN1, some salt1 =>
                          ih (bsConsStrict nextItem accItems) loP1 loN1 salt1
                      | _, _, _ => ([], 0, 0))
    items0 [] loP0 loN0 salt0

structure BSOuterRowsSt where
  items : List BSOuter1DItem
  accM  : List (List BSInt)
  rem   : Nat

def bsOuterSum2DFallback (nRows nCols : Nat)
    (pairs0 : List ((List BSInt × Nat) × (List BSInt × Nat))) : List (List BSInt) × Nat :=
  bsFoldl2D (fun acc (tx, ty) => bsTube2DAdd acc (bsTube2DOuterRect nRows nCols tx ty))
    (bsTube2DZero nRows nCols) pairs0

/-- Fast 1D row-packed mixed-radix 2D outer-product sum `∑_k tx_k ⊗ ty_k * 2^{-88}` (`≤ 2 KB` lanes). -/
def bsOuterSum2D (nRows nCols : Nat)
    (pairs0 : List ((List BSInt × Nat) × (List BSInt × Nat))) : List (List BSInt) × Nat :=
  match pairs0 with
  | [] => bsTube2DZero nRows nCols
  | _ :: _ =>
      let prep := @List.rec ((List BSInt × Nat) × (List BSInt × Nat))
        (fun _ => BSOuter1DPrep)
        (BSOuter1DPrep.mk [] 0 0)
        (fun p _ ih =>
          match ih with
          | BSOuter1DPrep.mk items sCap eP =>
              match bsTubeTrunc nRows p.1, bsTubeTrunc nCols p.2 with
              | (tx0, ex), (ty0, ey) =>
                  let tx := bsNormList (bsPadTake nRows tx0)
                  let ty := bsNormList (bsPadTake nCols ty0)
                  match bsSplitPosNegRev ty with
                  | (ryP, ryN, syP, syN) =>
                      let lx := bsL1 tx
                      let ly := Nat.add syP syN
                      let eAdd := Nat.add (Nat.mul ex (Nat.add ly ey)) (Nat.mul lx ey)
                      let yP0 := bsPack1DPure bsP2_208 ryP 0
                      let yN0 := bsPack1DPure bsP2_208 ryN 0
                      let d := bsPickDeltaMod4 yP0 yN0
                      let sAdd := Nat.add (Nat.mul lx (Nat.add ly d)) 1073741790
                      match bsForceNatOpt (Nat.add yP0 d),
                            bsForceNatOpt (Nat.add yN0 d),
                            bsForceNatOpt (Nat.add sCap sAdd),
                            bsForceNatOpt (Nat.add eP eAdd) with
                      | some yP, some yN, some sCap1, some eP1 =>
                          BSOuter1DPrep.mk (bsConsStrict (BSOuter1DItem.mk tx yP yN) items) sCap1 eP1
                      | _, _, _, _ => BSOuter1DPrep.mk [] bsP2_208 0)
        pairs0
      match prep with
      | BSOuter1DPrep.mk items sCap eProd =>
          if Nat.blt sCap bsP2_208 then
            fOptBind (bsForceNatOpt (Nat.pow bsP2_208 16)) (bsOuterSum2DFallback nRows nCols pairs0) fun b16 =>
            fOptBind (bsForceNatOpt (bsMkSaltUnit bsP2_208 nCols)) (bsOuterSum2DFallback nRows nCols pairs0) fun saltRow =>
            let canSalt := Nat.blt (Nat.add sCap bsP2_64) bsP2_208
            let seedBase := bsMixSeed sCap eProd
            match @Nat.rec (fun _ => BSOuterRowsSt)
              (BSOuterRowsSt.mk items [] 0)
              (fun rIdx ih =>
                match ih with
                | BSOuterRowsSt.mk curItems accM rem =>
                    let rSeed := bsMixSeed (Nat.add rIdx 1) (Nat.add seedBase 1)
                    let initMask := if canSalt then Nat.mul rSeed saltRow else 0
                    match bsForceNatOpt initMask with
                    | some maskF =>
                        match bsOuterPeelRow curItems maskF maskF rSeed with
                        | (nextItems, loP, loN) =>
                            match bsUnpackRowBlock16 b16 nCols loP loN rem with
                            | ([], remF) => BSOuterRowsSt.mk nextItems (bsConsStrict [] accM) remF
                            | (h :: tl, remF) => BSOuterRowsSt.mk nextItems (bsConsStrict (h :: tl) accM) remF
                    | none => BSOuterRowsSt.mk [] [] 0)
              nRows with
            | BSOuterRowsSt.mk _ accM remL1 =>
                match bsForceNatOpt (bsCeilDiv (Nat.add eProd remL1) bsP2_88) with
                | some eOut => (bsRevPlain accM [], eOut)
                | none => bsOuterSum2DFallback nRows nCols pairs0
          else
            bsOuterSum2DFallback nRows nCols pairs0

def bsPushPair1D (tx ty : List BSInt × Nat)
    (acc : List ((List BSInt × Nat) × (List BSInt × Nat))) :
    List ((List BSInt × Nat) × (List BSInt × Nat)) :=
  match bsForceTube1DOpt tx, bsForceTube1DOpt ty with
  | some txF, some tyF => bsConsStrict (txF, tyF) acc
  | _, _ => acc

def bsRestrictYRowsFast (ctxOpt : Option BSAffFastCtx) (pB pA : BSInt) (q rKeep cKeep i0 : Nat)
    (rs0 accM0 : List (List BSInt)) (eAdd0 : Nat) : List (List BSInt) × Nat :=
  @List.rec (List BSInt) (fun _ => Nat → List (List BSInt) → Nat → List (List BSInt) × Nat)
    (fun _ accM eAdd =>
      let padRows := bsMat2DZero (Nat.sub rKeep (Nat.min rKeep accM.length)) cKeep
      (bsRevPlain accM padRows, eAdd))
    (fun row _ ih i accM eAdd =>
      match Nat.blt i rKeep with
      | true =>
          match bsApplyAffFast ctxOpt pB pA q row 0 with
          | (rAff, eAff) =>
              match bsTubeTrunc cKeep (rAff, eAff) with
              | (rTr, eTr) =>
                  let rRow := bsNormList (bsPadTake cKeep rTr)
                  ih (Nat.add i 1) (rRow :: accM) (Nat.add eAdd eTr)
      | false =>
          ih (Nat.add i 1) accM (Nat.add eAdd (bsL1 row)))
    rs0 i0 accM0 eAdd0

def bsRestrictYRectFast (ctxOpt : Option BSAffFastCtx) (pB pA : BSInt) (q rKeep cKeep : Nat)
    (T : List (List BSInt) × Nat) : List (List BSInt) × Nat :=
  match T with
  | (M, eps) =>
      match bsRestrictYRowsFast ctxOpt pB pA q rKeep cKeep 0 M [] 0 with
      | (MOut, eAdd) =>
          fOptBind (bsForceTube2DOpt (MOut, Nat.add eps eAdd)) ([], 0) fun r => r

def bsRestrictXRectFast (ctxOpt : Option BSAffFastCtx) (pB pA : BSInt) (q rIn cIn rKeep cKeep : Nat)
    (T : List (List BSInt) × Nat) : List (List BSInt) × Nat :=
  match T with
  | (M, eps) =>
      let Mt := bsNormMat (bsMat2DTranspose rIn cIn M)
      match bsRestrictYRectFast ctxOpt pB pA q cKeep rKeep (Mt, eps) with
      | (Mr, er) =>
          fOptBind (bsForceTube2DOpt (bsMat2DTranspose cKeep rKeep Mr, er)) ([], 0) fun r => r

/-! ### Row-Packed 2D Half-Sum (`BSHalfSumCtx` + Fast 1-Shot Packed Clenshaw) -/

def bsTruncHalfSumDirect (rKeep cKeep scNat i0 : Nat)
    (rs0 accM0 : List (List BSInt)) (remL10 : Nat) : List (List BSInt) × Nat :=
  @List.rec (List BSInt) (fun _ => Nat → List (List BSInt) → Nat → List (List BSInt) × Nat)
    (fun _ accM remL1 =>
      let padRows := bsMat2DZero (Nat.sub rKeep (Nat.min rKeep accM.length)) cKeep
      (bsRevPlain accM padRows, remL1))
    (fun rowHi _ ih i accM remL1 =>
      let i1 := Nat.add i 1
      match Nat.ble rKeep i with
      | false =>
          match bsTakeDivTailL1Gen scNat cKeep rowHi [] 0 with
          | (rowLoRaw, remRow) =>
              let rowLo := bsPadTake cKeep rowLoRaw
              ih i1 (rowLo :: accM) (Nat.add remL1 remRow)
      | true =>
          ih i1 accM (Nat.add remL1 (bsL1 rowHi)))
    rs0 i0 accM0 remL10

def bsHS2XStep (xs0 : List (Nat × Nat)) (prev0 : Nat × Nat) (acc0 : List (Nat × Nat)) : List (Nat × Nat) :=
  @List.rec (Nat × Nat) (fun _ => (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat))
    (fun prev acc => bsRevPlain (prev :: acc) [])
    (fun cur rest ih prev acc =>
      match rest with
      | [] => bsRevPlain (cur :: prev :: acc) []
      | nxt :: _ => ih cur ((Nat.add prev.1 nxt.1, Nat.add prev.2 nxt.2) :: acc))
    xs0 prev0 acc0

def bsHSMul2XPacked (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  match xs with
  | [] => []
  | [p0] => [(0, 0), (Nat.mul 2 p0.1, Nat.mul 2 p0.2)]
  | p0 :: p1 :: rest =>
      match rest with
      | [] => [(p1.1, p1.2), (Nat.mul 2 p0.1, Nat.mul 2 p0.2), (p1.1, p1.2)]
      | p2 :: _ =>
          p1 :: bsHS2XStep rest p1 [(Nat.add (Nat.mul 2 p0.1) p2.1, Nat.add (Nat.mul 2 p0.2) p2.2)]

def bsHSNextTk (limY : Nat) (lX0 lY0 l00 acc0 : List (Nat × Nat)) : List (Nat × Nat) :=
  @List.rec (Nat × Nat) (fun _ => List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat))
    (fun _ _ acc => bsRevPlain acc [])
    (fun x _ ih lY l0 acc =>
      match lY, l0 with
      | y :: ys, [] =>
          ih ys [] ((Nat.add x.1 (bsMul2ZPacked limY y.1),
                     Nat.add x.2 (bsMul2ZPacked limY y.2)) :: acc)
      | y :: ys, z :: zs =>
          ih ys zs ((Nat.add (Nat.add x.1 (bsMul2ZPacked limY y.1)) (Nat.mul 4 z.2),
                     Nat.add (Nat.add x.2 (bsMul2ZPacked limY y.2)) (Nat.mul 4 z.1)) :: acc)
      | [], [] =>
          ih [] [] (x :: acc)
      | [], z :: zs =>
          ih [] zs ((Nat.add x.1 (Nat.mul 4 z.2),
                     Nat.add x.2 (Nat.mul 4 z.1)) :: acc))
    lX0 lY0 l00 acc0

def bsHSAddConstRow0 (c : BSInt) (p2 : Nat) (rows : List (Nat × Nat)) : List (Nat × Nat) :=
  match c with
  | .pos m =>
      match Nat.beq m 0 with
      | true => rows
      | false =>
          let v := Nat.mul m p2
          match rows with
          | [] => [(v, 0)]
          | (p, n) :: rs => (Nat.add p v, n) :: rs
  | .neg m =>
      match Nat.beq m 0 with
      | true => rows
      | false =>
          let v := Nat.mul m p2
          match rows with
          | [] => [(0, v)]
          | (p, n) :: rs => (p, Nat.add n v) :: rs

def bsHSClenshawLoop (limY : Nat) (revRest0 : List BSInt)
    (p20 : Nat) (b10 b20 : List (Nat × Nat)) (s10 s20 : Nat) :
    List (Nat × Nat) × List (Nat × Nat) × Nat × Nat × Nat :=
  @List.rec BSInt (fun _ => Nat → List (Nat × Nat) → List (Nat × Nat) → Nat → Nat →
                            List (Nat × Nat) × List (Nat × Nat) × Nat × Nat × Nat)
    (fun p2 b1 b2 s1 s2 => (b1, b2, p2, s1, s2))
    (fun ck _ ih p2 b1 b2 s1 s2 =>
      let bk0 := bsHSNextTk limY (bsHSMul2XPacked b1) b1 b2 []
      let bk := bsNormPairList (bsHSAddConstRow0 ck p2 bk0)
      let sk := Nat.add (Nat.mul (bsMag ck) p2) (Nat.add (Nat.mul 4 s1) (Nat.mul 4 s2))
      ih (Nat.mul 2 p2) bk b1 sk s1)
    revRest0 p20 b10 b20 s10 s20

def bsHSUnpackRowsFast (splitY : BSSplit208) (canSalt : Bool) (seedBase nRowsHi i0 : Nat)
    (rows0 : List (Nat × Nat)) (acc0 : List (List BSInt)) : List (List BSInt) :=
  @List.rec (Nat × Nat) (fun _ => Nat → List (List BSInt) → List (List BSInt))
    (fun _ acc => bsRevPlain acc [])
    (fun r _ ih i acc =>
      let rowLen := Nat.sub nRowsHi i
      let rSeed := bsMixSeed (Nat.add r.1 (Nat.add i 1)) (Nat.add r.2 seedBase)
      let rowHi := bsUnpackPowSalted splitY canSalt rSeed rowLen r.1 r.2
      ih (Nat.add i 1) (rowHi :: acc))
    rows0 i0 acc0

/-- Fast 1-shot row-packed Clenshaw 2D half-sum (`~6s` for `L = 128`, bit-for-bit exact). -/
def bsApplyHalfSum1Shot (bBitsY nInMax rKeep cKeep : Nat) (t2aIn : List BSInt × Nat) :
    List (List BSInt) × Nat :=
  match bsTubeTrunc nInMax t2aIn with
  | ([], eps) => (bsMat2DZero rKeep cKeep, eps)
  | ([c0], eps) =>
      match bsTruncHalfSumDirect rKeep cKeep 1 0 [[c0]] [] 0 with
      | (MOut, remL1) =>
          fOptBind (bsForceTube2DOpt (MOut, Nat.add eps remL1)) ([], 0) fun r => r
  | (c0 :: rest, eps) =>
      fOptBind (bsForceNatOpt (bsFastPow2 bBitsY)) ([], 0) fun limY =>
      fOptBind (bsMkSplitPowOpt limY) ([], 0) fun sp =>
      let L := Nat.add rest.length 1
      match bsHSClenshawLoop limY (bsRevPlain rest []) 1 [] [] 0 0 with
      | (b1, b2, p2L1, s1, s2) =>
          let b2Double := @List.rec (Nat × Nat) (fun _ => List (Nat × Nat)) []
                            (fun z _ ih => (Nat.mul 2 z.1, Nat.mul 2 z.2) :: ih) b2
          let twoMHiP := bsNormPairList (bsHSAddConstRow0 c0 (Nat.mul 2 p2L1)
                           (bsHSNextTk limY (bsHSMul2XPacked b1) b1 b2Double []))
          let sTot := Nat.add (Nat.mul (bsMag c0) (Nat.mul 2 p2L1))
                              (Nat.add (Nat.mul 4 s1) (Nat.mul 8 s2))
          if Nat.blt sTot limY then
            let twoSc := Nat.mul 2 p2L1
            let canSalt := Nat.blt (Nat.add sTot bsP2_64) limY
            let seedBase := bsMixSeed sTot eps
            let twoMHi := bsHSUnpackRowsFast sp canSalt seedBase L 0 twoMHiP []
            match bsTruncHalfSumDirect rKeep cKeep twoSc 0 twoMHi [] 0 with
            | (MOut, remL1) =>
                fOptBind (bsForceTube2DOpt (MOut, Nat.add eps (bsCeilDiv remL1 twoSc))) ([], 0) fun r => r
          else ([], 0)

def bsHSAddScaledRows (sc : BSInt) (fuel0 : Nat)
    (lA0 lT0 acc0 : List (Nat × Nat)) : List (Nat × Nat) :=
  @Nat.rec (fun _ => List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat))
    (fun _ _ acc => bsRevPlain acc [])
    (fun _ ih lA lT acc =>
      match lA, lT with
      | [], [] => bsRevPlain acc []
      | (ap, an) :: as, [] => ih as [] ((ap, an) :: acc)
      | [], (tp, tn) :: ts =>
          match bsScaleBSIntPacked sc tp tn with
          | (dp, dn) => ih [] ts ((dp, dn) :: acc)
      | (ap, an) :: as, (tp, tn) :: ts =>
          match bsScaleBSIntPacked sc tp tn with
          | (dp, dn) => ih as ts ((Nat.add ap dp, Nat.add an dn) :: acc))
    fuel0 lA0 lT0 acc0

def bsBuildHSBasisAux (limY k0 : Nat) (tk0 : List (Nat × Nat)) (sk0 : Nat)
    (tk10 : List (Nat × Nat)) (sk10 : Nat) (acc0 : List (List (Nat × Nat) × Nat)) :
    List (List (Nat × Nat) × Nat) :=
  @Nat.rec (fun _ => List (Nat × Nat) → Nat → List (Nat × Nat) → Nat → List (List (Nat × Nat) × Nat) → List (List (Nat × Nat) × Nat))
    (fun _ _ _ _ acc => bsRevPlain acc [])
    (fun _ ih tk sk tk1 sk1 acc =>
      let tk2 := bsNormPairList (bsHSNextTk limY (bsHSMul2XPacked tk1) tk1 tk [])
      match bsForceNatOpt (Nat.add (Nat.mul 4 sk1) (Nat.mul 4 sk)) with
      | some sk2 => ih tk1 sk1 tk2 sk2 ((tk2, sk2) :: acc)
      | none => [])
    k0 tk0 sk0 tk10 sk10 acc0

structure BSHalfSumCtx where
  nMax   : Nat
  limY   : Nat
  splitY : BSSplit208
  fuelR  : Nat
  basis  : List (List (Nat × Nat) × Nat)

def bsMkHalfSumCtxOpt (bBitsY nMax : Nat) : Option BSHalfSumCtx :=
  fOptBind (bsForceNatOpt (bsFastPow2 bBitsY)) none fun limY =>
  fOptBind (bsMkSplitPowOpt limY) none fun splitY =>
  let fuelR := Nat.add nMax 4
  let tk0 : List (Nat × Nat) := [(1, 0)]
  let tk1 : List (Nat × Nat) := [(limY, 0), (1, 0)]
  let basis :=
    if Nat.beq nMax 0 then []
    else if Nat.beq nMax 1 then [(tk0, 1)]
    else bsBuildHSBasisAux limY (Nat.sub nMax 2) tk0 1 tk1 1 [(tk1, 1), (tk0, 1)]
  match basis with
  | [] =>
      if Nat.beq nMax 0 then
        some { nMax := nMax, limY := limY, splitY := splitY, fuelR := fuelR, basis := [] }
      else none
  | h :: tl =>
      some { nMax := nMax, limY := limY, splitY := splitY, fuelR := fuelR, basis := h :: tl }

def bsHSAccumBasisChecked (fuelR : Nat) (cs0 : List BSInt)
    (tks0 : List (List (Nat × Nat) × Nat)) (acc0 : List (Nat × Nat)) (sAcc0 : Nat) :
    List (Nat × Nat) × Nat :=
  @List.rec BSInt (fun _ => List (List (Nat × Nat) × Nat) → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat)
    (fun _ acc sAcc => (acc, sAcc))
    (fun c cs ih tks acc sAcc =>
      match tks with
      | [] => (acc, sAcc)
      | (tk, sk) :: tks' =>
          match bsIsZero c with
          | true => ih tks' acc sAcc
          | false =>
              let sc := bsNorm (bsMul c (.pos (bsFastPow2 cs.length)))
              let sAcc' := Nat.add sAcc (Nat.mul (bsMag sc) sk)
              let acc' := bsNormPairList (bsHSAddScaledRows sc fuelR acc tk [])
              ih tks' acc' sAcc')
    cs0 tks0 acc0 sAcc0

def bsApplyHalfSumFast (hsCtxOpt : Option BSHalfSumCtx) (nInMax rKeep cKeep : Nat)
    (t2aIn : List BSInt × Nat) : List (List BSInt) × Nat :=
  match bsTubeTrunc nInMax t2aIn with
  | ([], eps) => (bsMat2DZero rKeep cKeep, eps)
  | (c0 :: rest, eps) =>
      let L := Nat.add rest.length 1
      match hsCtxOpt with
      | none => bsApplyHalfSum1Shot 577 nInMax rKeep cKeep (c0 :: rest, eps)
      | some hsCtx =>
          if Nat.ble L hsCtx.nMax then
            match bsHSAccumBasisChecked hsCtx.fuelR (c0 :: rest) hsCtx.basis [] 0 with
            | (packedRows, sAcc) =>
                if Nat.blt sAcc hsCtx.limY then
                  let scNat := bsFastPow2 rest.length
                  let canSalt := Nat.blt (Nat.add sAcc bsP2_64) hsCtx.limY
                  let seedBase := bsMixSeed sAcc eps
                  let MHi := bsHSUnpackRowsFast hsCtx.splitY canSalt seedBase L 0 packedRows []
                  match bsTruncHalfSumDirect rKeep cKeep scNat 0 MHi [] 0 with
                  | (MOut, remL1) =>
                      fOptBind (bsForceTube2DOpt (MOut, Nat.add eps (bsCeilDiv remL1 scNat))) ([], 0) fun r => r
                else
                  bsApplyHalfSum1Shot 577 nInMax rKeep cKeep (c0 :: rest, eps)
          else
            bsApplyHalfSum1Shot 577 nInMax rKeep cKeep (c0 :: rest, eps)

/-! ## Section 4: Zero-CPS Factorial-Pre-Multiplied Monomial Convolution (`BSMonomFastCtx`) -/

structure BSMonomFastCtx where
  nIn         : Nat
  limC        : Nat
  limM        : Nat
  splitC      : BSSplit208
  splitM      : BSSplit208
  t2mFactCols : List (Nat × Nat × Nat × Nat)
  dens        : List Nat
  m2tRows     : List (Nat × Nat × Nat)

def bsT2MonStepMag (fuel0 : Nat) (l10 l20 : List Nat) (prevShift40 : Nat) : List Nat :=
  @Nat.rec (fun _ => List Nat → List Nat → Nat → List Nat)
    (fun _ _ _ => [])
    (fun _ ih l1 l2 prevShift4 =>
      match l1, l2 with
      | [], [] => if Nat.beq prevShift4 0 then [] else [prevShift4]
      | c :: cs, [] =>
          Nat.add prevShift4 (Nat.mul 2 c) :: ih cs [] (Nat.mul 4 c)
      | [], p :: ps =>
          Nat.sub prevShift4 p :: ih [] ps 0
      | c :: cs, p :: ps =>
          Nat.sub (Nat.add prevShift4 (Nat.mul 2 c)) p :: ih cs ps (Nat.mul 4 c))
    fuel0 l10 l20 prevShift40

def bsPackT2MFactCol (rMod2 : Nat) (mags0 fs0 : List Nat) (aMod20 : Nat)
    (revP0 revN0 : List Nat) (sP0 sN0 : Nat) : List Nat × List Nat × Nat × Nat :=
  @List.rec Nat (fun _ => List Nat → Nat → List Nat → List Nat → Nat → Nat → List Nat × List Nat × Nat × Nat)
    (fun _ _ revP revN sP sN => (revP, revN, sP, sN))
    (fun mag _ ih fs aMod2 revP revN sP sN =>
      match fs with
      | [] => (revP, revN, sP, sN)
      | f :: fs' =>
          let vf := Nat.mul mag f
          let nextAMod2 := Nat.sub 1 aMod2
          match Nat.beq rMod2 aMod2 with
          | true => ih fs' nextAMod2 (vf :: revP) (0 :: revN) (Nat.add sP vf) sN
          | false => ih fs' nextAMod2 (0 :: revP) (vf :: revN) sP (Nat.add sN vf))
    mags0 fs0 aMod20 revP0 revN0 sP0 sN0

def bsBuildT2MFactColsAux (limC : Nat) (facts : List Nat)
    (fuel0 r0 : Nat) (mPrev0 mCur0 : List Nat) (acc0 : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) :=
  @Nat.rec (fun _ => Nat → List Nat → List Nat → List (Nat × Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat))
    (fun _ _ _ acc => bsRevPlain acc [])
    (fun _ ih r mPrev mCur acc =>
      let magsRaw :=
        if Nat.beq r 0 then [1]
        else if Nat.beq r 1 then [1, 2]
        else bsT2MonStepMag (Nat.add r 2) mCur mPrev 0
      let mags := bsNormNatList magsRaw
      match bsPackT2MFactCol (Nat.mod r 2) mags facts 0 [] [] 0 0 with
      | (revP, revN, sP, sN) =>
          let pPRaw := bsPack1DPure limC revP 0
          let pNRaw := bsPack1DPure limC revN 0
          let d := bsPickDeltaMod4 pPRaw pNRaw
          match bsForceNatOpt (Nat.add pPRaw d),
                bsForceNatOpt (Nat.add pNRaw d),
                bsForceNatOpt (Nat.add sP d),
                bsForceNatOpt (Nat.add sN d) with
          | some pP, some pN, some sPF, some sNF =>
              let ge2 := Nat.ble 2 r
              ih (Nat.add r 1) (if ge2 then mCur else mPrev) (if ge2 then mags else mCur)
                 ((pP, pN, sPF, sNF) :: acc)
          | _, _, _, _ => [])
    fuel0 r0 mPrev0 mCur0 acc0

def bsBuildFactsAux (fuel0 k0 cur0 : Nat) (acc0 : List Nat) : List Nat :=
  @Nat.rec (fun _ => Nat → Nat → List Nat → List Nat)
    (fun _ _ acc => bsRevPlain acc [])
    (fun _ ih k cur acc =>
      match bsForceNatOpt (Nat.mul cur (Nat.add k 1)) with
      | some nxt => ih (Nat.add k 1) nxt (cur :: acc)
      | none => [])
    fuel0 k0 cur0 acc0

def bsBuildDensAux (fuel0 m0 factM0 : Nat) (acc0 : List Nat) : List Nat :=
  @Nat.rec (fun _ => Nat → Nat → List Nat → List Nat)
    (fun _ _ acc => bsRevPlain acc [])
    (fun _ ih m factM acc =>
      match bsForceNatOpt (Nat.mul 125 factM), bsForceNatOpt (Nat.mul factM (Nat.add m 1)) with
      | some den, some factNxt => ih (Nat.add m 1) factNxt (den :: acc)
      | _, _ => [])
    fuel0 m0 factM0 acc0

def bsBuildM2TRowsGMPAux (limM bmPlus2 mMax rowL1 fuel0 m0 vPrev0 : Nat)
    (acc0 : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  @Nat.rec (fun _ => Nat → Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat))
    (fun _ _ acc => bsRevPlain acc [])
    (fun _ ih m vPrev acc =>
      let c0 := Nat.mod vPrev limM
      let vRaw := Nat.add (Nat.add (Nat.mul bmPlus2 vPrev) (Nat.div vPrev limM))
                          (Nat.mul c0 limM)
      match bsForceNatOpt vRaw with
      | some vCur =>
          let shPow := bsFastPow2 (Nat.mul 2 (Nat.sub mMax m))
          let rowSalt := Nat.add (Nat.mul 2 m) 1
          match bsForceNatOpt (Nat.add (Nat.mul vCur shPow) rowSalt),
                bsForceNatOpt rowSalt,
                bsForceNatOpt (Nat.add rowL1 rowSalt) with
          | some rowPacked, some rSaltF, some rL1F =>
              ih (Nat.add m 1) vCur ((rowPacked, rSaltF, rL1F) :: acc)
          | _, _, _ => []
      | none => [])
    fuel0 m0 vPrev0 acc0

def bsMkMonomFastCtxOpt (nIn bC bM : Nat) : Option BSMonomFastCtx :=
  fOptBind (bsForceNatOpt (bsFastPow2 bC)) none fun limC =>
  fOptBind (bsForceNatOpt (bsFastPow2 bM)) none fun limM =>
  fOptBind (bsMkSplitPowOpt limC) none fun splitC =>
  fOptBind (bsMkSplitPowOpt limM) none fun splitM =>
  let facts := bsBuildFactsAux nIn 0 1 []
  let t2mFactCols := bsBuildT2MFactColsAux limC facts nIn 0 [1] [1, 2] []
  let mMax := Nat.sub (Nat.mul 2 nIn) 1
  fOptBind (bsForceNatOpt (bsFastPow2 (Nat.mul 2 mMax))) none fun rowL1 =>
  let m2tRows := bsBuildM2TRowsGMPAux limM (Nat.add limM 2) mMax rowL1 mMax 1 1 []
  let dens := bsBuildDensAux mMax 1 1 []
  match t2mFactCols, m2tRows, dens with
  | c :: cs, r :: rs, d :: ds =>
      some { nIn := nIn, limC := limC, limM := limM, splitC := splitC, splitM := splitM,
             t2mFactCols := c :: cs, dens := d :: ds, m2tRows := r :: rs }
  | _, _, _ => none

structure BSMonomPM where
  nIn  : Nat
  eJ   : Nat
  l1J  : Nat
  okJ  : Bool
  jP   : Nat
  jN   : Nat
  sJP  : Nat
  sJN  : Nat

def bsMkMonomPMFastOpt (ctx : BSMonomFastCtx) (tJ : List BSInt × Nat) : Option BSMonomPM :=
  match ctx with
  | { nIn, limC, t2mFactCols, .. } =>
      match bsTubeTrunc nIn tJ with
      | (j88, eJRaw) =>
          fOptBind (bsForceNatOpt nIn) none fun nInF =>
          fOptBind (bsForceNatOpt eJRaw) none fun eJF =>
          fOptBind (bsForceNatOpt (bsCeilDiv (Nat.mul 132 (Nat.add (bsL1 j88) eJF)) 125)) none fun l1JF =>
          match bsAccumPacked j88 t2mFactCols 0 0 0 0 with
          | (pPRaw, pNRaw, sPRaw, sNRaw) =>
              let okJF := Nat.blt sPRaw limC && Nat.blt sNRaw limC
              match okJF with
              | true =>
                  fOptBind (bsForceNatOpt pPRaw) none fun jPF =>
                  fOptBind (bsForceNatOpt pNRaw) none fun jNF =>
                  fOptBind (bsForceNatOpt sPRaw) none fun sJPF =>
                  fOptBind (bsForceNatOpt sNRaw) none fun sJNF =>
                    some (BSMonomPM.mk nInF eJF l1JF true jPF jNF sJPF sJNF)
              | false =>
                  some (BSMonomPM.mk nInF eJF l1JF false 0 0 0 0)

def bsMkMonomPMFast (ctx : BSMonomFastCtx) (tJ : List BSInt × Nat) : BSMonomPM :=
  match bsMkMonomPMFastOpt ctx tJ with
  | some pm => pm
  | none => BSMonomPM.mk 0 0 0 false 0 0 0 0

def bsBuildMonomPMListFast (ctx : BSMonomFastCtx) (ts0 : List (List BSInt × Nat)) (acc0 : List BSMonomPM) : List BSMonomPM :=
  @List.rec (List BSInt × Nat) (fun _ => List BSMonomPM → List BSMonomPM)
    (fun acc => bsRevPlain acc [])
    (fun tJ _ ih acc =>
      match bsMkMonomPMFastOpt ctx tJ with
      | some pm => ih (pm :: acc)
      | none => [])
    ts0 acc0

def bsZipMonomPMs (ps0 : List BSMonomPM) (ms0 : List (List (List BSInt) × Nat))
    (acc0 : List (BSMonomPM × (List (List BSInt) × Nat))) :
    List (BSMonomPM × (List (List BSInt) × Nat)) :=
  @List.rec BSMonomPM (fun _ => List (List (List BSInt) × Nat) → List (BSMonomPM × (List (List BSInt) × Nat)) → List (BSMonomPM × (List (List BSInt) × Nat)))
    (fun _ acc => bsRevPlain acc [])
    (fun p _ ih ms acc =>
      match ms with
      | [] => bsRevPlain acc []
      | m :: ms' => ih ms' ((p, m) :: acc))
    ps0 ms0 acc0

def bsZipMonomPM1D (ps0 : List BSMonomPM) (ts0 : List (List BSInt × Nat))
    (acc0 : List (BSMonomPM × (List BSInt × Nat))) :
    List (BSMonomPM × (List BSInt × Nat)) :=
  @List.rec BSMonomPM (fun _ => List (List BSInt × Nat) → List (BSMonomPM × (List BSInt × Nat)) → List (BSMonomPM × (List BSInt × Nat)))
    (fun _ acc => bsRevPlain acc [])
    (fun p _ ih ts acc =>
      match ts with
      | [] => bsRevPlain acc []
      | t :: ts' => ih ts' ((p, t) :: acc))
    ps0 ts0 acc0

def bsAccumMonomPairsInner (nIn limC p88 : Nat) (t2mFactCols : List (Nat × Nat × Nat × Nat))
    (pairs0 : List (BSMonomPM × (List BSInt × Nat))) (ok0 : Bool)
    (accCP0 accCN0 sCP0 sCN0 ePert0 : Nat) : Bool × Nat × Nat × Nat × Nat × Nat :=
  let saltInit := bsMixSeed pairs0.length 31
  @List.rec (BSMonomPM × (List BSInt × Nat))
    (fun _ => Bool → Nat → Nat → Nat → Nat → Nat → Nat → Bool × Nat × Nat × Nat × Nat × Nat)
    (fun ok accCP accCN sCP sCN ePert _ => (ok, accCP, accCN, sCP, sCN, ePert))
    (fun item _ ih ok accCP accCN sCP sCN ePert salt =>
      match item with
      | (BSMonomPM.mk _ eJ l1J okJ jP jN sJP sJN, (cPFull, ePFull)) =>
          let cP := bsListTake nIn cPFull
          let eP := Nat.add ePFull (bsL1 (bsListDrop nIn cPFull))
          let l1cP := bsL1 cP
          match Nat.beq l1cP 0 && Nat.beq eP 0 with
          | true => ih ok accCP accCN sCP sCN ePert salt
          | false =>
              let supP := Nat.add l1cP eP
              let errJ := bsCeilDiv (Nat.mul (Nat.mul 132 eJ) supP) (Nat.mul 125 p88)
              let l1Jp := Nat.add l1J (bsCeilDiv (Nat.mul 132 eJ) 125)
              let errPt := bsCeilDiv (Nat.mul eP l1Jp) p88
              match bsAccumPacked cP t2mFactCols 0 0 0 0 with
              | (pP, pN, sPP, sPN) =>
                  let okP := !(Nat.ble limC sPP) && !(Nat.ble limC sPN)
                  let ok' := match ok && okJ && okP with | true => true | false => false
                  match bsForceNatOpt (Nat.add (Nat.add accCP salt) (Nat.add (Nat.mul jP pP) (Nat.mul jN pN))),
                        bsForceNatOpt (Nat.add (Nat.add accCN salt) (Nat.add (Nat.mul jP pN) (Nat.mul jN pP))),
                        bsForceNatOpt (Nat.add (Nat.add sCP salt) (Nat.add (Nat.mul sJP sPP) (Nat.mul sJN sPN))),
                        bsForceNatOpt (Nat.add (Nat.add sCN salt) (Nat.add (Nat.mul sJP sPN) (Nat.mul sJN sPP))),
                        bsForceNatOpt (Nat.add ePert (Nat.add errJ errPt)),
                        bsForceNatOpt (bsNextSalt salt) with
                  | some acP, some acN, some scP, some scN, some ep1, some salt' =>
                      ih ok' acP acN scP scN ep1 salt'
                  | _, _, _, _, _, _ => (false, 0, 0, 0, 0, 0))
    pairs0 ok0 accCP0 accCN0 sCP0 sCN0 ePert0 saltInit

def bsSumM2TFused (p64 : Nat) (cms0 : List BSInt) (dens0 : List Nat)
    (rows0 : List (Nat × Nat × Nat)) (ap0 an0 sp0 sn0 : Nat) : Nat × Nat × Nat × Nat :=
  let saltInit := bsMixSeed cms0.length 19
  @List.rec BSInt
    (fun _ => List Nat → List (Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat)
    (fun _ _ ap an sp sn _ => (ap, an, sp, sn))
    (fun c _ ih dens rows ap an sp sn salt =>
      match dens, rows with
      | [], _ => (ap, an, sp, sn)
      | _, [] => (ap, an, sp, sn)
      | den :: dens', (rowP, rowSalt, rowL1) :: rows' =>
          match c with
          | .pos cm =>
              match Nat.beq cm 0 with
              | true => ih dens' rows' ap an sp sn salt
              | false =>
                  let qm := Nat.div (Nat.mul (Nat.mul 132 cm) p64) den
                  let qSalt := Nat.mul qm rowSalt
                  match bsForceNatOpt (bsMulAddSalted ap qm rowP salt),
                        bsForceNatOpt (Nat.add (Nat.add an salt) qSalt),
                        bsForceNatOpt (Nat.add (Nat.add sp salt) (Nat.mul qm rowL1)),
                        bsForceNatOpt (Nat.add (Nat.add sn salt) qSalt),
                        bsForceNatOpt (bsNextSalt salt) with
                  | some ap1, some an1, some sp1, some sn1, some salt' =>
                      ih dens' rows' ap1 an1 sp1 sn1 salt'
                  | _, _, _, _, _ => (0, 0, 0, 0)
          | .neg cm =>
              match Nat.beq cm 0 with
              | true => ih dens' rows' ap an sp sn salt
              | false =>
                  let mag := Nat.mul (Nat.mul 132 cm) p64
                  let qm := Nat.div (Nat.sub (Nat.add mag den) 1) den
                  let qSalt := Nat.mul qm rowSalt
                  match bsForceNatOpt (Nat.add (Nat.add ap salt) qSalt),
                        bsForceNatOpt (bsMulAddSalted an qm rowP salt),
                        bsForceNatOpt (Nat.add (Nat.add sp salt) qSalt),
                        bsForceNatOpt (Nat.add (Nat.add sn salt) (Nat.mul qm rowL1)),
                        bsForceNatOpt (bsNextSalt salt) with
                  | some ap1, some an1, some sp1, some sn1, some salt' =>
                      ih dens' rows' ap1 an1 sp1 sn1 salt'
                  | _, _, _, _, _ => (0, 0, 0, 0))
    cms0 dens0 rows0 ap0 an0 sp0 sn0 saltInit

def bsApplyMonomSumFast (ctx : BSMonomFastCtx) (mult2a nOut : Nat)
    (pairs : List (BSMonomPM × (List BSInt × Nat))) : List BSInt × Nat :=
  match ctx with
  | { nIn, limC, limM, splitC, splitM, t2mFactCols, dens, m2tRows } =>
  match bsAccumMonomPairsInner nIn limC bsP2_88 t2mFactCols pairs true 0 0 0 0 0 with
  | (okC, accCPRaw, accCNRaw, sCP, sCN, ePertRaw) =>
      if okC && Nat.blt sCP limC && Nat.blt sCN limC then
        fOptBind (bsForceNatOpt accCPRaw) ([], 0) fun accCP =>
        fOptBind (bsForceNatOpt accCNRaw) ([], 0) fun accCN =>
        fOptBind (bsForceNatOpt ePertRaw) ([], 0) fun ePert =>
        let nModes := Nat.mul 2 nIn
        let mMax   := Nat.sub nModes 1
        let canSaltC := Nat.blt (Nat.add sCP bsP2_64) limC && Nat.blt (Nat.add sCN bsP2_64) limC
        let seedC := bsMixSeed (Nat.add accCP sCP) (Nat.add accCN (Nat.add sCN 3))
        let cauchyCs := bsUnpackPowSalted splitC canSaltC seedC mMax accCP accCN
        let p64 := bsFastPow2 64
        match bsSumM2TFused p64 cauchyCs dens m2tRows 0 0 0 0 with
        | (accMPRaw, accMNRaw, sMP, sMN) =>
            if Nat.blt sMP limM && Nat.blt sMN limM then
              fOptBind (bsForceNatOpt accMPRaw) ([], 0) fun accMP =>
              fOptBind (bsForceNatOpt accMNRaw) ([], 0) fun accMN =>
              let totSh := Nat.add 152 (Nat.mul 2 mMax)
              let shNat := bsFastPow2 totSh
              let eRoundHi := Nat.mul mMax (bsFastPow2 (Nat.mul 2 mMax))
              let canSaltM := Nat.blt (Nat.add sMP bsP2_64) limM && Nat.blt (Nat.add sMN bsP2_64) limM
              let seedM := bsMixSeed (Nat.add accMP sMP) (Nat.add accMN (Nat.add sMN 11))
              let combHi := bsUnpackPowSalted splitM canSaltM seedM nModes accMP accMN
              match bsTakeDivTailL1Gen shNat nOut combHi [] 0 with
              | (cLo, remL1) =>
                  let eShift := bsCeilDiv (Nat.add eRoundHi remL1) shNat
                  fOptBind (bsForceTube1DOpt (cLo, Nat.add ePert eShift)) ([], 0) fun out1 =>
                  if Nat.beq mult2a 2 then bsTubeScale (.pos 2) out1 else out1
            else ([], 0)
      else ([], 0)

def bsPrepMonomConvCols (nRowsIn nCols2D : Nat)
    (items0 : List (BSMonomPM × (List (List BSInt) × Nat)))
    (eBase0 : Nat) (acc0 : List (BSMonomPM × List (List BSInt))) :
    Nat × List (BSMonomPM × List (List BSInt)) :=
  @List.rec (BSMonomPM × (List (List BSInt) × Nat))
    (fun _ => Nat → List (BSMonomPM × List (List BSInt)) → Nat × List (BSMonomPM × List (List BSInt)))
    (fun eBase acc => (eBase, bsRevPlain acc []))
    (fun item _ ih eBase acc =>
      match item with
      | (pm, (M, eM)) =>
          let eTerm := bsCeilDiv (Nat.mul (Nat.add pm.l1J (bsCeilDiv (Nat.mul 132 pm.eJ) 125)) eM)
                                 bsP2_88
          let Mt := bsNormMat (bsMat2DTranspose nRowsIn nCols2D M)
          match bsForceNatOpt (Nat.add eBase eTerm) with
          | some eBase' => ih eBase' ((pm, Mt) :: acc)
          | none => (0, []))
    items0 eBase0 acc0

def bsPeelMonomCols (items0 : List (BSMonomPM × List (List BSInt)))
    (accPairs0 : List (BSMonomPM × (List BSInt × Nat)))
    (accRem0 : List (BSMonomPM × List (List BSInt))) :
    List (BSMonomPM × (List BSInt × Nat)) × List (BSMonomPM × List (List BSInt)) :=
  @List.rec (BSMonomPM × List (List BSInt))
    (fun _ => List (BSMonomPM × (List BSInt × Nat)) → List (BSMonomPM × List (List BSInt)) →
              List (BSMonomPM × (List BSInt × Nat)) × List (BSMonomPM × List (List BSInt)))
    (fun accPairs accRem => (bsRevPlain accPairs [], bsRevPlain accRem []))
    (fun item _ ih accPairs accRem =>
      match item with
      | (pm, Mt) =>
          match Mt with
          | [] => ih ((pm, ([], 0)) :: accPairs) ((pm, []) :: accRem)
          | col :: cols => ih ((pm, (col, 0)) :: accPairs) ((pm, cols) :: accRem))
    items0 accPairs0 accRem0

def bsMonomConvColsLoop (ctx : BSMonomFastCtx) (nRowsOut rem0 : Nat)
    (pmMts0 : List (BSMonomPM × List (List BSInt)))
    (accCols0 : List (List BSInt)) (eAcc0 : Nat) : List (List BSInt) × Nat :=
  @Nat.rec (fun _ => List (BSMonomPM × List (List BSInt)) → List (List BSInt) → Nat → List (List BSInt) × Nat)
    (fun _ accCols eAcc => (bsRevPlain accCols [], eAcc))
    (fun _ ih pmMts accCols eAcc =>
      match bsPeelMonomCols pmMts [] [] with
      | (pairs, nextPmMts) =>
          match bsApplyMonomSumFast ctx 1 nRowsOut pairs with
          | (cCol, eCol) =>
              let cCol' := bsNormList (bsPadTake nRowsOut cCol)
              match bsForceNatOpt (Nat.add eAcc eCol) with
              | some eAcc' => ih nextPmMts (cCol' :: accCols) eAcc'
              | none => ([], 0))
    rem0 pmMts0 accCols0 eAcc0

def bsApplyMonomConvColsBatched (ctx : BSMonomFastCtx) (nRowsIn nCols2D nRowsOut _batchSz : Nat)
    (items : List (BSMonomPM × (List (List BSInt) × Nat))) : List (List BSInt) × Nat :=
  match bsPrepMonomConvCols nRowsIn nCols2D items 0 [] with
  | (eBase, pmMts) =>
      match bsMonomConvColsLoop ctx nRowsOut nCols2D pmMts [] eBase with
      | (outCols, eTot) =>
          fOptBind (bsForceTube2DOpt (bsMat2DTranspose nCols2D nRowsOut outCols, eTot)) ([], 0) fun r => r

/-! ## Section 5: 10-Stage Low-RSS Chunked Surrogate Builder -/

def bsUvs44ToT88Aux (sh44 : BSInt) (uvs0 : List (List Int × List Int))
    (acc0 : List ((List BSInt × Nat) × (List BSInt × Nat))) :
    List ((List BSInt × Nat) × (List BSInt × Nat)) :=
  @List.rec (List Int × List Int)
    (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat)) → List ((List BSInt × Nat) × (List BSInt × Nat)))
    (fun acc => bsRevPlain acc [])
    (fun p _ ih acc =>
      let u' := bsNormList (bsVecScale sh44 (bsListOfInt p.1))
      let v' := bsNormList (bsVecScale sh44 (bsListOfInt p.2))
      ih (((u', 0), (v', 0)) :: acc))
    uvs0 acc0

def bsUvs44ToT88 (uvs : List (List Int × List Int)) :
    List ((List BSInt × Nat) × (List BSInt × Nat)) :=
  bsUvs44ToT88Aux (.pos bsP2_44) uvs []

def bsSplitU72V (nV : Nat) (xs0 : List ((List BSInt × Nat) × (List BSInt × Nat)))
    (accU0 accV0 : List (List BSInt × Nat)) : List (List BSInt × Nat) × List (List BSInt × Nat) :=
  @List.rec ((List BSInt × Nat) × (List BSInt × Nat))
    (fun _ => List (List BSInt × Nat) → List (List BSInt × Nat) → List (List BSInt × Nat) × List (List BSInt × Nat))
    (fun accU accV => (bsRevPlain accU [], bsRevPlain accV []))
    (fun p _ ih accU accV =>
      match bsForceTube1DOpt (bsTubeTrunc 72 p.1), bsForceTube1DOpt (bsTubeTrunc nV p.2) with
      | some u72, some vT => ih (u72 :: accU) (vT :: accV)
      | _, _ => ([], []))
    xs0 accU0 accV0

def bsSplitU72VA (aff2aToA : Option BSAffFastCtx) (nVa : Nat)
    (xs0 : List ((List BSInt × Nat) × (List BSInt × Nat)))
    (accU0 accVa0 : List (List BSInt × Nat)) : List (List BSInt × Nat) × List (List BSInt × Nat) :=
  @List.rec ((List BSInt × Nat) × (List BSInt × Nat))
    (fun _ => List (List BSInt × Nat) → List (List BSInt × Nat) → List (List BSInt × Nat) × List (List BSInt × Nat))
    (fun accU accVa => (bsRevPlain accU [], bsRevPlain accVa []))
    (fun p _ ih accU accVa =>
      match bsForceTube1DOpt (bsTubeTrunc 72 p.1),
            bsForceTube1DOpt (bsTubeTrunc nVa (bsApplyAffFast aff2aToA (.neg 1) (.pos 1) 2 p.2.1 p.2.2)) with
      | some u72, some va => ih (u72 :: accU) (va :: accVa)
      | _, _ => ([], []))
    xs0 accU0 accVa0

def bsSplitC2AFast (aff2aToA : Option BSAffFastCtx) (nV2a nVa : Nat)
    (xs0 : List ((List BSInt × Nat) × (List BSInt × Nat)))
    (accU0 accV2a0 accVa0 : List (List BSInt × Nat)) :
    List (List BSInt × Nat) × List (List BSInt × Nat) × List (List BSInt × Nat) :=
  @List.rec ((List BSInt × Nat) × (List BSInt × Nat))
    (fun _ => List (List BSInt × Nat) → List (List BSInt × Nat) → List (List BSInt × Nat) →
              List (List BSInt × Nat) × List (List BSInt × Nat) × List (List BSInt × Nat))
    (fun accU accV2a accVa => (bsRevPlain accU [], bsRevPlain accV2a [], bsRevPlain accVa []))
    (fun p _ ih accU accV2a accVa =>
      match bsForceTube1DOpt (bsTubeTrunc 72 p.1),
            bsForceTube1DOpt (bsTubeTrunc nV2a p.2),
            bsForceTube1DOpt (bsTubeTrunc nVa (bsApplyAffFast aff2aToA (.neg 1) (.pos 1) 2 p.2.1 p.2.2)) with
      | some u72, some v2a, some va => ih (u72 :: accU) (v2a :: accV2a) (va :: accVa)
      | _, _, _ => ([], [], []))
    xs0 accU0 accV2a0 accVa0

def bsMulMatColsByLinN (nKeep : Nat) (ttA : List BSInt × Nat)
    (cols0 accCols0 : List (List BSInt)) (eAcc0 : Nat) : List (List BSInt) × Nat :=
  @List.rec (List BSInt) (fun _ => List (List BSInt) → Nat → List (List BSInt) × Nat)
    (fun accCols eAcc => (bsRevPlain accCols [], eAcc))
    (fun col _ ih accCols eAcc =>
      match Nat.beq (bsL1 col) 0 with
      | true => ih (bsMkZeroRow nKeep [] :: accCols) eAcc
      | false =>
          match bsTubeMul88 nKeep ttA (col, 0) with
          | (tc, etc) =>
              let tc' := bsNormList (bsPadTake nKeep tc)
              match bsForceNatOpt (Nat.add eAcc etc) with
              | some eAcc' => ih (tc' :: accCols) eAcc'
              | none => ([], 0))
    cols0 accCols0 eAcc0

def bsSum4IntTube2D (t0 t1 t2 t3 : List (List Int) × Nat) : List (List Int) × Nat :=
  bsTube2DToInt
    (bsTube2DAdd (bsTube2DAdd (bsTube2DOfInt t0) (bsTube2DOfInt t1))
                 (bsTube2DAdd (bsTube2DOfInt t2) (bsTube2DOfInt t3)))

def bsSum8IntTube2D (t0 t1 t2 t3 t4 t5 t6 t7 : List (List Int) × Nat) : List (List Int) × Nat :=
  bsTube2DToInt
    (bsTube2DAdd
      (bsTube2DAdd (bsTube2DAdd (bsTube2DOfInt t0) (bsTube2DOfInt t1))
                   (bsTube2DAdd (bsTube2DOfInt t2) (bsTube2DOfInt t3)))
      (bsTube2DAdd (bsTube2DAdd (bsTube2DOfInt t4) (bsTube2DOfInt t5))
                   (bsTube2DAdd (bsTube2DOfInt t6) (bsTube2DOfInt t7))))

def bsSum8IntTube1D (t0 t1 t2 t3 t4 t5 t6 t7 : List Int × Nat) : List Int × Nat :=
  bsTube1DToInt
    (bsTubeAdd
      (bsTubeAdd (bsTubeAdd (bsTube1DOfInt t0) (bsTube1DOfInt t1))
                 (bsTubeAdd (bsTube1DOfInt t2) (bsTube1DOfInt t3)))
      (bsTubeAdd (bsTubeAdd (bsTube1DOfInt t4) (bsTube1DOfInt t5))
                 (bsTubeAdd (bsTube1DOfInt t6) (bsTube1DOfInt t7))))

def bsSum4IntTube2DPair
    (p0 p1 p2 p3 : (List (List Int) × Nat) × (List (List Int) × Nat)) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  (bsSum4IntTube2D p0.1 p1.1 p2.1 p3.1, bsSum4IntTube2D p0.2 p1.2 p2.2 p3.2)

def bsSum8IntTube2DPair
    (p0 p1 p2 p3 p4 p5 p6 p7 : (List (List Int) × Nat) × (List (List Int) × Nat)) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  (bsSum8IntTube2D p0.1 p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1,
   bsSum8IntTube2D p0.2 p1.2 p2.2 p3.2 p4.2 p5.2 p6.2 p7.2)

def bsSum8IntTube2D1D
    (p0 p1 p2 p3 p4 p5 p6 p7 : (List (List Int) × Nat) × (List Int × Nat)) :
    (List (List Int) × Nat) × (List Int × Nat) :=
  (bsSum8IntTube2D p0.1 p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1,
   bsSum8IntTube1D p0.2 p1.2 p2.2 p3.2 p4.2 p5.2 p6.2 p7.2)

def bsL2D1OuterLoop56Pre44 (s112 : BSSplit208) (intCmNum : BSInt) (trCm : List BSInt × Nat)
    (zEp : List (BSPacked1D × ((List BSInt × Nat) × BSScalarVec1D)))
    (pUBp0 : List BSPacked1D) (accT2d0 : List (List (List BSInt) × Nat)) (accGII0 : List (List BSInt × Nat)) :
    List (List (List BSInt) × Nat) × List (List BSInt × Nat) :=
  @List.rec BSPacked1D
    (fun _ => List (List (List BSInt) × Nat) → List (List BSInt × Nat) →
              List (List (List BSInt) × Nat) × List (List BSInt × Nat))
    (fun accT2d accGII => (bsRevPlain accT2d [], bsRevPlain accGII []))
    (fun ubpK _ ih accT2d accGII =>
      let inner := @List.rec (BSPacked1D × ((List BSInt × Nat) × BSScalarVec1D))
        (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat)) → (List BSInt × Nat) →
                  List ((List BSInt × Nat) × (List BSInt × Nat)) × (List BSInt × Nat))
        (fun pairsAcc gIIAcc => (pairsAcc, gIIAcc))
        (fun (uepL, (vepLA, pvEpLA)) _ ihIn pairsAcc gIIAcc =>
          let prod := bsTubeMul44To88Pre s112 72 ubpK uepL
          let pr0  := bsPolyIntTube intCmNum 125 prod
          let pr1  := bsPolyIntTube intCmNum 125 (bsTubeMul88 72 trCm prod)
          let pr0End := bsTubeEvalAtEnd pr0
          let pr1End := bsTubeEvalAtEnd pr1
          let myI  := bsTubeAdd pr1 (bsTubeMul88 56 trCm (bsTubeSub pr0End pr0))
          match bsPushPair1D vepLA myI pairsAcc,
                bsForceTube1DOpt (bsTubeAddMul88ScalarPre 56 gIIAcc pr1End pvEpLA) with
          | [], some gII1 => ihIn [] gII1
          | pH :: pT, some gII1 => ihIn (pH :: pT) gII1
          | _, none => ([], ([], 0)))
        zEp [] ([], 0)
      match inner with
      | (pairsL2, gIIOut) =>
          match bsForceTube2DOpt (bsOuterSum2D 56 56 pairsL2), bsForceTube1DOpt gIIOut with
          | some gT2d, some gIIF => ih (bsConsStrict gT2d accT2d) (bsConsStrict gIIF accGII)
          | _, _ => ([], []))
    pUBp0 accT2d0 accGII0

def bsL2D1OuterLoop5644 (intCmNum : BSInt) (trCm : List BSInt × Nat)
    (uEp44 vEpA uBp44 : List (List BSInt × Nat))
    (accT2d : List (List (List BSInt) × Nat)) (accGII : List (List BSInt × Nat)) :
    List (List (List BSInt) × Nat) × List (List BSInt × Nat) :=
  bsWithSplit112 fun s112 =>
  fOptBind (bsForceTube1DOpt trCm) ([], []) fun trCmF =>
  bsWithSpine (bsPrepack44List false uBp44) fun pUBp =>
  bsWithSpine (bsPrepack44List true  uEp44) fun pUEp =>
  bsWithSpine (bsPrepackVecListFast vEpA []) fun pvEpA =>
  bsWithSpine (bsZipPlain pUEp (bsZipPlain vEpA pvEpA []) []) fun zEp =>
    bsL2D1OuterLoop56Pre44 s112 intCmNum trCmF zEp pUBp accT2d accGII

def bsExactESep (isCL : Bool)
    (bLz bpLz : List BSInt) (tBa : List BSInt × Nat) (eBB l1B l1Bp : Nat)
    (ebC ebpC ebA ebpA eBARaw : Nat)
    (eLz epLz : List BSInt) (l1E l1Ep : Nat)
    (eeC eepC eeA eepA : Nat) : Nat × Nat :=
  let cN : Nat := if isCL then 96 else 48
  let aN : Nat := 132
  let d1 : Nat := 125
  let d2 : Nat := Nat.mul 125 125
  let d3 : Nat := Nat.mul d2 125
  let cN2 : Nat := Nat.mul cN cN
  let cN3 : Nat := Nat.mul cN2 cN
  let mB  : Nat := bsL1 bLz
  let mBp : Nat := bsL1 bpLz
  let mBi : Nat := Nat.add (bsL1 tBa.1) tBa.2
  let mE  : Nat := bsL1 eLz
  let mEp : Nat := bsL1 epLz
  let eBA : Nat := Nat.add eBB eBARaw
  let l1SbpA  : Nat := Nat.add l1Bp (bsCeilDiv (Nat.mul aN ebpC) d1)
  let l1Sbp2A : Nat := Nat.add l1Bp (bsCeilDiv (Nat.mul (Nat.mul 2 aN) ebpC) d1)
  let l1SepA  : Nat := Nat.add l1Ep (bsCeilDiv (Nat.mul aN eepC) d1)
  let l1SeA   : Nat := Nat.add l1E  (bsCeilDiv (Nat.mul aN eeC) d1)
  let l1SbA   : Nat := Nat.add l1B  (bsCeilDiv (Nat.mul aN ebC) d1)
  let mSbp : Nat := Nat.add mBp ebpC
  let mSe  : Nat := Nat.add mE  eeC
  let mSb  : Nat := Nat.add mB  ebC
  let numL1 :=
    Nat.add
      (Nat.add (Nat.mul (Nat.mul 12 d3) (Nat.add (Nat.mul eeA l1B) (Nat.mul 3 (Nat.mul ebA l1E))))
               (Nat.mul (Nat.mul 24 (Nat.mul aN d2)) (Nat.mul ebA l1Ep)))
      (Nat.add (Nat.mul (Nat.mul 6 d3) (Nat.mul eBA l1Ep))
               (Nat.mul (Nat.mul 18 (Nat.mul aN d2)) (Nat.mul eepA mBi)))
  let numL2 :=
    Nat.add
      (Nat.add (Nat.mul (Nat.mul 3 (Nat.mul cN2 d1)) (Nat.add (Nat.mul ebpC l1Ep) (Nat.mul l1SbpA eepC)))
               (Nat.mul (Nat.mul 3 (Nat.mul cN2 d1)) (Nat.add (Nat.mul ebpA l1Ep) (Nat.mul eepA l1Bp))))
      (Nat.mul (Nat.mul 6 cN3) (Nat.add (Nat.mul ebpC mEp) (Nat.mul mSbp eepC)))
  let numL3 :=
    Nat.add
      (Nat.mul (Nat.mul 6 (Nat.mul cN d2))
               (Nat.add (Nat.add (Nat.mul ebpC l1E) (Nat.mul l1SbpA eeC))
                        (Nat.add (Nat.mul eepC l1B) (Nat.mul l1SepA ebC))))
      (Nat.mul (Nat.mul 12 (Nat.mul cN2 d1))
               (Nat.add (Nat.add (Nat.mul eeC mBp) (Nat.mul mSe ebpC))
                        (Nat.add (Nat.mul ebC mEp) (Nat.mul mSb eepC))))
  let numL4p1 :=
    Nat.add
      (Nat.add (Nat.mul (Nat.mul 24 (Nat.mul cN d2)) (Nat.add (Nat.mul eeC mB) (Nat.mul mSe ebC)))
               (Nat.mul (Nat.mul 12 (Nat.mul cN d2))
                        (Nat.add (Nat.add (Nat.mul eeC l1Bp) (Nat.mul l1SeA ebpC))
                                 (Nat.add (Nat.mul ebC l1Ep) (Nat.mul l1SbA eepC)))))
      (Nat.mul (Nat.mul 24 (Nat.mul (Nat.mul cN aN) d1))
               (Nat.add (Nat.mul ebpC l1Ep) (Nat.mul l1Sbp2A eepC)))
  let numL4p2I :=
    Nat.add
      (Nat.add (Nat.mul (Nat.mul 12 (Nat.mul (Nat.add aN (Nat.mul 2 cN)) d2)) (Nat.mul ebpA l1E))
               (Nat.mul (Nat.mul 12 (Nat.mul cN d2)) (Nat.mul eepA l1B)))
      (Nat.mul (Nat.mul 3 (Nat.mul cN2 d1)) (Nat.add (Nat.mul ebpA l1Ep) (Nat.mul 3 (Nat.mul eepA l1Bp))))
  let numL4p2II :=
    Nat.add
      (Nat.add (Nat.mul (Nat.mul 12 (Nat.mul cN d2)) (Nat.add (Nat.mul ebpA l1E) (Nat.mul eepA l1B)))
               (Nat.mul (Nat.mul 6 (Nat.mul cN2 d1)) (Nat.add (Nat.mul mE ebpC) (Nat.mul mB eepC))))
      (Nat.add (Nat.mul (Nat.mul 6 (Nat.mul (Nat.mul cN aN) d1))
                        (Nat.add (Nat.mul ebpA l1Ep) (Nat.mul 3 (Nat.mul eepA l1Bp))))
               (Nat.mul cN3 (Nat.add (Nat.mul mBp eepC) (Nat.mul mEp ebpC))))
  let base := Nat.add (Nat.add numL1 numL2) (Nat.add numL3 numL4p1)
  let den := Nat.mul (Nat.mul 24 d3) (bsFastPow2 88)
  (bsCeilDiv (Nat.add base numL4p2I) den, bsCeilDiv (Nat.add base numL4p2II) den)

/-- Chunked `bsBuildCd` (`len = 4` outer rows at a time, `u1 * u2` at `2^44` scale). -/
def fBuildCdChunk (isCL isL2 : Bool) (off len : Nat)
    (uvs1 uvs2 : List (List Int × List Int)) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  let sub1 := bsSlice off len uvs1
  if sub1.isEmpty then (([], 0), ([], 0))
  else
    let pBAcm : BSInt := if isCL then .neg 3 else .neg 7
    let pAAcm : BSInt := if isCL then .pos 8 else .pos 4
    let pBAup : BSInt := if isCL then .pos 8 else .pos 4
    let pAAup : BSInt := if isCL then .pos 3 else .pos 7
    let cMaxNum  : Nat   := if isCL then 96 else 48
    let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
    let d := (([], 0), ([], 0))
    bsWithSplit112 fun s112 =>
    bsWithSplit208 fun s208 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    bsBindOpt (bsMkAffFastCtxOpt 832 98 pBAcm pAAcm 11) fun affAcm =>
    bsBindOpt (bsMkAffFastCtxOpt 832 98 pBAup pAAup 11) fun affAup =>
    fOptBind (bsForceTube1DOpt (bsMkLinT cMaxNum 125)) d fun trCm =>
    fOptBind (bsForceTube1DOpt ([.pos (Nat.div (Nat.mul cMaxNum bsP2_88) 125)], 1)) d fun tcmConst =>
    fOptBind (bsForceTube1DOpt (bsTubeSub tcmConst trCm)) d fun tcmw1 =>
    fOptBind (bsForceTube1DOpt (if isL2 then bsTubeMul88 8 trCm trCm else trCm)) d fun tWeightF =>
    fOptBind (bsForceTube1DOpt (if isL2 then bsTubeMul88 8 tcmw1 tcmw1 else tcmw1)) d fun tCwF =>
    match bsSplitU72VA aff2aToA 96 (bsUvs44ToT88 sub1) [] [],
          bsSplitU72VA aff2aToA 96 (bsUvs44ToT88 uvs2) [] [] with
    | (_, v1A), (_, v2A) =>
        bsWithSpine (bsRestrictListFast affAup pBAup pAAup 11 56 v1A []) fun v1Up =>
        bsWithSpine (bsRestrictListFast affAcm pBAcm pAAcm 11 56 v2A []) fun v2Cm =>
        bsWithSpine (bsRestrictListFast affAup pBAup pAAup 11 56 v2A []) fun v2Up =>
        bsWithSpine (bsPrepack44List false (bsExtractU44_72 sub1)) fun pU1 =>
        bsWithSpine (bsPrepack44List true  (bsExtractU44_72 uvs2)) fun pU2 =>
        bsWithSpine (bsPrepackListFast true v2Cm []) fun pV2Cm =>
        bsWithSpine (bsPrepackVecListFast v2Up []) fun pv2Up =>
        bsWithSpine (bsZipPlain pU1 (bsZipPlain v1A v1Up []) []) fun z1 =>
        bsWithSpine (bsZipPlain pU2 (bsZipPlain pV2Cm pv2Up []) []) fun z2 =>
        let pairs := @List.rec (BSPacked1D × ((List BSInt × Nat) × (List BSInt × Nat)))
          (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat)) × List ((List BSInt × Nat) × (List BSInt × Nat)))
          ([], [])
          (fun (u1K, (v1KA, v1KUp)) _ ih =>
            match ih with
            | (pI, pII) =>
                match bsFoldl2_1D (fun (ayI, ayII) (u2L, (v2LCm, v2LUp)) =>
                  let prod := bsTubeMul44To88Pre s112 72 u1K u2L
                  let p0   := bsPolyIntTube intCmNum 125 prod
                  let pc   := bsPolyIntTube intCmNum 125 (bsTubeMul88 72 tCwF prod)
                  let pcEnd := bsTubeEvalAtEnd pc
                  let wyI  := bsTubeAdd (bsTubeMul88 56 tWeightF (bsTubeRevExact p0))
                                        (bsTubeSub pcEnd (bsTubeRevExact pc))
                  let pWyI := bsPrepackTube1DFast false wyI
                  (bsTubeAdd ayI (bsTubeMul88Pre s208 56 pWyI v2LCm), bsTubeAddMul88ScalarPre 56 ayII pcEnd v2LUp))
                  (([], 0), ([], 0)) z2 with
                | (ayI, ayII) => (bsPushPair1D v1KA ayI pI, bsPushPair1D v1KUp ayII pII))
          z1
        match pairs with
        | (pI, pII) =>
            (bsTube2DToInt (bsOuterSum2D 56 56 pI), bsTube2DToInt (bsOuterSum2D 56 56 pII))

def fBuildCdAll (isCL isL2 : Bool)
    (uvs1 uvs2 : List (List Int × List Int)) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  bsSum8IntTube2DPair
    (fBuildCdChunk isCL isL2 0  4 uvs1 uvs2)
    (fBuildCdChunk isCL isL2 4  4 uvs1 uvs2)
    (fBuildCdChunk isCL isL2 8  4 uvs1 uvs2)
    (fBuildCdChunk isCL isL2 12 4 uvs1 uvs2)
    (fBuildCdChunk isCL isL2 16 4 uvs1 uvs2)
    (fBuildCdChunk isCL isL2 20 4 uvs1 uvs2)
    (fBuildCdChunk isCL isL2 24 4 uvs1 uvs2)
    (fBuildCdChunk isCL isL2 28 4 uvs1 uvs2)

/-- Stage A (`Xy` sub-chunks `C`, `D`, `E` + `Join`). -/
def fStageAXyCChunk (isCL sameBE : Bool) (off len : Nat)
    (bLz bpLz eLz epLz : List Int) (sbAaUvs : List (List Int × List Int)) :
    List (List Int) × Nat :=
  let sub := bsSlice off len sbAaUvs
  if sub.isEmpty then ([], 0)
  else
    let pBLa : BSInt := if isCL then .neg 19 else .neg 15
    let qLa  : Nat   := if isCL then 30 else 26
    let d := ([], 0)
    fOptBind (bsMkMonomFastCtxOpt 88 1728 1408) d fun mctx96 =>
    fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt bLz) 0))) d fun tbA =>
    fOptBind (bsForceTube1DOpt (if sameBE then tbA else bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt eLz) 0))) d fun teA =>
    fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt bpLz) 0))) d fun tbpA =>
    fOptBind (bsForceTube1DOpt (if sameBE then tbpA else bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt epLz) 0))) d fun tepA =>
    fOptBind (bsForceTube1DOpt (bsMkLinT 132 125)) d fun ttA =>
    fOptBind (bsMkMonomPMFastOpt mctx96 teA) d fun pmTeA =>
    fOptBind (bsMkMonomPMFastOpt mctx96 (bsTubeScale (.neg 1) tepA)) d fun pmNegTep =>
    bsWithSpine (bsUvs44ToT88 sub) fun sbAa =>
    let pairsXy2 := @List.rec ((List BSInt × Nat) × (List BSInt × Nat))
      (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat))) []
      (fun (tu, tv) _ ih =>
        let tuT := bsTubeTrunc 96 tu
        let tvT := bsTubeTrunc 96 tv
        let cx := bsApplyMonomSumFast mctx96 1 80 [(pmTeA, tuT), (pmNegTep, bsTubeMul88 96 ttA tuT)]
        let cy := bsApplyMonomSumFast mctx96 1 80 [(pmTeA, tvT), (pmNegTep, bsTubeMul88 96 ttA tvT)]
        bsPushPair1D cx tvT (bsPushPair1D tuT cy ih))
      sbAa
    bsTube2DToInt (bsOuterSum2D 80 80 pairsXy2)

def fStageAXyD (isCL : Bool) (bLz epLz : List Int) : List (List Int) × Nat :=
  let pBL2a : BSInt := if isCL then .neg 4 else .neg 2
  let qL2a  : Nat   := if isCL then 15 else 13
  let d := ([], 0)
  fOptBind (bsMkMonomFastCtxOpt 88 1728 1408) d fun mctx128 =>
  fOptBind (bsForceTube1DOpt (bsMkLinT 264 125)) d fun tt2a =>
  fOptBind (bsForceTube1DOpt (bsTubeTrunc 128 (bsAffineTubeDirect pBL2a (.pos 11) qL2a (bsListOfInt epLz) 0))) d fun tep2a =>
  fOptBind (bsForceTube1DOpt (bsTubeTrunc 128 (bsAffineTubeDirect pBL2a (.pos 11) qL2a (bsListOfInt bLz) 0))) d fun tb2a =>
  fOptBind (bsMkMonomPMFastOpt mctx128 tep2a) d fun pmTep2a =>
  let csL1 := bsApplyMonomSumFast mctx128 2 128 [(pmTep2a, bsTubeMul88 128 tt2a tb2a)]
  bsTube2DToInt (bsTube2DScaleDiv (.pos 1) 2 (bsApplyHalfSum1Shot 577 128 80 80 csL1))

def fStageAXyEChunk (isCL : Bool) (off len : Nat)
    (bIntLz : List Int) (eBB : Nat) (sepAaUvs : List (List Int × List Int)) :
    List (List Int) × Nat :=
  let sub := bsSlice off len sepAaUvs
  if sub.isEmpty then ([], 0)
  else
    let pBLa : BSInt := if isCL then .neg 19 else .neg 15
    let qLa  : Nat   := if isCL then 30 else 26
    let d := ([], 0)
    fOptBind (bsMkMonomFastCtxOpt 88 1728 1408) d fun mctx96 =>
    fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt bIntLz) eBB))) d fun tBA =>
    fOptBind (bsMkMonomPMFastOpt mctx96 tBA) d fun pmTBA =>
    bsWithSpine (bsUvs44ToT88 sub) fun sepAa' =>
    let pairsXy4 := @List.rec ((List BSInt × Nat) × (List BSInt × Nat))
      (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat))) []
      (fun (tu, tv) _ ih =>
        let tuT := bsTubeTrunc 96 tu
        let tvT := bsTubeTrunc 96 tv
        let cx := bsApplyMonomSumFast mctx96 1 80 [(pmTBA, tuT)]
        let cy := bsApplyMonomSumFast mctx96 1 80 [(pmTBA, tvT)]
        bsPushPair1D cx tvT (bsPushPair1D tuT cy ih))
      sepAa'
    bsTube2DToInt (bsOuterSum2D 80 80 pairsXy4)

def fStageAXyJoin (c0 c1 c2 c3 d e0 e1 e2 e3 : List (List Int) × Nat) : List (List Int) × Nat :=
  let cSum := bsTube2DOfInt (bsSum4IntTube2D c0 c1 c2 c3)
  let eSum := bsTube2DOfInt (bsSum4IntTube2D e0 e1 e2 e3)
  let xyL1c := bsTube2DScaleDiv (.pos 1) 2 cSum
  let xyL1d := bsTube2DOfInt d
  let xyL1e := bsTube2DScaleDiv (.pos 1) 4 eSum
  bsTube2DToInt (bsTube2DAdd (bsTube2DAdd xyL1c xyL1d) xyL1e)

def fStageAXy (isCL sameBE : Bool)
    (bLz bpLz bIntLz : List Int) (eBB : Nat)
    (sbAaUvs : List (List Int × List Int))
    (eLz epLz : List Int) (sepAaUvs : List (List Int × List Int)) :
    List (List Int) × Nat :=
  fStageAXyJoin
    (fStageAXyCChunk isCL sameBE 0  8 bLz bpLz eLz epLz sbAaUvs)
    (fStageAXyCChunk isCL sameBE 8  8 bLz bpLz eLz epLz sbAaUvs)
    (fStageAXyCChunk isCL sameBE 16 8 bLz bpLz eLz epLz sbAaUvs)
    (fStageAXyCChunk isCL sameBE 24 8 bLz bpLz eLz epLz sbAaUvs)
    (fStageAXyD isCL bLz epLz)
    (fStageAXyEChunk isCL 0  8 bIntLz eBB sepAaUvs)
    (fStageAXyEChunk isCL 8  8 bIntLz eBB sepAaUvs)
    (fStageAXyEChunk isCL 16 8 bIntLz eBB sepAaUvs)
    (fStageAXyEChunk isCL 24 8 bIntLz eBB sepAaUvs)

/-- Stage A (`Qy` component): Line 1 `cQyBase0` on `[0, α49]^2`, `80 × 80`. -/
def fStageAQy (isCL sameBE : Bool)
    (bLz bpLz bIntLz : List Int) (eBB : Nat)
    (sbAaUvs sBAaUvs : List (List Int × List Int))
    (eLz epLz : List Int) (seAaUvs sepAaUvs : List (List Int × List Int)) :
    List (List Int) × Nat :=
  let pBLa  : BSInt := if isCL then .neg 19 else .neg 15
  let qLa   : Nat   := if isCL then 30 else 26
  let d := ([], 0)
  fOptBind (bsMkMonomFastCtxOpt 88 1728 1408) d fun mctx96 =>
  bsWithSpine (bsListOfInt bLz) fun bLzS =>
  bsWithSpine (bsListOfInt bpLz) fun bpLzS =>
  bsWithSpine (bsListOfInt bIntLz) fun bIntLzS =>
  bsWithSpine (bsListOfInt eLz) fun eLzS =>
  bsWithSpine (bsListOfInt epLz) fun epLzS =>
  fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa bLzS 0))) d fun tbA =>
  fOptBind (bsForceTube1DOpt (if sameBE then tbA else bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa eLzS 0))) d fun teA =>
  fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa bpLzS 0))) d fun tbpA =>
  fOptBind (bsForceTube1DOpt (if sameBE then tbpA else bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa epLzS 0))) d fun tepA =>
  fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa bIntLzS eBB))) d fun tBA =>
  let t1A : List BSInt × Nat := ([.pos bsP2_88], 0)
  bsWithSpine (bsUvs44ToT88 sbAaUvs) fun sbAa =>
  bsWithSpine (bsUvs44ToT88 sBAaUvs) fun sBAa =>
  bsWithSpine (if sameBE then sbAa else bsUvs44ToT88 seAaUvs) fun seAa =>
  bsWithSpine (bsUvs44ToT88 sepAaUvs) fun sepAa' =>
  fOptBind (bsMkMonomPMFastOpt mctx96 (bsTubeScale (.neg 1) tepA)) d fun pmNegTep =>
  fOptBind (bsMkMonomPMFastOpt mctx96 (bsTubeScale (.pos 2) teA)) d fun pm2Te =>
  let cL1Q  := bsApplyMonomSumFast mctx96 1 80 [(pm2Te, tbA), (pmNegTep, tBA)]
  let qyL1a := bsTube2DScaleDiv (.pos 1) 4 (bsTube2DOuter 80 cL1Q t1A)
  let pairsQy2a := @List.rec ((List BSInt × Nat) × (List BSInt × Nat))
    (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat))) []
    (fun (tu, tv) _ ih =>
      let tuT := bsTubeTrunc 96 tu
      let tvT := bsTubeTrunc 96 tv
      bsPushPair1D tuT (bsPolyIntTube (.pos 66) 125 (bsTubeMul88 96 tvT tbA)) ih)
    seAa
  let qyL1b := bsTube2DScaleDiv (.pos 1) 2 (bsOuterSum2D 80 80 pairsQy2a)
  let pairsQy2b := @List.rec ((List BSInt × Nat) × (List BSInt × Nat))
    (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat))) []
    (fun (tu, tv) _ ih =>
      let tuT := bsTubeTrunc 96 tu
      let tvT := bsTubeTrunc 96 tv
      bsPushPair1D tuT (bsPolyIntTube (.pos 66) 125 (bsTubeMul88 96 teA tvT)) ih)
    sbAa
  let qyL1c := bsTube2DScaleDiv (.pos 1) 2 (bsOuterSum2D 80 80 pairsQy2b)
  let pairsQy4a := @List.rec ((List BSInt × Nat) × (List BSInt × Nat))
    (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat))) []
    (fun (tu, tv) _ ih =>
      let tuT := bsTubeTrunc 96 tu
      let tvT := bsTubeTrunc 96 tv
      bsPushPair1D tuT (bsPolyIntTube (.pos 66) 125 (bsTubeMul88 96 tepA tvT)) ih)
    sBAa
  let pairsQy4 := @List.rec ((List BSInt × Nat) × (List BSInt × Nat))
    (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat))) pairsQy4a
    (fun (tu, tv) _ ih =>
      let tuT := bsTubeTrunc 96 tu
      let tvT := bsTubeTrunc 96 tv
      bsPushPair1D tuT (bsPolyIntTube (.pos 66) 125 (bsTubeMul88 96 tvT tBA)) ih)
    sepAa'
  let qyL1e := bsTube2DScaleDiv (.pos 1) 4 (bsOuterSum2D 80 80 pairsQy4)
  bsTube2DToInt (bsTube2DAdd (bsTube2DAdd qyL1a qyL1b) (bsTube2DAdd qyL1c qyL1e))

def fStageA (isCL sameBE : Bool)
    (bLz bpLz bIntLz : List Int) (eBB : Nat)
    (sbAaUvs sBAaUvs : List (List Int × List Int))
    (eLz epLz : List Int) (seAaUvs sepAaUvs : List (List Int × List Int)) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  (fStageAXy isCL sameBE bLz bpLz bIntLz eBB sbAaUvs eLz epLz sepAaUvs,
   fStageAQy isCL sameBE bLz bpLz bIntLz eBB sbAaUvs sBAaUvs eLz epLz seAaUvs sepAaUvs)

/-- Stage B Cx chunk (`len = 4` pairs × `80` columns, `u * u` at `2^44` scale). -/
def fStageBCxChunk (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int)) : List (List Int) × Nat :=
  let seSub := bsSlice off len seC2aUvs
  if seSub.isEmpty then ([], 0)
  else
    let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
    bsWithSplit112 fun s112 =>
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) ([], 0) fun mctx56 =>
    bsBindOpt (bsMkHalfSumCtxOpt 480 104) fun hsCtx104 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 seSub) [] [] with
    | (_, vE56Sub) =>
        let vBp104 := bsExtractV88 104 sbpC2aUvs
        bsWithSpine (bsPrepack44List false (bsExtractU44_72 seSub)) fun pUE =>
        bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sbpC2aUvs)) fun pUBp =>
        bsWithSpine (bsPrepackVecListFast vBp104 []) fun pvBp104 =>
        bsWithSpine (bsZipPlain pUBp pvBp104 []) fun zBp =>
        bsWithSpine (bsBuildMonomPMListFast mctx56 vE56Sub []) fun pmVE56 =>
        let t2dCxSub := bsMap2D (fun ueK =>
          let w2_2a := bsFoldl1DPready (fun wAcc (ubpL, vbpL104) =>
            let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ueK ubpL)
            bsTubeAddMul88ScalarPre 104 wAcc iv vbpL104) ([], 0) zBp
          bsApplyHalfSumFast hsCtx104 104 56 80 w2_2a) pUE []
        bsTube2DToInt (bsApplyMonomConvColsBatched mctx56 56 80 80 10 (bsZipMonomPMs pmVE56 t2dCxSub []))

def fStageBCxHalf (isCL : Bool) (off16 : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int)) : List (List Int) × Nat :=
  bsSum4IntTube2D
    (fStageBCxChunk isCL off16              4 sbpC2aUvs seC2aUvs)
    (fStageBCxChunk isCL (Nat.add off16 4)  4 sbpC2aUvs seC2aUvs)
    (fStageBCxChunk isCL (Nat.add off16 8)  4 sbpC2aUvs seC2aUvs)
    (fStageBCxChunk isCL (Nat.add off16 12) 4 sbpC2aUvs seC2aUvs)

/-- Stage B tensor chunk (`len = 4` outer rows, `u * u` at `2^44` scale). -/
def fStageBTenChunk (isCL sameBE : Bool) (off len : Nat)
    (sbC2aUvs seC2aUvs : List (List Int × List Int)) : List (List Int) × Nat :=
  let sbSub := bsSlice off len sbC2aUvs
  if sbSub.isEmpty then ([], 0)
  else
    let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
    let seEff := if sameBE then sbC2aUvs else seC2aUvs
    bsWithSplit112 fun s112 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    match bsSplitU72VA aff2aToA 96 (bsUvs44ToT88 sbSub) [] [],
          bsSplitU72VA aff2aToA 96 (bsUvs44ToT88 seEff) [] [] with
    | (_, vBA), (_, vEA) =>
        bsWithSpine (bsPrepack44List false (bsExtractU44_72 seEff)) fun pUE =>
        bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sbSub)) fun pUB =>
        bsWithSpine (bsPrepackVecListFast vEA []) fun pvEA =>
        bsWithSpine (bsZipPlain pUE pvEA []) fun zE =>
        bsWithSpine (bsZipPlain pUB vBA []) fun zB =>
        let pairsTen := @List.rec (BSPacked1D × (List BSInt × Nat))
          (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat))) []
          (fun (ubL, vbLA) _ ih =>
            let w1A := bsFoldl1DPready (fun wAcc (ueK, veKA) =>
              let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ueK ubL)
              bsTubeAddMul88ScalarPre 96 wAcc iv veKA) ([], 0) zE
            bsPushPair1D w1A vbLA ih)
          zB
        bsTube2DToInt (bsOuterSum2D 80 80 pairsTen)

def fStageBJoinTen (sameBE : Bool)
    (cXyBase0 xyL4TenInt cx0 cx1 cySrc0 cySrc1 : List (List Int) × Nat) :
    List (List Int) × Nat :=
  let xyL4Ten := bsTube2DOfInt xyL4TenInt
  let accL4Cx := bsTube2DAdd (bsTube2DOfInt cx0) (bsTube2DOfInt cx1)
  let cySrcSum :=
    if sameBE then accL4Cx
    else bsTube2DAdd (bsTube2DOfInt cySrc0) (bsTube2DOfInt cySrc1)
  fOptBind (bsForceTube2DOpt (bsMat2DTranspose 80 80 cySrcSum.1, cySrcSum.2)) ([], 0) fun accL4Cy =>
  bsTube2DToInt (bsTube2DAdd (bsTube2DOfInt cXyBase0)
    (bsTube2DAdd (bsTube2DAdd xyL4Ten (bsTube2DScaleDiv (.pos 1) 2 accL4Cx))
                 (bsTube2DScaleDiv (.pos 1) 2 accL4Cy)))

def fStageBJoin (isCL sameBE : Bool)
    (sbC2aUvs seC2aUvs : List (List Int × List Int))
    (cXyBase0 cx0 cx1 cySrc0 cySrc1 : List (List Int) × Nat) :
    List (List Int) × Nat :=
  let tenAll := bsSum8IntTube2D
    (fStageBTenChunk isCL sameBE 0  4 sbC2aUvs seC2aUvs)
    (fStageBTenChunk isCL sameBE 4  4 sbC2aUvs seC2aUvs)
    (fStageBTenChunk isCL sameBE 8  4 sbC2aUvs seC2aUvs)
    (fStageBTenChunk isCL sameBE 12 4 sbC2aUvs seC2aUvs)
    (fStageBTenChunk isCL sameBE 16 4 sbC2aUvs seC2aUvs)
    (fStageBTenChunk isCL sameBE 20 4 sbC2aUvs seC2aUvs)
    (fStageBTenChunk isCL sameBE 24 4 sbC2aUvs seC2aUvs)
    (fStageBTenChunk isCL sameBE 28 4 sbC2aUvs seC2aUvs)
  fStageBJoinTen sameBE cXyBase0 tenAll cx0 cx1 cySrc0 cySrc1

/-- Stage C1 chunk (`len = 4` pairs × `128` 1D modes, `u * u` at `2^44` scale). -/
def fStageC1Chunk (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) : List Int × Nat :=
  let sbpSub := bsSlice off len sbpC2aUvs
  if sbpSub.isEmpty then ([], 0)
  else
    let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
    bsWithSplit112 fun s112 =>
    fOptBind (bsMkMonomFastCtxOpt 88 1728 1408) ([], 0) fun mctx128 =>
    let vSub   := bsExtractV88 128 sbpSub
    let vEp2a  := bsExtractV88 128 sepC2aUvs
    bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
    bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sepC2aUvs)) fun pUEp =>
    bsWithSpine (bsPrepackVecListFast vEp2a []) fun pvEp2a =>
    bsWithSpine (bsZipPlain pUEp pvEp2a []) fun zEp =>
    let wSub := bsMap1D (fun ubpK =>
      bsFoldl1DPready (fun wAcc (uepL, vepL2a) =>
        let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ubpK uepL)
        bsTubeAddMul88ScalarPre 128 wAcc iv vepL2a) ([], 0) zEp) pUBp []
    fOptBind (bsForceTube1DOpt (bsMkLinT 264 125)) ([], 0) fun tt2a =>
    bsWithSpine (bsBuildMonomPMListFast mctx128 vSub []) fun pmSub =>
    let rhsSub := bsMap1D (fun w2 => bsTubeMul88 128 tt2a w2) wSub []
    bsTube1DToInt (bsApplyMonomSumFast mctx128 2 128 (bsZipMonomPM1D pmSub rhsSub []))

def fStageC1All (isCL : Bool)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) : List Int × Nat :=
  bsSum8IntTube1D
    (fStageC1Chunk isCL 0  4 sbpC2aUvs sepC2aUvs)
    (fStageC1Chunk isCL 4  4 sbpC2aUvs sepC2aUvs)
    (fStageC1Chunk isCL 8  4 sbpC2aUvs sepC2aUvs)
    (fStageC1Chunk isCL 12 4 sbpC2aUvs sepC2aUvs)
    (fStageC1Chunk isCL 16 4 sbpC2aUvs sepC2aUvs)
    (fStageC1Chunk isCL 20 4 sbpC2aUvs sepC2aUvs)
    (fStageC1Chunk isCL 24 4 sbpC2aUvs sepC2aUvs)
    (fStageC1Chunk isCL 28 4 sbpC2aUvs sepC2aUvs)

/-- Stage C2 chunk (`len = 4` pairs × `80` columns, `u * u` at `2^44` scale). -/
def fStageC2Chunk (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) : List (List Int) × Nat :=
  let sbpSub := bsSlice off len sbpC2aUvs
  if sbpSub.isEmpty then ([], 0)
  else
    let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
    bsWithSplit112 fun s112 =>
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) ([], 0) fun mctx56 =>
    bsBindOpt (bsMkHalfSumCtxOpt 480 104) fun hsCtx104 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [] with
    | (_, vBp56Sub) =>
        let vEp104 := bsExtractV88 104 sepC2aUvs
        bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
        bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sepC2aUvs)) fun pUEp =>
        bsWithSpine (bsPrepackVecListFast vEp104 []) fun pvEp104 =>
        bsWithSpine (bsZipPlain pUEp pvEp104 []) fun zEp =>
        let w2Sub := bsMap1D (fun ubpK =>
          bsFoldl1DPready (fun wAcc (uepL, vepL104) =>
            let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ubpK uepL)
            bsTubeAddMul88ScalarPre 104 wAcc iv vepL104) ([], 0) zEp) pUBp []
        fOptBind (bsForceTube1DOpt (bsMkLinT 132 125)) ([], 0) fun ttA =>
        let negVBp56 := bsMap1D (bsTubeScale (.neg 1)) vBp56Sub []
        bsWithSpine (bsBuildMonomPMListFast mctx56 negVBp56 []) fun pmNegVBp =>
        let t2dCtCols := bsMap2D (fun w2 =>
          match bsApplyHalfSumFast hsCtx104 104 56 80 w2 with
          | (mHs, eHs) =>
              let mHsT := bsMat2DTranspose 56 80 mHs
              match bsMulMatColsByLinN 56 ttA mHsT [] (bsCeilDiv (Nat.mul 132 eHs) 125) with
              | (mcT, eCm) => (bsMat2DTranspose 80 56 mcT, eCm)) w2Sub []
        bsTube2DToInt (bsApplyMonomConvColsBatched mctx56 56 80 80 10 (bsZipMonomPMs pmNegVBp t2dCtCols []))

def fStageC2Half (isCL : Bool) (off16 : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) : List (List Int) × Nat :=
  bsSum4IntTube2D
    (fStageC2Chunk isCL off16              4 sbpC2aUvs sepC2aUvs)
    (fStageC2Chunk isCL (Nat.add off16 4)  4 sbpC2aUvs sepC2aUvs)
    (fStageC2Chunk isCL (Nat.add off16 8)  4 sbpC2aUvs sepC2aUvs)
    (fStageC2Chunk isCL (Nat.add off16 12) 4 sbpC2aUvs sepC2aUvs)

def fStageC3Join
    (cXyBase1 : List (List Int) × Nat)
    (csAll : List Int × Nat)
    (ctC0 ctC1 : List (List Int) × Nat) : List (List Int) × Nat :=
  let csL4Sum := bsTube1DOfInt csAll
  let ctCS := bsTube2DAdd (bsTube2DOfInt ctC0) (bsTube2DOfInt ctC1)
  fOptBind (bsForceTube2DOpt (bsMat2DTranspose 80 80 ctCS.1, ctCS.2)) ([], 0) fun ctRS =>
  let accL4Ct := bsTube2DAdd (bsTube2DAdd ctCS ctRS) (bsApplyHalfSum1Shot 577 128 80 80 csL4Sum)
  bsTube2DToInt (bsTube2DAdd (bsTube2DOfInt cXyBase1) (bsTube2DScaleDiv (.pos 1) 4 accL4Ct))

/-- Stage Da (`Qy` sub-stage): Line 2 Part 1 + `Qy` restriction (`56 × 56`). -/
def fStageDaQy (isCL sameBE : Bool)
    (bpLz : List Int) (sbpAaUvs : List (List Int × List Int))
    (epLz : List Int) (sepAaUvs : List (List Int × List Int))
    (cQyBase0 : List (List Int) × Nat) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  let pBLa  : BSInt := if isCL then .neg 19 else .neg 15
  let qLa   : Nat   := if isCL then 30 else 26
  let pBAcm : BSInt := if isCL then .neg 3 else .neg 7
  let pAAcm : BSInt := if isCL then .pos 8 else .pos 4
  let pBAup : BSInt := if isCL then .pos 8 else .pos 4
  let pAAup : BSInt := if isCL then .pos 3 else .pos 7
  let cMaxNum : Nat := if isCL then 96 else 48
  let d := (([], 0), ([], 0))
  bsBindOpt (bsMkAffFastCtxOpt 832 98 pBAcm pAAcm 11) fun affAcm =>
  bsBindOpt (bsMkAffFastCtxOpt 832 98 pBAup pAAup 11) fun affAup =>
  fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt bpLz) 0))) d fun tbpA =>
  fOptBind (bsForceTube1DOpt (if sameBE then tbpA else bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt epLz) 0))) d fun tepA =>
  fOptBind (bsForceTube1DOpt (bsMkLinT 132 125)) d fun ttA =>
  fOptBind (bsForceTube1DOpt (bsTubeMul88 8 ttA ttA)) d fun tt2A =>
  fOptBind (bsForceTube1DOpt ([.pos (Nat.div (Nat.mul cMaxNum bsP2_88) 125)], 1)) d fun tcmConst =>
  fOptBind (bsForceTube1DOpt (bsTubeMul88 4 tcmConst tcmConst)) d fun tcm2Const =>
  bsWithSpine (bsUvs44ToT88 sbpAaUvs) fun sbpAa =>
  bsWithSpine (if sameBE then sbpAa else bsUvs44ToT88 sepAaUvs) fun sepAa =>
  let pairsL2P1 := bsAppendPlain (bsMapPlain (fun p => (p, tepA)) sbpAa [])
                                 (bsMapPlain (fun p => (p, tbpA)) sepAa [])
  let pairsDaQy := @List.rec (((List BSInt × Nat) × (List BSInt × Nat)) × (List BSInt × Nat))
    (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat)) × List ((List BSInt × Nat) × (List BSInt × Nat)))
    ([], [])
    (fun ((tu, tv), tBCh) _ ih =>
      match ih with
      | (pI, pII) =>
          let tuT := bsTubeTrunc 96 tu
          let tvT := bsTubeTrunc 96 tv
          let vbP := bsTubeMul88 96 tvT tBCh
          let p0  := bsPolyIntTube (.pos 66) 125 vbP
          let p2  := bsPolyIntTube (.pos 66) 125 (bsTubeMul88 96 tt2A vbP)
          let p2Cm := bsTubeEvalAtEnd (bsApplyAffFast affAcm pBAcm pAAcm 11 p2.1 p2.2)
          let p0Cm := bsTubeEvalAtEnd (bsApplyAffFast affAcm pBAcm pAAcm 11 p0.1 p0.2)
          let fyII := bsTubeAdd (bsTubeSub p2Cm (bsTubeMul88 4 tcm2Const p0Cm)) (bsTubeMul88 96 tcm2Const p0)
          (bsPushPair1D tuT p2 pI, bsPushPair1D tuT fyII pII))
    pairsL2P1
  match pairsDaQy with
  | (pI, pII) =>
      let accL2P1I  := bsOuterSum2D 80 80 pI
      let accL2P1II := bsOuterSum2D 80 80 pII
      let cQyBase0S := bsTube2DOfInt cQyBase0
      let cQyGI  := bsTube2DAdd cQyBase0S (bsTube2DScaleDiv (.pos 1) 8 accL2P1I)
      let cQyGII := bsTube2DAdd cQyBase0S (bsTube2DScaleDiv (.pos 1) 8 accL2P1II)
      (bsTube2DToInt (bsRestrictYRectFast affAcm pBAcm pAAcm 11 56 56 cQyGI),
       bsTube2DToInt (bsRestrictYRectFast affAup pBAup pAAup 11 56 56 cQyGII))

/-- Stage Da (`a2Ia, a2IIa` chunk, `len = 8`). -/
def fStageDa2Chunk (isCL sameBE : Bool) (off len : Nat)
    (bLz : List Int) (sbpAaUvs : List (List Int × List Int))
    (eLz : List Int) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  let sub := bsSlice off len sbpAaUvs
  if sub.isEmpty then (([], 0), ([], 0))
  else
    let pBLa  : BSInt := if isCL then .neg 19 else .neg 15
    let qLa   : Nat   := if isCL then 30 else 26
    let cMaxNum : Nat := if isCL then 96 else 48
    let d := (([], 0), ([], 0))
    fOptBind (bsMkMonomFastCtxOpt 88 1728 1408) d fun mctx96 =>
    fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt bLz) 0))) d fun tbA =>
    fOptBind (bsForceTube1DOpt (if sameBE then tbA else bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt eLz) 0))) d fun teA =>
    fOptBind (bsForceTube1DOpt (bsMkLinT 132 125)) d fun ttA =>
    fOptBind (bsForceTube1DOpt ([.pos (Nat.div (Nat.mul cMaxNum bsP2_88) 125)], 1)) d fun tcmConst =>
    fOptBind (bsForceTube1DOpt (bsTubeMul88 96 ttA teA)) d fun teTA =>
    fOptBind (bsMkMonomPMFastOpt mctx96 teA) d fun pmTeA =>
    fOptBind (bsMkMonomPMFastOpt mctx96 teTA) d fun pmTeTA =>
    bsWithSpine (bsUvs44ToT88 sub) fun sbpAa =>
    let pairsDa2 := @List.rec ((List BSInt × Nat) × (List BSInt × Nat))
      (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat)) × List ((List BSInt × Nat) × (List BSInt × Nat)))
      ([], [])
      (fun (tu, tv) _ ih =>
        match ih with
        | (p2I, p2II) =>
            let tuT := bsTubeTrunc 96 tu
            let tvT := bsTubeTrunc 96 tv
            let nTu := bsTubeScale (.neg 1) tuT
            let cx0 := bsApplyMonomSumFast mctx96 1 80 [(pmTeA, tuT)]
            let nCx0 := bsTubeScale (.neg 1) cx0
            let cy0 := bsApplyMonomSumFast mctx96 1 80 [(pmTeA, tvT)]
            let cy1 := bsApplyMonomSumFast mctx96 1 80 [(pmTeTA, tvT)]
            let p2I' := bsPushPair1D nTu cy1
              (bsPushPair1D nCx0 (bsTubeMul88 96 ttA tvT)
                (bsPushPair1D tuT (bsTubeMul88 96 ttA cy0) p2I))
            let p2II' := bsPushPair1D nCx0 (bsTubeMul88 96 tcmConst tvT) p2II
            (p2I', p2II'))
      sbpAa
    match pairsDa2 with
    | (p2I, p2II) =>
        (bsTube2DToInt (bsOuterSum2D 80 80 p2I), bsTube2DToInt (bsOuterSum2D 80 80 p2II))

def fStageDa2 (isCL sameBE : Bool)
    (bLz : List Int) (sbpAaUvs : List (List Int × List Int))
    (eLz : List Int) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  bsSum4IntTube2DPair
    (fStageDa2Chunk isCL sameBE 0  8 bLz sbpAaUvs eLz)
    (fStageDa2Chunk isCL sameBE 8  8 bLz sbpAaUvs eLz)
    (fStageDa2Chunk isCL sameBE 16 8 bLz sbpAaUvs eLz)
    (fStageDa2Chunk isCL sameBE 24 8 bLz sbpAaUvs eLz)

/-- Stage Da (`a8Ia, a4IIa` chunk, `len = 8`). -/
def fStageDa84Chunk (isCL sameBE : Bool) (off len : Nat)
    (bpLz : List Int) (sbpAaUvs : List (List Int × List Int))
    (epLz : List Int) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  let sub := bsSlice off len sbpAaUvs
  if sub.isEmpty then (([], 0), ([], 0))
  else
    let pBLa  : BSInt := if isCL then .neg 19 else .neg 15
    let qLa   : Nat   := if isCL then 30 else 26
    let cMaxNum : Nat := if isCL then 96 else 48
    let d := (([], 0), ([], 0))
    fOptBind (bsMkMonomFastCtxOpt 88 1728 1408) d fun mctx96 =>
    fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt bpLz) 0))) d fun tbpA =>
    fOptBind (bsForceTube1DOpt (if sameBE then tbpA else bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt epLz) 0))) d fun tepA =>
    fOptBind (bsForceTube1DOpt (bsMkLinT 132 125)) d fun ttA =>
    fOptBind (bsForceTube1DOpt (bsTubeMul88 8 ttA ttA)) d fun tt2A =>
    fOptBind (bsForceTube1DOpt ([.pos (Nat.div (Nat.mul cMaxNum bsP2_88) 125)], 1)) d fun tcmConst =>
    fOptBind (bsForceTube1DOpt (bsTubeMul88 4 tcmConst tcmConst)) d fun tcm2Const =>
    fOptBind (bsForceTube1DOpt (bsTubeDivNat 2 tcm2Const)) d fun tHalfCm2 =>
    fOptBind (bsForceTube1DOpt (bsTubeMul88 96 ttA tepA)) d fun tepTA =>
    fOptBind (bsForceTube1DOpt (bsTubeMul88 96 tt2A tepA)) d fun tepT2A =>
    fOptBind (bsMkMonomPMFastOpt mctx96 tepA) d fun pmTepA =>
    fOptBind (bsMkMonomPMFastOpt mctx96 tepTA) d fun pmTepTA =>
    fOptBind (bsMkMonomPMFastOpt mctx96 tepT2A) d fun pmTepT2A =>
    bsWithSpine (bsUvs44ToT88 sub) fun sbpAa =>
    let pairsDa84 := @List.rec ((List BSInt × Nat) × (List BSInt × Nat))
      (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat)) × List ((List BSInt × Nat) × (List BSInt × Nat)))
      ([], [])
      (fun (tu, tv) _ ih =>
        match ih with
        | (p8I, p4II) =>
            let tuT := bsTubeTrunc 96 tu
            let tvT := bsTubeTrunc 96 tv
            let nTu := bsTubeScale (.neg 1) tuT
            let fy0 := bsApplyMonomSumFast mctx96 1 80 [(pmTepA, tvT)]
            let fy1 := bsApplyMonomSumFast mctx96 1 80 [(pmTepTA, tvT)]
            let fy2 := bsApplyMonomSumFast mctx96 1 80 [(pmTepT2A, tvT)]
            let p8I'  := bsPushPair1D nTu fy2 p8I
            let p4II' := bsPushPair1D nTu (bsTubeSub (bsTubeMul88 96 tcmConst fy1) (bsTubeMul88 96 tHalfCm2 fy0)) p4II
            (p8I', p4II'))
      sbpAa
    match pairsDa84 with
    | (p8I, p4II) =>
        (bsTube2DToInt (bsOuterSum2D 80 80 p8I), bsTube2DToInt (bsOuterSum2D 80 80 p4II))

def fStageDa84 (isCL sameBE : Bool)
    (bpLz : List Int) (sbpAaUvs : List (List Int × List Int))
    (epLz : List Int) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  bsSum4IntTube2DPair
    (fStageDa84Chunk isCL sameBE 0  8 bpLz sbpAaUvs epLz)
    (fStageDa84Chunk isCL sameBE 8  8 bpLz sbpAaUvs epLz)
    (fStageDa84Chunk isCL sameBE 16 8 bpLz sbpAaUvs epLz)
    (fStageDa84Chunk isCL sameBE 24 8 bpLz sbpAaUvs epLz)

def fStageDa (isCL sameBE : Bool)
    (bLz bpLz : List Int) (sbpAaUvs : List (List Int × List Int))
    (eLz epLz : List Int) (sepAaUvs : List (List Int × List Int))
    (cQyBase0 : List (List Int) × Nat) :
    (List (List Int) × Nat) × (List (List Int) × Nat) ×
    (List (List Int) × Nat) × (List (List Int) × Nat) ×
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  let qy  := fStageDaQy isCL sameBE bpLz sbpAaUvs epLz sepAaUvs cQyBase0
  let a2  := fStageDa2  isCL sameBE bLz sbpAaUvs eLz
  let a84 := fStageDa84 isCL sameBE bpLz sbpAaUvs epLz
  (qy.1, qy.2, a2.1, a2.2, a84.1, a84.2)

/-- Stage Db (`I` chunk, `len = 8` + `Join`). -/
def fStageDbIChunk (isCL : Bool) (off len : Nat)
    (bLz bpLz : List Int) (sepAaUvs : List (List Int × List Int)) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  let sub := bsSlice off len sepAaUvs
  if sub.isEmpty then (([], 0), ([], 0))
  else
    let pBLa  : BSInt := if isCL then .neg 19 else .neg 15
    let qLa   : Nat   := if isCL then 30 else 26
    let d := (([], 0), ([], 0))
    fOptBind (bsMkMonomFastCtxOpt 88 1728 1408) d fun mctx96 =>
    fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt bLz) 0))) d fun tbA =>
    fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt bpLz) 0))) d fun tbpA =>
    fOptBind (bsForceTube1DOpt (bsMkLinT 132 125)) d fun ttA =>
    fOptBind (bsForceTube1DOpt (bsTubeMul88 8 ttA ttA)) d fun tt2A =>
    fOptBind (bsForceTube1DOpt (bsTubeMul88 96 ttA tbA)) d fun tbTA =>
    fOptBind (bsForceTube1DOpt (bsTubeMul88 96 tt2A tbpA)) d fun tbpT2A =>
    fOptBind (bsMkMonomPMFastOpt mctx96 tbpA) d fun pmTbpA =>
    fOptBind (bsMkMonomPMFastOpt mctx96 tbTA) d fun pmTbTA =>
    fOptBind (bsMkMonomPMFastOpt mctx96 tbpT2A) d fun pmTbpT2A =>
    bsWithSpine (bsUvs44ToT88 sub) fun sepAa =>
    let pairsDbI := @List.rec ((List BSInt × Nat) × (List BSInt × Nat))
      (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat)) × List ((List BSInt × Nat) × (List BSInt × Nat)))
      ([], [])
      (fun (tu, tv) _ ih =>
        match ih with
        | (p2I, p8I) =>
            let tuT := bsTubeTrunc 96 tu
            let tvT := bsTubeTrunc 96 tv
            let nTu := bsTubeScale (.neg 1) tuT
            let by1 := bsApplyMonomSumFast mctx96 1 80 [(pmTbTA, tvT)]
            let p2I' := bsPushPair1D nTu by1 p2I
            let fx0 := bsApplyMonomSumFast mctx96 1 80 [(pmTbpA, tuT)]
            let nFx0 := bsTubeScale (.neg 1) fx0
            let fy0 := bsApplyMonomSumFast mctx96 1 80 [(pmTbpA, tvT)]
            let fy2 := bsApplyMonomSumFast mctx96 1 80 [(pmTbpT2A, tvT)]
            let p8I' := bsPushPair1D nTu fy2
              (bsPushPair1D nFx0 (bsTubeMul88 96 tt2A tvT)
                (bsPushPair1D tuT (bsTubeMul88 96 tt2A fy0) p8I))
            (p2I', p8I'))
      sepAa
    match pairsDbI with
    | (p2I, p8I) =>
        (bsTube2DToInt (bsOuterSum2D 80 80 p2I), bsTube2DToInt (bsOuterSum2D 80 80 p8I))

def fStageDbIJoin (isCL sameBE : Bool)
    (bLz eLz : List Int) (cXyBase a2Ia a8Ia : List (List Int) × Nat)
    (dbSum : (List (List Int) × Nat) × (List (List Int) × Nat)) :
    List (List Int) × Nat :=
  let pBLa  : BSInt := if isCL then .neg 19 else .neg 15
  let qLa   : Nat   := if isCL then 30 else 26
  let pBAcm : BSInt := if isCL then .neg 3 else .neg 7
  let pAAcm : BSInt := if isCL then .pos 8 else .pos 4
  let dDb := ([], 0)
  bsBindOpt (bsMkAffFastCtxOpt 832 98 pBAcm pAAcm 11) fun affAcm =>
  fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt bLz) 0))) dDb fun tbA =>
  fOptBind (bsForceTube1DOpt (if sameBE then tbA else bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt eLz) 0))) dDb fun teA =>
  fOptBind (bsForceTube1DOpt (bsMkLinT 132 125)) dDb fun ttA =>
  let cXyBaseS := bsTube2DOfInt cXyBase
  let cXyGI0 := bsTube2DAdd cXyBaseS (bsTube2DScaleDiv (.neg 1) 1 (bsTube2DOuter 80 teA (bsTubeMul88 96 ttA tbA)))
  let acc42_2I := bsTube2DAdd (bsTube2DOfInt a2Ia) (bsTube2DOfInt dbSum.1)
  let acc42_8I := bsTube2DAdd (bsTube2DOfInt a8Ia) (bsTube2DOfInt dbSum.2)
  let cXyGI := bsTube2DAdd cXyGI0 (bsTube2DAdd (bsTube2DScaleDiv (.pos 1) 2 acc42_2I) (bsTube2DScaleDiv (.pos 1) 8 acc42_8I))
  bsTube2DToInt (bsRestrictYRectFast affAcm pBAcm pAAcm 11 56 56 cXyGI)

def fStageDbI (isCL sameBE : Bool)
    (bLz bpLz eLz : List Int) (sepAaUvs : List (List Int × List Int))
    (cXyBase a2Ia a8Ia : List (List Int) × Nat) :
    List (List Int) × Nat :=
  let dbSum := bsSum4IntTube2DPair
    (fStageDbIChunk isCL 0  8 bLz bpLz sepAaUvs)
    (fStageDbIChunk isCL 8  8 bLz bpLz sepAaUvs)
    (fStageDbIChunk isCL 16 8 bLz bpLz sepAaUvs)
    (fStageDbIChunk isCL 24 8 bLz bpLz sepAaUvs)
  fStageDbIJoin isCL sameBE bLz eLz cXyBase a2Ia a8Ia dbSum

/-- Stage Db (`II` chunk, `len = 8` + `Join`). -/
def fStageDbIIChunk (isCL : Bool) (off len : Nat)
    (bLz bpLz : List Int) (sepAaUvs : List (List Int × List Int)) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  let sub := bsSlice off len sepAaUvs
  if sub.isEmpty then (([], 0), ([], 0))
  else
    let pBLa  : BSInt := if isCL then .neg 19 else .neg 15
    let qLa   : Nat   := if isCL then 30 else 26
    let cMaxNum : Nat := if isCL then 96 else 48
    let d := (([], 0), ([], 0))
    fOptBind (bsMkMonomFastCtxOpt 88 1728 1408) d fun mctx96 =>
    fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt bLz) 0))) d fun tbA =>
    fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt bpLz) 0))) d fun tbpA =>
    fOptBind (bsForceTube1DOpt (bsMkLinT 132 125)) d fun ttA =>
    fOptBind (bsForceTube1DOpt ([.pos (Nat.div (Nat.mul cMaxNum bsP2_88) 125)], 1)) d fun tcmConst =>
    fOptBind (bsForceTube1DOpt (bsTubeMul88 4 tcmConst tcmConst)) d fun tcm2Const =>
    fOptBind (bsForceTube1DOpt (bsTubeDivNat 2 tcm2Const)) d fun tHalfCm2 =>
    fOptBind (bsForceTube1DOpt (bsTubeSub (bsTubeMul88 8 tcmConst ttA) tHalfCm2)) d fun tLiny =>
    fOptBind (bsForceTube1DOpt (bsTubeMul88 96 ttA tbpA)) d fun tbpTA =>
    fOptBind (bsMkMonomPMFastOpt mctx96 tbA) d fun pmTbA =>
    fOptBind (bsMkMonomPMFastOpt mctx96 tbpA) d fun pmTbpA =>
    fOptBind (bsMkMonomPMFastOpt mctx96 tbpTA) d fun pmTbpTA =>
    bsWithSpine (bsUvs44ToT88 sub) fun sepAa =>
    let pairsDbII := @List.rec ((List BSInt × Nat) × (List BSInt × Nat))
      (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat)) × List ((List BSInt × Nat) × (List BSInt × Nat)))
      ([], [])
      (fun (tu, tv) _ ih =>
        match ih with
        | (p2II, p4II) =>
            let tuT := bsTubeTrunc 96 tu
            let tvT := bsTubeTrunc 96 tv
            let nTu := bsTubeScale (.neg 1) tuT
            let by0 := bsApplyMonomSumFast mctx96 1 80 [(pmTbA, tvT)]
            let p2II' := bsPushPair1D nTu (bsTubeMul88 96 tcmConst by0) p2II
            let fx0 := bsApplyMonomSumFast mctx96 1 80 [(pmTbpA, tuT)]
            let nFx0 := bsTubeScale (.neg 1) fx0
            let fy0 := bsApplyMonomSumFast mctx96 1 80 [(pmTbpA, tvT)]
            let fy1 := bsApplyMonomSumFast mctx96 1 80 [(pmTbpTA, tvT)]
            let p4II' := bsPushPair1D nTu (bsTubeSub (bsTubeMul88 96 tcmConst fy1) (bsTubeMul88 96 tHalfCm2 fy0))
              (bsPushPair1D nFx0 (bsTubeMul88 96 tLiny tvT)
                (bsPushPair1D tuT (bsTubeMul88 96 tLiny fy0) p4II))
            (p2II', p4II'))
      sepAa
    match pairsDbII with
    | (p2II, p4II) =>
        (bsTube2DToInt (bsOuterSum2D 80 80 p2II), bsTube2DToInt (bsOuterSum2D 80 80 p4II))

def fStageDbIIJoin (isCL sameBE : Bool)
    (bLz eLz : List Int) (cXyBase a2IIa a4IIa : List (List Int) × Nat)
    (dbSum : (List (List Int) × Nat) × (List (List Int) × Nat)) :
    List (List Int) × Nat :=
  let pBLa  : BSInt := if isCL then .neg 19 else .neg 15
  let qLa   : Nat   := if isCL then 30 else 26
  let pBAup : BSInt := if isCL then .pos 8 else .pos 4
  let pAAup : BSInt := if isCL then .pos 3 else .pos 7
  let cMaxNum : Nat := if isCL then 96 else 48
  let dDb := ([], 0)
  bsBindOpt (bsMkAffFastCtxOpt 832 98 pBAup pAAup 11) fun affAup =>
  fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt bLz) 0))) dDb fun tbA =>
  fOptBind (bsForceTube1DOpt (if sameBE then tbA else bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa (bsListOfInt eLz) 0))) dDb fun teA =>
  fOptBind (bsForceTube1DOpt ([.pos (Nat.div (Nat.mul cMaxNum bsP2_88) 125)], 1)) dDb fun tcmConst =>
  let cXyBaseS := bsTube2DOfInt cXyBase
  let cXyGII0 := bsTube2DAdd cXyBaseS (bsTube2DScaleDiv (.neg 1) 1 (bsTube2DOuter 80 teA (bsTubeMul88 96 tcmConst tbA)))
  let acc42_2II := bsTube2DAdd (bsTube2DOfInt a2IIa) (bsTube2DOfInt dbSum.1)
  let acc42_4II := bsTube2DAdd (bsTube2DOfInt a4IIa) (bsTube2DOfInt dbSum.2)
  let cXyGII := bsTube2DAdd cXyGII0 (bsTube2DAdd (bsTube2DScaleDiv (.pos 1) 2 acc42_2II) (bsTube2DScaleDiv (.pos 1) 4 acc42_4II))
  bsTube2DToInt (bsRestrictXRectFast affAup pBAup pAAup 11 80 56 56 56
    (bsRestrictYRectFast affAup pBAup pAAup 11 80 56 cXyGII))

def fStageDbII (isCL sameBE : Bool)
    (bLz bpLz eLz : List Int) (sepAaUvs : List (List Int × List Int))
    (cXyBase a2IIa a4IIa : List (List Int) × Nat) :
    List (List Int) × Nat :=
  let dbSum := bsSum4IntTube2DPair
    (fStageDbIIChunk isCL 0  8 bLz bpLz sepAaUvs)
    (fStageDbIIChunk isCL 8  8 bLz bpLz sepAaUvs)
    (fStageDbIIChunk isCL 16 8 bLz bpLz sepAaUvs)
    (fStageDbIIChunk isCL 24 8 bLz bpLz sepAaUvs)
  fStageDbIIJoin isCL sameBE bLz eLz cXyBase a2IIa a4IIa dbSum

def fStageDb (isCL sameBE : Bool)
    (bLz bpLz eLz : List Int) (sepAaUvs : List (List Int × List Int))
    (cXyBase a2Ia a2IIa a8Ia a4IIa : List (List Int) × Nat) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  (fStageDbI  isCL sameBE bLz bpLz eLz sepAaUvs cXyBase a2Ia a8Ia,
   fStageDbII isCL sameBE bLz bpLz eLz sepAaUvs cXyBase a2IIa a4IIa)

/-- Stage E1 L2+GII chunk (`len = 4` pairs × `56` columns, `u * u` at `2^44` scale). -/
def fStageE1L2GChunk (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) :
    (List (List Int) × Nat) × (List Int × Nat) :=
  let sbpSub := bsSlice off len sbpC2aUvs
  if sbpSub.isEmpty then (([], 0), ([], 0))
  else
    let cMaxNum  : Nat   := if isCL then 96 else 48
    let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) (([], 0), ([], 0)) fun mctx56 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    fOptBind (bsForceTube1DOpt (bsMkLinT cMaxNum 125)) (([], 0), ([], 0)) fun trCm =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [],
          bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sepC2aUvs) [] [] with
    | (_, vBp56Sub), (_, vEp56) =>
        bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
        match bsL2D1OuterLoop5644 intCmNum trCm (bsExtractU44_72 sepC2aUvs) vEp56 (bsExtractU44_72 sbpSub) [] [] with
        | (t2dL2Sub, gIISub) =>
            let l2ISub  := bsApplyMonomConvColsBatched mctx56 56 56 56 10 (bsZipMonomPMs pmVBp t2dL2Sub [])
            let convSub := bsApplyMonomSumFast mctx56 1 56 (bsZipMonomPM1D pmVBp gIISub [])
            (bsTube2DToInt l2ISub, bsTube1DToInt convSub)

def fStageE1L2GAll (isCL : Bool)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) :
    (List (List Int) × Nat) × (List Int × Nat) :=
  bsSum8IntTube2D1D
    (fStageE1L2GChunk isCL 0  4 sbpC2aUvs sepC2aUvs)
    (fStageE1L2GChunk isCL 4  4 sbpC2aUvs sepC2aUvs)
    (fStageE1L2GChunk isCL 8  4 sbpC2aUvs sepC2aUvs)
    (fStageE1L2GChunk isCL 12 4 sbpC2aUvs sepC2aUvs)
    (fStageE1L2GChunk isCL 16 4 sbpC2aUvs sepC2aUvs)
    (fStageE1L2GChunk isCL 20 4 sbpC2aUvs sepC2aUvs)
    (fStageE1L2GChunk isCL 24 4 sbpC2aUvs sepC2aUvs)
    (fStageE1L2GChunk isCL 28 4 sbpC2aUvs sepC2aUvs)

/-- Stage E1 L3 chunk (`len = 4` pairs × `56` columns, `u * u` at `2^44` scale). -/
def fStageE1L3Chunk (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int)) : List (List Int) × Nat :=
  let sbpSub := bsSlice off len sbpC2aUvs
  if sbpSub.isEmpty then ([], 0)
  else
    let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
    bsWithSplit112 fun s112 =>
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) ([], 0) fun mctx56 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [],
          bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 seC2aUvs) [] [] with
    | (_, vBp56Sub), (_, vE56) =>
        bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
        bsWithSpine (bsPrepack44List true  (bsExtractU44_72 seC2aUvs)) fun pUE =>
        bsWithSpine (bsZipPlain pUE vE56 []) fun zE =>
        bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
        let t2dL3Sub := bsMap2D (fun u1K =>
          let pairsL3 := @List.rec (BSPacked1D × (List BSInt × Nat))
            (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat))) []
            (fun (u2L, v2L56) _ ih =>
              let pr0 := bsPolyIntTube intCmNum 125 (bsTubeMul44To88Pre s112 72 u1K u2L)
              let myI := bsTubeSub (bsTubeEvalAtEnd pr0) pr0
              bsPushPair1D v2L56 myI ih)
            zE
          bsOuterSum2D 56 56 pairsL3) pUBp []
        bsTube2DToInt (bsApplyMonomConvColsBatched mctx56 56 56 56 10 (bsZipMonomPMs pmVBp t2dL3Sub []))

def fStageE1L3All (isCL : Bool)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int)) : List (List Int) × Nat :=
  bsSum8IntTube2D
    (fStageE1L3Chunk isCL 0  4 sbpC2aUvs seC2aUvs)
    (fStageE1L3Chunk isCL 4  4 sbpC2aUvs seC2aUvs)
    (fStageE1L3Chunk isCL 8  4 sbpC2aUvs seC2aUvs)
    (fStageE1L3Chunk isCL 12 4 sbpC2aUvs seC2aUvs)
    (fStageE1L3Chunk isCL 16 4 sbpC2aUvs seC2aUvs)
    (fStageE1L3Chunk isCL 20 4 sbpC2aUvs seC2aUvs)
    (fStageE1L3Chunk isCL 24 4 sbpC2aUvs seC2aUvs)
    (fStageE1L3Chunk isCL 28 4 sbpC2aUvs seC2aUvs)

def fStageE1Join (sameBE : Bool)
    (cQyI0 cQyII0 : List (List Int) × Nat)
    (l2gAll : (List (List Int) × Nat) × (List Int × Nat))
    (l3aAll l3bAll : List (List Int) × Nat) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  let t1A : List BSInt × Nat := ([.pos bsP2_88], 0)
  let accL2D1I := bsTube2DOfInt l2gAll.1
  let convGII  := bsTube1DOfInt l2gAll.2
  let l3aSum   := bsTube2DOfInt l3aAll
  let l3bSum   := if sameBE then l3aSum else bsTube2DOfInt l3bAll
  let accL2D1II := bsTube2DOuter 56 convGII t1A
  let cQyI1 := bsTube2DAdd (bsTube2DOfInt cQyI0)  (bsTube2DScaleDiv (.neg 1) 4 accL2D1I)
  let cQyII := bsTube2DAdd (bsTube2DOfInt cQyII0) (bsTube2DScaleDiv (.neg 1) 4 accL2D1II)
  let accL3D1I := bsTube2DAdd l3aSum l3bSum
  (bsTube2DToInt (bsTube2DAdd cQyI1 (bsTube2DScaleDiv (.pos 1) 4 accL3D1I)),
   bsTube2DToInt cQyII)

/-- Stage E2 (`l2a + l2b`, chunked via `fBuildCdAll`). -/
def fStageE2Join (sameBE : Bool)
    (cXyI0 cXyII0 : List (List Int) × Nat)
    (l2a l2b : (List (List Int) × Nat) × (List (List Int) × Nat)) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  let l2aI  := bsTube2DOfInt l2a.1
  let l2aII := bsTube2DOfInt l2a.2
  let l2bI  := if sameBE then l2aI  else bsTube2DOfInt l2b.1
  let l2bII := if sameBE then l2aII else bsTube2DOfInt l2b.2
  (bsTube2DToInt (bsTube2DAdd (bsTube2DOfInt cXyI0)  (bsTube2DScaleDiv (.pos 1) 8 (bsTube2DAdd l2aI l2bI))),
   bsTube2DToInt (bsTube2DAdd (bsTube2DOfInt cXyII0) (bsTube2DScaleDiv (.pos 1) 8 (bsTube2DAdd l2aII l2bII))))

def fStageE2 (isCL sameBE : Bool)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int))
    (cXyI0 cXyII0 : List (List Int) × Nat) :
    (List (List Int) × Nat) × (List (List Int) × Nat) :=
  let l2a := fBuildCdAll isCL true sbpC2aUvs sepC2aUvs
  let l2b := if sameBE then (([], 0), ([], 0)) else fBuildCdAll isCL true sepC2aUvs sbpC2aUvs
  fStageE2Join sameBE cXyI0 cXyII0 l2a l2b

/-- Stage E3 (`cd` via `fBuildCdAll` + `mCorrII` + `bsExactESep` -> `BK2SurrOut`). -/
def fStageE3Join (isCL sameBE : Bool)
    (bLz bpLz bIntLz : List Int) (eBB l1B l1Bp : Nat)
    (sbpC2aUvs : List (List Int × List Int))
    (ebC ebpC ebA ebpA eBA : Nat)
    (eLz epLz : List Int) (l1E l1Ep : Nat)
    (sepC2aUvs : List (List Int × List Int))
    (eeC eepC eeA eepA : Nat)
    (cXyI1 cXyII1 cQyI cQyII : List (List Int) × Nat)
    (l3a l3b l3c l3d : (List (List Int) × Nat) × (List (List Int) × Nat)) : BK2SurrOut :=
  let pBLa  : BSInt := if isCL then .neg 19 else .neg 15
  let qLa   : Nat   := if isCL then 30 else 26
  let pBLcm : BSInt := .neg 11
  let pALcm : BSInt := if isCL then .pos 4 else .pos 2
  let qLcm  : Nat   := if isCL then 15 else 13
  let pBAup : BSInt := if isCL then .pos 8 else .pos 4
  let pAAup : BSInt := if isCL then .pos 3 else .pos 7
  let pBAsh : BSInt := if isCL then .neg 8 else .neg 4
  let pAAsh : BSInt := if isCL then .pos 3 else .pos 7
  let cMaxNum  : Nat   := if isCL then 96 else 48
  let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
  let dOut0 : BK2SurrOut := { cXyI := [], cQyI := [], cXyII := [], cQyII := [], epsI := 0, epsII := 0 }
  bsWithSplit208 fun s =>
  bsBindOpt (bsMkAffFastCtxOpt 832 98 pBAup pAAup 11) fun affAup =>
  bsBindOpt (bsMkAffFastCtxOpt 832 82 pBAsh pAAsh 11) fun affAsh =>
  bsWithSpine (bsListOfInt bLz) fun bLzS =>
  bsWithSpine (bsListOfInt bpLz) fun bpLzS =>
  bsWithSpine (bsListOfInt bIntLz) fun bIntLzS =>
  bsWithSpine (bsListOfInt eLz) fun eLzS =>
  bsWithSpine (bsListOfInt epLz) fun epLzS =>
  fOptBind (bsForceTube1DOpt (bsTubeTrunc 96 (bsAffineTubeDirect pBLa (.pos 11) qLa bIntLzS eBB))) dOut0 fun tBA =>
  fOptBind (bsForceTube1DOpt (bsMkLinT cMaxNum 125)) dOut0 fun trCm =>
  fOptBind (bsForceTube1DOpt (bsTubeMul88 8 trCm trCm)) dOut0 fun tr2Cm =>
  match bsSplitU72V 128 (bsUvs44ToT88 sbpC2aUvs) [] [],
        (if sameBE then ([], []) else bsSplitU72V 128 (bsUvs44ToT88 sepC2aUvs) [] []) with
  | (uBp, vBp2a), (uEp0, vEp2a0) =>
  let uEp   := if sameBE then uBp else uEp0
  let vEp2a := if sameBE then vBp2a else vEp2a0
  let l3aI  := bsTube2DOfInt l3a.1
  let l3aII := bsTube2DOfInt l3a.2
  let l3bI  := bsTube2DOfInt l3b.1
  let l3bII := bsTube2DOfInt l3b.2
  let l3abI  := bsTube2DAdd l3aI l3bI
  let l3abII := bsTube2DAdd l3aII l3bII
  let l3cd2I  := if sameBE then l3abI  else bsTube2DAdd (bsTube2DOfInt l3c.1) (bsTube2DOfInt l3d.1)
  let l3cd2II := if sameBE then l3abII else bsTube2DAdd (bsTube2DOfInt l3c.2) (bsTube2DOfInt l3d.2)
  let accL3CdI  := bsTube2DAdd l3abI l3cd2I
  let accL3CdII := bsTube2DAdd l3abII l3cd2II
  let cXyIS  := bsTube2DAdd (bsTube2DOfInt cXyI1)  (bsTube2DScaleDiv (.neg 1) 4 accL3CdI)
  let cXyII2 := bsTube2DAdd (bsTube2DOfInt cXyII1) (bsTube2DScaleDiv (.neg 1) 4 accL3CdII)
  let eRev  := bsTubeRevExact (bsTubeTrunc 72 (bsAffineTubeDirect pBLcm pALcm qLcm eLzS 0))
  let bRev  := if sameBE then eRev else bsTubeRevExact (bsTubeTrunc 72 (bsAffineTubeDirect pBLcm pALcm qLcm bLzS 0))
  let bpRev := bsTubeRevExact (bsTubeTrunc 72 (bsAffineTubeDirect pBLcm pALcm qLcm bpLzS 0))
  let epRev := if sameBE then bpRev else bsTubeRevExact (bsTubeTrunc 72 (bsAffineTubeDirect pBLcm pALcm qLcm epLzS 0))
  let buildPCorr := fun (wt : List BSInt × Nat) (usV vsV2a : List (List BSInt × Nat)) =>
    let pWt := bsPrepackTube1DFast false wt
    bsWithSpine (bsPrepackListFast true usV []) fun pUs =>
    bsWithSpine (bsPrepackVecListFast vsV2a []) fun pVs =>
    bsWithSpine (bsZipPlain pUs pVs []) fun zUs =>
    bsFoldl1DPready (fun acc (uk, vk2a) =>
      let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul88Pre s 72 pWt uk)
      bsTubeAddMul88ScalarPre 128 acc iv vk2a) ([], 0) zUs
  let p2a := buildPCorr (bsTubeMul88 72 trCm eRev) uBp vBp2a
  let p2b := if sameBE then p2a else buildPCorr (bsTubeMul88 72 trCm bRev) uEp vEp2a
  let p8a := buildPCorr (bsTubeMul88 72 tr2Cm bpRev) uEp vEp2a
  let p8b := if sameBE then p8a else buildPCorr (bsTubeMul88 72 tr2Cm epRev) uBp vBp2a
  let pCorr := bsTubeSub (bsTubeDivNat 2 (bsTubeAdd p2a p2b)) (bsTubeDivNat 8 (bsTubeAdd p8a p8b))
  let mCorrII := bsRestrictXRectFast affAsh pBAsh pAAsh 11 80 56 56 56
    (bsRestrictYRectFast affAup pBAup pAAup 11 80 56 (bsApplyHalfSum1Shot 577 128 80 80 pCorr))
  let cXyIIS := bsTube2DAdd cXyII2 mCorrII
  let cQyIS  := bsTube2DOfInt cQyI
  let cQyIIS := bsTube2DOfInt cQyII
  match bsExactESep isCL bLzS bpLzS tBA eBB l1B l1Bp ebC ebpC ebA ebpA eBA
                         eLzS epLzS l1E l1Ep eeC eepC eeA eepA with
  | (eSepI, eSepII) =>
      let dOut : BK2SurrOut := { cXyI := [], cQyI := [], cXyII := [], cQyII := [], epsI := 0, epsII := 0 }
      fOptBind (bsForceNatOpt (Nat.add (Nat.add cXyIS.2 cQyIS.2) eSepI)) dOut fun epsI =>
      fOptBind (bsForceNatOpt (Nat.add (Nat.add cXyIIS.2 cQyIIS.2) eSepII)) dOut fun epsII =>
        { cXyI := bsMatToInt cXyIS.1, cQyI := bsMatToInt cQyIS.1,
          cXyII := bsMatToInt cXyIIS.1, cQyII := bsMatToInt cQyIIS.1,
          epsI := epsI, epsII := epsII }

def fStageE3 (isCL sameBE : Bool)
    (bLz bpLz bIntLz : List Int) (eBB l1B l1Bp : Nat)
    (sbC2aUvs sbpC2aUvs : List (List Int × List Int))
    (ebC ebpC ebA ebpA eBA : Nat)
    (eLz epLz : List Int) (l1E l1Ep : Nat)
    (seC2aUvs sepC2aUvs : List (List Int × List Int))
    (eeC eepC eeA eepA : Nat)
    (cXyI1 cXyII1 cQyI cQyII : List (List Int) × Nat) : BK2SurrOut :=
  let seEff  := if sameBE then sbC2aUvs  else seC2aUvs
  let sepEff := if sameBE then sbpC2aUvs else sepC2aUvs
  let l3a := fBuildCdAll isCL false seEff  sbpC2aUvs
  let l3b := fBuildCdAll isCL false sepEff sbC2aUvs
  let l3c := if sameBE then (([], 0), ([], 0)) else fBuildCdAll isCL false sbC2aUvs  sepEff
  let l3d := if sameBE then (([], 0), ([], 0)) else fBuildCdAll isCL false sbpC2aUvs seEff
  fStageE3Join isCL sameBE bLz bpLz bIntLz eBB l1B l1Bp sbpC2aUvs
    ebC ebpC ebA ebpA eBA eLz epLz l1E l1Ep sepC2aUvs eeC eepC eeA eepA
    cXyI1 cXyII1 cQyI cQyII l3a l3b l3c l3d

/-- Complete chunked `K2` surrogate builder. -/
def fBuildK2Chunked (isCL sameBE : Bool)
    (bLz bpLz bIntLz : List Int) (eBB l1B l1Bp : Nat)
    (sbC2aUvs sbpC2aUvs sbAaUvs sbpAaUvs sBAaUvs : List (List Int × List Int))
    (ebC ebpC ebA ebpA eBA : Nat)
    (eLz epLz : List Int) (l1E l1Ep : Nat)
    (seC2aUvs sepC2aUvs seAaUvs sepAaUvs : List (List Int × List Int))
    (eeC eepC eeA eepA : Nat) : BK2SurrOut :=
  let sA   := fStageA isCL sameBE bLz bpLz bIntLz eBB sbAaUvs sBAaUvs eLz epLz seAaUvs (if sameBE then sbpAaUvs else sepAaUvs)
  let seC  := if sameBE then sbC2aUvs else seC2aUvs
  let sepC := if sameBE then sbpC2aUvs else sepC2aUvs
  let bx0  := fStageBCxHalf isCL 0  sbpC2aUvs seC
  let bx1  := fStageBCxHalf isCL 16 sbpC2aUvs seC
  let by0  := if sameBE then ([], 0) else fStageBCxHalf isCL 0  sepC2aUvs sbC2aUvs
  let by1  := if sameBE then ([], 0) else fStageBCxHalf isCL 16 sepC2aUvs sbC2aUvs
  let sB   := fStageBJoin isCL sameBE sbC2aUvs seC sA.1 bx0 bx1 by0 by1
  let csAll := fStageC1All isCL sbpC2aUvs sepC
  let cc0  := fStageC2Half isCL 0  sbpC2aUvs sepC
  let cc1  := fStageC2Half isCL 16 sbpC2aUvs sepC
  let sC3  := fStageC3Join sB csAll cc0 cc1
  let sDa  := fStageDa isCL sameBE bLz bpLz sbpAaUvs eLz epLz (if sameBE then sbpAaUvs else sepAaUvs) sA.2
  let sDb  := fStageDb isCL sameBE bLz bpLz eLz (if sameBE then sbpAaUvs else sepAaUvs) sC3
                sDa.2.2.1 sDa.2.2.2.1 sDa.2.2.2.2.1 sDa.2.2.2.2.2
  let l2gAll := fStageE1L2GAll isCL sbpC2aUvs sepC
  let l3aAll := fStageE1L3All  isCL sbpC2aUvs seC
  let l3bAll := if sameBE then ([], 0) else fStageE1L3All isCL sepC2aUvs sbC2aUvs
  let sE1  := fStageE1Join sameBE sDa.1 sDa.2.1 l2gAll l3aAll l3bAll
  let sE2  := fStageE2 isCL sameBE sbpC2aUvs sepC sDb.1 sDb.2
  fStageE3 isCL sameBE bLz bpLz bIntLz eBB l1B l1Bp sbC2aUvs sbpC2aUvs
           ebC ebpC ebA ebpA eBA eLz epLz l1E l1Ep seC2aUvs sepC2aUvs eeC eepC eeA eepA
           sE2.1 sE2.2 sE1.1 sE1.2

/-! ### `@List.rec` Stage Equality Checkers, Panel Supremum Checker & Soundness Lemmas -/

def bsListIntEqRec (xs0 ys0 : List Int) : Bool :=
  @List.rec Int (fun _ => List Int → Bool)
    (fun ys => match ys with | [] => true | _ :: _ => false)
    (fun x _ ih ys =>
      match ys with
      | [] => false
      | y :: ys' => bIntEq x y && ih ys')
    xs0 ys0

theorem eq_of_bsListIntEqRec {xs : List Int} :
    ∀ {ys : List Int}, bsListIntEqRec xs ys = true → xs = ys := by
  induction xs with
  | nil =>
      intro ys h
      cases ys with
      | nil => rfl
      | cons _ _ => simp [bsListIntEqRec] at h
  | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => simp [bsListIntEqRec] at h
      | cons y ys' =>
          dsimp [bsListIntEqRec] at h
          rw [Bool.and_eq_true] at h
          rw [eq_of_bIntEq h.1, ih h.2]

def bsMat2DEqRec (A0 B0 : List (List Int)) : Bool :=
  @List.rec (List Int) (fun _ => List (List Int) → Bool)
    (fun B => match B with | [] => true | _ :: _ => false)
    (fun r _ ih B =>
      match B with
      | [] => false
      | s :: ss => bsListIntEqRec r s && ih ss)
    A0 B0

theorem eq_of_bsMat2DEqRec {A : List (List Int)} :
    ∀ {B : List (List Int)}, bsMat2DEqRec A B = true → A = B := by
  induction A with
  | nil =>
      intro B h
      cases B with
      | nil => rfl
      | cons _ _ => simp [bsMat2DEqRec] at h
  | cons r rs ih =>
      intro B h
      cases B with
      | nil => simp [bsMat2DEqRec] at h
      | cons s ss =>
          dsimp [bsMat2DEqRec] at h
          rw [Bool.and_eq_true] at h
          rw [eq_of_bsListIntEqRec h.1, ih h.2]

def bTube1DEq (got exp : List Int × Nat) : Bool :=
  bsListIntEqRec got.1 exp.1 && Nat.beq got.2 exp.2

theorem eq_of_bTube1DEq {got exp : List Int × Nat} (h : bTube1DEq got exp = true) :
    got = exp := by
  rcases got with ⟨v1, e1⟩; rcases exp with ⟨v2, e2⟩
  simp only [bTube1DEq, Bool.and_eq_true, Nat.beq_eq] at h
  rw [eq_of_bsListIntEqRec h.1, h.2]

theorem eq_of_bMat2DEq {A : List (List Int)} :
    ∀ {B : List (List Int)}, bMat2DEq A B = true → A = B := by
  induction A with
  | nil =>
      intro B h
      cases B with
      | nil => rfl
      | cons _ _ => simp [bMat2DEq] at h
  | cons r rs ih =>
      intro B h
      cases B with
      | nil => simp [bMat2DEq] at h
      | cons s ss =>
          simp only [bMat2DEq, Bool.and_eq_true] at h
          rw [eq_of_bListIntEq h.1, ih h.2]

def bTube2DEq (got exp : List (List Int) × Nat) : Bool :=
  bsMat2DEqRec got.1 exp.1 && Nat.beq got.2 exp.2

theorem eq_of_bTube2DEq {got exp : List (List Int) × Nat} (h : bTube2DEq got exp = true) :
    got = exp := by
  rcases got with ⟨m1, e1⟩; rcases exp with ⟨m2, e2⟩
  simp only [bTube2DEq, Bool.and_eq_true, Nat.beq_eq] at h
  rw [eq_of_bsMat2DEqRec h.1, h.2]

def bTube2DPairEq (got exp : (List (List Int) × Nat) × (List (List Int) × Nat)) : Bool :=
  bTube2DEq got.1 exp.1 && bTube2DEq got.2 exp.2

theorem eq_of_bTube2DPairEq {got exp : (List (List Int) × Nat) × (List (List Int) × Nat)}
    (h : bTube2DPairEq got exp = true) : got = exp := by
  rcases got with ⟨a1, b1⟩; rcases exp with ⟨a2, b2⟩
  simp only [bTube2DPairEq, Bool.and_eq_true] at h
  rw [eq_of_bTube2DEq h.1, eq_of_bTube2DEq h.2]

def bTube2D1DEq (got exp : (List (List Int) × Nat) × (List Int × Nat)) : Bool :=
  bTube2DEq got.1 exp.1 && bTube1DEq got.2 exp.2

theorem eq_of_bTube2D1DEq {got exp : (List (List Int) × Nat) × (List Int × Nat)}
    (h : bTube2D1DEq got exp = true) : got = exp := by
  rcases got with ⟨a1, b1⟩; rcases exp with ⟨a2, b2⟩
  simp only [bTube2D1DEq, Bool.and_eq_true] at h
  rw [eq_of_bTube2DEq h.1, eq_of_bTube1DEq h.2]

def bTube2D6Eq
    (got exp : (List (List Int) × Nat) × (List (List Int) × Nat) ×
               (List (List Int) × Nat) × (List (List Int) × Nat) ×
               (List (List Int) × Nat) × (List (List Int) × Nat)) : Bool :=
  bTube2DEq got.1 exp.1 && bTube2DEq got.2.1 exp.2.1 &&
  bTube2DEq got.2.2.1 exp.2.2.1 && bTube2DEq got.2.2.2.1 exp.2.2.2.1 &&
  bTube2DEq got.2.2.2.2.1 exp.2.2.2.2.1 && bTube2DEq got.2.2.2.2.2 exp.2.2.2.2.2

theorem eq_of_bTube2D6Eq
    {got exp : (List (List Int) × Nat) × (List (List Int) × Nat) ×
               (List (List Int) × Nat) × (List (List Int) × Nat) ×
               (List (List Int) × Nat) × (List (List Int) × Nat)}
    (h : bTube2D6Eq got exp = true) : got = exp := by
  rcases got with ⟨a1, b1, c1, d1, e1, f1⟩; rcases exp with ⟨a2, b2, c2, d2, e2, f2⟩
  simp only [bTube2D6Eq, Bool.and_eq_true] at h
  rw [eq_of_bTube2DEq h.1.1.1.1.1, eq_of_bTube2DEq h.1.1.1.1.2, eq_of_bTube2DEq h.1.1.1.2,
      eq_of_bTube2DEq h.1.1.2, eq_of_bTube2DEq h.1.2, eq_of_bTube2DEq h.2]

structure BSAffSpec where
  ctx : Option BSAffFastCtx
  pB  : BSInt
  pA  : BSInt
  q   : Nat

def bsMkAffSpec (bBits nMax : Nat) (pB pA : BSInt) (q : Nat) : BSAffSpec :=
  bsBindOpt (bsMkAffFastCtxOpt bBits nMax pB pA q) fun ctx =>
    { ctx := ctx, pB := pB, pA := pA, q := q }

def bsBuildAffSpecList {α : Type} (f : α → BSAffSpec) (xs0 : List α) (acc0 : List BSAffSpec) : List BSAffSpec :=
  @List.rec α (fun _ => List BSAffSpec → List BSAffSpec)
    (fun acc => bsRevPlain acc [])
    (fun x _ ih acc =>
      match f x with
      | BSAffSpec.mk ctx pB pA q => ih (BSAffSpec.mk ctx pB pA q :: acc))
    xs0 acc0

def bsRestrict2DRowsLoopFast (affY : BSAffSpec) (rs0 accM0 : List (List BSInt)) (eAcc0 : Nat) :
    List (List BSInt) × Nat :=
  @List.rec (List BSInt) (fun _ => List (List BSInt) → Nat → List (List BSInt) × Nat)
    (fun accM eAcc => (bsRevPlain accM [], eAcc))
    (fun row _ ih accM eAcc =>
      match bsApplyAffFast affY.ctx affY.pB affY.pA affY.q row 0 with
      | (ra, ea) =>
          let r' := bsNormList (bsPadTake 56 ra)
          match bsForceNatOpt (Nat.add eAcc ea) with
          | some eAcc' => ih (r' :: accM) eAcc'
          | none => ([], 0))
    rs0 accM0 eAcc0

def bsPrepYBoxFast (affY : BSAffSpec) (M : List (List BSInt)) : List (List BSInt) × Nat :=
  match bsRestrict2DRowsLoopFast affY M [] 0 with
  | (m1, e1) =>
      fOptBind (bsForceTube2DOpt (bsMat2DTranspose 56 56 m1, e1)) ([], 0) fun r => r

def bsBoxSupFromPrepFast (affX : BSAffSpec) (prepY : List (List BSInt) × Nat) : Nat :=
  bsFoldlNat (fun totAcc col =>
    match bsApplyAffFast affX.ctx affX.pB affX.pA affX.q col 0 with
    | (ca, ea) => Nat.add totAcc (Nat.add (bsL1 ca) ea)) prepY.2 prepY.1

def fCheckPanelSup11 (cXyI cQyI cXyII cQyII : List (List Int)) (epsTot88 : Nat)
    (caps1e7 : List (List Nat)) : Bool :=
  match bsMkAffSpec 832 58 (.neg 10) (.pos 1) 11 with
  | BSAffSpec.mk qdCtx qdPB qdPA qdQ =>
  let affQDiag := BSAffSpec.mk qdCtx qdPB qdPA qdQ
  bsWithSpine (bsBuildAffSpecList (fun px =>
    let pB := if Nat.ble 10 (Nat.mul 2 px) then BSInt.pos (Nat.sub (Nat.mul 2 px) 10)
              else BSInt.neg (Nat.sub 10 (Nat.mul 2 px))
    bsMkAffSpec 832 58 pB (.pos 1) 11) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] []) fun affX11 =>
  bsWithSpine (bsBuildAffSpecList (fun py =>
    let pB := if Nat.ble 3 (Nat.mul 2 py) then BSInt.pos (Nat.sub (Nat.mul 2 py) 3)
              else BSInt.neg (Nat.sub 3 (Nat.mul 2 py))
    bsMkAffSpec 832 58 pB (.pos 1) 4) [0, 1, 2, 3] []) fun affY4 =>
  bsWithSpine (bsBuildAffSpecList (fun p =>
    let pB := if Nat.ble 6 (Nat.mul 2 p) then BSInt.pos (Nat.sub (Nat.mul 2 p) 6)
              else BSInt.neg (Nat.sub 6 (Nat.mul 2 p))
    bsMkAffSpec 832 58 pB (.pos 1) 7) [0, 1, 2, 3, 4, 5, 6] []) fun aff7 =>
  bsWithSpine (bsBuildAffSpecList (fun d =>
    let pB := if Nat.ble 11 (Nat.mul 2 d) then BSInt.pos (Nat.sub (Nat.mul 2 d) 11)
              else BSInt.neg (Nat.sub 11 (Nat.mul 2 d))
    bsMkAffSpec 832 58 pB (.pos 2) 11) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] []) fun affQOff =>
  let mXyI  := bsNormMat (bsMatOfInt cXyI)
  let mQyI  := bsNormMat (bsMatOfInt cQyI)
  let mXyII := bsNormMat (bsMatOfInt cXyII)
  let mQyII := bsNormMat (bsMatOfInt cQyII)
  bsWithSpine (bsMap2D (fun ctxY => bsPrepYBoxFast ctxY mXyI)  affY4 []) fun prepXyI =>
  bsWithSpine (bsMap2D (fun ctxY => bsPrepYBoxFast ctxY mQyI)  affY4 []) fun prepQyI =>
  bsWithSpine (bsMap2D (fun ctxY => bsPrepYBoxFast ctxY mXyII) aff7  []) fun prepXyII =>
  bsWithSpine (bsMap2D (fun ctxY => bsPrepYBoxFast ctxY mQyII) aff7  []) fun prepQyII =>
  let dPrep : List (List BSInt) × Nat := ([], 0)
  bsAllPlain (fun px =>
    bsAllPlain (fun py =>
      let pHi := if Nat.ble py px then px else py
      let pLo := if Nat.ble py px then py else px
      let ctxQ :=
        if Nat.beq pHi pLo then affQDiag
        else affQOff.getD (Nat.sub (Nat.sub pHi pLo) 1) affQDiag
      let sup88 :=
        if Nat.blt pLo 4 then
          let ctxX := affX11.getD pHi affQDiag
          Nat.add (Nat.add (bsBoxSupFromPrepFast ctxX (prepXyI.getD pLo dPrep))
                           (bsBoxSupFromPrepFast ctxQ (prepQyI.getD pLo dPrep))) epsTot88
        else
          let ctxX := aff7.getD (Nat.sub pHi 4) affQDiag
          let yIdx := Nat.sub pLo 4
          Nat.add (Nat.add (bsBoxSupFromPrepFast ctxX (prepXyII.getD yIdx dPrep))
                           (bsBoxSupFromPrepFast ctxQ (prepQyII.getD yIdx dPrep))) epsTot88
      let cap := (caps1e7.getD px []).getD py 0
      Nat.ble (Nat.mul sup88 10000000) (Nat.mul cap bsP2_88)) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

end

end TruthMines.UnconditionalPrimeGaps
