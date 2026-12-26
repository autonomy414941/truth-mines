module

public import TruthMines.Results.AdderFourth.Regime3Check

/-!
# Pure `Bool`/`Nat` Kernel-Primitive Split-Mask Verifier for Regime 3 (`a ∈ [17/10, 2]`)

Translates `R3Ctx`, `TangTree`/`ThreshTree`, `stereoFgA4`, `evalMid4`, `evalLow4`, and
`checkTree3D` into pure kernel-primitive `Bool`/`Nat` arithmetic (`SInt`, `SAff4`, `CTangS`),
eliminating all `ℤ` typeclass dictionaries, `Fin 5` proof terms, `R3Ctx` closure retention, and
internal-node leaf evaluations during `decide +kernel`.
-/

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime3

open Finset Function Real
open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder
open TruthMines.Results.AdderFourth TruthMines.Results.AdderFourth.Regime1

def strictNatOpt (n : Nat) : Option Nat :=
  match Nat.add n 1 with
  | 0 => none
  | v + 1 => some v

@[simp] private theorem strictNatOpt_eq (n : Nat) : strictNatOpt n = some n := rfl

def forceNat {α : Type} [Inhabited α] (n : Nat) (k : Nat → α) : α :=
  match strictNatOpt n with
  | none => default
  | some v => k v

@[simp] private theorem forceNat_eq {α : Type} [Inhabited α] (n : Nat) (k : Nat → α) :
    forceNat n k = k n := rfl

structure SInt where
  neg : Bool
  mag : Nat

def zSInt : SInt := ⟨false, 0⟩
instance : Inhabited SInt := ⟨zSInt⟩

def SInt.toInt : SInt → ℤ
  | ⟨false, n⟩ => Int.ofNat n
  | ⟨true, n⟩ => -(Int.ofNat n)

def SInt.ofInt : ℤ → SInt
  | Int.ofNat n => forceNat n fun n => ⟨false, n⟩
  | Int.negSucc m => forceNat (Nat.add m 1) fun n => ⟨true, n⟩

@[simp] private theorem toInt_ofInt (z : ℤ) : (SInt.ofInt z).toInt = z := by
  cases z <;> rfl

def strictSOpt (x : SInt) : Option SInt :=
  match x with
  | ⟨false, m⟩ =>
    match Nat.beq m 0 with
    | true => some ⟨false, 0⟩
    | false =>
      match Nat.add m 1 with
      | 0 => none
      | v + 1 => some ⟨false, v⟩
  | ⟨true, m⟩ =>
    match Nat.beq m 0 with
    | true => some ⟨true, 0⟩
    | false =>
      match Nat.add m 1 with
      | 0 => none
      | v + 1 => some ⟨true, v⟩

@[simp] private theorem strictSOpt_eq (x : SInt) : strictSOpt x = some x := by
  rcases x with ⟨_ | _, _ | m⟩ <;> rfl

def forceS {α : Type} [Inhabited α] (x : SInt) (k : SInt → α) : α :=
  match strictSOpt x with
  | none => default
  | some v => k v

@[simp] private theorem forceS_eq {α : Type} [Inhabited α] (x : SInt) (k : SInt → α) :
    forceS x k = k x := by
  rw [forceS, strictSOpt_eq]

def sNeg : SInt → SInt
  | ⟨false, n⟩ => ⟨true, n⟩
  | ⟨true, n⟩ => ⟨false, n⟩

@[simp] private theorem toInt_sNeg (a : SInt) : (sNeg a).toInt = -a.toInt := by
  rcases a with ⟨_ | _, n⟩ <;> simp [sNeg, SInt.toInt]

def sAdd : SInt → SInt → SInt
  | ⟨false, ma⟩, ⟨false, mb⟩ => ⟨false, Nat.add ma mb⟩
  | ⟨true, ma⟩, ⟨true, mb⟩ => ⟨true, Nat.add ma mb⟩
  | ⟨false, ma⟩, ⟨true, mb⟩ =>
    match Nat.ble mb ma with
    | true => ⟨false, Nat.sub ma mb⟩
    | false => ⟨true, Nat.sub mb ma⟩
  | ⟨true, ma⟩, ⟨false, mb⟩ =>
    match Nat.ble mb ma with
    | true => ⟨true, Nat.sub ma mb⟩
    | false => ⟨false, Nat.sub mb ma⟩

private theorem nat_ble_iff (a b : Nat) : (Nat.ble a b = true) ↔ a ≤ b := by
  induction a generalizing b with
  | zero => cases b <;> simp [Nat.ble]
  | succ a ih => cases b <;> simp [Nat.ble, ih]

@[simp] private theorem toInt_sAdd (a b : SInt) : (sAdd a b).toInt = a.toInt + b.toInt := by
  rcases a with ⟨_ | _, ma⟩ <;> rcases b with ⟨_ | _, mb⟩
  · dsimp [sAdd, SInt.toInt]
  · dsimp [sAdd]
    cases h : Nat.ble mb ma
    · have hle : ¬ mb ≤ ma := fun hc => Bool.false_ne_true (h.symm.trans ((nat_ble_iff mb ma).mpr hc))
      dsimp [SInt.toInt]; omega
    · have hle : mb ≤ ma := (nat_ble_iff mb ma).mp h
      dsimp [SInt.toInt]; omega
  · dsimp [sAdd]
    cases h : Nat.ble mb ma
    · have hle : ¬ mb ≤ ma := fun hc => Bool.false_ne_true (h.symm.trans ((nat_ble_iff mb ma).mpr hc))
      dsimp [SInt.toInt]; omega
    · have hle : mb ≤ ma := (nat_ble_iff mb ma).mp h
      dsimp [SInt.toInt]; omega
  · dsimp [sAdd, SInt.toInt]; omega

def sSub (a b : SInt) : SInt := sAdd a (sNeg b)

@[simp] private theorem toInt_sSub (a b : SInt) : (sSub a b).toInt = a.toInt - b.toInt := by
  rw [sSub, toInt_sAdd, toInt_sNeg, sub_eq_add_neg]

def sMul : SInt → SInt → SInt
  | ⟨sa, ma⟩, ⟨sb, mb⟩ => ⟨Bool.xor sa sb, Nat.mul ma mb⟩

@[simp] private theorem toInt_sMul (a b : SInt) : (sMul a b).toInt = a.toInt * b.toInt := by
  rcases a with ⟨_ | _, ma⟩ <;> rcases b with ⟨_ | _, mb⟩ <;> simp [sMul, SInt.toInt]

def sAbs (a : SInt) : SInt := ⟨false, a.mag⟩

@[simp] private theorem toInt_sAbs (a : SInt) : (sAbs a).toInt = iabs a.toInt := by
  rcases a with ⟨_ | _, m⟩ <;> simp [sAbs, SInt.toInt, iabs_eq]

@[simp] private theorem ofNat_mag (a : SInt) : (Int.ofNat a.mag : ℤ) = iabs a.toInt := by
  rcases a with ⟨_ | _, m⟩ <;> simp [SInt.toInt, iabs_eq]

def sFdiv (a : SInt) (d : Nat) : SInt :=
  match a with
  | ⟨false, n⟩ => ⟨false, Nat.div n d⟩
  | ⟨true, m⟩ =>
    match Nat.beq m 0 || Nat.beq d 0 with
    | true => zSInt
    | false => ⟨true, Nat.add (Nat.div (Nat.sub m 1) d) 1⟩

@[simp] private theorem toInt_sFdiv (a : SInt) (d : Nat) :
    (sFdiv a d).toInt = a.toInt / (d : ℤ) := by
  rcases a with ⟨_ | _, _ | m⟩ <;> cases d
  · rfl
  · change (((0 / (_ + 1) : Nat) : ℤ)) = 0 / _; simp
  · change ((((m + 1) / 0 : Nat) : ℤ)) = _ / 0; simp
  · change (((m + 1) / (_ + 1) : Nat) : ℤ) = ((m + 1 : Nat) : ℤ) / ((_ + 1 : Nat) : ℤ)
    exact Int.natCast_ediv (m + 1) (_ + 1)
  · simp [sFdiv, zSInt, Nat.beq, SInt.toInt]
  · simp [sFdiv, zSInt, Nat.beq, SInt.toInt]
  · simp [sFdiv, zSInt, Nat.beq, SInt.toInt]
  · change -(Int.ofNat (m / (_ + 1) + 1)) = Int.negSucc m / Int.ofNat (_ + 1)
    rfl

def sCdiv (a : SInt) (d : Nat) : SInt :=
  sFdiv (sSub (sAdd a ⟨false, d⟩) ⟨false, 1⟩) d

@[simp] private theorem toInt_sCdiv (a : SInt) (d : Nat) :
    (sCdiv a d).toInt = cdiv a.toInt (d : ℤ) := by
  have hd : (⟨false, d⟩ : SInt).toInt = (d : ℤ) := rfl
  have h1 : (⟨false, 1⟩ : SInt).toInt = 1 := rfl
  simp [sCdiv, cdiv, hd, h1]

def sMax (a b : SInt) : SInt :=
  match sSub b a with
  | ⟨false, _ + 1⟩ => b
  | _ => a

@[simp] private theorem toInt_sMax (a b : SInt) : (sMax a b).toInt = max a.toInt b.toInt := by
  unfold sMax
  have h := toInt_sSub b a
  cases hs : sSub b a with
  | mk neg mag =>
    rw [hs] at h
    rcases neg with _ | _ <;> rcases mag with _ | m
    · change a.toInt = max a.toInt b.toInt
      change (0 : ℤ) = b.toInt - a.toInt at h
      rw [max_def]; split_ifs <;> omega
    · change b.toInt = max a.toInt b.toInt
      change ((m + 1 : Nat) : ℤ) = b.toInt - a.toInt at h
      rw [max_def]; split_ifs <;> omega
    · change a.toInt = max a.toInt b.toInt
      change -(0 : ℤ) = b.toInt - a.toInt at h
      rw [max_def]; split_ifs <;> omega
    · change a.toInt = max a.toInt b.toInt
      change -((m + 1 : Nat) : ℤ) = b.toInt - a.toInt at h
      rw [max_def]; split_ifs <;> omega

def sLe (a b : SInt) : Bool :=
  match sSub b a with
  | ⟨true, _ + 1⟩ => false
  | _ => true

@[simp] private theorem sLe_iff (a b : SInt) : sLe a b = decide (a.toInt ≤ b.toInt) := by
  unfold sLe
  have h := toInt_sSub b a
  cases hs : sSub b a with
  | mk neg mag =>
    rw [hs] at h
    rcases neg with _ | _ <;> rcases mag with _ | m
    · change true = decide (a.toInt ≤ b.toInt)
      change (0 : ℤ) = b.toInt - a.toInt at h
      symm; exact decide_eq_true (by omega)
    · change true = decide (a.toInt ≤ b.toInt)
      change ((m + 1 : Nat) : ℤ) = b.toInt - a.toInt at h
      symm; exact decide_eq_true (by omega)
    · change true = decide (a.toInt ≤ b.toInt)
      change -(0 : ℤ) = b.toInt - a.toInt at h
      symm; exact decide_eq_true (by omega)
    · change false = decide (a.toInt ≤ b.toInt)
      change -((m + 1 : Nat) : ℤ) = b.toInt - a.toInt at h
      symm; exact decide_eq_false (by omega)

def sLt (a b : SInt) : Bool :=
  match sSub b a with
  | ⟨false, _ + 1⟩ => true
  | _ => false

@[simp] private theorem sLt_iff (a b : SInt) : sLt a b = decide (a.toInt < b.toInt) := by
  unfold sLt
  have h := toInt_sSub b a
  cases hs : sSub b a with
  | mk neg mag =>
    rw [hs] at h
    rcases neg with _ | _ <;> rcases mag with _ | m
    · change false = decide (a.toInt < b.toInt)
      change (0 : ℤ) = b.toInt - a.toInt at h
      symm; exact decide_eq_false (by omega)
    · change true = decide (a.toInt < b.toInt)
      change ((m + 1 : Nat) : ℤ) = b.toInt - a.toInt at h
      symm; exact decide_eq_true (by omega)
    · change false = decide (a.toInt < b.toInt)
      change -(0 : ℤ) = b.toInt - a.toInt at h
      symm; exact decide_eq_false (by omega)
    · change false = decide (a.toInt < b.toInt)
      change -((m + 1 : Nat) : ℤ) = b.toInt - a.toInt at h
      symm; exact decide_eq_false (by omega)

def SNat : Nat := 1000000000
def twoSNat : Nat := 2000000000

private theorem int_SNat : (SNat : ℤ) = S := rfl
private theorem int_twoSNat : (twoSNat : ℤ) = 2 * S := rfl

structure SAff4 where
  c0 : SInt
  c1 : SInt
  c2 : SInt
  c3 : SInt
  c4 : SInt
  e : SInt

def zSAff4 : SAff4 := ⟨zSInt, zSInt, zSInt, zSInt, zSInt, zSInt⟩
instance : Inhabited SAff4 := ⟨zSAff4⟩

def SAff4.toIAff4 (a : SAff4) : IAff4 :=
  ⟨a.c0.toInt, a.c1.toInt, a.c2.toInt, a.c3.toInt, a.c4.toInt, a.e.toInt⟩

def SAff4.ofIAff4 (a : IAff4) : SAff4 :=
  match a with
  | ⟨c0, c1, c2, c3, c4, e⟩ =>
    ⟨SInt.ofInt c0, SInt.ofInt c1, SInt.ofInt c2, SInt.ofInt c3, SInt.ofInt c4, SInt.ofInt e⟩

@[simp] private theorem toIAff4_ofIAff4 (a : IAff4) : (SAff4.ofIAff4 a).toIAff4 = a := by
  cases a; simp [SAff4.ofIAff4, SAff4.toIAff4]

def strictSA4Opt (a : SAff4) : Option SAff4 :=
  match a with
  | ⟨c0, c1, c2, c3, c4, e⟩ =>
    match strictSOpt c0, strictSOpt c1, strictSOpt c2, strictSOpt c3, strictSOpt c4, strictSOpt e with
    | some c0, some c1, some c2, some c3, some c4, some e =>
      some ⟨c0, c1, c2, c3, c4, e⟩
    | _, _, _, _, _, _ => none

def forceSA4 {α : Type} [Inhabited α] (a : SAff4) (k : SAff4 → α) : α :=
  match strictSA4Opt a with
  | none => default
  | some v => k v

@[simp] private theorem forceSA4_eq {α : Type} [Inhabited α] (a : SAff4) (k : SAff4 → α) :
    forceSA4 a k = k a := by
  rcases a with ⟨c0, c1, c2, c3, c4, e⟩
  simp [forceSA4, strictSA4Opt]

def s4Lo (a : SAff4) : SInt :=
  match a with
  | ⟨c0, c1, c2, c3, c4, e⟩ =>
    let rad : SInt := ⟨false, Nat.add (Nat.add (Nat.add c1.mag c2.mag) c3.mag) c4.mag⟩
    sSub (sSub c0 rad) e

@[simp] private theorem toInt_s4Lo (a : SAff4) : (s4Lo a).toInt = a4Lo a.toIAff4 := by
  rcases a with ⟨c0, c1, c2, c3, c4, e⟩
  simp only [s4Lo, a4Lo, SAff4.toIAff4, toInt_sSub]
  have h1 := ofNat_mag c1; have h2 := ofNat_mag c2; have h3 := ofNat_mag c3; have h4 := ofNat_mag c4
  dsimp [SInt.toInt] at h1 h2 h3 h4 ⊢
  omega

def s4Hi (a : SAff4) : SInt :=
  match a with
  | ⟨c0, c1, c2, c3, c4, e⟩ =>
    let rad : SInt := ⟨false, Nat.add (Nat.add (Nat.add c1.mag c2.mag) c3.mag) c4.mag⟩
    sAdd (sAdd c0 rad) e

@[simp] private theorem toInt_s4Hi (a : SAff4) : (s4Hi a).toInt = a4Hi a.toIAff4 := by
  rcases a with ⟨c0, c1, c2, c3, c4, e⟩
  simp only [s4Hi, a4Hi, SAff4.toIAff4, toInt_sAdd]
  have h1 := ofNat_mag c1; have h2 := ofNat_mag c2; have h3 := ofNat_mag c3; have h4 := ofNat_mag c4
  dsimp [SInt.toInt] at h1 h2 h3 h4 ⊢
  omega

def s4M (a : SAff4) : SInt :=
  match a with
  | ⟨c0, c1, c2, c3, c4, _⟩ =>
    ⟨false, Nat.add (Nat.add (Nat.add (Nat.add c0.mag c1.mag) c2.mag) c3.mag) c4.mag⟩

@[simp] private theorem toInt_s4M (a : SAff4) : (s4M a).toInt = a4M a.toIAff4 := by
  rcases a with ⟨c0, c1, c2, c3, c4, e⟩
  simp only [s4M, a4M, SAff4.toIAff4]
  have h0 := ofNat_mag c0; have h1 := ofNat_mag c1; have h2 := ofNat_mag c2
  have h3 := ofNat_mag c3; have h4 := ofNat_mag c4
  dsimp [SInt.toInt] at h0 h1 h2 h3 h4 ⊢
  omega

def s4Add (a b : SAff4) : SAff4 :=
  match a, b with
  | ⟨a0, a1, a2, a3, a4, ae⟩, ⟨b0, b1, b2, b3, b4, be⟩ =>
    ⟨sAdd a0 b0, sAdd a1 b1, sAdd a2 b2, sAdd a3 b3, sAdd a4 b4, sAdd ae be⟩

@[simp] private theorem toIAff4_s4Add (a b : SAff4) :
    (s4Add a b).toIAff4 = a4Add a.toIAff4 b.toIAff4 := by
  rcases a with ⟨a0, a1, a2, a3, a4, ae⟩; rcases b with ⟨b0, b1, b2, b3, b4, be⟩
  simp [s4Add, a4Add, SAff4.toIAff4]

def s4Sub (a b : SAff4) : SAff4 :=
  match a, b with
  | ⟨a0, a1, a2, a3, a4, ae⟩, ⟨b0, b1, b2, b3, b4, be⟩ =>
    ⟨sSub a0 b0, sSub a1 b1, sSub a2 b2, sSub a3 b3, sSub a4 b4, sAdd ae be⟩

@[simp] private theorem toIAff4_s4Sub (a b : SAff4) :
    (s4Sub a b).toIAff4 = a4Sub a.toIAff4 b.toIAff4 := by
  rcases a with ⟨a0, a1, a2, a3, a4, ae⟩; rcases b with ⟨b0, b1, b2, b3, b4, be⟩
  simp [s4Sub, a4Sub, SAff4.toIAff4]

def s4Neg (a : SAff4) : SAff4 :=
  match a with
  | ⟨a0, a1, a2, a3, a4, ae⟩ => ⟨sNeg a0, sNeg a1, sNeg a2, sNeg a3, sNeg a4, ae⟩

@[simp] private theorem toIAff4_s4Neg (a : SAff4) :
    (s4Neg a).toIAff4 = a4Neg a.toIAff4 := by
  rcases a with ⟨a0, a1, a2, a3, a4, ae⟩
  simp [s4Neg, a4Neg, SAff4.toIAff4]

def natCdiv (n d : Nat) : Nat :=
  Nat.div (Nat.add n (Nat.sub d 1)) d

private theorem natCdiv_toInt (n d : Nat) (hd : 0 < d) :
    ((natCdiv n d : Nat) : ℤ) = cdiv (n : ℤ) (d : ℤ) := by
  unfold natCdiv cdiv
  have h1 : ((Nat.add n (Nat.sub d 1) : Nat) : ℤ) = (n : ℤ) + (d : ℤ) - 1 := by
    change ((n + (d - 1) : Nat) : ℤ) = (n : ℤ) + (d : ℤ) - 1
    omega
  rw [← h1]
  exact Int.natCast_ediv (n + (d - 1)) d

def cdivS (n : Nat) : Nat := natCdiv n SNat
def cdiv2S (n : Nat) : Nat := natCdiv n twoSNat

private theorem cdivS_toInt (n : Nat) : ((cdivS n : Nat) : ℤ) = cdiv (n : ℤ) S := by
  rw [cdivS, natCdiv_toInt n SNat (by decide), int_SNat]

private theorem cdiv2S_toInt (n : Nat) : ((cdiv2S n : Nat) : ℤ) = cdiv (n : ℤ) (2 * S) := by
  rw [cdiv2S, natCdiv_toInt n twoSNat (by decide), int_twoSNat]

private theorem natCast_natDiv (a b : Nat) : ((Nat.div a b : Nat) : ℤ) = (a : ℤ) / (b : ℤ) :=
  Int.natCast_ediv a b

def s4ScalePos (a : SAff4) (num den : Nat) : SAff4 :=
  match a with
  | ⟨a0, a1, a2, a3, a4, ae⟩ =>
    let ns : SInt := ⟨false, num⟩
    let eOut : SInt :=
      match ae, Nat.beq den 0 with
      | ⟨false, mae⟩, false => ⟨false, Nat.add (natCdiv (Nat.mul mae num) den) 5⟩
      | _, _ => sAdd (sCdiv (sMul ae ns) den) ⟨false, 5⟩
    ⟨sFdiv (sMul a0 ns) den, sFdiv (sMul a1 ns) den, sFdiv (sMul a2 ns) den,
     sFdiv (sMul a3 ns) den, sFdiv (sMul a4 ns) den, eOut⟩

@[simp] private theorem toIAff4_s4ScalePos (a : SAff4) (num den : Nat) :
    (s4ScalePos a num den).toIAff4 = a4Scale a.toIAff4 (num : ℤ) (den : ℤ) := by
  rcases a with ⟨a0, a1, a2, a3, a4, ⟨_ | _, mae⟩⟩ <;> cases den
  · have hns : (⟨false, num⟩ : SInt).toInt = (num : ℤ) := rfl
    have h5 : (⟨false, 5⟩ : SInt).toInt = 5 := rfl
    have hiabs : iabs (num : ℤ) = (num : ℤ) := by simp [iabs_eq]
    simp [s4ScalePos, a4Scale, SAff4.toIAff4, hns, h5, hiabs]
  · rename_i d
    have hns : (⟨false, num⟩ : SInt).toInt = (num : ℤ) := rfl
    have hiabs : iabs (num : ℤ) = (num : ℤ) := by simp [iabs_eq]
    have hc := natCdiv_toInt (mae * num) (d + 1) (Nat.succ_pos d)
    simp only [s4ScalePos, a4Scale, SAff4.toIAff4, bindA4_eq, id_eq,
      toInt_sFdiv, toInt_sMul, hns, hiabs, Nat.beq]
    dsimp [SInt.toInt]
    push_cast at hc ⊢
    rw [hc]
  · have hns : (⟨false, num⟩ : SInt).toInt = (num : ℤ) := rfl
    have h5 : (⟨false, 5⟩ : SInt).toInt = 5 := rfl
    have hiabs : iabs (num : ℤ) = (num : ℤ) := by simp [iabs_eq]
    simp [s4ScalePos, a4Scale, SAff4.toIAff4, hns, h5, hiabs]
  · have hns : (⟨false, num⟩ : SInt).toInt = (num : ℤ) := rfl
    have h5 : (⟨false, 5⟩ : SInt).toInt = 5 := rfl
    have hiabs : iabs (num : ℤ) = (num : ℤ) := by simp [iabs_eq]
    simp [s4ScalePos, a4Scale, SAff4.toIAff4, hns, h5, hiabs]

def s4MulGen (a b : SAff4) : SAff4 :=
  match a, b with
  | ⟨a0, a1, a2, a3, a4, ae⟩, ⟨b0, b1, b2, b3, b4, be⟩ =>
    let p00 := sMul a0 b0
    let p11 := sMul a1 b1
    let p22 := sMul a2 b2
    let p33 := sMul a3 b3
    let p44 := sMul a4 b4
    let c0 := sFdiv (sAdd (sAdd (sAdd (sAdd (sMul ⟨false, 2⟩ p00) p11) p22) p33) p44) twoSNat
    let c1 := sFdiv (sAdd (sMul a0 b1) (sMul a1 b0)) SNat
    let c2 := sFdiv (sAdd (sMul a0 b2) (sMul a2 b0)) SNat
    let c3 := sFdiv (sAdd (sMul a0 b3) (sMul a3 b0)) SNat
    let c4 := sFdiv (sAdd (sMul a0 b4) (sMul a4 b0)) SNat
    let diag := Nat.add (Nat.add (Nat.add p11.mag p22.mag) p33.mag) p44.mag
    let c12 := (sAdd (sMul a1 b2) (sMul a2 b1)).mag
    let c13 := (sAdd (sMul a1 b3) (sMul a3 b1)).mag
    let c14 := (sAdd (sMul a1 b4) (sMul a4 b1)).mag
    let c23 := (sAdd (sMul a2 b3) (sMul a3 b2)).mag
    let c24 := (sAdd (sMul a2 b4) (sMul a4 b2)).mag
    let c34 := (sAdd (sMul a3 b4) (sMul a4 b3)).mag
    let cross := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add c12 c13) c14) c23) c24) c34
    let dcNat := Nat.add diag (Nat.mul 2 cross)
    let e : SInt :=
      match ae, be with
      | ⟨false, mae⟩, ⟨false, mbe⟩ =>
        let ma := Nat.add (Nat.add (Nat.add (Nat.add a0.mag a1.mag) a2.mag) a3.mag) a4.mag
        let mb := Nat.add (Nat.add (Nat.add (Nat.add b0.mag b1.mag) b2.mag) b3.mag) b4.mag
        let eNat := Nat.add (Nat.add (Nat.mul mae mb) (Nat.mul mbe ma)) (Nat.mul mae mbe)
        ⟨false, Nat.add (Nat.add (cdiv2S dcNat) (cdivS eNat)) 5⟩
      | _, _ =>
        let ma := s4M ⟨a0, a1, a2, a3, a4, ae⟩
        let mb := s4M ⟨b0, b1, b2, b3, b4, be⟩
        let eTerm := sAdd (sAdd (sMul ae mb) (sMul be ma)) (sMul ae be)
        sAdd (sAdd (sCdiv ⟨false, dcNat⟩ twoSNat) (sCdiv eTerm SNat)) ⟨false, 5⟩
    ⟨c0, c1, c2, c3, c4, e⟩

@[simp] private theorem natCast_mag (a : SInt) : (a.mag : ℤ) = iabs a.toInt := ofNat_mag a

private theorem iaff4_eq {x y : IAff4}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2)
    (h3 : x.c3 = y.c3) (h4 : x.c4 = y.c4) (he : x.e = y.e) : x = y := by
  cases x; cases y; dsimp at *; subst h0 h1 h2 h3 h4 he; rfl

private theorem a4Mul_def (a b : IAff4) :
    a4Mul a b =
    ⟨(2 * a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3 + a.c4 * b.c4) / (2 * S),
     (a.c0 * b.c1 + a.c1 * b.c0) / S,
     (a.c0 * b.c2 + a.c2 * b.c0) / S,
     (a.c0 * b.c3 + a.c3 * b.c0) / S,
     (a.c0 * b.c4 + a.c4 * b.c0) / S,
     cdiv ((iabs (a.c1 * b.c1) + iabs (a.c2 * b.c2) + iabs (a.c3 * b.c3) + iabs (a.c4 * b.c4)) +
       2 * (iabs (a.c1 * b.c2 + a.c2 * b.c1) + iabs (a.c1 * b.c3 + a.c3 * b.c1) +
         iabs (a.c1 * b.c4 + a.c4 * b.c1) + iabs (a.c2 * b.c3 + a.c3 * b.c2) +
         iabs (a.c2 * b.c4 + a.c4 * b.c2) + iabs (a.c3 * b.c4 + a.c4 * b.c3))) (2 * S) +
     cdiv (a.e * a4M b + b.e * a4M a + a.e * b.e) S + 5⟩ := by
  unfold a4Mul
  simp only [bindA4_eq, bindZ_eq]

private theorem sint_sq_mag (a : SInt) : a.toInt * a.toInt = (a.mag : ℤ) * (a.mag : ℤ) := by
  rcases a with ⟨_ | _, m⟩
  · rfl
  · dsimp [SInt.toInt]; ring

private theorem iabs_mul_eq (x y : ℤ) : iabs (x * y) = iabs x * iabs y := by
  simp only [iabs_eq, abs_mul]

private theorem toIAff4_s4MulGen (a b : SAff4) :
    (s4MulGen a b).toIAff4 = a4Mul a.toIAff4 b.toIAff4 := by
  rcases a with ⟨a0, a1, a2, a3, a4, ae⟩; rcases b with ⟨b0, b1, b2, b3, b4, be⟩
  unfold s4MulGen
  dsimp only
  have h2 : (⟨false, 2⟩ : SInt).toInt = 2 := rfl
  have h5 : (⟨false, 5⟩ : SInt).toInt = 5 := rfl
  have hp0 : 2 * (a0.toInt * b0.toInt) = 2 * a0.toInt * b0.toInt := by ring
  set dcNat := Nat.add (Nat.add (Nat.add (Nat.add (sMul a1 b1).mag (sMul a2 b2).mag) (sMul a3 b3).mag) (sMul a4 b4).mag)
      (Nat.mul 2 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
        (sAdd (sMul a1 b2) (sMul a2 b1)).mag (sAdd (sMul a1 b3) (sMul a3 b1)).mag)
        (sAdd (sMul a1 b4) (sMul a4 b1)).mag) (sAdd (sMul a2 b3) (sMul a3 b2)).mag)
        (sAdd (sMul a2 b4) (sMul a4 b2)).mag) (sAdd (sMul a3 b4) (sMul a4 b3)).mag))
  have hdc : ((dcNat : Nat) : ℤ) =
    (iabs (a1.toInt * b1.toInt) + iabs (a2.toInt * b2.toInt) + iabs (a3.toInt * b3.toInt) + iabs (a4.toInt * b4.toInt)) +
    2 * (iabs (a1.toInt * b2.toInt + a2.toInt * b1.toInt) + iabs (a1.toInt * b3.toInt + a3.toInt * b1.toInt) +
      iabs (a1.toInt * b4.toInt + a4.toInt * b1.toInt) + iabs (a2.toInt * b3.toInt + a3.toInt * b2.toInt) +
      iabs (a2.toInt * b4.toInt + a4.toInt * b2.toInt) + iabs (a3.toInt * b4.toInt + a4.toInt * b3.toInt)) := by
    have q11 := ofNat_mag (sMul a1 b1); have q22 := ofNat_mag (sMul a2 b2)
    have q33 := ofNat_mag (sMul a3 b3); have q44 := ofNat_mag (sMul a4 b4)
    have q12 := ofNat_mag (sAdd (sMul a1 b2) (sMul a2 b1))
    have q13 := ofNat_mag (sAdd (sMul a1 b3) (sMul a3 b1))
    have q14 := ofNat_mag (sAdd (sMul a1 b4) (sMul a4 b1))
    have q23 := ofNat_mag (sAdd (sMul a2 b3) (sMul a3 b2))
    have q24 := ofNat_mag (sAdd (sMul a2 b4) (sMul a4 b2))
    have q34 := ofNat_mag (sAdd (sMul a3 b4) (sMul a4 b3))
    simp only [toInt_sAdd, toInt_sMul] at q11 q22 q33 q44 q12 q13 q14 q23 q24 q34
    dsimp [dcNat, SInt.toInt] at q11 q22 q33 q44 q12 q13 q14 q23 q24 q34 ⊢
    omega
  rcases ae with ⟨_ | _, mae⟩ <;> rcases be with ⟨_ | _, mbe⟩
  · dsimp only
    set eNat := Nat.add (Nat.add (Nat.mul mae (Nat.add (Nat.add (Nat.add (Nat.add b0.mag b1.mag) b2.mag) b3.mag) b4.mag))
      (Nat.mul mbe (Nat.add (Nat.add (Nat.add (Nat.add a0.mag a1.mag) a2.mag) a3.mag) a4.mag))) (Nat.mul mae mbe)
    have hc1 := cdiv2S_toInt dcNat
    have hc2 := cdivS_toInt eNat
    have heNat : ((eNat : Nat) : ℤ) =
        (mae : ℤ) * a4M (SAff4.toIAff4 ⟨b0, b1, b2, b3, b4, ⟨false, mbe⟩⟩) +
        (mbe : ℤ) * a4M (SAff4.toIAff4 ⟨a0, a1, a2, a3, a4, ⟨false, mae⟩⟩) +
        (mae : ℤ) * (mbe : ℤ) := by
      have haM := toInt_s4M ⟨a0, a1, a2, a3, a4, ⟨false, mae⟩⟩
      have hbM := toInt_s4M ⟨b0, b1, b2, b3, b4, ⟨false, mbe⟩⟩
      dsimp [s4M, SInt.toInt] at haM hbM
      rw [← haM, ← hbM]; dsimp [eNat]
    clear_value dcNat eNat
    rw [a4Mul_def]
    dsimp only [SAff4.toIAff4]
    apply iaff4_eq
    · simp only [toInt_sFdiv, toInt_sAdd, toInt_sMul, int_twoSNat, h2, hp0]
    · simp only [toInt_sFdiv, toInt_sAdd, toInt_sMul, int_SNat]
    · simp only [toInt_sFdiv, toInt_sAdd, toInt_sMul, int_SNat]
    · simp only [toInt_sFdiv, toInt_sAdd, toInt_sMul, int_SNat]
    · simp only [toInt_sFdiv, toInt_sAdd, toInt_sMul, int_SNat]
    · change (((cdiv2S dcNat + cdivS eNat + 5 : Nat) : ℤ)) = _
      push_cast
      rw [hc1, hc2, hdc, heNat]; rfl
  all_goals
    clear_value dcNat
    have hdcS : (⟨false, dcNat⟩ : SInt).toInt = (dcNat : ℤ) := rfl
    rw [a4Mul_def]
    dsimp only [SAff4.toIAff4]
    apply iaff4_eq
    · simp only [toInt_sFdiv, toInt_sAdd, toInt_sMul, int_twoSNat, h2, hp0]
    · simp only [toInt_sFdiv, toInt_sAdd, toInt_sMul, int_SNat]
    · simp only [toInt_sFdiv, toInt_sAdd, toInt_sMul, int_SNat]
    · simp only [toInt_sFdiv, toInt_sAdd, toInt_sMul, int_SNat]
    · simp only [toInt_sFdiv, toInt_sAdd, toInt_sMul, int_SNat]
    · simp only [toInt_sAdd, toInt_sCdiv, toInt_sMul, toInt_s4M, int_SNat, int_twoSNat, h5, hdcS, hdc]
      rfl

def s4MulBLeft (a0 a4 : SInt) (mae : Nat) (b0 b1 b2 b3 b4 : SInt) (mbe : Nat) : SAff4 :=
  let p44 := sMul a4 b4
  let c0 := sFdiv (sAdd (sMul ⟨false, 2⟩ (sMul a0 b0)) p44) twoSNat
  let c1 := sFdiv (sMul a0 b1) SNat
  let c2 := sFdiv (sMul a0 b2) SNat
  let c3 := sFdiv (sMul a0 b3) SNat
  let c4 := sFdiv (sAdd (sMul a0 b4) (sMul a4 b0)) SNat
  let ma4 := a4.mag
  let cross := Nat.mul ma4 (Nat.add (Nat.add b1.mag b2.mag) b3.mag)
  let dcNat := Nat.add p44.mag (Nat.mul 2 cross)
  let ma := Nat.add a0.mag ma4
  let mb := Nat.add (Nat.add (Nat.add (Nat.add b0.mag b1.mag) b2.mag) b3.mag) b4.mag
  let eNat := Nat.add (Nat.add (Nat.mul mae mb) (Nat.mul mbe ma)) (Nat.mul mae mbe)
  ⟨c0, c1, c2, c3, c4,
   ⟨false, Nat.add (Nat.add (cdiv2S dcNat) (cdivS eNat)) 5⟩⟩

private theorem toIAff4_s4MulBLeft
    (a b : SAff4)
    (ha1 : a.c1.toInt = 0) (ha2 : a.c2.toInt = 0) (ha3 : a.c3.toInt = 0)
    (hae : a.e.neg = false) (hbe : b.e.neg = false) :
    (s4MulBLeft a.c0 a.c4 a.e.mag b.c0 b.c1 b.c2 b.c3 b.c4 b.e.mag).toIAff4 =
    a4Mul a.toIAff4 b.toIAff4 := by
  rcases a with ⟨a0, a1, a2, a3, a4, ⟨_ | _, mae⟩⟩
  · rcases b with ⟨b0, b1, b2, b3, b4, ⟨_ | _, mbe⟩⟩
    · dsimp only [s4MulBLeft] at ha1 ha2 ha3 ⊢
      have h2 : (⟨false, 2⟩ : SInt).toInt = 2 := rfl
      set dcNat := Nat.add (sMul a4 b4).mag (Nat.mul 2 (Nat.mul a4.mag (Nat.add (Nat.add b1.mag b2.mag) b3.mag)))
      set eNat := Nat.add (Nat.add (Nat.mul mae (Nat.add (Nat.add (Nat.add (Nat.add b0.mag b1.mag) b2.mag) b3.mag) b4.mag))
        (Nat.mul mbe (Nat.add a0.mag a4.mag))) (Nat.mul mae mbe)
      have hc1 := cdiv2S_toInt dcNat
      have hc2 := cdivS_toInt eNat
      have hdc : ((dcNat : Nat) : ℤ) =
          iabs (a4.toInt * b4.toInt) +
          2 * (iabs (a4.toInt * b1.toInt) + iabs (a4.toInt * b2.toInt) + iabs (a4.toInt * b3.toInt)) := by
        dsimp [dcNat]
        simp only [natCast_mag, toInt_sMul, iabs_mul_eq]; ring
      have heNat : ((eNat : Nat) : ℤ) =
          (mae : ℤ) * (iabs b0.toInt + iabs b1.toInt + iabs b2.toInt + iabs b3.toInt + iabs b4.toInt) +
          (mbe : ℤ) * (iabs a0.toInt + iabs a4.toInt) + (mae : ℤ) * (mbe : ℤ) := by
        dsimp [eNat]
        simp only [natCast_mag]
      clear_value dcNat eNat
      rw [a4Mul_def]
      unfold a4M
      dsimp only [SAff4.toIAff4]
      have hz0 : iabs 0 = 0 := rfl
      have hp0 : 2 * (a0.toInt * b0.toInt) = 2 * a0.toInt * b0.toInt := by ring
      apply iaff4_eq
      · rw [ha1, ha2, ha3]
        simp only [toInt_sFdiv, toInt_sAdd, toInt_sMul, int_twoSNat, h2, hp0, zero_mul, add_zero]
      · rw [ha1]; simp only [toInt_sFdiv, toInt_sMul, int_SNat, zero_mul, add_zero]
      · rw [ha2]; simp only [toInt_sFdiv, toInt_sMul, int_SNat, zero_mul, add_zero]
      · rw [ha3]; simp only [toInt_sFdiv, toInt_sMul, int_SNat, zero_mul, add_zero]
      · simp only [toInt_sFdiv, toInt_sAdd, toInt_sMul, int_SNat]
      · rw [ha1, ha2, ha3]
        simp only [zero_mul, add_zero, zero_add, hz0]
        change (((cdiv2S dcNat + cdivS eNat + 5 : Nat) : ℤ)) = _
        push_cast
        rw [hc1, hc2, hdc, heNat]; rfl
    · simp at hbe
  · simp at hae

def s4MulC12Zero (a0 a3 a4 : SInt) (mae : Nat) (b0 b1 b2 b3 b4 : SInt) (mbe : Nat) : SAff4 :=
  let p33 := sMul a3 b3
  let p44 := sMul a4 b4
  let c0 := sFdiv (sAdd (sAdd (sMul ⟨false, 2⟩ (sMul a0 b0)) p33) p44) twoSNat
  let c1 := sFdiv (sMul a0 b1) SNat
  let c2 := sFdiv (sMul a0 b2) SNat
  let c3 := sFdiv (sAdd (sMul a0 b3) (sMul a3 b0)) SNat
  let c4 := sFdiv (sAdd (sMul a0 b4) (sMul a4 b0)) SNat
  let ma3 := a3.mag
  let ma4 := a4.mag
  let c34 := (sAdd (sMul a3 b4) (sMul a4 b3)).mag
  let cross := Nat.add (Nat.mul (Nat.add ma3 ma4) (Nat.add b1.mag b2.mag)) c34
  let dcNat := Nat.add (Nat.add p33.mag p44.mag) (Nat.mul 2 cross)
  let ma := Nat.add a0.mag (Nat.add ma3 ma4)
  let mb := Nat.add (Nat.add (Nat.add (Nat.add b0.mag b1.mag) b2.mag) b3.mag) b4.mag
  let eNat := Nat.add (Nat.add (Nat.mul mae mb) (Nat.mul mbe ma)) (Nat.mul mae mbe)
  ⟨c0, c1, c2, c3, c4,
   ⟨false, Nat.add (Nat.add (cdiv2S dcNat) (cdivS eNat)) 5⟩⟩

private theorem toIAff4_s4MulC12Zero
    (a b : SAff4)
    (ha1 : a.c1.toInt = 0) (ha2 : a.c2.toInt = 0)
    (hae : a.e.neg = false) (hbe : b.e.neg = false) :
    (s4MulC12Zero a.c0 a.c3 a.c4 a.e.mag b.c0 b.c1 b.c2 b.c3 b.c4 b.e.mag).toIAff4 =
    a4Mul a.toIAff4 b.toIAff4 := by
  rcases a with ⟨a0, a1, a2, a3, a4, ⟨_ | _, mae⟩⟩
  · rcases b with ⟨b0, b1, b2, b3, b4, ⟨_ | _, mbe⟩⟩
    · dsimp only [s4MulC12Zero] at ha1 ha2 ⊢
      have h2 : (⟨false, 2⟩ : SInt).toInt = 2 := rfl
      set dcNat := Nat.add (Nat.add (sMul a3 b3).mag (sMul a4 b4).mag)
        (Nat.mul 2 (Nat.add (Nat.mul (Nat.add a3.mag a4.mag) (Nat.add b1.mag b2.mag))
          (sAdd (sMul a3 b4) (sMul a4 b3)).mag))
      set eNat := Nat.add (Nat.add (Nat.mul mae (Nat.add (Nat.add (Nat.add (Nat.add b0.mag b1.mag) b2.mag) b3.mag) b4.mag))
        (Nat.mul mbe (Nat.add a0.mag (Nat.add a3.mag a4.mag)))) (Nat.mul mae mbe)
      have hc1 := cdiv2S_toInt dcNat
      have hc2 := cdivS_toInt eNat
      have hdc : ((dcNat : Nat) : ℤ) =
          (iabs (a3.toInt * b3.toInt) + iabs (a4.toInt * b4.toInt)) +
          2 * (iabs (a3.toInt * b1.toInt) + iabs (a4.toInt * b1.toInt) +
            iabs (a3.toInt * b2.toInt) + iabs (a4.toInt * b2.toInt) +
            iabs (a3.toInt * b4.toInt + a4.toInt * b3.toInt)) := by
        dsimp [dcNat]
        simp only [natCast_mag, toInt_sAdd, toInt_sMul, iabs_mul_eq]; ring
      have heNat : ((eNat : Nat) : ℤ) =
          (mae : ℤ) * (iabs b0.toInt + iabs b1.toInt + iabs b2.toInt + iabs b3.toInt + iabs b4.toInt) +
          (mbe : ℤ) * (iabs a0.toInt + iabs a3.toInt + iabs a4.toInt) + (mae : ℤ) * (mbe : ℤ) := by
        dsimp [eNat]
        simp only [natCast_mag]; ring
      clear_value dcNat eNat
      rw [a4Mul_def]
      unfold a4M
      dsimp only [SAff4.toIAff4]
      have hz0 : iabs 0 = 0 := rfl
      have hp0 : 2 * (a0.toInt * b0.toInt) = 2 * a0.toInt * b0.toInt := by ring
      apply iaff4_eq
      · rw [ha1, ha2]
        simp only [toInt_sFdiv, toInt_sAdd, toInt_sMul, int_twoSNat, h2, hp0, zero_mul, add_zero]
      · rw [ha1]; simp only [toInt_sFdiv, toInt_sMul, int_SNat, zero_mul, add_zero]
      · rw [ha2]; simp only [toInt_sFdiv, toInt_sMul, int_SNat, zero_mul, add_zero]
      · simp only [toInt_sFdiv, toInt_sAdd, toInt_sMul, int_SNat]
      · simp only [toInt_sFdiv, toInt_sAdd, toInt_sMul, int_SNat]
      · rw [ha1, ha2]
        simp only [zero_mul, add_zero, zero_add, hz0]
        change (((cdiv2S dcNat + cdivS eNat + 5 : Nat) : ℤ)) = _
        push_cast
        rw [hc1, hc2, hdc, heNat]; rfl
    · simp at hbe
  · simp at hae

def isC12Zero (a : SAff4) : Bool :=
  Nat.beq a.c1.mag 0 && Nat.beq a.c2.mag 0

private theorem isC12Zero_toInt {a : SAff4} (h : isC12Zero a = true) :
    a.c1.toInt = 0 ∧ a.c2.toInt = 0 := by
  rcases a with ⟨a0, ⟨s1, _ | m1⟩, c2, c3, a4, ae⟩
  · rcases c2 with ⟨s2, _ | m2⟩
    · cases s1 <;> cases s2 <;> exact ⟨rfl, rfl⟩
    · nomatch h
  · nomatch h

private theorem beq_mag_zero_toInt {s : SInt} (h : Nat.beq s.mag 0 = true) :
    s.toInt = 0 := by
  rcases s with ⟨_ | _, _ | m⟩
  · rfl
  · nomatch h
  · rfl
  · nomatch h

def s4Mul (a b : SAff4) : SAff4 :=
  match !a.e.neg && !b.e.neg with
  | false => s4MulGen a b
  | true =>
    match isC12Zero a with
    | true =>
      match Nat.beq a.c3.mag 0 with
      | true => s4MulBLeft a.c0 a.c4 a.e.mag b.c0 b.c1 b.c2 b.c3 b.c4 b.e.mag
      | false => s4MulC12Zero a.c0 a.c3 a.c4 a.e.mag b.c0 b.c1 b.c2 b.c3 b.c4 b.e.mag
    | false =>
      match isC12Zero b with
      | true =>
        match Nat.beq b.c3.mag 0 with
        | true => s4MulBLeft b.c0 b.c4 b.e.mag a.c0 a.c1 a.c2 a.c3 a.c4 a.e.mag
        | false => s4MulC12Zero b.c0 b.c3 b.c4 b.e.mag a.c0 a.c1 a.c2 a.c3 a.c4 a.e.mag
      | false => s4MulGen a b

private theorem a4Mul_comm (x y : IAff4) : a4Mul y x = a4Mul x y := by
  rcases x with ⟨x0, x1, x2, x3, x4, xe⟩; rcases y with ⟨y0, y1, y2, y3, y4, ye⟩
  rw [a4Mul_def, a4Mul_def]
  unfold a4M
  dsimp only
  have i12 : iabs (y1 * x2 + y2 * x1) = iabs (x1 * y2 + x2 * y1) := by congr 1; ring
  have i13 : iabs (y1 * x3 + y3 * x1) = iabs (x1 * y3 + x3 * y1) := by congr 1; ring
  have i14 : iabs (y1 * x4 + y4 * x1) = iabs (x1 * y4 + x4 * y1) := by congr 1; ring
  have i23 : iabs (y2 * x3 + y3 * x2) = iabs (x2 * y3 + x3 * y2) := by congr 1; ring
  have i24 : iabs (y2 * x4 + y4 * x2) = iabs (x2 * y4 + x4 * y2) := by congr 1; ring
  have i34 : iabs (y3 * x4 + y4 * x3) = iabs (x3 * y4 + x4 * y3) := by congr 1; ring
  have i11 : iabs (y1 * x1) = iabs (x1 * y1) := by congr 1; ring
  have i22 : iabs (y2 * x2) = iabs (x2 * y2) := by congr 1; ring
  have i33 : iabs (y3 * x3) = iabs (x3 * y3) := by congr 1; ring
  have i44 : iabs (y4 * x4) = iabs (x4 * y4) := by congr 1; ring
  rw [i12, i13, i14, i23, i24, i34, i11, i22, i33, i44]
  have hc0 : (2 * y0 * x0 + y1 * x1 + y2 * x2 + y3 * x3 + y4 * x4) =
      (2 * x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4) := by ring
  have hc1 : y0 * x1 + y1 * x0 = x0 * y1 + x1 * y0 := by ring
  have hc2 : y0 * x2 + y2 * x0 = x0 * y2 + x2 * y0 := by ring
  have hc3 : y0 * x3 + y3 * x0 = x0 * y3 + x3 * y0 := by ring
  have hc4 : y0 * x4 + y4 * x0 = x0 * y4 + x4 * y0 := by ring
  have he : ye * (iabs x0 + iabs x1 + iabs x2 + iabs x3 + iabs x4) +
      xe * (iabs y0 + iabs y1 + iabs y2 + iabs y3 + iabs y4) + ye * xe =
      xe * (iabs y0 + iabs y1 + iabs y2 + iabs y3 + iabs y4) +
      ye * (iabs x0 + iabs x1 + iabs x2 + iabs x3 + iabs x4) + xe * ye := by ring
  rw [hc0, hc1, hc2, hc3, hc4, he]

@[simp] private theorem toIAff4_s4Mul (a b : SAff4) :
    (s4Mul a b).toIAff4 = a4Mul a.toIAff4 b.toIAff4 := by
  unfold s4Mul
  cases he : (!a.e.neg && !b.e.neg)
  · exact toIAff4_s4MulGen a b
  · dsimp only
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
    cases ha : isC12Zero a
    · dsimp only
      cases hb : isC12Zero b
      · exact toIAff4_s4MulGen a b
      · dsimp only
        obtain ⟨hb1, hb2⟩ := isC12Zero_toInt hb
        cases hb3 : Nat.beq b.c3.mag 0
        · dsimp only
          rw [toIAff4_s4MulC12Zero b a hb1 hb2 he.2 he.1, a4Mul_comm]
        · dsimp only
          rw [toIAff4_s4MulBLeft b a hb1 hb2 (beq_mag_zero_toInt hb3) he.2 he.1, a4Mul_comm]
    · dsimp only
      obtain ⟨ha1, ha2⟩ := isC12Zero_toInt ha
      cases ha3 : Nat.beq a.c3.mag 0
      · dsimp only
        exact toIAff4_s4MulC12Zero a b ha1 ha2 he.1 he.2
      · dsimp only
        exact toIAff4_s4MulBLeft a b ha1 ha2 (beq_mag_zero_toInt ha3) he.1 he.2

def s4Sq (a : SAff4) : SAff4 :=
  match a with
  | ⟨a0, a1, a2, a3, a4, ⟨false, mae⟩⟩ =>
    let m0 := a0.mag; let m1 := a1.mag; let m2 := a2.mag; let m3 := a3.mag; let m4 := a4.mag
    let diag := Nat.add (Nat.add (Nat.add (Nat.mul m1 m1) (Nat.mul m2 m2)) (Nat.mul m3 m3)) (Nat.mul m4 m4)
    let c0 : SInt := ⟨false, Nat.div (Nat.add (Nat.mul 2 (Nat.mul m0 m0)) diag) twoSNat⟩
    let twoA0 := sMul ⟨false, 2⟩ a0
    let c1 := sFdiv (sMul twoA0 a1) SNat
    let c2 := sFdiv (sMul twoA0 a2) SNat
    let c3 := sFdiv (sMul twoA0 a3) SNat
    let c4 := sFdiv (sMul twoA0 a4) SNat
    let s34 := Nat.add m3 m4
    let s234 := Nat.add m2 s34
    let pairs := Nat.add (Nat.add (Nat.mul m1 s234) (Nat.mul m2 s34)) (Nat.mul m3 m4)
    let dcNat := Nat.add diag (Nat.mul 4 pairs)
    let ma := Nat.add m0 (Nat.add m1 s234)
    let eNat := Nat.mul mae (Nat.add (Nat.mul 2 ma) mae)
    ⟨c0, c1, c2, c3, c4, ⟨false, Nat.add (Nat.add (cdiv2S dcNat) (cdivS eNat)) 5⟩⟩
  | _ => s4MulGen a a

@[simp] private theorem toIAff4_s4Sq (a : SAff4) :
    (s4Sq a).toIAff4 = a4Sq a.toIAff4 := by
  rcases a with ⟨a0, a1, a2, a3, a4, ⟨_ | _, mae⟩⟩
  · dsimp only [s4Sq]
    have h2 : (⟨false, 2⟩ : SInt).toInt = 2 := rfl
    have hi2 : iabs 2 = 2 := rfl
    set diag := Nat.add (Nat.add (Nat.add (Nat.mul a1.mag a1.mag) (Nat.mul a2.mag a2.mag)) (Nat.mul a3.mag a3.mag)) (Nat.mul a4.mag a4.mag)
    set num0 := Nat.add (Nat.mul 2 (Nat.mul a0.mag a0.mag)) diag
    set dcNat := Nat.add diag (Nat.mul 4 (Nat.add (Nat.add (Nat.mul a1.mag (Nat.add a2.mag (Nat.add a3.mag a4.mag)))
      (Nat.mul a2.mag (Nat.add a3.mag a4.mag))) (Nat.mul a3.mag a4.mag)))
    set eNat := Nat.mul mae (Nat.add (Nat.mul 2 (Nat.add a0.mag (Nat.add a1.mag (Nat.add a2.mag (Nat.add a3.mag a4.mag))))) mae)
    have hnum0 : ((num0 : Nat) : ℤ) =
        2 * a0.toInt * a0.toInt + a1.toInt * a1.toInt + a2.toInt * a2.toInt + a3.toInt * a3.toInt + a4.toInt * a4.toInt := by
      dsimp [num0, diag]
      rw [← sint_sq_mag a0, ← sint_sq_mag a1, ← sint_sq_mag a2, ← sint_sq_mag a3, ← sint_sq_mag a4]
      ring
    have hc0_div := natCast_natDiv num0 twoSNat
    have hc1 := cdiv2S_toInt dcNat
    have hc2 := cdivS_toInt eNat
    have hdc : ((dcNat : Nat) : ℤ) =
        (iabs (a1.toInt * a1.toInt) + iabs (a2.toInt * a2.toInt) + iabs (a3.toInt * a3.toInt) + iabs (a4.toInt * a4.toInt)) +
        2 * (iabs (a1.toInt * a2.toInt + a2.toInt * a1.toInt) + iabs (a1.toInt * a3.toInt + a3.toInt * a1.toInt) +
          iabs (a1.toInt * a4.toInt + a4.toInt * a1.toInt) + iabs (a2.toInt * a3.toInt + a3.toInt * a2.toInt) +
          iabs (a2.toInt * a4.toInt + a4.toInt * a2.toInt) + iabs (a3.toInt * a4.toInt + a4.toInt * a3.toInt)) := by
      have p2 : ∀ x y : ℤ, iabs (x * y + y * x) = 2 * (iabs x * iabs y) := by
        intro x y; rw [show x * y + y * x = 2 * (x * y) by ring, iabs_mul_eq, iabs_mul_eq, hi2]
      rw [p2, p2, p2, p2, p2, p2, iabs_mul_eq, iabs_mul_eq, iabs_mul_eq, iabs_mul_eq]
      dsimp [dcNat, diag]
      simp only [natCast_mag]; ring
    have heNat : ((eNat : Nat) : ℤ) =
        (mae : ℤ) * (iabs a0.toInt + iabs a1.toInt + iabs a2.toInt + iabs a3.toInt + iabs a4.toInt) +
        (mae : ℤ) * (iabs a0.toInt + iabs a1.toInt + iabs a2.toInt + iabs a3.toInt + iabs a4.toInt) +
        (mae : ℤ) * (mae : ℤ) := by
      dsimp [eNat]
      simp only [natCast_mag]; ring
    clear_value diag num0 dcNat eNat
    unfold a4Sq
    rw [a4Mul_def]
    unfold a4M
    dsimp only [SAff4.toIAff4]
    apply iaff4_eq
    · change ((Nat.div num0 twoSNat : Nat) : ℤ) = _
      rw [hc0_div, hnum0, int_twoSNat]
    · simp only [toInt_sFdiv, toInt_sMul, int_SNat, h2]; congr 1; ring
    · simp only [toInt_sFdiv, toInt_sMul, int_SNat, h2]; congr 1; ring
    · simp only [toInt_sFdiv, toInt_sMul, int_SNat, h2]; congr 1; ring
    · simp only [toInt_sFdiv, toInt_sMul, int_SNat, h2]; congr 1; ring
    · change (((cdiv2S dcNat + cdivS eNat + 5 : Nat) : ℤ)) = _
      push_cast
      rw [hc1, hc2, hdc, heNat]; rfl
  · exact toIAff4_s4MulGen _ _

def s4AbsHi (a : SAff4) : SAff4 :=
  forceSA4 a fun a =>
  forceS (s4Lo a) fun lo =>
  forceS (s4Hi a) fun hi =>
  match sLe ⟨false, 0⟩ lo with
  | true => a
  | false =>
    match sLe hi ⟨false, 0⟩ with
    | true => forceSA4 (s4Neg a) id
    | false =>
      forceS (sFdiv (sAdd (sMax (sNeg lo) hi) ⟨false, 1⟩) 2) fun c0 =>
      ⟨c0, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, c0⟩

@[simp] private theorem toIAff4_s4AbsHi (a : SAff4) :
    (s4AbsHi a).toIAff4 = a4AbsHi a.toIAff4 := by
  unfold s4AbsHi a4AbsHi
  have h0 : (⟨false, 0⟩ : SInt).toInt = 0 := rfl
  have h1 : (⟨false, 1⟩ : SInt).toInt = 1 := rfl
  simp only [forceSA4_eq, forceS_eq, bindA4_eq, bindZ_eq, sLe_iff, h0, toInt_s4Lo, toInt_s4Hi, id_eq]
  by_cases hc1 : 0 ≤ a4Lo a.toIAff4
  · simp [hc1]
  · by_cases hc2 : a4Hi a.toIAff4 ≤ 0
    · simp [hc1, hc2]
    · have hd1 : decide (0 ≤ a4Lo a.toIAff4) = false := decide_eq_false hc1
      have hd2 : decide (a4Hi a.toIAff4 ≤ 0) = false := decide_eq_false hc2
      rw [hd1, hd2]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h => False.elim (hc1 h)]
      rw [ite_eq_right_iff.mpr fun h => False.elim (hc2 h)]
      simp [SAff4.toIAff4, h0, h1]

def s4One : SAff4 :=
  ⟨⟨false, SNat⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩

@[simp] private theorem toIAff4_s4One : s4One.toIAff4 = a4Const 1 := rfl

@[simp] private theorem toInt_false (n : Nat) : (⟨false, n⟩ : SInt).toInt = (n : ℤ) := rfl
@[simp] private theorem toInt_true (n : Nat) : (⟨true, n⟩ : SInt).toInt = -(n : ℤ) := rfl

private theorem mag_mul_mag (p : SInt) : (p.mag : ℤ) * (p.mag : ℤ) = p.toInt * p.toInt := by
  rcases p with ⟨_ | _, m⟩ <;> simp [SInt.toInt]

def stereoFgS4 (p : SInt) (D : Nat) (axis : Nat) : SAff4 × SAff4 :=
  forceNat (D * D) fun D2 =>
  forceNat (p.mag * p.mag) fun p2 =>
  forceNat (D2 + p2) fun den =>
  forceNat (den * den) fun den2 =>
  let sD : SInt := ⟨false, D⟩
  let sD2 : SInt := ⟨false, D2⟩
  let sp2 : SInt := ⟨false, p2⟩
  let sS : SInt := ⟨false, SNat⟩
  let dmp : SInt := sSub sD2 sp2
  forceS (sFdiv (sMul (sMul (sMul ⟨false, 2⟩ p) sD) sS) den) fun fc0 =>
  forceS (sFdiv (sMul dmp sS) den) fun gc0 =>
  forceS (sFdiv (sMul (sMul (sMul ⟨false, 2⟩ sD) dmp) sS) den2) fun fc_ax =>
  forceS (sFdiv (sMul (sMul (sMul ⟨true, 4⟩ p) sD2) sS) den2) fun gc_ax =>
  let remNum : SInt :=
    sMul (sMul ⟨false, 2⟩ (sSub (sAdd sD2 (sMul (sMul ⟨false, 2⟩ (sAbs p)) sD)) sp2)) sS
  forceS (sAdd (sCdiv remNum den2) ⟨false, 2⟩) fun rem =>
  let z0 : SInt := ⟨false, 0⟩
  match axis with
  | 1 => (⟨fc0, fc_ax, z0, z0, z0, rem⟩, ⟨gc0, gc_ax, z0, z0, z0, rem⟩)
  | 2 => (⟨fc0, z0, fc_ax, z0, z0, rem⟩, ⟨gc0, z0, gc_ax, z0, z0, rem⟩)
  | _ => (⟨fc0, z0, z0, fc_ax, z0, rem⟩, ⟨gc0, z0, z0, gc_ax, z0, rem⟩)

private theorem stereoFgS4_eq (p : SInt) (D : Nat) (axis : Nat) :
    (stereoFgS4 p D axis).1.toIAff4 = (stereoFgA4 p.toInt 1 (D : ℤ) axis).1 ∧
    (stereoFgS4 p D axis).2.toIAff4 = (stereoFgA4 p.toInt 1 (D : ℤ) axis).2 := by
  unfold stereoFgS4 stereoFgA4
  simp only [forceNat_eq, forceS_eq, bindZ_eq]
  have hfc0 : (sFdiv (sMul (sMul (sMul ⟨false, 2⟩ p) ⟨false, D⟩) ⟨false, SNat⟩) (D * D + p.mag * p.mag)).toInt =
      (2 * p.toInt * (D : ℤ) * S) / ((D : ℤ) * (D : ℤ) + p.toInt * p.toInt) := by
    simp only [toInt_sFdiv, toInt_sMul, toInt_false, int_SNat]
    push_cast; rw [mag_mul_mag]
  have hgc0 : (sFdiv (sMul (sSub ⟨false, D * D⟩ ⟨false, p.mag * p.mag⟩) ⟨false, SNat⟩) (D * D + p.mag * p.mag)).toInt =
      (((D : ℤ) * (D : ℤ) - p.toInt * p.toInt) * S) / ((D : ℤ) * (D : ℤ) + p.toInt * p.toInt) := by
    simp only [toInt_sFdiv, toInt_sMul, toInt_sSub, toInt_false, int_SNat]
    push_cast; rw [mag_mul_mag]
  have hfc1 : (sFdiv (sMul (sMul (sMul ⟨false, 2⟩ ⟨false, D⟩) (sSub ⟨false, D * D⟩ ⟨false, p.mag * p.mag⟩)) ⟨false, SNat⟩)
      ((D * D + p.mag * p.mag) * (D * D + p.mag * p.mag))).toInt =
      (2 * (D : ℤ) * ((D : ℤ) * (D : ℤ) - p.toInt * p.toInt) * 1 * S) /
        (((D : ℤ) * (D : ℤ) + p.toInt * p.toInt) * ((D : ℤ) * (D : ℤ) + p.toInt * p.toInt)) := by
    simp only [toInt_sFdiv, toInt_sMul, toInt_sSub, toInt_false, int_SNat, mul_one]
    push_cast; rw [mag_mul_mag]
  have hgc1 : (sFdiv (sMul (sMul (sMul ⟨true, 4⟩ p) ⟨false, D * D⟩) ⟨false, SNat⟩)
      ((D * D + p.mag * p.mag) * (D * D + p.mag * p.mag))).toInt =
      (-4 * p.toInt * ((D : ℤ) * (D : ℤ)) * 1 * S) /
        (((D : ℤ) * (D : ℤ) + p.toInt * p.toInt) * ((D : ℤ) * (D : ℤ) + p.toInt * p.toInt)) := by
    simp only [toInt_sFdiv, toInt_sMul, toInt_true, toInt_false, int_SNat, mul_one]
    push_cast; rw [mag_mul_mag]
  have hrem : (sAdd (sCdiv (sMul (sMul ⟨false, 2⟩
      (sSub (sAdd ⟨false, D * D⟩ (sMul (sMul ⟨false, 2⟩ (sAbs p)) ⟨false, D⟩)) ⟨false, p.mag * p.mag⟩)) ⟨false, SNat⟩)
      ((D * D + p.mag * p.mag) * (D * D + p.mag * p.mag))) ⟨false, 2⟩).toInt =
      cdiv (2 * ((D : ℤ) * (D : ℤ) + 2 * iabs p.toInt * (D : ℤ) - p.toInt * p.toInt) * 1 * 1 * S)
        (((D : ℤ) * (D : ℤ) + p.toInt * p.toInt) * ((D : ℤ) * (D : ℤ) + p.toInt * p.toInt)) + 2 := by
    simp only [toInt_sAdd, toInt_sCdiv, toInt_sMul, toInt_sSub, toInt_sAbs, toInt_false, int_SNat, mul_one]
    push_cast; rw [mag_mul_mag]
  rcases axis with _ | _ | _ | _ <;>
    simp [SAff4.toIAff4, hfc0, hgc0, hfc1, hgc1, hrem]

inductive CTangS where
  | leaf (tb4 dab4 : SAff4)
  | node (th : SInt) (left right : CTangS)

def CTangS.lookup : CTangS → SInt → SAff4 × SAff4
  | .leaf tb4 dab4, _ => (tb4, dab4)
  | .node th l r, x =>
    match sLe x th with
    | true => l.lookup x
    | false => r.lookup x

def rawCTangS (tang : TangTree) (loM : ℤ) : ThreshTree → CTangS
  | .leaf m =>
    let te := tang.lookup (max loM m)
    .leaf (SAff4.ofIAff4 te.tb4) (SAff4.ofIAff4 te.dab4)
  | .node th l r =>
    .node (SInt.ofInt th) (rawCTangS tang loM l) (rawCTangS tang loM r)

def forceCTangS : CTangS → Option CTangS
  | .leaf tb4 dab4 =>
    forceSA4 tb4 fun tb4 => forceSA4 dab4 fun dab4 => some (.leaf tb4 dab4)
  | .node th l r =>
    forceS th fun th =>
    match forceCTangS l, forceCTangS r with
    | some l', some r' => some (.node th l' r')
    | _, _ => none

@[simp] private theorem forceCTangS_eq (t : CTangS) : forceCTangS t = some t := by
  induction t with
  | leaf tb4 dab4 => simp [forceCTangS]
  | node th l r ihl ihr => simp [forceCTangS, ihl, ihr]

private theorem rawCTangS_lookup (tang : TangTree) (loM : ℤ) (tr : ThreshTree) (x : SInt) :
    ((rawCTangS tang loM tr).lookup x).1.toIAff4 = (tang.lookup (pickM tr x.toInt loM)).tb4 ∧
    ((rawCTangS tang loM tr).lookup x).2.toIAff4 = (tang.lookup (pickM tr x.toInt loM)).dab4 := by
  unfold pickM
  induction tr with
  | leaf m => simp [rawCTangS, CTangS.lookup, ThreshTree.lookup]
  | node th l r ihl ihr =>
    unfold rawCTangS CTangS.lookup ThreshTree.lookup
    simp only [sLe_iff, toInt_ofInt]
    by_cases h : x.toInt ≤ th
    · simp [h, ihl]
    · have hd : decide (x.toInt ≤ th) = false := decide_eq_false h
      rw [hd]; dsimp only
      rw [ite_eq_right_iff.mpr fun hc => False.elim (h hc)]
      exact ihr

structure PerKS where
  wt : SAff4
  wh1 : SAff4
  h1 : SAff4
  h2 : SAff4
  h3 : SAff4
  h4 : SAff4
  inv_g : SAff4
  inv_g2 : SAff4

def rawPerKS (ctx : R3Ctx) (k : Count 4) : PerKS :=
  ⟨SAff4.ofIAff4 (ctx.wt4.get k),
   SAff4.ofIAff4 (ctx.wh1_4.get k),
   SAff4.ofIAff4 (ctx.h1_4.get k),
   SAff4.ofIAff4 (ctx.h2_4.get k),
   SAff4.ofIAff4 (ctx.h3_4.get k),
   SAff4.ofIAff4 (ctx.h4_4.get k),
   SAff4.ofIAff4 (ctx.inv_g4.get k),
   SAff4.ofIAff4 (ctx.inv_g2_4.get k)⟩

def forcePerKS (p : PerKS) : Option PerKS :=
  match p with
  | ⟨wt, wh1, h1, h2, h3, h4, ig, ig2⟩ =>
    forceSA4 wt fun wt => forceSA4 wh1 fun wh1 =>
    forceSA4 h1 fun h1 => forceSA4 h2 fun h2 =>
    forceSA4 h3 fun h3 => forceSA4 h4 fun h4 =>
    forceSA4 ig fun ig => forceSA4 ig2 fun ig2 =>
    some ⟨wt, wh1, h1, h2, h3, h4, ig, ig2⟩

@[simp] private theorem forcePerKS_eq (p : PerKS) : forcePerKS p = some p := by
  cases p; simp [forcePerKS]

structure FlatR3CtxS where
  N00_lo : SInt
  N00_4 : SAff4
  N01_4 : SAff4
  N11_4 : SAff4
  N22_4 : SAff4
  N23_4 : SAff4
  N33_4 : SAff4
  sig1_4 : SAff4
  sig1_2_4 : SAff4
  sig1_3_4 : SAff4
  sig1_4_4 : SAff4
  k0 : PerKS
  k1 : PerKS
  k2 : PerKS
  k3 : PerKS
  k4 : PerKS
  ctMid : CTangS
  ctLow : CTangS

def rawFlatR3CtxS (ctx : R3Ctx) : FlatR3CtxS :=
  ⟨SInt.ofInt ctx.N00_lo,
   SAff4.ofIAff4 ctx.N00_4,
   SAff4.ofIAff4 ctx.N01_4,
   SAff4.ofIAff4 ctx.N11_4,
   SAff4.ofIAff4 ctx.N22_4,
   SAff4.ofIAff4 ctx.N23_4,
   SAff4.ofIAff4 ctx.N33_4,
   SAff4.ofIAff4 ctx.sig1_4,
   SAff4.ofIAff4 ctx.sig1_2_4,
   SAff4.ofIAff4 ctx.sig1_3_4,
   SAff4.ofIAff4 ctx.sig1_4_4,
   rawPerKS ctx 0,
   rawPerKS ctx 1,
   rawPerKS ctx 2,
   rawPerKS ctx 3,
   rawPerKS ctx 4,
   rawCTangS ctx.tang (-45) ctx.thresh,
   rawCTangS ctx.tang (-25) ctx.thresh⟩

def forceFlatR3CtxS (f : FlatR3CtxS) : Option FlatR3CtxS :=
  match f with
  | ⟨n00l, n00, n01, n11, n22, n23, n33, s1, s2, s3, s4, k0, k1, k2, k3, k4, cm, cl⟩ =>
    forceS n00l fun n00l =>
    forceSA4 n00 fun n00 => forceSA4 n01 fun n01 => forceSA4 n11 fun n11 =>
    forceSA4 n22 fun n22 => forceSA4 n23 fun n23 => forceSA4 n33 fun n33 =>
    forceSA4 s1 fun s1 => forceSA4 s2 fun s2 => forceSA4 s3 fun s3 => forceSA4 s4 fun s4 =>
    match forcePerKS k0, forcePerKS k1, forcePerKS k2, forcePerKS k3, forcePerKS k4,
          forceCTangS cm, forceCTangS cl with
    | some k0, some k1, some k2, some k3, some k4, some cm, some cl =>
      some ⟨n00l, n00, n01, n11, n22, n23, n33, s1, s2, s3, s4, k0, k1, k2, k3, k4, cm, cl⟩
    | _, _, _, _, _, _, _ => none

@[simp] private theorem forceFlatR3CtxS_eq (f : FlatR3CtxS) : forceFlatR3CtxS f = some f := by
  cases f; simp [forceFlatR3CtxS]

def mkFlatR3CtxS (ctx : R3Ctx) : Option FlatR3CtxS :=
  forceFlatR3CtxS (rawFlatR3CtxS ctx)

@[simp] private theorem mkFlatR3CtxS_eq (ctx : R3Ctx) :
    mkFlatR3CtxS ctx = some (rawFlatR3CtxS ctx) := by
  simp [mkFlatR3CtxS]

structure MidBandS where
  u1_4 : SAff4
  ur_4 : SAff4
  rho_4 : SAff4
  rho2_4 : SAff4
  u1_2_N00_4 : SAff4

def rawMidBandS (N00_lo : ℤ) (bandIdx : Nat) (sgn : ℤ) : MidBandS :=
  let (uL_n, uL_d, uR_n, uR_d, rL_n, rL_d, rR_n, rR_d) := pythBandParams bandIdx
  let u1_4 := if 0 < sgn then a4Iv (fdiv (uL_n * S) uL_d) (cdiv (uR_n * S) uR_d)
              else a4Iv (-cdiv (uR_n * S) uR_d) (-fdiv (uL_n * S) uL_d)
  let ur_4 := if 0 < sgn then a4Iv (fdiv (uL_n * rL_n * S) (uL_d * rL_d)) (cdiv (uR_n * rR_n * S) (uR_d * rR_d))
              else a4Iv (-cdiv (uR_n * rR_n * S) (uR_d * rR_d)) (-fdiv (uL_n * rL_n * S) (uL_d * rL_d))
  let u1_sq_lo := fdiv (uL_n * uL_n * S) (uL_d * uL_d)
  let rho_4 := a4Iv (fdiv (rL_n * S) rL_d) (cdiv (rR_n * S) rR_d)
  let rho2_4 := a4Iv (fdiv (rL_n * rL_n * S) (rL_d * rL_d)) (cdiv (rR_n * rR_n * S) (rR_d * rR_d))
  let u1_2_N00 := fdiv (u1_sq_lo * N00_lo) S
  ⟨SAff4.ofIAff4 u1_4, SAff4.ofIAff4 ur_4, SAff4.ofIAff4 rho_4, SAff4.ofIAff4 rho2_4,
   SAff4.ofIAff4 ⟨u1_2_N00, 0, 0, 0, 0, 0⟩⟩

def mkMidBandS (N00_lo : ℤ) (bandIdx : Nat) (sgn : ℤ) : Option MidBandS :=
  match rawMidBandS N00_lo bandIdx sgn with
  | ⟨u1_4, ur_4, rho_4, rho2_4, u1_2_N00_4⟩ =>
    forceSA4 u1_4 fun u1_4 =>
    forceSA4 ur_4 fun ur_4 =>
    forceSA4 rho_4 fun rho_4 =>
    forceSA4 rho2_4 fun rho2_4 =>
    forceSA4 u1_2_N00_4 fun u1_2_N00_4 =>
    some ⟨u1_4, ur_4, rho_4, rho2_4, u1_2_N00_4⟩

@[simp] private theorem mkMidBandS_eq (N00_lo : ℤ) (bandIdx : Nat) (sgn : ℤ) :
    mkMidBandS N00_lo bandIdx sgn = some (rawMidBandS N00_lo bandIdx sgn) := by
  unfold mkMidBandS
  cases rawMidBandS N00_lo bandIdx sgn
  simp

def midPerkS (ctMid : CTangS) (pk : PerKS) (u1_4 rho_4 xA yA v2 v3 v4 : SAff4) : SAff4 :=
  forceSA4 (s4Add (s4Mul pk.h2 v2) (s4Add (s4Mul pk.h3 v3) (s4Mul pk.h4 v4))) fun dp =>
  forceSA4 (s4Add (s4Mul u1_4 pk.h1) (s4Mul rho_4 dp)) fun dk =>
  forceSA4 (s4Add xA (s4Mul pk.inv_g (s4Mul yA dk))) fun arg =>
  forceSA4 (s4Sq arg) fun arg2 =>
  match ctMid.lookup (sFdiv (sMul arg.c0 arg.c0) SNat) with
  | (tb4, dab4) =>
    forceSA4 (s4Add dab4 (s4Mul tb4 (s4Sub arg2 s4One))) fun Pk =>
    s4Mul pk.wt (s4Mul (s4Sq dk) Pk)

private theorem toIAff4_c0 (a : SAff4) : a.c0.toInt = a.toIAff4.c0 := rfl

private theorem toIAff4_midPerkS (ctx : R3Ctx) (k : Count 4)
    (u1_4 rho_4 xA yA v2 v3 v4 : SAff4) :
    (midPerkS (rawCTangS ctx.tang (-45) ctx.thresh) (rawPerKS ctx k)
      u1_4 rho_4 xA yA v2 v3 v4).toIAff4 =
    midPerk ctx u1_4.toIAff4 rho_4.toIAff4 xA.toIAff4 yA.toIAff4
      v2.toIAff4 v3.toIAff4 v4.toIAff4 k := by
  unfold midPerkS midPerk rawPerKS
  rw [forceSA4_eq, bindA4_eq]
  set dpS := s4Add (s4Mul (SAff4.ofIAff4 (ctx.h2_4.get k)) v2)
    (s4Add (s4Mul (SAff4.ofIAff4 (ctx.h3_4.get k)) v3) (s4Mul (SAff4.ofIAff4 (ctx.h4_4.get k)) v4))
  set dpA := a4Add (a4Mul (ctx.h2_4.get k) v2.toIAff4)
    (a4Add (a4Mul (ctx.h3_4.get k) v3.toIAff4) (a4Mul (ctx.h4_4.get k) v4.toIAff4))
  have hdp : dpS.toIAff4 = dpA := by
    simp only [dpS, dpA, toIAff4_s4Add, toIAff4_s4Mul, toIAff4_ofIAff4]
  rw [forceSA4_eq, bindA4_eq]
  set dkS := s4Add (s4Mul u1_4 (SAff4.ofIAff4 (ctx.h1_4.get k))) (s4Mul rho_4 dpS)
  set dkA := a4Add (a4Mul u1_4.toIAff4 (ctx.h1_4.get k)) (a4Mul rho_4.toIAff4 dpA)
  have hdk : dkS.toIAff4 = dkA := by
    simp only [dkS, dkA, toIAff4_s4Add, toIAff4_s4Mul, toIAff4_ofIAff4, hdp]
  rw [forceSA4_eq, bindA4_eq]
  set argS := s4Add xA (s4Mul (SAff4.ofIAff4 (ctx.inv_g4.get k)) (s4Mul yA dkS))
  set argA := a4Add xA.toIAff4 (a4Mul (ctx.inv_g4.get k) (a4Mul yA.toIAff4 dkA))
  have harg : argS.toIAff4 = argA := by
    simp only [argS, argA, toIAff4_s4Add, toIAff4_s4Mul, toIAff4_ofIAff4, hdk]
  rw [forceSA4_eq, bindA4_eq]
  have hc0 : argS.c0.toInt = argA.c0 :=
    (toIAff4_c0 argS).trans (congrArg IAff4.c0 harg)
  have hlk := rawCTangS_lookup ctx.tang (-45) ctx.thresh (sFdiv (sMul argS.c0 argS.c0) SNat)
  have hkey : (sFdiv (sMul argS.c0 argS.c0) SNat).toInt = (argA.c0 * argA.c0) / S := by
    rw [toInt_sFdiv, toInt_sMul, hc0, int_SNat]
  rw [hkey] at hlk
  dsimp only
  rw [forceSA4_eq, bindA4_eq]
  simp only [toIAff4_s4Mul, toIAff4_s4Sq, toIAff4_s4Add, toIAff4_s4Sub,
    toIAff4_ofIAff4, toIAff4_s4One, hlk.1, hlk.2, harg, hdk]

def evalMid4S (fctx : FlatR3CtxS) (mb : MidBandS)
    (pw : SInt) (Dw : Nat) (pz : SInt) (Dz : Nat) (pt : SInt) (Dt : Nat) : Bool :=
  match stereoFgS4 pw Dw 1 with
  | (v2, rhow) =>
  match stereoFgS4 pz Dz 2 with
  | (sz, cz) =>
  match stereoFgS4 pt Dt 3 with
  | (yA, xA) =>
  forceSA4 (s4Mul rhow cz) fun v3 =>
  forceSA4 (s4Mul rhow sz) fun v4 =>
  forceSA4 (s4Sq yA) fun y2A =>
  forceSA4 (s4Add (s4Mul fctx.N11_4 (s4Sq v2))
    (s4Add (s4Mul fctx.N22_4 (s4Sq v3))
      (s4Add (s4ScalePos (s4Mul fctx.N23_4 (s4Mul v3 v4)) 2 1)
             (s4Mul fctx.N33_4 (s4Sq v4))))) fun Nperp =>
  let gap0 := s4Add y2A (s4Add mb.u1_2_N00_4
    (s4Add (s4ScalePos (s4Mul mb.ur_4 (s4Mul fctx.N01_4 v2)) 2 1)
           (s4Mul mb.rho2_4 Nperp)))
  let gap1 := s4Sub gap0 (midPerkS fctx.ctMid fctx.k0 mb.u1_4 mb.rho_4 xA yA v2 v3 v4)
  let gap2 := s4Sub gap1 (midPerkS fctx.ctMid fctx.k1 mb.u1_4 mb.rho_4 xA yA v2 v3 v4)
  let gap3 := s4Sub gap2 (midPerkS fctx.ctMid fctx.k2 mb.u1_4 mb.rho_4 xA yA v2 v3 v4)
  let gap4 := s4Sub gap3 (midPerkS fctx.ctMid fctx.k3 mb.u1_4 mb.rho_4 xA yA v2 v3 v4)
  let gap5 := s4Sub gap4 (midPerkS fctx.ctMid fctx.k4 mb.u1_4 mb.rho_4 xA yA v2 v3 v4)
  sLt ⟨false, 0⟩ (s4Lo gap5)

private theorem evalMid4S_eq (ctx : R3Ctx) (bandIdx : Nat) (sgn : ℤ)
    (pw : SInt) (Dw : Nat) (pz : SInt) (Dz : Nat) (pt : SInt) (Dt : Nat) :
    evalMid4S (rawFlatR3CtxS ctx) (rawMidBandS ctx.N00_lo bandIdx sgn) pw Dw pz Dz pt Dt =
    evalMid4 ctx bandIdx sgn pw.toInt 1 (Dw : ℤ) pz.toInt 1 (Dz : ℤ) pt.toInt 1 (Dt : ℤ) := by
  unfold evalMid4S evalMid4
  rcases hpeq : pythBandParams bandIdx with ⟨uL_n, uL_d, uR_n, uR_d, rL_n, rL_d, rR_n, rR_d⟩
  have hmb : rawMidBandS ctx.N00_lo bandIdx sgn =
      ⟨SAff4.ofIAff4 (if 0 < sgn then a4Iv (fdiv (uL_n * S) uL_d) (cdiv (uR_n * S) uR_d)
                      else a4Iv (-cdiv (uR_n * S) uR_d) (-fdiv (uL_n * S) uL_d)),
       SAff4.ofIAff4 (if 0 < sgn then a4Iv (fdiv (uL_n * rL_n * S) (uL_d * rL_d)) (cdiv (uR_n * rR_n * S) (uR_d * rR_d))
                      else a4Iv (-cdiv (uR_n * rR_n * S) (uR_d * rR_d)) (-fdiv (uL_n * rL_n * S) (uL_d * rL_d))),
       SAff4.ofIAff4 (a4Iv (fdiv (rL_n * S) rL_d) (cdiv (rR_n * S) rR_d)),
       SAff4.ofIAff4 (a4Iv (fdiv (rL_n * rL_n * S) (rL_d * rL_d)) (cdiv (rR_n * rR_n * S) (rR_d * rR_d))),
       SAff4.ofIAff4 ⟨fdiv (fdiv (uL_n * uL_n * S) (uL_d * uL_d) * ctx.N00_lo) S, 0, 0, 0, 0, 0⟩⟩ := by
    unfold rawMidBandS; rw [hpeq]
  rw [hmb]
  have hw := stereoFgS4_eq pw Dw 1
  have hz := stereoFgS4_eq pz Dz 2
  have ht := stereoFgS4_eq pt Dt 3
  cases hw_p : stereoFgS4 pw Dw 1 with | mk v2S rhowS =>
  cases hz_p : stereoFgS4 pz Dz 2 with | mk szS czS =>
  cases ht_p : stereoFgS4 pt Dt 3 with | mk yAS xAS =>
  cases hw_a : stereoFgA4 pw.toInt 1 (Dw : ℤ) 1 with | mk v2A rhowA =>
  cases hz_a : stereoFgA4 pz.toInt 1 (Dz : ℤ) 2 with | mk szA czA =>
  cases ht_a : stereoFgA4 pt.toInt 1 (Dt : ℤ) 3 with | mk yAA xAA =>
  rw [hw_p, hw_a] at hw; rw [hz_p, hz_a] at hz; rw [ht_p, ht_a] at ht
  dsimp only at hw hz ht ⊢
  have h0 : (⟨false, 0⟩ : SInt).toInt = 0 := rfl
  simp only [rawFlatR3CtxS, forceSA4_eq, bindA4_eq, bindZ_eq, sLt_iff, h0,
    toInt_s4Lo, toIAff4_s4Sub, toIAff4_s4Add, toIAff4_s4Mul, toIAff4_s4Sq,
    toIAff4_s4ScalePos, toIAff4_ofIAff4, toIAff4_midPerkS,
    hw.1, hw.2, hz.1, hz.2, ht.1, ht.2, Nat.cast_ofNat, Nat.cast_one]

structure LowTripleS where
  tA0 : SAff4
  tL1 : SAff4
  tCu1 : SAff4

def zLowTripleS : LowTripleS := ⟨zSAff4, zSAff4, zSAff4⟩
instance : Inhabited LowTripleS := ⟨zLowTripleS⟩

def lowPerkS (fctx : FlatR3CtxS) (pk : PerKS)
    (xA yA xyA y2A v2 v3 v4 : SAff4) : LowTripleS :=
  forceSA4 (s4Add (s4Mul pk.h2 v2) (s4Add (s4Mul pk.h3 v3) (s4Mul pk.h4 v4))) fun dp =>
  forceS (sAdd xA.c0 (sFdiv (sMul (sFdiv (sMul yA.c0 dp.c0) SNat) pk.inv_g.c0) SNat)) fun arg_c0 =>
  match fctx.ctLow.lookup (sFdiv (sMul arg_c0 arg_c0) SNat) with
  | (tb4, dab4) =>
  forceSA4 (s4Sub dab4 (s4Mul tb4 y2A)) fun gam =>
  forceSA4 (s4ScalePos (s4Mul (s4Mul tb4 pk.inv_g) xyA) 2 1) fun mu =>
  forceSA4 (s4Mul (s4Mul tb4 pk.inv_g2) y2A) fun nu =>
  forceSA4 (s4Sq dp) fun dp2 =>
  forceSA4 (s4Mul dp2 dp) fun dp3 =>
  forceSA4 (s4Sq dp2) fun dp4 =>
  forceSA4 (s4AbsHi dp) fun adp =>
  forceSA4 (s4Mul dp2 adp) fun adp3 =>
  forceSA4 (s4Mul pk.wt (s4Add (s4Mul gam dp2) (s4Add (s4Mul mu dp3) (s4Mul nu dp4)))) fun termA0 =>
  forceSA4 (s4Mul pk.wh1
    (s4Add (s4ScalePos (s4Mul gam dp) 2 1)
      (s4Add (s4ScalePos (s4Mul mu dp2) 3 1) (s4ScalePos (s4Mul nu dp3) 4 1)))) fun termL1 =>
  let agam := s4AbsHi gam
  let c_deg2 := s4Sub (s4Mul gam (s4Sub dp2 fctx.sig1_2_4))
    (s4ScalePos (s4Mul fctx.sig1_4 (s4Mul agam adp)) 1 2)
  let c_deg3 := s4Sub (s4ScalePos dp3 1585 1088)
    (s4Add (s4ScalePos adp3 47 1088)
      (s4Add (s4ScalePos (s4Mul fctx.sig1_4 dp2) 24 17)
        (s4Add (s4ScalePos (s4Mul fctx.sig1_2_4 adp) 3 1)
               (s4ScalePos fctx.sig1_3_4 8 17))))
  let c_deg4 := s4Sub (s4ScalePos dp4 514 289)
    (s4Add (s4ScalePos (s4Mul fctx.sig1_4 adp3) 48 17)
      (s4Add (s4ScalePos (s4Mul fctx.sig1_2_4 dp2) 6 1)
        (s4Add (s4ScalePos (s4Mul fctx.sig1_3_4 adp) 32 17)
               (s4ScalePos fctx.sig1_4_4 64 289))))
  forceSA4 (s4Mul pk.wt (s4Add c_deg2 (s4Add (s4Mul mu c_deg3) (s4Mul nu c_deg4)))) fun termCu1 =>
  ⟨termA0, termL1, termCu1⟩

private theorem toIAff4_lowPerkS (ctx : R3Ctx) (k : Count 4)
    (xA yA xyA y2A v2 v3 v4 : SAff4) :
    let r := lowPerkS (rawFlatR3CtxS ctx) (rawPerKS ctx k) xA yA xyA y2A v2 v3 v4
    let p := lowPerk ctx xA.toIAff4 yA.toIAff4 xyA.toIAff4 y2A.toIAff4
      v2.toIAff4 v3.toIAff4 v4.toIAff4 k
    r.tA0.toIAff4 = p.1 ∧ r.tL1.toIAff4 = p.2.1 ∧ r.tCu1.toIAff4 = p.2.2 := by
  dsimp only
  unfold lowPerkS lowPerk rawFlatR3CtxS rawPerKS
  simp only [forceSA4_eq, forceS_eq, bindA4_eq, bindZ_eq]
  set dpS := s4Add (s4Mul (SAff4.ofIAff4 (ctx.h2_4.get k)) v2)
    (s4Add (s4Mul (SAff4.ofIAff4 (ctx.h3_4.get k)) v3) (s4Mul (SAff4.ofIAff4 (ctx.h4_4.get k)) v4))
  set dpA := a4Add (a4Mul (ctx.h2_4.get k) v2.toIAff4)
    (a4Add (a4Mul (ctx.h3_4.get k) v3.toIAff4) (a4Mul (ctx.h4_4.get k) v4.toIAff4))
  have hdp : dpS.toIAff4 = dpA := by
    simp only [dpS, dpA, toIAff4_s4Add, toIAff4_s4Mul, toIAff4_ofIAff4]
  have hdpc0 : dpS.c0.toInt = dpA.c0 :=
    (toIAff4_c0 dpS).trans (congrArg IAff4.c0 hdp)
  have higc0 : (SAff4.ofIAff4 (ctx.inv_g4.get k)).c0.toInt = (ctx.inv_g4.get k).c0 := by
    cases h : ctx.inv_g4.get k; simp [SAff4.ofIAff4]
  set arg_c0S := sAdd xA.c0 (sFdiv (sMul (sFdiv (sMul yA.c0 dpS.c0) SNat)
    (SAff4.ofIAff4 (ctx.inv_g4.get k)).c0) SNat)
  have harg_c0 : arg_c0S.toInt =
      xA.toIAff4.c0 + ((yA.toIAff4.c0 * dpA.c0) / S * (ctx.inv_g4.get k).c0) / S := by
    have hx0 : xA.c0.toInt = xA.toIAff4.c0 := toIAff4_c0 xA
    have hy0 : yA.c0.toInt = yA.toIAff4.c0 := toIAff4_c0 yA
    simp only [arg_c0S, toInt_sAdd, toInt_sFdiv, toInt_sMul, hx0, hy0, hdpc0, higc0, int_SNat]
  set keyS := sFdiv (sMul arg_c0S arg_c0S) SNat
  have hkey : keyS.toInt = (arg_c0S.toInt * arg_c0S.toInt) / S := by
    simp only [keyS, toInt_sFdiv, toInt_sMul, int_SNat]
  clear_value keyS
  have hlk := rawCTangS_lookup ctx.tang (-25) ctx.thresh keyS
  cases hpair : (rawCTangS ctx.tang (-25) ctx.thresh).lookup keyS with
  | mk tb4 dab4 =>
    rw [hpair] at hlk
    dsimp only at hlk ⊢
    rw [hkey, harg_c0] at hlk
    set te := ctx.tang.lookup (pickM ctx.thresh
      (((xA.toIAff4.c0 + ((yA.toIAff4.c0 * dpA.c0) / S * (ctx.inv_g4.get k).c0) / S) *
        (xA.toIAff4.c0 + ((yA.toIAff4.c0 * dpA.c0) / S * (ctx.inv_g4.get k).c0) / S)) / S) (-25))
    change tb4.toIAff4 = te.tb4 ∧ dab4.toIAff4 = te.dab4 at hlk
    set gamS := s4Sub dab4 (s4Mul tb4 y2A)
    set gamA := a4Sub te.dab4 (a4Mul te.tb4 y2A.toIAff4)
    have hgam : gamS.toIAff4 = gamA := by
      simp only [gamS, gamA, toIAff4_s4Sub, toIAff4_s4Mul, hlk.1, hlk.2]
    set muS := s4ScalePos (s4Mul (s4Mul tb4 (SAff4.ofIAff4 (ctx.inv_g4.get k))) xyA) 2 1
    set muA := a4Scale (a4Mul (a4Mul te.tb4 (ctx.inv_g4.get k)) xyA.toIAff4) 2 1
    have hmu : muS.toIAff4 = muA := by
      simp only [muS, muA, toIAff4_s4ScalePos, toIAff4_s4Mul, toIAff4_ofIAff4, hlk.1,
        Nat.cast_ofNat, Nat.cast_one]
    set nuS := s4Mul (s4Mul tb4 (SAff4.ofIAff4 (ctx.inv_g2_4.get k))) y2A
    set nuA := a4Mul (a4Mul te.tb4 (ctx.inv_g2_4.get k)) y2A.toIAff4
    have hnu : nuS.toIAff4 = nuA := by
      simp only [nuS, nuA, toIAff4_s4Mul, toIAff4_ofIAff4, hlk.1]
    set dp2S := s4Sq dpS; set dp2A := a4Sq dpA
    have hdp2 : dp2S.toIAff4 = dp2A := by simp only [dp2S, dp2A, toIAff4_s4Sq, hdp]
    set dp3S := s4Mul dp2S dpS; set dp3A := a4Mul dp2A dpA
    have hdp3 : dp3S.toIAff4 = dp3A := by simp only [dp3S, dp3A, toIAff4_s4Mul, hdp2, hdp]
    set dp4S := s4Sq dp2S; set dp4A := a4Sq dp2A
    have hdp4 : dp4S.toIAff4 = dp4A := by simp only [dp4S, dp4A, toIAff4_s4Sq, hdp2]
    set adpS := s4AbsHi dpS; set adpA := a4AbsHi dpA
    have hadp : adpS.toIAff4 = adpA := by simp only [adpS, adpA, toIAff4_s4AbsHi, hdp]
    set adp3S := s4Mul dp2S adpS; set adp3A := a4Mul dp2A adpA
    have hadp3 : adp3S.toIAff4 = adp3A := by simp only [adp3S, adp3A, toIAff4_s4Mul, hdp2, hadp]
    set agamS := s4AbsHi gamS; set agamA := a4AbsHi gamA
    have hagam : agamS.toIAff4 = agamA := by simp only [agamS, agamA, toIAff4_s4AbsHi, hgam]
    refine ⟨?_, ?_, ?_⟩
    · simp only [toIAff4_s4Mul, toIAff4_s4Add, toIAff4_ofIAff4, hgam, hmu, hnu, hdp2, hdp3, hdp4]
    · simp only [toIAff4_s4Mul, toIAff4_s4Add, toIAff4_s4ScalePos, toIAff4_ofIAff4,
        hgam, hmu, hnu, hdp, hdp2, hdp3, Nat.cast_ofNat, Nat.cast_one]
    · simp only [toIAff4_s4Mul, toIAff4_s4Add, toIAff4_s4Sub, toIAff4_s4ScalePos, toIAff4_ofIAff4,
        hgam, hagam, hmu, hnu, hdp2, hdp3, hdp4, hadp, hadp3, Nat.cast_ofNat, Nat.cast_one]

def mkLowBaseS (fctx : FlatR3CtxS) (v2 v3 v4 y2A : SAff4) : LowTripleS :=
  forceSA4 (s4Add (s4Mul fctx.N11_4 (s4Sq v2))
    (s4Add (s4Mul fctx.N22_4 (s4Sq v3))
      (s4Add (s4ScalePos (s4Mul fctx.N23_4 (s4Mul v3 v4)) 2 1)
             (s4Mul fctx.N33_4 (s4Sq v4))))) fun Nperp =>
  forceSA4 (s4Add y2A Nperp) fun A0_0 =>
  forceSA4 (s4ScalePos (s4Mul fctx.N01_4 v2) 2 1) fun L1_0 =>
  forceSA4 (s4Sub (s4Sub fctx.N00_4 Nperp)
    (s4ScalePos (s4Mul (s4AbsHi fctx.N01_4) (s4AbsHi v2)) 1 2)) fun Cu1_0 =>
  ⟨A0_0, L1_0, Cu1_0⟩

def evalLowQuadTailS (A0 L1 Cu1 : SAff4) : Bool :=
  forceSA4 (s4AbsHi L1) fun aL1 =>
  forceSA4 (s4Sub (s4Add A0 (s4ScalePos Cu1 64 289)) (s4ScalePos aL1 8 17)) fun endpt =>
  let z0 : SInt := ⟨false, 0⟩
  match sLe (s4Lo endpt) z0 with
  | true => false
  | false =>
    match sLe (s4Hi Cu1) z0 with
    | true => true
    | false =>
      match sLt z0 (s4Lo (s4Sub A0 (s4ScalePos aL1 8 17))) with
      | true => true
      | false =>
        forceS (s4Lo A0) fun A0_lo =>
        forceS (s4Lo Cu1) fun Cu1_lo =>
        forceS (sMax (sAbs (s4Lo L1)) (sAbs (s4Hi L1))) fun L1_max =>
        match sLt z0 A0_lo && sLt z0 Cu1_lo &&
            sLt (sMul L1_max L1_max) (sMul (sMul ⟨false, 4⟩ Cu1_lo) A0_lo) with
        | true => true
        | false =>
          sLt z0 Cu1_lo &&
            sLt z0 (s4Lo (s4Sub (s4ScalePos (s4Mul Cu1 A0) 4 1) (s4Sq L1)))

private theorem match_bool_eq_ite {α : Type} (b : Bool) (t e : α) :
    (match b with | true => t | false => e) = (if b = true then t else e) := by
  cases b <;> rfl

private theorem bool_and_eq_ite_false (b : Bool) :
    b = (if b = true then true else false) := by
  cases b <;> rfl

def evalLow4S (fctx : FlatR3CtxS)
    (pw : SInt) (Dw : Nat) (pz : SInt) (Dz : Nat) (pt : SInt) (Dt : Nat) : Bool :=
  match stereoFgS4 pw Dw 1 with
  | (v2, rhow) =>
  match stereoFgS4 pz Dz 2 with
  | (sz, cz) =>
  match stereoFgS4 pt Dt 3 with
  | (yA, xA) =>
  forceSA4 (s4Mul rhow cz) fun v3 =>
  forceSA4 (s4Mul rhow sz) fun v4 =>
  forceSA4 (s4Mul xA yA) fun xyA =>
  forceSA4 (s4Sq yA) fun y2A =>
  match mkLowBaseS fctx v2 v3 v4 y2A with
  | ⟨A0_0, L1_0, Cu1_0⟩ =>
  match lowPerkS fctx fctx.k0 xA yA xyA y2A v2 v3 v4 with
  | ⟨p0A, p0L, p0C⟩ =>
  match lowPerkS fctx fctx.k1 xA yA xyA y2A v2 v3 v4 with
  | ⟨p1A, p1L, p1C⟩ =>
  match lowPerkS fctx fctx.k2 xA yA xyA y2A v2 v3 v4 with
  | ⟨p2A, p2L, p2C⟩ =>
  match lowPerkS fctx fctx.k3 xA yA xyA y2A v2 v3 v4 with
  | ⟨p3A, p3L, p3C⟩ =>
  match lowPerkS fctx fctx.k4 xA yA xyA y2A v2 v3 v4 with
  | ⟨p4A, p4L, p4C⟩ =>
  forceSA4 (s4Sub (s4Sub (s4Sub (s4Sub (s4Sub A0_0 p0A) p1A) p2A) p3A) p4A) fun A0 =>
  forceSA4 (s4Sub (s4Sub (s4Sub (s4Sub (s4Sub L1_0 p0L) p1L) p2L) p3L) p4L) fun L1 =>
  forceSA4 (s4Add (s4Add (s4Add (s4Add (s4Add Cu1_0 p0C) p1C) p2C) p3C) p4C) fun Cu1 =>
  evalLowQuadTailS A0 L1 Cu1

private theorem evalLow4S_eq (ctx : R3Ctx)
    (pw : SInt) (Dw : Nat) (pz : SInt) (Dz : Nat) (pt : SInt) (Dt : Nat) :
    evalLow4S (rawFlatR3CtxS ctx) pw Dw pz Dz pt Dt =
    evalLow4 ctx pw.toInt 1 (Dw : ℤ) pz.toInt 1 (Dz : ℤ) pt.toInt 1 (Dt : ℤ) := by
  unfold evalLow4S evalLow4 mkLowBaseS evalLowQuadTailS
  have hw := stereoFgS4_eq pw Dw 1
  have hz := stereoFgS4_eq pz Dz 2
  have ht := stereoFgS4_eq pt Dt 3
  cases hw_p : stereoFgS4 pw Dw 1 with | mk v2S rhowS =>
  cases hz_p : stereoFgS4 pz Dz 2 with | mk szS czS =>
  cases ht_p : stereoFgS4 pt Dt 3 with | mk yAS xAS =>
  cases hw_a : stereoFgA4 pw.toInt 1 (Dw : ℤ) 1 with | mk v2A rhowA =>
  cases hz_a : stereoFgA4 pz.toInt 1 (Dz : ℤ) 2 with | mk szA czA =>
  cases ht_a : stereoFgA4 pt.toInt 1 (Dt : ℤ) 3 with | mk yAA xAA =>
  rw [hw_p, hw_a] at hw; rw [hz_p, hz_a] at hz; rw [ht_p, ht_a] at ht
  dsimp only at hw hz ht ⊢
  simp only [forceSA4_eq, forceS_eq, bindA4_eq, bindZ_eq]
  set v3S := s4Mul rhowS czS; set v3A := a4Mul rhowA czA
  have hv3 : v3S.toIAff4 = v3A := by simp only [v3S, v3A, toIAff4_s4Mul, hw.2, hz.2]
  set v4S := s4Mul rhowS szS; set v4A := a4Mul rhowA szA
  have hv4 : v4S.toIAff4 = v4A := by simp only [v4S, v4A, toIAff4_s4Mul, hw.2, hz.1]
  set xyS := s4Mul xAS yAS; set xyA := a4Mul xAA yAA
  have hxy : xyS.toIAff4 = xyA := by simp only [xyS, xyA, toIAff4_s4Mul, ht.1, ht.2]
  set y2S := s4Sq yAS; set y2A := a4Sq yAA
  have hy2 : y2S.toIAff4 = y2A := by simp only [y2S, y2A, toIAff4_s4Sq, ht.1]
  have hp0 := toIAff4_lowPerkS ctx 0 xAS yAS xyS y2S v2S v3S v4S
  have hp1 := toIAff4_lowPerkS ctx 1 xAS yAS xyS y2S v2S v3S v4S
  have hp2 := toIAff4_lowPerkS ctx 2 xAS yAS xyS y2S v2S v3S v4S
  have hp3 := toIAff4_lowPerkS ctx 3 xAS yAS xyS y2S v2S v3S v4S
  have hp4 := toIAff4_lowPerkS ctx 4 xAS yAS xyS y2S v2S v3S v4S
  have hk0 : (rawFlatR3CtxS ctx).k0 = rawPerKS ctx 0 := rfl
  have hk1 : (rawFlatR3CtxS ctx).k1 = rawPerKS ctx 1 := rfl
  have hk2 : (rawFlatR3CtxS ctx).k2 = rawPerKS ctx 2 := rfl
  have hk3 : (rawFlatR3CtxS ctx).k3 = rawPerKS ctx 3 := rfl
  have hk4 : (rawFlatR3CtxS ctx).k4 = rawPerKS ctx 4 := rfl
  rw [hk0, hk1, hk2, hk3, hk4]
  cases hq0 : lowPerkS (rawFlatR3CtxS ctx) (rawPerKS ctx 0) xAS yAS xyS y2S v2S v3S v4S with | mk p0A p0L p0C =>
  cases hq1 : lowPerkS (rawFlatR3CtxS ctx) (rawPerKS ctx 1) xAS yAS xyS y2S v2S v3S v4S with | mk p1A p1L p1C =>
  cases hq2 : lowPerkS (rawFlatR3CtxS ctx) (rawPerKS ctx 2) xAS yAS xyS y2S v2S v3S v4S with | mk p2A p2L p2C =>
  cases hq3 : lowPerkS (rawFlatR3CtxS ctx) (rawPerKS ctx 3) xAS yAS xyS y2S v2S v3S v4S with | mk p3A p3L p3C =>
  cases hq4 : lowPerkS (rawFlatR3CtxS ctx) (rawPerKS ctx 4) xAS yAS xyS y2S v2S v3S v4S with | mk p4A p4L p4C =>
  rw [hq0] at hp0; rw [hq1] at hp1; rw [hq2] at hp2; rw [hq3] at hp3; rw [hq4] at hp4
  dsimp only at hp0 hp1 hp2 hp3 hp4 ⊢
  rw [hw.1, ht.1, ht.2, hv3, hv4, hxy, hy2] at hp0 hp1 hp2 hp3 hp4
  have h0 : (⟨false, 0⟩ : SInt).toInt = 0 := rfl
  have h4 : (⟨false, 4⟩ : SInt).toInt = 4 := rfl
  have hn00 : (rawFlatR3CtxS ctx).N00_4 = SAff4.ofIAff4 ctx.N00_4 := rfl
  have hn01 : (rawFlatR3CtxS ctx).N01_4 = SAff4.ofIAff4 ctx.N01_4 := rfl
  have hn11 : (rawFlatR3CtxS ctx).N11_4 = SAff4.ofIAff4 ctx.N11_4 := rfl
  have hn22 : (rawFlatR3CtxS ctx).N22_4 = SAff4.ofIAff4 ctx.N22_4 := rfl
  have hn23 : (rawFlatR3CtxS ctx).N23_4 = SAff4.ofIAff4 ctx.N23_4 := rfl
  have hn33 : (rawFlatR3CtxS ctx).N33_4 = SAff4.ofIAff4 ctx.N33_4 := rfl
  rw [hn00, hn01, hn11, hn22, hn23, hn33]
  set NperpS := s4Add (s4Mul (SAff4.ofIAff4 ctx.N11_4) (s4Sq v2S))
    (s4Add (s4Mul (SAff4.ofIAff4 ctx.N22_4) (s4Sq v3S))
      (s4Add (s4ScalePos (s4Mul (SAff4.ofIAff4 ctx.N23_4) (s4Mul v3S v4S)) 2 1)
             (s4Mul (SAff4.ofIAff4 ctx.N33_4) (s4Sq v4S))))
  set NperpA := a4Add (a4Mul ctx.N11_4 (a4Sq v2A))
    (a4Add (a4Mul ctx.N22_4 (a4Sq v3A))
      (a4Add (a4Scale (a4Mul ctx.N23_4 (a4Mul v3A v4A)) 2 1)
             (a4Mul ctx.N33_4 (a4Sq v4A))))
  have hNp : NperpS.toIAff4 = NperpA := by
    simp only [NperpS, NperpA, toIAff4_s4Add, toIAff4_s4Mul, toIAff4_s4Sq,
      toIAff4_s4ScalePos, toIAff4_ofIAff4, hw.1, hv3, hv4, Nat.cast_ofNat, Nat.cast_one]
  set A0S := s4Sub (s4Sub (s4Sub (s4Sub (s4Sub (s4Add y2S NperpS) p0A) p1A) p2A) p3A) p4A
  set A0A := a4Sub (a4Sub (a4Sub (a4Sub (a4Sub (a4Add y2A NperpA)
    (lowPerk ctx xAA yAA xyA y2A v2A v3A v4A 0).1)
    (lowPerk ctx xAA yAA xyA y2A v2A v3A v4A 1).1)
    (lowPerk ctx xAA yAA xyA y2A v2A v3A v4A 2).1)
    (lowPerk ctx xAA yAA xyA y2A v2A v3A v4A 3).1)
    (lowPerk ctx xAA yAA xyA y2A v2A v3A v4A 4).1
  have hA0 : A0S.toIAff4 = A0A := by
    simp only [A0S, A0A, toIAff4_s4Sub, toIAff4_s4Add, hy2, hNp,
      hp0.1, hp1.1, hp2.1, hp3.1, hp4.1]
  set L1S := s4Sub (s4Sub (s4Sub (s4Sub (s4Sub (s4ScalePos (s4Mul (SAff4.ofIAff4 ctx.N01_4) v2S) 2 1) p0L) p1L) p2L) p3L) p4L
  set L1A := a4Sub (a4Sub (a4Sub (a4Sub (a4Sub (a4Scale (a4Mul ctx.N01_4 v2A) 2 1)
    (lowPerk ctx xAA yAA xyA y2A v2A v3A v4A 0).2.1)
    (lowPerk ctx xAA yAA xyA y2A v2A v3A v4A 1).2.1)
    (lowPerk ctx xAA yAA xyA y2A v2A v3A v4A 2).2.1)
    (lowPerk ctx xAA yAA xyA y2A v2A v3A v4A 3).2.1)
    (lowPerk ctx xAA yAA xyA y2A v2A v3A v4A 4).2.1
  have hL1 : L1S.toIAff4 = L1A := by
    simp only [L1S, L1A, toIAff4_s4Sub, toIAff4_s4ScalePos, toIAff4_s4Mul, toIAff4_ofIAff4,
      hw.1, hp0.2.1, hp1.2.1, hp2.2.1, hp3.2.1, hp4.2.1, Nat.cast_ofNat, Nat.cast_one]
  set Cu1S := s4Add (s4Add (s4Add (s4Add (s4Add
    (s4Sub (s4Sub (SAff4.ofIAff4 ctx.N00_4) NperpS)
      (s4ScalePos (s4Mul (s4AbsHi (SAff4.ofIAff4 ctx.N01_4)) (s4AbsHi v2S)) 1 2))
    p0C) p1C) p2C) p3C) p4C
  set Cu1A := a4Add (a4Add (a4Add (a4Add (a4Add
    (a4Sub (a4Sub ctx.N00_4 NperpA)
      (a4Scale (a4Mul (a4AbsHi ctx.N01_4) (a4AbsHi v2A)) 1 2))
    (lowPerk ctx xAA yAA xyA y2A v2A v3A v4A 0).2.2)
    (lowPerk ctx xAA yAA xyA y2A v2A v3A v4A 1).2.2)
    (lowPerk ctx xAA yAA xyA y2A v2A v3A v4A 2).2.2)
    (lowPerk ctx xAA yAA xyA y2A v2A v3A v4A 3).2.2)
    (lowPerk ctx xAA yAA xyA y2A v2A v3A v4A 4).2.2
  have hCu1 : Cu1S.toIAff4 = Cu1A := by
    simp only [Cu1S, Cu1A, toIAff4_s4Add, toIAff4_s4Sub, toIAff4_s4ScalePos, toIAff4_s4Mul,
      toIAff4_s4AbsHi, toIAff4_ofIAff4, hw.1, hNp,
      hp0.2.2, hp1.2.2, hp2.2.2, hp3.2.2, hp4.2.2, Nat.cast_ofNat, Nat.cast_one]
  rw [match_bool_eq_ite, match_bool_eq_ite, match_bool_eq_ite, match_bool_eq_ite]
  rw [bool_and_eq_ite_false (sLt ⟨false, 0⟩ (s4Lo Cu1S) && _)]
  simp only [sLe_iff, sLt_iff, h0, h4, toInt_s4Lo, toInt_s4Hi, toInt_sMax, toInt_sAbs,
    toInt_sMul, toIAff4_s4Sub, toIAff4_s4Add, toIAff4_s4Mul, toIAff4_s4Sq,
    toIAff4_s4ScalePos, toIAff4_s4AbsHi, hA0, hL1, hCu1,
    Nat.cast_ofNat, Nat.cast_one, decide_eq_true_eq]

/-! #### Tree-Hoisted `W` and `(W, Z)` Evaluators for `Mid` and `Low` Certificates -/

structure MidWS where
  rhow : SAff4
  n11_v2 : SAff4
  ur_n01_v2 : SAff4
  h2v_0 : SAff4
  h2v_1 : SAff4
  h2v_2 : SAff4
  h2v_3 : SAff4
  h2v_4 : SAff4
  deriving Inhabited

def forceMidWS {α : Type} (w : MidWS) (k : MidWS → α) : α :=
  match w with
  | ⟨a, b, c, d0, d1, d2, d3, d4⟩ => k ⟨a, b, c, d0, d1, d2, d3, d4⟩

@[simp] private theorem forceMidWS_eq {α : Type} (w : MidWS) (k : MidWS → α) :
    forceMidWS w k = k w := by cases w; rfl

def mkMidWS (fctx : FlatR3CtxS) (mb : MidBandS) (pw : SInt) (Dw : Nat) : MidWS :=
  match stereoFgS4 pw Dw 1 with
  | (v2, rhow) =>
  forceSA4 (s4Mul fctx.N11_4 (s4Sq v2)) fun n11_v2 =>
  forceSA4 (s4ScalePos (s4Mul mb.ur_4 (s4Mul fctx.N01_4 v2)) 2 1) fun ur_n01_v2 =>
  forceSA4 (s4Mul fctx.k0.h2 v2) fun h2v_0 =>
  forceSA4 (s4Mul fctx.k1.h2 v2) fun h2v_1 =>
  forceSA4 (s4Mul fctx.k2.h2 v2) fun h2v_2 =>
  forceSA4 (s4Mul fctx.k3.h2 v2) fun h2v_3 =>
  forceSA4 (s4Mul fctx.k4.h2 v2) fun h2v_4 =>
  ⟨rhow, n11_v2, ur_n01_v2, h2v_0, h2v_1, h2v_2, h2v_3, h2v_4⟩

structure MidPerkWZS where
  dk : SAff4
  dk2 : SAff4
  deriving Inhabited

def forceMidPerkWZS {α : Type} (p : MidPerkWZS) (k : MidPerkWZS → α) : α :=
  match p with | ⟨dk, dk2⟩ => k ⟨dk, dk2⟩

@[simp] private theorem forceMidPerkWZS_eq {α : Type} (p : MidPerkWZS) (k : MidPerkWZS → α) :
    forceMidPerkWZS p k = k p := by cases p; rfl

def mkMidPerkWZS (pk : PerKS) (u1_4 rho_4 h2v v3 v4 : SAff4) : MidPerkWZS :=
  forceSA4 (s4Add h2v (s4Add (s4Mul pk.h3 v3) (s4Mul pk.h4 v4))) fun dp =>
  forceSA4 (s4Add (s4Mul u1_4 pk.h1) (s4Mul rho_4 dp)) fun dk =>
  forceSA4 (s4Sq dk) fun dk2 =>
  ⟨dk, dk2⟩

structure MidWZS where
  gapBase : SAff4
  p0 : MidPerkWZS
  p1 : MidPerkWZS
  p2 : MidPerkWZS
  p3 : MidPerkWZS
  p4 : MidPerkWZS
  deriving Inhabited

def forceMidWZS {α : Type} (wz : MidWZS) (k : MidWZS → α) : α :=
  match wz with | ⟨g, p0, p1, p2, p3, p4⟩ => k ⟨g, p0, p1, p2, p3, p4⟩

@[simp] private theorem forceMidWZS_eq {α : Type} (wz : MidWZS) (k : MidWZS → α) :
    forceMidWZS wz k = k wz := by cases wz; rfl

def mkMidWZS (fctx : FlatR3CtxS) (mb : MidBandS) (ws : MidWS) (pz : SInt) (Dz : Nat) : MidWZS :=
  match stereoFgS4 pz Dz 2 with
  | (sz, cz) =>
  forceSA4 (s4Mul ws.rhow cz) fun v3 =>
  forceSA4 (s4Mul ws.rhow sz) fun v4 =>
  forceSA4 (s4Add ws.n11_v2
    (s4Add (s4Mul fctx.N22_4 (s4Sq v3))
      (s4Add (s4ScalePos (s4Mul fctx.N23_4 (s4Mul v3 v4)) 2 1)
             (s4Mul fctx.N33_4 (s4Sq v4))))) fun Nperp =>
  forceSA4 (s4Add mb.u1_2_N00_4 (s4Add ws.ur_n01_v2 (s4Mul mb.rho2_4 Nperp))) fun gapBase =>
  forceMidPerkWZS (mkMidPerkWZS fctx.k0 mb.u1_4 mb.rho_4 ws.h2v_0 v3 v4) fun p0 =>
  forceMidPerkWZS (mkMidPerkWZS fctx.k1 mb.u1_4 mb.rho_4 ws.h2v_1 v3 v4) fun p1 =>
  forceMidPerkWZS (mkMidPerkWZS fctx.k2 mb.u1_4 mb.rho_4 ws.h2v_2 v3 v4) fun p2 =>
  forceMidPerkWZS (mkMidPerkWZS fctx.k3 mb.u1_4 mb.rho_4 ws.h2v_3 v3 v4) fun p3 =>
  forceMidPerkWZS (mkMidPerkWZS fctx.k4 mb.u1_4 mb.rho_4 ws.h2v_4 v3 v4) fun p4 =>
  ⟨gapBase, p0, p1, p2, p3, p4⟩

def evalMidPerkLeafS (ctMid : CTangS) (pk : PerKS) (pwz : MidPerkWZS) (xA yA : SAff4) : SAff4 :=
  forceSA4 (s4Add xA (s4Mul pk.inv_g (s4Mul yA pwz.dk))) fun arg =>
  forceSA4 (s4Sq arg) fun arg2 =>
  match ctMid.lookup (sFdiv (sMul arg.c0 arg.c0) SNat) with
  | (tb4, dab4) =>
    forceSA4 (s4Add dab4 (s4Mul tb4 (s4Sub arg2 s4One))) fun Pk =>
    s4Mul pk.wt (s4Mul pwz.dk2 Pk)

private theorem evalMidPerkLeafS_eq (ctMid : CTangS) (pk : PerKS)
    (u1_4 rho_4 xA yA v2 v3 v4 : SAff4) :
    evalMidPerkLeafS ctMid pk (mkMidPerkWZS pk u1_4 rho_4 (s4Mul pk.h2 v2) v3 v4) xA yA =
    midPerkS ctMid pk u1_4 rho_4 xA yA v2 v3 v4 := by
  unfold evalMidPerkLeafS mkMidPerkWZS midPerkS
  simp only [forceSA4_eq]

def evalMidLeafWZS (fctx : FlatR3CtxS) (wzs : MidWZS) (pt : SInt) (Dt : Nat) : Bool :=
  match stereoFgS4 pt Dt 3 with
  | (yA, xA) =>
  forceSA4 (s4Sq yA) fun y2A =>
  let gap0 := s4Add y2A wzs.gapBase
  let gap1 := s4Sub gap0 (evalMidPerkLeafS fctx.ctMid fctx.k0 wzs.p0 xA yA)
  let gap2 := s4Sub gap1 (evalMidPerkLeafS fctx.ctMid fctx.k1 wzs.p1 xA yA)
  let gap3 := s4Sub gap2 (evalMidPerkLeafS fctx.ctMid fctx.k2 wzs.p2 xA yA)
  let gap4 := s4Sub gap3 (evalMidPerkLeafS fctx.ctMid fctx.k3 wzs.p3 xA yA)
  let gap5 := s4Sub gap4 (evalMidPerkLeafS fctx.ctMid fctx.k4 wzs.p4 xA yA)
  sLt ⟨false, 0⟩ (s4Lo gap5)

private theorem evalMidLeafWZS_eq (fctx : FlatR3CtxS) (mb : MidBandS)
    (pw : SInt) (Dw : Nat) (pz : SInt) (Dz : Nat) (pt : SInt) (Dt : Nat) :
    evalMidLeafWZS fctx (mkMidWZS fctx mb (mkMidWS fctx mb pw Dw) pz Dz) pt Dt =
    evalMid4S fctx mb pw Dw pz Dz pt Dt := by
  unfold evalMidLeafWZS mkMidWZS mkMidWS evalMid4S
  cases stereoFgS4 pw Dw 1 with | mk v2 rhow =>
  cases stereoFgS4 pz Dz 2 with | mk sz cz =>
  cases stereoFgS4 pt Dt 3 with | mk yA xA =>
  simp only [forceSA4_eq, forceMidPerkWZS_eq, evalMidPerkLeafS_eq]

structure LowWS where
  rhow : SAff4
  n11_v2 : SAff4
  L1_0 : SAff4
  cu1_v2 : SAff4
  h2v_0 : SAff4
  h2v_1 : SAff4
  h2v_2 : SAff4
  h2v_3 : SAff4
  h2v_4 : SAff4
  deriving Inhabited

def forceLowWS {α : Type} (w : LowWS) (k : LowWS → α) : α :=
  match w with
  | ⟨a, b, c, d, e0, e1, e2, e3, e4⟩ => k ⟨a, b, c, d, e0, e1, e2, e3, e4⟩

@[simp] private theorem forceLowWS_eq {α : Type} (w : LowWS) (k : LowWS → α) :
    forceLowWS w k = k w := by cases w; rfl

def mkLowWS (fctx : FlatR3CtxS) (pw : SInt) (Dw : Nat) : LowWS :=
  match stereoFgS4 pw Dw 1 with
  | (v2, rhow) =>
  forceSA4 (s4Mul fctx.N11_4 (s4Sq v2)) fun n11_v2 =>
  forceSA4 (s4ScalePos (s4Mul fctx.N01_4 v2) 2 1) fun L1_0 =>
  forceSA4 (s4ScalePos (s4Mul (s4AbsHi fctx.N01_4) (s4AbsHi v2)) 1 2) fun cu1_v2 =>
  forceSA4 (s4Mul fctx.k0.h2 v2) fun h2v_0 =>
  forceSA4 (s4Mul fctx.k1.h2 v2) fun h2v_1 =>
  forceSA4 (s4Mul fctx.k2.h2 v2) fun h2v_2 =>
  forceSA4 (s4Mul fctx.k3.h2 v2) fun h2v_3 =>
  forceSA4 (s4Mul fctx.k4.h2 v2) fun h2v_4 =>
  ⟨rhow, n11_v2, L1_0, cu1_v2, h2v_0, h2v_1, h2v_2, h2v_3, h2v_4⟩

structure LowPerkWZS where
  dp : SAff4
  dp2 : SAff4
  dp3 : SAff4
  dp4 : SAff4
  adp : SAff4
  dp2_sub : SAff4
  c_deg3 : SAff4
  c_deg4 : SAff4
  deriving Inhabited

def forceLowPerkWZS {α : Type} (p : LowPerkWZS) (k : LowPerkWZS → α) : α :=
  match p with
  | ⟨a, b, c, d, e, f, g, h⟩ => k ⟨a, b, c, d, e, f, g, h⟩

@[simp] private theorem forceLowPerkWZS_eq {α : Type} (p : LowPerkWZS) (k : LowPerkWZS → α) :
    forceLowPerkWZS p k = k p := by cases p; rfl

def mkLowPerkWZS (fctx : FlatR3CtxS) (pk : PerKS) (h2v v3 v4 : SAff4) : LowPerkWZS :=
  forceSA4 (s4Add h2v (s4Add (s4Mul pk.h3 v3) (s4Mul pk.h4 v4))) fun dp =>
  forceSA4 (s4Sq dp) fun dp2 =>
  forceSA4 (s4Mul dp2 dp) fun dp3 =>
  forceSA4 (s4Sq dp2) fun dp4 =>
  forceSA4 (s4AbsHi dp) fun adp =>
  forceSA4 (s4Mul dp2 adp) fun adp3 =>
  forceSA4 (s4Sub dp2 fctx.sig1_2_4) fun dp2_sub =>
  forceSA4 (s4Sub (s4ScalePos dp3 1585 1088)
    (s4Add (s4ScalePos adp3 47 1088)
      (s4Add (s4ScalePos (s4Mul fctx.sig1_4 dp2) 24 17)
        (s4Add (s4ScalePos (s4Mul fctx.sig1_2_4 adp) 3 1)
               (s4ScalePos fctx.sig1_3_4 8 17))))) fun c_deg3 =>
  forceSA4 (s4Sub (s4ScalePos dp4 514 289)
    (s4Add (s4ScalePos (s4Mul fctx.sig1_4 adp3) 48 17)
      (s4Add (s4ScalePos (s4Mul fctx.sig1_2_4 dp2) 6 1)
        (s4Add (s4ScalePos (s4Mul fctx.sig1_3_4 adp) 32 17)
               (s4ScalePos fctx.sig1_4_4 64 289))))) fun c_deg4 =>
  ⟨dp, dp2, dp3, dp4, adp, dp2_sub, c_deg3, c_deg4⟩

structure LowWZS where
  Nperp : SAff4
  L1_0 : SAff4
  Cu1_0 : SAff4
  p0 : LowPerkWZS
  p1 : LowPerkWZS
  p2 : LowPerkWZS
  p3 : LowPerkWZS
  p4 : LowPerkWZS
  deriving Inhabited

def forceLowWZS {α : Type} (wz : LowWZS) (k : LowWZS → α) : α :=
  match wz with
  | ⟨a, b, c, p0, p1, p2, p3, p4⟩ => k ⟨a, b, c, p0, p1, p2, p3, p4⟩

@[simp] private theorem forceLowWZS_eq {α : Type} (wz : LowWZS) (k : LowWZS → α) :
    forceLowWZS wz k = k wz := by cases wz; rfl

def mkLowWZS (fctx : FlatR3CtxS) (ws : LowWS) (pz : SInt) (Dz : Nat) : LowWZS :=
  match stereoFgS4 pz Dz 2 with
  | (sz, cz) =>
  forceSA4 (s4Mul ws.rhow cz) fun v3 =>
  forceSA4 (s4Mul ws.rhow sz) fun v4 =>
  forceSA4 (s4Add ws.n11_v2
    (s4Add (s4Mul fctx.N22_4 (s4Sq v3))
      (s4Add (s4ScalePos (s4Mul fctx.N23_4 (s4Mul v3 v4)) 2 1)
             (s4Mul fctx.N33_4 (s4Sq v4))))) fun Nperp =>
  forceSA4 (s4Sub (s4Sub fctx.N00_4 Nperp) ws.cu1_v2) fun Cu1_0 =>
  forceLowPerkWZS (mkLowPerkWZS fctx fctx.k0 ws.h2v_0 v3 v4) fun p0 =>
  forceLowPerkWZS (mkLowPerkWZS fctx fctx.k1 ws.h2v_1 v3 v4) fun p1 =>
  forceLowPerkWZS (mkLowPerkWZS fctx fctx.k2 ws.h2v_2 v3 v4) fun p2 =>
  forceLowPerkWZS (mkLowPerkWZS fctx fctx.k3 ws.h2v_3 v3 v4) fun p3 =>
  forceLowPerkWZS (mkLowPerkWZS fctx fctx.k4 ws.h2v_4 v3 v4) fun p4 =>
  ⟨Nperp, ws.L1_0, Cu1_0, p0, p1, p2, p3, p4⟩

def evalLowPerkLeafS (fctx : FlatR3CtxS) (pk : PerKS) (pwz : LowPerkWZS)
    (xA yA xyA y2A : SAff4) : LowTripleS :=
  forceS (sAdd xA.c0 (sFdiv (sMul (sFdiv (sMul yA.c0 pwz.dp.c0) SNat) pk.inv_g.c0) SNat)) fun arg_c0 =>
  match fctx.ctLow.lookup (sFdiv (sMul arg_c0 arg_c0) SNat) with
  | (tb4, dab4) =>
  forceSA4 (s4Sub dab4 (s4Mul tb4 y2A)) fun gam =>
  forceSA4 (s4ScalePos (s4Mul (s4Mul tb4 pk.inv_g) xyA) 2 1) fun mu =>
  forceSA4 (s4Mul (s4Mul tb4 pk.inv_g2) y2A) fun nu =>
  forceSA4 (s4Mul pk.wt (s4Add (s4Mul gam pwz.dp2) (s4Add (s4Mul mu pwz.dp3) (s4Mul nu pwz.dp4)))) fun termA0 =>
  forceSA4 (s4Mul pk.wh1
    (s4Add (s4ScalePos (s4Mul gam pwz.dp) 2 1)
      (s4Add (s4ScalePos (s4Mul mu pwz.dp2) 3 1) (s4ScalePos (s4Mul nu pwz.dp3) 4 1)))) fun termL1 =>
  let agam := s4AbsHi gam
  let c_deg2 := s4Sub (s4Mul gam pwz.dp2_sub)
    (s4ScalePos (s4Mul fctx.sig1_4 (s4Mul agam pwz.adp)) 1 2)
  forceSA4 (s4Mul pk.wt (s4Add c_deg2 (s4Add (s4Mul mu pwz.c_deg3) (s4Mul nu pwz.c_deg4)))) fun termCu1 =>
  ⟨termA0, termL1, termCu1⟩

private theorem evalLowPerkLeafS_eq (fctx : FlatR3CtxS) (pk : PerKS)
    (xA yA xyA y2A v2 v3 v4 : SAff4) :
    evalLowPerkLeafS fctx pk (mkLowPerkWZS fctx pk (s4Mul pk.h2 v2) v3 v4) xA yA xyA y2A =
    lowPerkS fctx pk xA yA xyA y2A v2 v3 v4 := by
  unfold evalLowPerkLeafS mkLowPerkWZS lowPerkS
  simp only [forceSA4_eq]

def evalLowLeafWZS (fctx : FlatR3CtxS) (wzs : LowWZS) (pt : SInt) (Dt : Nat) : Bool :=
  match stereoFgS4 pt Dt 3 with
  | (yA, xA) =>
  forceSA4 (s4Mul xA yA) fun xyA =>
  forceSA4 (s4Sq yA) fun y2A =>
  forceSA4 (s4Add y2A wzs.Nperp) fun A0_0 =>
  match evalLowPerkLeafS fctx fctx.k0 wzs.p0 xA yA xyA y2A with
  | ⟨p0A, p0L, p0C⟩ =>
  match evalLowPerkLeafS fctx fctx.k1 wzs.p1 xA yA xyA y2A with
  | ⟨p1A, p1L, p1C⟩ =>
  match evalLowPerkLeafS fctx fctx.k2 wzs.p2 xA yA xyA y2A with
  | ⟨p2A, p2L, p2C⟩ =>
  match evalLowPerkLeafS fctx fctx.k3 wzs.p3 xA yA xyA y2A with
  | ⟨p3A, p3L, p3C⟩ =>
  match evalLowPerkLeafS fctx fctx.k4 wzs.p4 xA yA xyA y2A with
  | ⟨p4A, p4L, p4C⟩ =>
  forceSA4 (s4Sub (s4Sub (s4Sub (s4Sub (s4Sub A0_0 p0A) p1A) p2A) p3A) p4A) fun A0 =>
  forceSA4 (s4Sub (s4Sub (s4Sub (s4Sub (s4Sub wzs.L1_0 p0L) p1L) p2L) p3L) p4L) fun L1 =>
  forceSA4 (s4Add (s4Add (s4Add (s4Add (s4Add wzs.Cu1_0 p0C) p1C) p2C) p3C) p4C) fun Cu1 =>
  evalLowQuadTailS A0 L1 Cu1

private theorem evalLowLeafWZS_eq (fctx : FlatR3CtxS)
    (pw : SInt) (Dw : Nat) (pz : SInt) (Dz : Nat) (pt : SInt) (Dt : Nat) :
    evalLowLeafWZS fctx (mkLowWZS fctx (mkLowWS fctx pw Dw) pz Dz) pt Dt =
    evalLow4S fctx pw Dw pz Dz pt Dt := by
  unfold evalLowLeafWZS mkLowWZS mkLowWS evalLow4S mkLowBaseS
  cases stereoFgS4 pw Dw 1 with | mk v2 rhow =>
  cases stereoFgS4 pz Dz 2 with | mk sz cz =>
  cases stereoFgS4 pt Dt 3 with | mk yA xA =>
  simp only [forceSA4_eq, forceLowPerkWZS_eq, evalLowPerkLeafS_eq]

private theorem ite_true_of_right (b : Bool) {r : Bool} (hr : r = true) :
    (if b then true else r) = true := by
  cases b <;> simp [hr]

private theorem nat_ble_decide (a b : Nat) :
    decide ((1 : ℤ) * (b : ℤ) ≥ 1 * (a : ℤ)) = Nat.ble a b := by
  cases h : Nat.ble a b
  · have hle : ¬ a ≤ b := fun hc => Bool.false_ne_true (h.symm.trans ((nat_ble_iff a b).mpr hc))
    exact decide_eq_false (by omega)
  · have hle : a ≤ b := (nat_ble_iff a b).mp h
    exact decide_eq_true (by omega)

private theorem nat_ble2_decide (a b : Nat) :
    decide ((1 : ℤ) * (b : ℤ) ≥ 2 * 1 * (a : ℤ)) = Nat.ble (Nat.mul 2 a) b := by
  cases h : Nat.ble (Nat.mul 2 a) b
  · have hle : ¬ (2 * a) ≤ b := fun hc => Bool.false_ne_true (h.symm.trans ((nat_ble_iff (2 * a) b).mpr hc))
    exact decide_eq_false (by omega)
  · have hle : 2 * a ≤ b := (nat_ble_iff (2 * a) b).mp h
    exact decide_eq_true (by omega)

private theorem split_pL_toInt (p : SInt) :
    (sSub (sAdd p p) ⟨false, 1⟩).toInt = 2 * p.toInt - 1 := by
  have h1 : (⟨false, 1⟩ : SInt).toInt = 1 := rfl
  simp [h1]; omega

private theorem split_pR_toInt (p : SInt) :
    (sAdd (sAdd p p) ⟨false, 1⟩).toInt = 2 * p.toInt + 1 := by
  have h1 : (⟨false, 1⟩ : SInt).toInt = 1 := rfl
  simp [h1]; omega

private theorem split_D2_toInt (D : Nat) :
    ((Nat.mul 2 D : Nat) : ℤ) = 2 * (D : ℤ) := by
  change ((2 * D : Nat) : ℤ) = 2 * (D : ℤ)
  push_cast; rfl


def grid4CoordS : Nat → SInt
  | 0 => ⟨true, 3⟩
  | 1 => ⟨true, 1⟩
  | 2 => ⟨false, 1⟩
  | _ => ⟨false, 3⟩

private theorem grid4CoordS_toInt (i : Nat) (hi : i < 4) :
    (grid4CoordS i).toInt = 2 * (i : ℤ) - 3 := by
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-! ### Constant-Memory Precomputed-Context & Sub-Box Batch Verifier -/

def sEq (a b : SInt) : Bool :=
  Bool.beq a.neg b.neg && Nat.beq a.mag b.mag

private theorem sEq_eq {a b : SInt} (h : sEq a b = true) : a = b := by
  rcases a with ⟨_ | _, ma⟩ <;> rcases b with ⟨_ | _, mb⟩ <;>
    simp [sEq, Bool.beq, Nat.beq_eq] at h <;> simp [h]

def s4Eq (a b : SAff4) : Bool :=
  sEq a.c0 b.c0 && sEq a.c1 b.c1 && sEq a.c2 b.c2 &&
  sEq a.c3 b.c3 && sEq a.c4 b.c4 && sEq a.e b.e

private theorem s4Eq_eq {a b : SAff4} (h : s4Eq a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, ae⟩; rcases b with ⟨b0, b1, b2, b3, b4, be⟩
  unfold s4Eq at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, he⟩ := h
  rw [sEq_eq h0, sEq_eq h1, sEq_eq h2, sEq_eq h3, sEq_eq h4, sEq_eq he]

def ctangEq : CTangS → CTangS → Bool
  | .leaf t1 d1, .leaf t2 d2 => s4Eq t1 t2 && s4Eq d1 d2
  | .node th1 l1 r1, .node th2 l2 r2 => sEq th1 th2 && ctangEq l1 l2 && ctangEq r1 r2
  | _, _ => false

private theorem ctangEq_eq : ∀ {a b : CTangS}, ctangEq a b = true → a = b
  | .leaf _ _, .leaf _ _, h => by
    unfold ctangEq at h; simp only [Bool.and_eq_true] at h
    rw [s4Eq_eq h.1, s4Eq_eq h.2]
  | .node _ _ _, .node _ _ _, h => by
    unfold ctangEq at h; simp only [Bool.and_eq_true] at h
    rw [sEq_eq h.1.1, ctangEq_eq h.1.2, ctangEq_eq h.2]
  | .leaf _ _, .node _ _ _, h => by simp [ctangEq] at h
  | .node _ _ _, .leaf _ _, h => by simp [ctangEq] at h

def perkEq (a b : PerKS) : Bool :=
  s4Eq a.wt b.wt && s4Eq a.wh1 b.wh1 && s4Eq a.h1 b.h1 && s4Eq a.h2 b.h2 &&
  s4Eq a.h3 b.h3 && s4Eq a.h4 b.h4 && s4Eq a.inv_g b.inv_g && s4Eq a.inv_g2 b.inv_g2

private theorem perkEq_eq {a b : PerKS} (h : perkEq a b = true) : a = b := by
  cases a; cases b
  unfold perkEq at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  rw [s4Eq_eq h0, s4Eq_eq h1, s4Eq_eq h2, s4Eq_eq h3,
      s4Eq_eq h4, s4Eq_eq h5, s4Eq_eq h6, s4Eq_eq h7]

def flatCtxEq (a b : FlatR3CtxS) : Bool :=
  sEq a.N00_lo b.N00_lo && s4Eq a.N00_4 b.N00_4 && s4Eq a.N01_4 b.N01_4 &&
  s4Eq a.N11_4 b.N11_4 && s4Eq a.N22_4 b.N22_4 && s4Eq a.N23_4 b.N23_4 &&
  s4Eq a.N33_4 b.N33_4 && s4Eq a.sig1_4 b.sig1_4 && s4Eq a.sig1_2_4 b.sig1_2_4 &&
  s4Eq a.sig1_3_4 b.sig1_3_4 && s4Eq a.sig1_4_4 b.sig1_4_4 &&
  perkEq a.k0 b.k0 && perkEq a.k1 b.k1 && perkEq a.k2 b.k2 &&
  perkEq a.k3 b.k3 && perkEq a.k4 b.k4 &&
  ctangEq a.ctMid b.ctMid && ctangEq a.ctLow b.ctLow

private theorem flatCtxEq_eq {a b : FlatR3CtxS} (h : flatCtxEq a b = true) : a = b := by
  cases a; cases b
  unfold flatCtxEq at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    k0⟩, k1⟩, k2⟩, k3⟩, k4⟩, cm⟩, cl⟩ := h
  rw [sEq_eq h0, s4Eq_eq h1, s4Eq_eq h2, s4Eq_eq h3, s4Eq_eq h4, s4Eq_eq h5,
      s4Eq_eq h6, s4Eq_eq h7, s4Eq_eq h8, s4Eq_eq h9, s4Eq_eq h10,
      perkEq_eq k0, perkEq_eq k1, perkEq_eq k2, perkEq_eq k3, perkEq_eq k4,
      ctangEq_eq cm, ctangEq_eq cl]

def midBandEq (a b : MidBandS) : Bool :=
  s4Eq a.u1_4 b.u1_4 && s4Eq a.ur_4 b.ur_4 && s4Eq a.rho_4 b.rho_4 &&
  s4Eq a.rho2_4 b.rho2_4 && s4Eq a.u1_2_N00_4 b.u1_2_N00_4

private theorem midBandEq_eq {a b : MidBandS} (h : midBandEq a b = true) : a = b := by
  cases a; cases b
  unfold midBandEq at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  rw [s4Eq_eq h0, s4Eq_eq h1, s4Eq_eq h2, s4Eq_eq h3, s4Eq_eq h4]

def checkStepCtxHiS (kb Db : ℤ) (fctx : FlatR3CtxS)
    (mb0p mb0n mb1p mb1n : MidBandS) : Bool :=
  match mkR3Ctx kb Db with
  | none => false
  | some ctx =>
    match checkHiU1 ctx with
    | false => false
    | true =>
      match mkFlatR3CtxS ctx,
            mkMidBandS ctx.N00_lo 0 1, mkMidBandS ctx.N00_lo 0 (-1),
            mkMidBandS ctx.N00_lo 1 1, mkMidBandS ctx.N00_lo 1 (-1) with
      | some f', some m0p', some m0n', some m1p', some m1n' =>
        flatCtxEq f' fctx &&
        midBandEq m0p' mb0p && midBandEq m0n' mb0n &&
        midBandEq m1p' mb1p && midBandEq m1n' mb1n
      | _, _, _, _, _ => false

inductive SplitCert where
  | leaf
  | split (l r : SplitCert)

def checkSubTree (leafS : SInt → Nat → SInt → Nat → SInt → Nat → Bool) :
    Nat → SplitCert → SInt → Nat → SInt → Nat → SInt → Nat → Bool
  | 0, _, pw, Dw, pz, Dz, pt, Dt =>
    leafS pw Dw pz Dz pt Dt
  | _ + 1, .leaf, pw, Dw, pz, Dz, pt, Dt =>
    leafS pw Dw pz Dz pt Dt
  | fuel + 1, .split cL cR, pw, Dw, pz, Dz, pt, Dt =>
    match Nat.ble Dw Dz && Nat.ble (Nat.mul 2 Dw) Dt with
    | true =>
      forceS (sSub (sAdd pw pw) ⟨false, 1⟩) fun pwL =>
      forceS (sAdd (sAdd pw pw) ⟨false, 1⟩) fun pwR =>
      forceNat (Nat.mul 2 Dw) fun Dw2 =>
      checkSubTree leafS fuel cL pwL Dw2 pz Dz pt Dt &&
      checkSubTree leafS fuel cR pwR Dw2 pz Dz pt Dt
    | false =>
      match Nat.ble (Nat.mul 2 Dz) Dt with
      | true =>
        forceS (sSub (sAdd pz pz) ⟨false, 1⟩) fun pzL =>
        forceS (sAdd (sAdd pz pz) ⟨false, 1⟩) fun pzR =>
        forceNat (Nat.mul 2 Dz) fun Dz2 =>
        checkSubTree leafS fuel cL pw Dw pzL Dz2 pt Dt &&
        checkSubTree leafS fuel cR pw Dw pzR Dz2 pt Dt
      | false =>
        forceS (sSub (sAdd pt pt) ⟨false, 1⟩) fun ptL =>
        forceS (sAdd (sAdd pt pt) ⟨false, 1⟩) fun ptR =>
        forceNat (Nat.mul 2 Dt) fun Dt2 =>
        checkSubTree leafS fuel cL pw Dw pz Dz ptL Dt2 &&
        checkSubTree leafS fuel cR pw Dw pz Dz ptR Dt2

private theorem checkSubTree_implies_checkTree3D
    {leafS : SInt → Nat → SInt → Nat → SInt → Nat → Bool}
    {leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    (hleaf : ∀ pw Dw pz Dz pt Dt,
      leafS pw Dw pz Dz pt Dt =
        leafFn pw.toInt 1 (Dw : ℤ) pz.toInt 1 (Dz : ℤ) pt.toInt 1 (Dt : ℤ))
    (fuel : Nat) :
    ∀ (cert : SplitCert) (pw : SInt) (Dw : Nat) (pz : SInt) (Dz : Nat) (pt : SInt) (Dt : Nat),
      checkSubTree leafS fuel cert pw Dw pz Dz pt Dt = true →
      checkTree3D leafFn fuel
        pw.toInt 1 (Dw : ℤ) pz.toInt 1 (Dz : ℤ) pt.toInt 1 (Dt : ℤ) = true := by
  induction fuel with
  | zero =>
    intro cert pw Dw pz Dz pt Dt hok
    unfold checkSubTree at hok; unfold checkTree3D; rwa [← hleaf]
  | succ fuel ih =>
    intro cert pw Dw pz Dz pt Dt hok
    cases cert with
    | leaf =>
      unfold checkSubTree at hok
      unfold checkTree3D; rw [← hleaf, hok]; rfl
    | split cL cR =>
      unfold checkSubTree at hok
      unfold checkTree3D
      apply ite_true_of_right
      rw [nat_ble_decide Dw Dz, nat_ble2_decide Dw Dt]
      cases hW : (Nat.ble Dw Dz && Nat.ble (Nat.mul 2 Dw) Dt)
      · rw [hW] at hok; dsimp only at hok
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcZ := nat_ble2_decide Dz Dt
        cases hZ : Nat.ble (Nat.mul 2 Dz) Dt
        · rw [hZ] at hok hcZ; dsimp only at hok
          have hZ' : ¬ ((1 : ℤ) * (Dt : ℤ) ≥ 2 * 1 * (Dz : ℤ)) := of_decide_eq_false hcZ
          simp only [forceS_eq, forceNat_eq, Bool.and_eq_true] at hok
          rw [ite_eq_right_iff.mpr fun h => False.elim (hZ' h)]
          simp only [bindZ_eq]
          have ihL := ih cL _ _ _ _ _ _ hok.1
          have ihR := ih cR _ _ _ _ _ _ hok.2
          rw [split_pL_toInt, split_D2_toInt] at ihL
          rw [split_pR_toInt, split_D2_toInt] at ihR
          simp [ihL, ihR]
        · rw [hZ] at hok hcZ; dsimp only at hok
          have hZ' : (1 : ℤ) * (Dt : ℤ) ≥ 2 * 1 * (Dz : ℤ) := of_decide_eq_true hcZ
          simp only [forceS_eq, forceNat_eq, Bool.and_eq_true] at hok
          rw [ite_eq_left_iff.mpr fun h => False.elim (h hZ')]
          simp only [bindZ_eq]
          have ihL := ih cL _ _ _ _ _ _ hok.1
          have ihR := ih cR _ _ _ _ _ _ hok.2
          rw [split_pL_toInt, split_D2_toInt] at ihL
          rw [split_pR_toInt, split_D2_toInt] at ihR
          simp [ihL, ihR]
      · rw [hW] at hok; dsimp only at hok
        simp only [forceS_eq, forceNat_eq, Bool.and_eq_true] at hok
        simp only [↓reduceIte, bindZ_eq]
        have ihL := ih cL _ _ _ _ _ _ hok.1
        have ihR := ih cR _ _ _ _ _ _ hok.2
        rw [split_pL_toInt, split_D2_toInt] at ihL
        rw [split_pR_toInt, split_D2_toInt] at ihR
        simp [ihL, ihR]

structure BoxHdr where
  fuel : Nat
  pw : SInt
  Dw : Nat
  pz : SInt
  Dz : Nat
  pt : SInt
  Dt : Nat

def boxHdrEq (a b : BoxHdr) : Bool :=
  Nat.beq a.fuel b.fuel &&
  sEq a.pw b.pw && Nat.beq a.Dw b.Dw &&
  sEq a.pz b.pz && Nat.beq a.Dz b.Dz &&
  sEq a.pt b.pt && Nat.beq a.Dt b.Dt

private theorem boxHdrEq_eq {a b : BoxHdr} (h : boxHdrEq a b = true) : a = b := by
  cases a; cases b
  unfold boxHdrEq at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hf, hpw⟩, hDw⟩, hpz⟩, hDz⟩, hpt⟩, hDt⟩ := h
  rw [hf, sEq_eq hpw, hDw, sEq_eq hpz, hDz, sEq_eq hpt, hDt]

structure SubBoxJob where
  hdr : BoxHdr
  cert : SplitCert

def checkJobList (leafS : SInt → Nat → SInt → Nat → SInt → Nat → Bool) :
    List SubBoxJob → Bool
  | [] => true
  | j :: js =>
    checkSubTree leafS j.hdr.fuel j.cert j.hdr.pw j.hdr.Dw j.hdr.pz j.hdr.Dz j.hdr.pt j.hdr.Dt &&
    checkJobList leafS js

def AllHdrsOk (leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool)
    (hdrs : List BoxHdr) : Prop :=
  ∀ h ∈ hdrs,
    checkTree3D leafFn h.fuel
      h.pw.toInt 1 (h.Dw : ℤ) h.pz.toInt 1 (h.Dz : ℤ) h.pt.toInt 1 (h.Dt : ℤ) = true

private theorem checkJobList_implies_AllHdrsOk
    {leafS : SInt → Nat → SInt → Nat → SInt → Nat → Bool}
    {leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    (hleaf : ∀ pw Dw pz Dz pt Dt,
      leafS pw Dw pz Dz pt Dt =
        leafFn pw.toInt 1 (Dw : ℤ) pz.toInt 1 (Dz : ℤ) pt.toInt 1 (Dt : ℤ)) :
    ∀ (jobs : List SubBoxJob),
      checkJobList leafS jobs = true →
      AllHdrsOk leafFn (jobs.map SubBoxJob.hdr)
  | [], _ => by intro _ hm; simp at hm
  | j :: js, hok => by
    unfold checkJobList at hok
    simp only [Bool.and_eq_true] at hok
    intro h hm
    simp only [List.map_cons, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact checkSubTree_implies_checkTree3D hleaf j.hdr.fuel j.cert _ _ _ _ _ _ hok.1
    · exact checkJobList_implies_AllHdrsOk hleaf js hok.2 h hm'

def AllBatchesOk (leafS : SInt → Nat → SInt → Nat → SInt → Nat → Bool) :
    List (List SubBoxJob) → Prop
  | [] => True
  | b :: bs => checkJobList leafS b = true ∧ AllBatchesOk leafS bs

private theorem AllBatchesOk_implies_AllHdrsOk
    {leafS : SInt → Nat → SInt → Nat → SInt → Nat → Bool}
    {leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    (hleaf : ∀ pw Dw pz Dz pt Dt,
      leafS pw Dw pz Dz pt Dt =
        leafFn pw.toInt 1 (Dw : ℤ) pz.toInt 1 (Dz : ℤ) pt.toInt 1 (Dt : ℤ)) :
    ∀ (batches : List (List SubBoxJob)),
      AllBatchesOk leafS batches →
      AllHdrsOk leafFn (batches.flatten.map SubBoxJob.hdr)
  | [], _ => by intro _ hm; simp at hm
  | b :: bs, ⟨hb, hbs⟩ => by
    intro h hm
    simp only [List.flatten_cons, List.map_append, List.mem_append] at hm
    rcases hm with hm1 | hm2
    · exact checkJobList_implies_AllHdrsOk hleaf b hb h hm1
    · exact AllBatchesOk_implies_AllHdrsOk hleaf bs hbs h hm2

def checkSubTreeHoisted {W WZ : Type}
    (forceW : W → (W → Bool) → Bool)
    (forceWZ : WZ → (WZ → Bool) → Bool)
    (mkW : SInt → Nat → W)
    (mkWZ : W → SInt → Nat → WZ)
    (evalLeaf : WZ → SInt → Nat → Bool) :
    Nat → SplitCert → SInt → Nat → Option W → SInt → Nat → Option WZ → SInt → Nat → Bool
  | 0, _, pw, Dw, ow, pz, Dz, owz, pt, Dt =>
    match owz with
    | some wz => evalLeaf wz pt Dt
    | none =>
      match ow with
      | some ws => forceWZ (mkWZ ws pz Dz) fun wz => evalLeaf wz pt Dt
      | none => forceW (mkW pw Dw) fun ws => forceWZ (mkWZ ws pz Dz) fun wz => evalLeaf wz pt Dt
  | _ + 1, .leaf, pw, Dw, ow, pz, Dz, owz, pt, Dt =>
    match owz with
    | some wz => evalLeaf wz pt Dt
    | none =>
      match ow with
      | some ws => forceWZ (mkWZ ws pz Dz) fun wz => evalLeaf wz pt Dt
      | none => forceW (mkW pw Dw) fun ws => forceWZ (mkWZ ws pz Dz) fun wz => evalLeaf wz pt Dt
  | fuel + 1, .split cL cR, pw, Dw, ow, pz, Dz, owz, pt, Dt =>
    match Nat.ble Dw Dz && Nat.ble (Nat.mul 2 Dw) Dt with
    | true =>
      forceS (sSub (sAdd pw pw) ⟨false, 1⟩) fun pwL =>
      forceS (sAdd (sAdd pw pw) ⟨false, 1⟩) fun pwR =>
      forceNat (Nat.mul 2 Dw) fun Dw2 =>
      match checkSubTreeHoisted forceW forceWZ mkW mkWZ evalLeaf fuel cL pwL Dw2 none pz Dz none pt Dt with
      | false => false
      | true => checkSubTreeHoisted forceW forceWZ mkW mkWZ evalLeaf fuel cR pwR Dw2 none pz Dz none pt Dt
    | false =>
      match Nat.ble (Nat.mul 2 Dz) Dt with
      | true =>
        let kW (ws : W) : Bool :=
          forceS (sSub (sAdd pz pz) ⟨false, 1⟩) fun pzL =>
          forceS (sAdd (sAdd pz pz) ⟨false, 1⟩) fun pzR =>
          forceNat (Nat.mul 2 Dz) fun Dz2 =>
          match checkSubTreeHoisted forceW forceWZ mkW mkWZ evalLeaf fuel cL pw Dw (some ws) pzL Dz2 none pt Dt with
          | false => false
          | true => checkSubTreeHoisted forceW forceWZ mkW mkWZ evalLeaf fuel cR pw Dw (some ws) pzR Dz2 none pt Dt
        match ow with
        | some ws => kW ws
        | none => forceW (mkW pw Dw) kW
      | false =>
        let kWZ (wz : WZ) : Bool :=
          forceS (sSub (sAdd pt pt) ⟨false, 1⟩) fun ptL =>
          forceS (sAdd (sAdd pt pt) ⟨false, 1⟩) fun ptR =>
          forceNat (Nat.mul 2 Dt) fun Dt2 =>
          match checkSubTreeHoisted forceW forceWZ mkW mkWZ evalLeaf fuel cL pw Dw ow pz Dz (some wz) ptL Dt2 with
          | false => false
          | true => checkSubTreeHoisted forceW forceWZ mkW mkWZ evalLeaf fuel cR pw Dw ow pz Dz (some wz) ptR Dt2
        match owz with
        | some wz => kWZ wz
        | none =>
          match ow with
          | some ws => forceWZ (mkWZ ws pz Dz) kWZ
          | none => forceW (mkW pw Dw) fun ws => forceWZ (mkWZ ws pz Dz) kWZ

private theorem match_bool_and (a b : Bool) :
    (match a with | false => false | true => b) = (a && b) := by
  cases a <;> rfl

private theorem checkSubTreeHoisted_eq {W WZ : Type}
    {forceW : W → (W → Bool) → Bool}
    {forceWZ : WZ → (WZ → Bool) → Bool}
    (hfw : ∀ w k, forceW w k = k w)
    (hfwz : ∀ wz k, forceWZ wz k = k wz)
    {mkW : SInt → Nat → W}
    {mkWZ : W → SInt → Nat → WZ}
    {evalLeaf : WZ → SInt → Nat → Bool}
    {leafS : SInt → Nat → SInt → Nat → SInt → Nat → Bool}
    (heq : ∀ pw Dw pz Dz pt Dt, evalLeaf (mkWZ (mkW pw Dw) pz Dz) pt Dt = leafS pw Dw pz Dz pt Dt) :
    ∀ (fuel : Nat) (cert : SplitCert) (pw : SInt) (Dw : Nat) (ow : Option W)
      (pz : SInt) (Dz : Nat) (owz : Option WZ) (pt : SInt) (Dt : Nat),
      (∀ ws, ow = some ws → ws = mkW pw Dw) →
      (∀ wz, owz = some wz → wz = mkWZ (mkW pw Dw) pz Dz) →
      checkSubTreeHoisted forceW forceWZ mkW mkWZ evalLeaf fuel cert pw Dw ow pz Dz owz pt Dt =
      checkSubTree leafS fuel cert pw Dw pz Dz pt Dt
  | 0, _, pw, Dw, ow, pz, Dz, owz, pt, Dt, how, howz => by
    unfold checkSubTreeHoisted checkSubTree
    rcases owz with _ | wz
    · dsimp only
      rcases ow with _ | ws
      · dsimp only; rw [hfw, hfwz, heq]
      · dsimp only; rw [hfwz, how ws rfl, heq]
    · dsimp only; rw [howz wz rfl, heq]
  | _ + 1, .leaf, pw, Dw, ow, pz, Dz, owz, pt, Dt, how, howz => by
    unfold checkSubTreeHoisted checkSubTree
    rcases owz with _ | wz
    · dsimp only
      rcases ow with _ | ws
      · dsimp only; rw [hfw, hfwz, heq]
      · dsimp only; rw [hfwz, how ws rfl, heq]
    · dsimp only; rw [howz wz rfl, heq]
  | fuel + 1, .split cL cR, pw, Dw, ow, pz, Dz, owz, pt, Dt, how, howz => by
    unfold checkSubTreeHoisted checkSubTree
    cases hW : (Nat.ble Dw Dz && Nat.ble (Nat.mul 2 Dw) Dt)
    · dsimp only
      cases hZ : Nat.ble (Nat.mul 2 Dz) Dt
      · dsimp only
        rcases owz with _ | wz
        · dsimp only
          rcases ow with _ | ws
          · dsimp only; rw [hfw, hfwz]
            simp only [forceS_eq, forceNat_eq, match_bool_and]
            rw [checkSubTreeHoisted_eq hfw hfwz heq fuel cL _ _ none _ _ _ _ _ (fun _ h => by cases h) (fun _ h => Option.some.inj h.symm),
                checkSubTreeHoisted_eq hfw hfwz heq fuel cR _ _ none _ _ _ _ _ (fun _ h => by cases h) (fun _ h => Option.some.inj h.symm)]
          · dsimp only; rw [hfwz, how ws rfl]
            simp only [forceS_eq, forceNat_eq, match_bool_and]
            rw [checkSubTreeHoisted_eq hfw hfwz heq fuel cL _ _ _ _ _ _ _ _ (fun _ h => Option.some.inj h.symm) (fun _ h => Option.some.inj h.symm),
                checkSubTreeHoisted_eq hfw hfwz heq fuel cR _ _ _ _ _ _ _ _ (fun _ h => Option.some.inj h.symm) (fun _ h => Option.some.inj h.symm)]
        · dsimp only; rw [howz wz rfl]
          simp only [forceS_eq, forceNat_eq, match_bool_and]
          rw [checkSubTreeHoisted_eq hfw hfwz heq fuel cL _ _ ow _ _ _ _ _ how (fun _ h => Option.some.inj h.symm),
              checkSubTreeHoisted_eq hfw hfwz heq fuel cR _ _ ow _ _ _ _ _ how (fun _ h => Option.some.inj h.symm)]
      · dsimp only
        rcases ow with _ | ws
        · dsimp only; rw [hfw]
          simp only [forceS_eq, forceNat_eq, match_bool_and]
          rw [checkSubTreeHoisted_eq hfw hfwz heq fuel cL _ _ _ _ _ _ _ _ (fun _ h => Option.some.inj h.symm) (fun _ h => by cases h),
              checkSubTreeHoisted_eq hfw hfwz heq fuel cR _ _ _ _ _ _ _ _ (fun _ h => Option.some.inj h.symm) (fun _ h => by cases h)]
        · dsimp only; rw [how ws rfl]
          simp only [forceS_eq, forceNat_eq, match_bool_and]
          rw [checkSubTreeHoisted_eq hfw hfwz heq fuel cL _ _ _ _ _ _ _ _ (fun _ h => Option.some.inj h.symm) (fun _ h => by cases h),
              checkSubTreeHoisted_eq hfw hfwz heq fuel cR _ _ _ _ _ _ _ _ (fun _ h => Option.some.inj h.symm) (fun _ h => by cases h)]
    · dsimp only
      simp only [forceS_eq, forceNat_eq, match_bool_and]
      rw [checkSubTreeHoisted_eq hfw hfwz heq fuel cL _ _ _ _ _ _ _ _ (fun _ h => by cases h) (fun _ h => by cases h),
          checkSubTreeHoisted_eq hfw hfwz heq fuel cR _ _ _ _ _ _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)]

def checkMidJobList (fctx : FlatR3CtxS) (mb : MidBandS) : List SubBoxJob → Bool
  | [] => true
  | j :: js =>
    match checkSubTreeHoisted forceMidWS forceMidWZS (mkMidWS fctx mb) (mkMidWZS fctx mb)
        (evalMidLeafWZS fctx) j.hdr.fuel j.cert j.hdr.pw j.hdr.Dw none j.hdr.pz j.hdr.Dz none j.hdr.pt j.hdr.Dt with
    | false => false
    | true => checkMidJobList fctx mb js

private theorem checkMidJobList_eq (fctx : FlatR3CtxS) (mb : MidBandS) :
    ∀ (jobs : List SubBoxJob), checkMidJobList fctx mb jobs = checkJobList (evalMid4S fctx mb) jobs
  | [] => rfl
  | j :: js => by
    unfold checkMidJobList checkJobList
    rw [match_bool_and, checkMidJobList_eq fctx mb js,
      checkSubTreeHoisted_eq forceMidWS_eq forceMidWZS_eq (evalMidLeafWZS_eq fctx mb)
        j.hdr.fuel j.cert j.hdr.pw j.hdr.Dw none j.hdr.pz j.hdr.Dz none j.hdr.pt j.hdr.Dt
        (fun _ h => by cases h) (fun _ h => by cases h)]

def checkLowJobList (fctx : FlatR3CtxS) : List SubBoxJob → Bool
  | [] => true
  | j :: js =>
    match checkSubTreeHoisted forceLowWS forceLowWZS (mkLowWS fctx) (mkLowWZS fctx)
        (evalLowLeafWZS fctx) j.hdr.fuel j.cert j.hdr.pw j.hdr.Dw none j.hdr.pz j.hdr.Dz none j.hdr.pt j.hdr.Dt with
    | false => false
    | true => checkLowJobList fctx js

private theorem checkLowJobList_eq (fctx : FlatR3CtxS) :
    ∀ (jobs : List SubBoxJob), checkLowJobList fctx jobs = checkJobList (evalLow4S fctx) jobs
  | [] => rfl
  | j :: js => by
    unfold checkLowJobList checkJobList
    rw [match_bool_and, checkLowJobList_eq fctx js,
      checkSubTreeHoisted_eq forceLowWS_eq forceLowWZS_eq (evalLowLeafWZS_eq fctx)
        j.hdr.fuel j.cert j.hdr.pw j.hdr.Dw none j.hdr.pz j.hdr.Dz none j.hdr.pt j.hdr.Dt
        (fun _ h => by cases h) (fun _ h => by cases h)]

def AllMidBatchesOk (fctx : FlatR3CtxS) (mb : MidBandS) : List (List SubBoxJob) → Prop
  | [] => True
  | b :: bs => checkMidJobList fctx mb b = true ∧ AllMidBatchesOk fctx mb bs

private theorem AllMidBatchesOk_to_AllBatchesOk (fctx : FlatR3CtxS) (mb : MidBandS) :
    ∀ (bs : List (List SubBoxJob)), AllMidBatchesOk fctx mb bs → AllBatchesOk (evalMid4S fctx mb) bs
  | [], _ => trivial
  | b :: bs, ⟨hb, hbs⟩ =>
    ⟨(checkMidJobList_eq fctx mb b).symm.trans hb, AllMidBatchesOk_to_AllBatchesOk fctx mb bs hbs⟩

def AllLowBatchesOk (fctx : FlatR3CtxS) : List (List SubBoxJob) → Prop
  | [] => True
  | b :: bs => checkLowJobList fctx b = true ∧ AllLowBatchesOk fctx bs

private theorem AllLowBatchesOk_to_AllBatchesOk (fctx : FlatR3CtxS) :
    ∀ (bs : List (List SubBoxJob)), AllLowBatchesOk fctx bs → AllBatchesOk (evalLow4S fctx) bs
  | [], _ => trivial
  | b :: bs, ⟨hb, hbs⟩ =>
    ⟨(checkLowJobList_eq fctx b).symm.trans hb, AllLowBatchesOk_to_AllBatchesOk fctx bs hbs⟩

inductive GlueTree where
  | job
  | split (l r : GlueTree)

def consumeGlue : GlueTree → List BoxHdr →
    Nat → SInt → Nat → SInt → Nat → SInt → Nat → Bool × List BoxHdr
  | .job, [], _, _, _, _, _, _, _ => (false, [])
  | .job, h :: rest, fuel, pw, Dw, pz, Dz, pt, Dt =>
    (boxHdrEq h ⟨fuel, pw, Dw, pz, Dz, pt, Dt⟩, rest)
  | .split _ _, _, 0, _, _, _, _, _, _ => (false, [])
  | .split gL gR, hdrs, fuel + 1, pw, Dw, pz, Dz, pt, Dt =>
    match Nat.ble Dw Dz && Nat.ble (Nat.mul 2 Dw) Dt with
    | true =>
      let pwL := sSub (sAdd pw pw) ⟨false, 1⟩
      let pwR := sAdd (sAdd pw pw) ⟨false, 1⟩
      let Dw2 := Nat.mul 2 Dw
      match consumeGlue gL hdrs fuel pwL Dw2 pz Dz pt Dt with
      | (true, rest1) => consumeGlue gR rest1 fuel pwR Dw2 pz Dz pt Dt
      | (false, rest1) => (false, rest1)
    | false =>
      match Nat.ble (Nat.mul 2 Dz) Dt with
      | true =>
        let pzL := sSub (sAdd pz pz) ⟨false, 1⟩
        let pzR := sAdd (sAdd pz pz) ⟨false, 1⟩
        let Dz2 := Nat.mul 2 Dz
        match consumeGlue gL hdrs fuel pw Dw pzL Dz2 pt Dt with
        | (true, rest1) => consumeGlue gR rest1 fuel pw Dw pzR Dz2 pt Dt
        | (false, rest1) => (false, rest1)
      | false =>
        let ptL := sSub (sAdd pt pt) ⟨false, 1⟩
        let ptR := sAdd (sAdd pt pt) ⟨false, 1⟩
        let Dt2 := Nat.mul 2 Dt
        match consumeGlue gL hdrs fuel pw Dw pz Dz ptL Dt2 with
        | (true, rest1) => consumeGlue gR rest1 fuel pw Dw pz Dz ptR Dt2
        | (false, rest1) => (false, rest1)

private theorem consumeGlue_sub :
    ∀ (g : GlueTree) (hdrs : List BoxHdr)
      (fuel : Nat) (pw : SInt) (Dw : Nat) (pz : SInt) (Dz : Nat) (pt : SInt) (Dt : Nat),
      ∀ x ∈ (consumeGlue g hdrs fuel pw Dw pz Dz pt Dt).2, x ∈ hdrs
  | .job, [], _, _, _, _, _, _, _, _, hx => hx
  | .job, _ :: _, _, _, _, _, _, _, _, _, hx => List.mem_cons_of_mem _ hx
  | .split _ _, _, 0, _, _, _, _, _, _, _, hx => by simp [consumeGlue] at hx
  | .split gL gR, hdrs, fuel + 1, pw, Dw, pz, Dz, pt, Dt, x, hx => by
    unfold consumeGlue at hx
    cases hW : (Nat.ble Dw Dz && Nat.ble (Nat.mul 2 Dw) Dt)
    · rw [hW] at hx; dsimp only at hx
      cases hZ : Nat.ble (Nat.mul 2 Dz) Dt
      · rw [hZ] at hx; dsimp only at hx
        cases hL : consumeGlue gL hdrs fuel pw Dw pz Dz
            (sSub (sAdd pt pt) ⟨false, 1⟩) (Nat.mul 2 Dt) with
        | mk bL rest1 =>
          rw [hL] at hx
          have hsub1 : ∀ y ∈ rest1, y ∈ hdrs := by
            intro y hy; exact consumeGlue_sub gL hdrs fuel _ _ _ _ _ _ y (by rw [hL]; exact hy)
          cases bL
          · exact hsub1 x hx
          · exact hsub1 x (consumeGlue_sub gR rest1 fuel _ _ _ _ _ _ x hx)
      · rw [hZ] at hx; dsimp only at hx
        cases hL : consumeGlue gL hdrs fuel pw Dw
            (sSub (sAdd pz pz) ⟨false, 1⟩) (Nat.mul 2 Dz) pt Dt with
        | mk bL rest1 =>
          rw [hL] at hx
          have hsub1 : ∀ y ∈ rest1, y ∈ hdrs := by
            intro y hy; exact consumeGlue_sub gL hdrs fuel _ _ _ _ _ _ y (by rw [hL]; exact hy)
          cases bL
          · exact hsub1 x hx
          · exact hsub1 x (consumeGlue_sub gR rest1 fuel _ _ _ _ _ _ x hx)
    · rw [hW] at hx; dsimp only at hx
      cases hL : consumeGlue gL hdrs fuel
          (sSub (sAdd pw pw) ⟨false, 1⟩) (Nat.mul 2 Dw) pz Dz pt Dt with
      | mk bL rest1 =>
        rw [hL] at hx
        have hsub1 : ∀ y ∈ rest1, y ∈ hdrs := by
          intro y hy; exact consumeGlue_sub gL hdrs fuel _ _ _ _ _ _ y (by rw [hL]; exact hy)
        cases bL
        · exact hsub1 x hx
        · exact hsub1 x (consumeGlue_sub gR rest1 fuel _ _ _ _ _ _ x hx)

private theorem consumeGlue_sound
    {leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool} :
    ∀ (g : GlueTree) (hdrs : List BoxHdr)
      (fuel : Nat) (pw : SInt) (Dw : Nat) (pz : SInt) (Dz : Nat) (pt : SInt) (Dt : Nat),
      AllHdrsOk leafFn hdrs →
      (consumeGlue g hdrs fuel pw Dw pz Dz pt Dt).1 = true →
      checkTree3D leafFn fuel
        pw.toInt 1 (Dw : ℤ) pz.toInt 1 (Dz : ℤ) pt.toInt 1 (Dt : ℤ) = true
  | .job, [], _, _, _, _, _, _, _, _, hok => by simp [consumeGlue] at hok
  | .job, h :: rest, fuel, pw, Dw, pz, Dz, pt, Dt, hall, hok => by
    unfold consumeGlue at hok; dsimp only at hok
    have heq := boxHdrEq_eq hok
    have hh := hall h (List.mem_cons_self ..)
    rw [heq] at hh; exact hh
  | .split _ _, _, 0, _, _, _, _, _, _, _, hok => by simp [consumeGlue] at hok
  | .split gL gR, hdrs, fuel + 1, pw, Dw, pz, Dz, pt, Dt, hall, hok => by
    unfold consumeGlue at hok
    unfold checkTree3D
    apply ite_true_of_right
    rw [nat_ble_decide Dw Dz, nat_ble2_decide Dw Dt]
    cases hW : (Nat.ble Dw Dz && Nat.ble (Nat.mul 2 Dw) Dt)
    · rw [hW] at hok; dsimp only at hok
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcZ := nat_ble2_decide Dz Dt
      cases hZ : Nat.ble (Nat.mul 2 Dz) Dt
      · rw [hZ] at hok hcZ; dsimp only at hok
        have hZ' : ¬ ((1 : ℤ) * (Dt : ℤ) ≥ 2 * 1 * (Dz : ℤ)) := of_decide_eq_false hcZ
        rw [ite_eq_right_iff.mpr fun h => False.elim (hZ' h)]
        simp only [bindZ_eq]
        cases hL : consumeGlue gL hdrs fuel pw Dw pz Dz
            (sSub (sAdd pt pt) ⟨false, 1⟩) (Nat.mul 2 Dt) with
        | mk bL rest1 =>
          rw [hL] at hok
          cases bL
          · simp at hok
          · have hall1 : AllHdrsOk leafFn rest1 := fun y hy =>
              hall y (consumeGlue_sub gL hdrs fuel _ _ _ _ _ _ y (by rw [hL]; exact hy))
            have ihL := consumeGlue_sound gL hdrs fuel _ _ _ _ _ _ hall (by rw [hL])
            have ihR := consumeGlue_sound gR rest1 fuel _ _ _ _ _ _ hall1 hok
            rw [split_pL_toInt, split_D2_toInt] at ihL
            rw [split_pR_toInt, split_D2_toInt] at ihR
            simp [ihL, ihR]
      · rw [hZ] at hok hcZ; dsimp only at hok
        have hZ' : (1 : ℤ) * (Dt : ℤ) ≥ 2 * 1 * (Dz : ℤ) := of_decide_eq_true hcZ
        rw [ite_eq_left_iff.mpr fun h => False.elim (h hZ')]
        simp only [bindZ_eq]
        cases hL : consumeGlue gL hdrs fuel pw Dw
            (sSub (sAdd pz pz) ⟨false, 1⟩) (Nat.mul 2 Dz) pt Dt with
        | mk bL rest1 =>
          rw [hL] at hok
          cases bL
          · simp at hok
          · have hall1 : AllHdrsOk leafFn rest1 := fun y hy =>
              hall y (consumeGlue_sub gL hdrs fuel _ _ _ _ _ _ y (by rw [hL]; exact hy))
            have ihL := consumeGlue_sound gL hdrs fuel _ _ _ _ _ _ hall (by rw [hL])
            have ihR := consumeGlue_sound gR rest1 fuel _ _ _ _ _ _ hall1 hok
            rw [split_pL_toInt, split_D2_toInt] at ihL
            rw [split_pR_toInt, split_D2_toInt] at ihR
            simp [ihL, ihR]
    · rw [hW] at hok; dsimp only at hok
      simp only [↓reduceIte, bindZ_eq]
      cases hL : consumeGlue gL hdrs fuel
          (sSub (sAdd pw pw) ⟨false, 1⟩) (Nat.mul 2 Dw) pz Dz pt Dt with
      | mk bL rest1 =>
        rw [hL] at hok
        cases bL
        · simp at hok
        · have hall1 : AllHdrsOk leafFn rest1 := fun y hy =>
            hall y (consumeGlue_sub gL hdrs fuel _ _ _ _ _ _ y (by rw [hL]; exact hy))
          have ihL := consumeGlue_sound gL hdrs fuel _ _ _ _ _ _ hall (by rw [hL])
          have ihR := consumeGlue_sound gR rest1 fuel _ _ _ _ _ _ hall1 hok
          rw [split_pL_toInt, split_D2_toInt] at ihL
          rw [split_pR_toInt, split_D2_toInt] at ihR
          simp [ihL, ihR]

def grid2Roots : List BoxHdr :=
  [⟨18, ⟨true, 1⟩, 2, ⟨true, 1⟩, 2, ⟨false, 1⟩, 4⟩,
   ⟨18, ⟨true, 1⟩, 2, ⟨true, 1⟩, 2, ⟨false, 3⟩, 4⟩,
   ⟨18, ⟨true, 1⟩, 2, ⟨false, 1⟩, 2, ⟨false, 1⟩, 4⟩,
   ⟨18, ⟨true, 1⟩, 2, ⟨false, 1⟩, 2, ⟨false, 3⟩, 4⟩,
   ⟨18, ⟨false, 1⟩, 2, ⟨true, 1⟩, 2, ⟨false, 1⟩, 4⟩,
   ⟨18, ⟨false, 1⟩, 2, ⟨true, 1⟩, 2, ⟨false, 3⟩, 4⟩,
   ⟨18, ⟨false, 1⟩, 2, ⟨false, 1⟩, 2, ⟨false, 1⟩, 4⟩,
   ⟨18, ⟨false, 1⟩, 2, ⟨false, 1⟩, 2, ⟨false, 3⟩, 4⟩]

def grid4RowTRoots (iw iz : Nat) : List BoxHdr :=
  let pw := grid4CoordS iw
  let pz := grid4CoordS iz
  [⟨18, pw, 4, pz, 4, ⟨false, 1⟩, 8⟩,
   ⟨18, pw, 4, pz, 4, ⟨false, 3⟩, 8⟩,
   ⟨18, pw, 4, pz, 4, ⟨false, 5⟩, 8⟩,
   ⟨18, pw, 4, pz, 4, ⟨false, 7⟩, 8⟩]

def grid4RowZRoots (iw : Nat) : List BoxHdr :=
  grid4RowTRoots iw 0 ++ grid4RowTRoots iw 1 ++ grid4RowTRoots iw 2 ++ grid4RowTRoots iw 3

def grid4Roots : List BoxHdr :=
  grid4RowZRoots 0 ++ grid4RowZRoots 1 ++ grid4RowZRoots 2 ++ grid4RowZRoots 3

def checkGlueRoots : List GlueTree → List BoxHdr → List BoxHdr → Bool
  | [], [], _ => true
  | g :: gs, r :: rs, hdrs =>
    match consumeGlue g hdrs r.fuel r.pw r.Dw r.pz r.Dz r.pt r.Dt with
    | (true, rest) => checkGlueRoots gs rs rest
    | (false, _) => false
  | _, _, _ => false

private theorem checkGlueRoots_all
    {leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool} :
    ∀ (gs : List GlueTree) (roots hdrs : List BoxHdr),
      AllHdrsOk leafFn hdrs →
      checkGlueRoots gs roots hdrs = true →
      AllHdrsOk leafFn roots
  | [], [], _, _, _ => by intro _ hm; simp at hm
  | [], _ :: _, _, _, hok => by simp [checkGlueRoots] at hok
  | _ :: _, [], _, _, hok => by simp [checkGlueRoots] at hok
  | g :: gs, r :: rs, hdrs, hall, hok => by
    unfold checkGlueRoots at hok
    cases h1 : consumeGlue g hdrs r.fuel r.pw r.Dw r.pz r.Dz r.pt r.Dt with
    | mk ok1 rest1 =>
      rw [h1] at hok
      cases ok1
      · simp at hok
      · have hall1 : AllHdrsOk leafFn rest1 := fun y hy =>
          hall y (consumeGlue_sub g hdrs _ _ _ _ _ _ _ y (by rw [h1]; exact hy))
        have hr := consumeGlue_sound g hdrs r.fuel r.pw r.Dw r.pz r.Dz r.pt r.Dt hall (by rw [h1])
        have hrs := checkGlueRoots_all gs rs rest1 hall1 hok
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hr
        · exact hrs x hx'

private theorem checkGrid2x2x2_of_glue
    {leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    (gs : List GlueTree) (hdrs : List BoxHdr)
    (hall : AllHdrsOk leafFn hdrs)
    (hok : checkGlueRoots gs grid2Roots hdrs = true) :
    checkGrid2x2x2 leafFn 18 = true := by
  have hr := checkGlueRoots_all gs grid2Roots hdrs hall hok
  unfold checkGrid2x2x2
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact hr ⟨18, ⟨true, 1⟩, 2, ⟨true, 1⟩, 2, ⟨false, 1⟩, 4⟩ (by simp [grid2Roots])
  · exact hr ⟨18, ⟨true, 1⟩, 2, ⟨true, 1⟩, 2, ⟨false, 3⟩, 4⟩ (by simp [grid2Roots])
  · exact hr ⟨18, ⟨true, 1⟩, 2, ⟨false, 1⟩, 2, ⟨false, 1⟩, 4⟩ (by simp [grid2Roots])
  · exact hr ⟨18, ⟨true, 1⟩, 2, ⟨false, 1⟩, 2, ⟨false, 3⟩, 4⟩ (by simp [grid2Roots])
  · exact hr ⟨18, ⟨false, 1⟩, 2, ⟨true, 1⟩, 2, ⟨false, 1⟩, 4⟩ (by simp [grid2Roots])
  · exact hr ⟨18, ⟨false, 1⟩, 2, ⟨true, 1⟩, 2, ⟨false, 3⟩, 4⟩ (by simp [grid2Roots])
  · exact hr ⟨18, ⟨false, 1⟩, 2, ⟨false, 1⟩, 2, ⟨false, 1⟩, 4⟩ (by simp [grid2Roots])
  · exact hr ⟨18, ⟨false, 1⟩, 2, ⟨false, 1⟩, 2, ⟨false, 3⟩, 4⟩ (by simp [grid2Roots])

private theorem checkGridRowT4_of_roots
    {leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    {iw iz : Nat} (hiw : iw < 4) (hiz : iz < 4)
    (hr : ∀ x ∈ grid4RowTRoots iw iz,
      checkTree3D leafFn x.fuel x.pw.toInt 1 (x.Dw : ℤ) x.pz.toInt 1 (x.Dz : ℤ) x.pt.toInt 1 (x.Dt : ℤ) = true) :
    checkGridRowT4 leafFn 18 (iw : ℤ) (iz : ℤ) = true := by
  have hw := grid4CoordS_toInt iw hiw
  have hz := grid4CoordS_toInt iz hiz
  have c0 := hr ⟨18, grid4CoordS iw, 4, grid4CoordS iz, 4, ⟨false, 1⟩, 8⟩ (by simp [grid4RowTRoots])
  have c1 := hr ⟨18, grid4CoordS iw, 4, grid4CoordS iz, 4, ⟨false, 3⟩, 8⟩ (by simp [grid4RowTRoots])
  have c2 := hr ⟨18, grid4CoordS iw, 4, grid4CoordS iz, 4, ⟨false, 5⟩, 8⟩ (by simp [grid4RowTRoots])
  have c3 := hr ⟨18, grid4CoordS iw, 4, grid4CoordS iz, 4, ⟨false, 7⟩, 8⟩ (by simp [grid4RowTRoots])
  dsimp only at c0 c1 c2 c3
  rw [hw, hz] at c0 c1 c2 c3
  unfold checkGridRowT4
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩

private theorem checkGridRowZ4_of_roots
    {leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    {iw : Nat} (hiw : iw < 4)
    (hr : ∀ x ∈ grid4RowZRoots iw,
      checkTree3D leafFn x.fuel x.pw.toInt 1 (x.Dw : ℤ) x.pz.toInt 1 (x.Dz : ℤ) x.pt.toInt 1 (x.Dt : ℤ) = true) :
    checkGridRowZ4 leafFn 18 (iw : ℤ) = true := by
  unfold checkGridRowZ4
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact checkGridRowT4_of_roots hiw (by decide : 0 < 4) fun x hx => hr x (by simp [grid4RowZRoots, hx])
  · exact checkGridRowT4_of_roots hiw (by decide : 1 < 4) fun x hx => hr x (by simp [grid4RowZRoots, hx])
  · exact checkGridRowT4_of_roots hiw (by decide : 2 < 4) fun x hx => hr x (by simp [grid4RowZRoots, hx])
  · exact checkGridRowT4_of_roots hiw (by decide : 3 < 4) fun x hx => hr x (by simp [grid4RowZRoots, hx])

private theorem checkGrid4x4x4_of_glue
    {leafFn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    (gs : List GlueTree) (hdrs : List BoxHdr)
    (hall : AllHdrsOk leafFn hdrs)
    (hok : checkGlueRoots gs grid4Roots hdrs = true) :
    checkGrid4x4x4 leafFn 18 = true := by
  have hr := checkGlueRoots_all gs grid4Roots hdrs hall hok
  unfold checkGrid4x4x4
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact checkGridRowZ4_of_roots (by decide : 0 < 4) fun x hx => hr x (by unfold grid4Roots; simp [hx])
  · exact checkGridRowZ4_of_roots (by decide : 1 < 4) fun x hx => hr x (by unfold grid4Roots; simp [hx])
  · exact checkGridRowZ4_of_roots (by decide : 2 < 4) fun x hx => hr x (by unfold grid4Roots; simp [hx])
  · exact checkGridRowZ4_of_roots (by decide : 3 < 4) fun x hx => hr x (by unfold grid4Roots; simp [hx])

def checkStepGlue
    (g0p g0n g1p g1n gLow : List GlueTree)
    (b0p b0n b1p b1n bLow : List (List SubBoxJob)) : Bool :=
  checkGlueRoots g0p grid2Roots (b0p.flatten.map SubBoxJob.hdr) &&
  checkGlueRoots g0n grid2Roots (b0n.flatten.map SubBoxJob.hdr) &&
  checkGlueRoots g1p grid2Roots (b1p.flatten.map SubBoxJob.hdr) &&
  checkGlueRoots g1n grid2Roots (b1n.flatten.map SubBoxJob.hdr) &&
  checkGlueRoots gLow grid4Roots (bLow.flatten.map SubBoxJob.hdr)

theorem checkStepSharded_sound {kb Db : ℤ}
    {fctx : FlatR3CtxS} {mb0p mb0n mb1p mb1n : MidBandS}
    {g0p g0n g1p g1n gLow : List GlueTree}
    {b0p b0n b1p b1n bLow : List (List SubBoxJob)}
    (v : Param) (hb7 : 7 / 10 ≤ v.b) (hb_lt : v.b < 1)
    (hbL : (kb : ℝ) / (Db : ℝ) ≤ v.b) (hbR : v.b ≤ ((kb : ℝ) + 1) / (Db : ℝ))
    (hctxOk : checkStepCtxHiS kb Db fctx mb0p mb0n mb1p mb1n = true)
    (hglue : checkStepGlue g0p g0n g1p g1n gLow b0p b0n b1p b1n bLow = true)
    (hm0p : AllMidBatchesOk fctx mb0p b0p)
    (hm0n : AllMidBatchesOk fctx mb0n b0n)
    (hm1p : AllMidBatchesOk fctx mb1p b1p)
    (hm1n : AllMidBatchesOk fctx mb1n b1n)
    (hlow : AllLowBatchesOk fctx bLow) :
    (κ6 v).Bounded v.a v.C ∧ (κ6 v).Attains v.a v.C := by
  refine checkRegime3Step_sound v hb7 hb_lt hbL hbR ?_
  unfold checkStepCtxHiS at hctxOk
  cases hctx : mkR3Ctx kb Db with
  | none => simp [hctx] at hctxOk
  | some ctx =>
    rw [hctx] at hctxOk; dsimp only at hctxOk
    cases hhi : checkHiU1 ctx
    · simp [hhi] at hctxOk
    · rw [hhi] at hctxOk; dsimp only at hctxOk
      rw [mkFlatR3CtxS_eq, mkMidBandS_eq, mkMidBandS_eq, mkMidBandS_eq, mkMidBandS_eq] at hctxOk
      dsimp only at hctxOk
      simp only [Bool.and_eq_true] at hctxOk
      obtain ⟨⟨⟨⟨hf, h0p⟩, h0n⟩, h1p⟩, h1n⟩ := hctxOk
      obtain rfl := flatCtxEq_eq hf
      obtain rfl := midBandEq_eq h0p
      obtain rfl := midBandEq_eq h0n
      obtain rfl := midBandEq_eq h1p
      obtain rfl := midBandEq_eq h1n
      unfold checkStepGlue at hglue
      simp only [Bool.and_eq_true] at hglue
      obtain ⟨⟨⟨⟨hg0p, hg0n⟩, hg1p⟩, hg1n⟩, hgLow⟩ := hglue
      have r0p := checkGrid2x2x2_of_glue g0p _
        (AllBatchesOk_implies_AllHdrsOk (evalMid4S_eq ctx 0 1) b0p
          (AllMidBatchesOk_to_AllBatchesOk _ _ b0p hm0p)) hg0p
      have r0n := checkGrid2x2x2_of_glue g0n _
        (AllBatchesOk_implies_AllHdrsOk (evalMid4S_eq ctx 0 (-1)) b0n
          (AllMidBatchesOk_to_AllBatchesOk _ _ b0n hm0n)) hg0n
      have r1p := checkGrid2x2x2_of_glue g1p _
        (AllBatchesOk_implies_AllHdrsOk (evalMid4S_eq ctx 1 1) b1p
          (AllMidBatchesOk_to_AllBatchesOk _ _ b1p hm1p)) hg1p
      have r1n := checkGrid2x2x2_of_glue g1n _
        (AllBatchesOk_implies_AllHdrsOk (evalMid4S_eq ctx 1 (-1)) b1n
          (AllMidBatchesOk_to_AllBatchesOk _ _ b1n hm1n)) hg1n
      have rLow := checkGrid4x4x4_of_glue gLow _
        (AllBatchesOk_implies_AllHdrsOk (evalLow4S_eq ctx) bLow
          (AllLowBatchesOk_to_AllBatchesOk _ bLow hlow)) hgLow
      unfold checkRegime3Step
      simp [hctx, hhi, r0p, r0n, r1p, r1n, rLow]

end TruthMines.Results.AdderFourth.Regime3
