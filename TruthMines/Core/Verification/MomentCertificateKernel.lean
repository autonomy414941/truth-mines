module

public import TruthMines.Core.Verification.SparseAffineFormScaling
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kernel-reducible rational and integer moment-certificate combinators

Use the original exact `mkRat`, integer operations, Boolean comparisons
and single-constructor WHNF forcing. The indexed form/list recursion is
shared for any finite number of variables. The original fixed-layout
accumulator and each concrete matrix or interval checker remain in their
respective certificate engines.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.MomentCertificateKernel

open TruthMines.Core.Verification
open TruthMines.Core.Verification.SparseAffineFormScaling
variable {d : Nat}

/-! ### Kernel-reducible `ℚ` operations via `mkRat` -/

def ratAdd (a b : ℚ) : ℚ :=
  mkRat (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)

def ratSub (a b : ℚ) : ℚ :=
  mkRat (a.num * (b.den : Int) - b.num * (a.den : Int)) (a.den * b.den)

def ratMul (a b : ℚ) : ℚ :=
  mkRat (a.num * b.num) (a.den * b.den)

def ratNeg (a : ℚ) : ℚ :=
  mkRat (-a.num) a.den

def ratDiv (a b : ℚ) : ℚ :=
  if b.num = 0 then Rat.ofInt 0
  else if b.num < 0 then mkRat (-a.num * (b.den : Int)) (a.den * b.num.natAbs)
  else mkRat (a.num * (b.den : Int)) (a.den * b.num.natAbs)

@[simp]
lemma ratAdd_eq (a b : ℚ) : ratAdd a b = a + b := by
  unfold ratAdd
  rw [Rat.mkRat_eq_div]
  have ha : ((a.den : Nat) : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  have hb : ((b.den : Nat) : ℚ) ≠ 0 := by exact_mod_cast b.den_nz
  conv_rhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
  push_cast
  field_simp [ha, hb]

@[simp]
lemma ratSub_eq (a b : ℚ) : ratSub a b = a - b := by
  unfold ratSub
  rw [Rat.mkRat_eq_div]
  have ha : ((a.den : Nat) : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  have hb : ((b.den : Nat) : ℚ) ≠ 0 := by exact_mod_cast b.den_nz
  conv_rhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
  push_cast
  field_simp [ha, hb]

@[simp]
lemma ratMul_eq (a b : ℚ) : ratMul a b = a * b := by
  unfold ratMul
  rw [Rat.mkRat_eq_div]
  have ha : ((a.den : Nat) : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  have hb : ((b.den : Nat) : ℚ) ≠ 0 := by exact_mod_cast b.den_nz
  conv_rhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
  push_cast
  field_simp [ha, hb]

@[simp]
lemma ratNeg_eq (a : ℚ) : ratNeg a = -a := by
  unfold ratNeg
  rw [Rat.mkRat_eq_div]
  conv_rhs => rw [← Rat.num_div_den a]
  push_cast
  ring

@[simp]
lemma ratDiv_eq (a b : ℚ) : ratDiv a b = a / b := by
  unfold ratDiv
  have ha : ((a.den : Nat) : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  have hb_den : ((b.den : Nat) : ℚ) ≠ 0 := by exact_mod_cast b.den_nz
  split_ifs with hb0 hbn
  · have hb : b = 0 := (Rat.num_eq_zero).mp hb0
    subst hb
    simp [Rat.ofInt]
  · rw [Rat.mkRat_eq_div]
    have hnat : ((b.num.natAbs : Nat) : Int) = -b.num := Int.ofNat_natAbs_of_nonpos hbn.le
    have hnat_q : ((b.num.natAbs : Nat) : ℚ) = -(b.num : ℚ) := by
      rw [← Int.cast_natCast, hnat, Int.cast_neg]
    have hb_num_q : (b.num : ℚ) ≠ 0 := by exact_mod_cast hb0
    conv_rhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    push_cast
    rw [hnat_q]
    field_simp [ha, hb_den, hb_num_q]
  · rw [Rat.mkRat_eq_div]
    have hpos : 0 ≤ b.num := le_of_not_gt hbn
    have hnat : ((b.num.natAbs : Nat) : Int) = b.num := Int.natAbs_of_nonneg hpos
    have hnat_q : ((b.num.natAbs : Nat) : ℚ) = (b.num : ℚ) := by
      rw [← Int.cast_natCast, hnat]
    have hb_num_q : (b.num : ℚ) ≠ 0 := by exact_mod_cast hb0
    conv_rhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    push_cast
    rw [hnat_q]
    field_simp [ha, hb_den, hb_num_q]

@[simp]
lemma ratOfInt_zero : Rat.ofInt 0 = (0 : ℚ) := rfl

@[simp]
lemma ratOfInt_one : Rat.ofInt 1 = (1 : ℚ) := rfl

@[simp]
lemma ratOfInt_2 : Rat.ofInt 2 = (2 : ℚ) := rfl

@[simp]
lemma ratOfInt_negOne : Rat.ofInt (-1) = (-1 : ℚ) := rfl

/-! ### Kernel-reducible `SparseAffineForm d ℚ` combinators and `buildRelaxedSystemQ` -/

def formZeroQ : SparseAffineForm d ℚ := { const := Rat.ofInt 0, terms := [] }

def formConstQ (c : ℚ) : SparseAffineForm d ℚ := { const := c, terms := [] }

def formVarQ (k : Fin d) : SparseAffineForm d ℚ := { const := Rat.ofInt 0, terms := [(k, Rat.ofInt 1)] }

def formAddQ (a b : SparseAffineForm d ℚ) : SparseAffineForm d ℚ :=
  { const := ratAdd a.const b.const, terms := a.terms ++ b.terms }

def formSmulQ (s : ℚ) (a : SparseAffineForm d ℚ) : SparseAffineForm d ℚ :=
  { const := ratMul s a.const, terms := a.terms.map (fun p => (p.1, ratMul s p.2)) }

def formSubQ (a b : SparseAffineForm d ℚ) : SparseAffineForm d ℚ :=
  formAddQ a (formSmulQ (Rat.ofInt (-1)) b)

@[simp] lemma formZeroQ_eq : formZeroQ = (SparseAffineForm.zero : SparseAffineForm d ℚ) := rfl
@[simp] lemma formConstQ_eq (c : ℚ) :
    formConstQ c = (SparseAffineForm.ofConst c : SparseAffineForm d ℚ) := rfl
@[simp] lemma formVarQ_eq (k : Fin d) : formVarQ k = (SparseAffineForm.ofVar k : SparseAffineForm d ℚ) := rfl

@[simp]
lemma formAddQ_eq (a b : SparseAffineForm d ℚ) : formAddQ a b = a.add b := by
  simp [formAddQ, SparseAffineForm.add]

@[simp]
lemma formSmulQ_eq (s : ℚ) (a : SparseAffineForm d ℚ) : formSmulQ s a = a.smul s := by
  simp [formSmulQ, SparseAffineForm.smul]

@[simp]
lemma formSubQ_eq (a b : SparseAffineForm d ℚ) : formSubQ a b = a.sub b := by
  simp [formSubQ, SparseAffineForm.sub]

/-! ### Pure `Bool` (proof-term-free) arithmetic comparisons and `StrictVal` WHNF forcing -/

def natEqB (a b : Nat) : Bool := Nat.beq a b

@[simp]
lemma natEqB_eq (a b : Nat) : natEqB a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp [natEqB, beq_iff_eq]

def intEqB : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

@[simp]
lemma intEqB_eq (a b : Int) : intEqB a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  cases a <;> cases b <;> simp [intEqB, beq_iff_eq]

def intLeB : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.ble a b
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc a, .negSucc b => Nat.ble b a

@[simp]
lemma intLeB_eq (a b : Int) : intLeB a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  cases a <;> cases b <;> simp [intLeB, Nat.ble_eq] <;> omega

def intLtB (a b : Int) : Bool := intLeB (a + 1) b

@[simp]
lemma intLtB_eq (a b : Int) : intLtB a b = decide (a < b) := by
  unfold intLtB
  rw [intLeB_eq]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

def ratLeB (a b : ℚ) : Bool :=
  intLeB (a.num * (b.den : Int)) (b.num * (a.den : Int))

@[simp]
lemma ratLeB_eq (a b : ℚ) : ratLeB a b = decide (a ≤ b) := by
  unfold ratLeB
  rw [intLeB_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have ha : (0 : ℚ) < (a.den : ℚ) := by exact_mod_cast a.pos
  have hb : (0 : ℚ) < (b.den : ℚ) := by exact_mod_cast b.pos
  have hiff : (a.num * (b.den : Int) ≤ b.num * (a.den : Int)) ↔
      ((a.num : ℚ) * (b.den : ℚ) ≤ (b.num : ℚ) * (a.den : ℚ)) := by
    exact_mod_cast Iff.rfl
  rw [hiff]
  conv_rhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
  rw [div_le_div_iff₀ ha hb]

def ratLtB (a b : ℚ) : Bool := !ratLeB b a

@[simp]
lemma ratLtB_eq (a b : ℚ) : ratLtB a b = decide (a < b) := by
  unfold ratLtB
  rw [ratLeB_eq]
  apply Bool.eq_iff_iff.mpr
  simp [not_le]

/-- Single-constructor inductive forcing `match eval* x with | ⟨v⟩ => ...` to reduce `eval* x` to
WHNF (without structure eta) and pop its stack frames before continuing. -/
inductive StrictVal (α : Type)
  | mk : α → StrictVal α

def forceIntStrict (x : Int) : StrictVal Int :=
  match x with
  | .ofNat n => if Nat.beq n 0 then ⟨.ofNat 0⟩ else ⟨.ofNat n⟩
  | .negSucc n => if Nat.beq n 0 then ⟨.negSucc 0⟩ else ⟨.negSucc n⟩

@[simp]
lemma forceIntStrict_eq (x : Int) : forceIntStrict x = ⟨x⟩ := by
  cases x with
  | ofNat n =>
    unfold forceIntStrict; dsimp only
    cases h : Nat.beq n 0
    · simp
    · simp only [Nat.beq_eq] at h; subst h; simp
  | negSucc n =>
    unfold forceIntStrict; dsimp only
    cases h : Nat.beq n 0
    · simp
    · simp only [Nat.beq_eq] at h; subst h; simp

def forceRowStrict : List Int → StrictVal (List Int)
  | [] => ⟨[]⟩
  | x :: xs =>
    match forceIntStrict x with
    | ⟨x'⟩ =>
      match forceRowStrict xs with
      | ⟨xs'⟩ => ⟨x' :: xs'⟩

@[simp]
lemma forceRowStrict_eq (xs : List Int) : forceRowStrict xs = ⟨xs⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [forceRowStrict, ih]

def forceMatStrict : List (List Int) → StrictVal (List (List Int))
  | [] => ⟨[]⟩
  | r :: rs =>
    match forceRowStrict r with
    | ⟨r'⟩ =>
      match forceMatStrict rs with
      | ⟨rs'⟩ => ⟨r' :: rs'⟩

@[simp]
lemma forceMatStrict_eq (rs : List (List Int)) : forceMatStrict rs = ⟨rs⟩ := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [forceMatStrict, ih]

def forceTermsStrict : List (Fin d × Int) → StrictVal (List (Fin d × Int))
  | [] => ⟨[]⟩
  | (idx, v) :: ts =>
    match forceIntStrict v with
    | ⟨v'⟩ =>
      match forceTermsStrict ts with
      | ⟨ts'⟩ => ⟨(idx, v') :: ts'⟩

@[simp]
lemma forceTermsStrict_eq (ts : List (Fin d × Int)) : forceTermsStrict ts = ⟨ts⟩ := by
  induction ts with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨idx, v⟩; simp [forceTermsStrict, ih]

def forceFormStrict (f : SparseAffineForm d Int) : StrictVal (SparseAffineForm d Int) :=
  match forceIntStrict f.const with
  | ⟨c'⟩ =>
    match forceTermsStrict f.terms with
    | ⟨ts'⟩ => ⟨⟨c', ts'⟩⟩

@[simp]
lemma forceFormStrict_eq (f : SparseAffineForm d Int) : forceFormStrict f = ⟨f⟩ := by
  rcases f with ⟨c, ts⟩; simp [forceFormStrict]

def forceFormListStrict : List (SparseAffineForm d Int) → StrictVal (List (SparseAffineForm d Int))
  | [] => ⟨[]⟩
  | f :: fs =>
    match forceFormStrict f with
    | ⟨f'⟩ =>
      match forceFormListStrict fs with
      | ⟨fs'⟩ => ⟨f' :: fs'⟩

@[simp]
lemma forceFormListStrict_eq (fs : List (SparseAffineForm d Int)) : forceFormListStrict fs = ⟨fs⟩ := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [forceFormListStrict, ih]

def forceFormMatStrict : List (List (SparseAffineForm d Int)) → StrictVal (List (List (SparseAffineForm d Int)))
  | [] => ⟨[]⟩
  | r :: rs =>
    match forceFormListStrict r with
    | ⟨r'⟩ =>
      match forceFormMatStrict rs with
      | ⟨rs'⟩ => ⟨r' :: rs'⟩

@[simp]
lemma forceFormMatStrict_eq (rs : List (List (SparseAffineForm d Int))) :
    forceFormMatStrict rs = ⟨rs⟩ := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [forceFormMatStrict, ih]

/-! ### Proof-free `(num, den)` pre-rational caching of cell-independent system blocks -/

abbrev PreRat := Int × Int

def toPreRat (q : ℚ) : PreRat := (q.num, (q.den : Int))

def forcePreRat (q : ℚ) : StrictVal PreRat :=
  match forceIntStrict q.num, forceIntStrict (q.den : Int) with
  | ⟨n⟩, ⟨d⟩ => ⟨(n, d)⟩

@[simp]
lemma forcePreRat_eq (q : ℚ) : forcePreRat q = ⟨toPreRat q⟩ := by
  simp [forcePreRat, toPreRat]

def toPreTerms : List (Fin d × ℚ) → List (Fin d × PreRat)
  | [] => []
  | (k, q) :: ts => (k, toPreRat q) :: toPreTerms ts

def forcePreTerms : List (Fin d × ℚ) → StrictVal (List (Fin d × PreRat))
  | [] => ⟨[]⟩
  | (k, q) :: ts =>
    match forcePreRat q, forcePreTerms ts with
    | ⟨p⟩, ⟨rest⟩ => ⟨(k, p) :: rest⟩

@[simp]
lemma forcePreTerms_eq (ts : List (Fin d × ℚ)) : forcePreTerms ts = ⟨toPreTerms ts⟩ := by
  induction ts with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨k, q⟩; simp [forcePreTerms, toPreTerms, ih]

def toPreForm (f : SparseAffineForm d ℚ) : SparseAffineForm d PreRat :=
  ⟨toPreRat f.const, toPreTerms f.terms⟩

def forcePreForm (f : SparseAffineForm d ℚ) : StrictVal (SparseAffineForm d PreRat) :=
  match forcePreRat f.const, forcePreTerms f.terms with
  | ⟨c⟩, ⟨ts⟩ => ⟨⟨c, ts⟩⟩

@[simp]
lemma forcePreForm_eq (f : SparseAffineForm d ℚ) : forcePreForm f = ⟨toPreForm f⟩ := by
  rcases f with ⟨c, ts⟩; simp [forcePreForm, toPreForm]

def forcePreFormList : List (SparseAffineForm d ℚ) → StrictVal (List (SparseAffineForm d PreRat))
  | [] => ⟨[]⟩
  | f :: fs =>
    match forcePreForm f, forcePreFormList fs with
    | ⟨p⟩, ⟨rest⟩ => ⟨p :: rest⟩

@[simp]
lemma forcePreFormList_eq (fs : List (SparseAffineForm d ℚ)) :
    forcePreFormList fs = ⟨fs.map toPreForm⟩ := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [forcePreFormList, ih]

def forcePreFormMat : List (List (SparseAffineForm d ℚ)) → StrictVal (List (List (SparseAffineForm d PreRat)))
  | [] => ⟨[]⟩
  | r :: rs =>
    match forcePreFormList r, forcePreFormMat rs with
    | ⟨pr⟩, ⟨prs⟩ => ⟨pr :: prs⟩

@[simp]
lemma forcePreFormMat_eq (rs : List (List (SparseAffineForm d ℚ))) :
    forcePreFormMat rs = ⟨rs.map (List.map toPreForm)⟩ := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [forcePreFormMat, ih]

def scalePreRatB (S : Int) (p : PreRat) : Option Int :=
  if intEqB (Int.emod S p.2) (Int.ofNat 0) then
    match forceIntStrict (Int.mul p.1 (Int.ediv S p.2)) with
    | ⟨v⟩ => some v
  else none

@[simp]
lemma scalePreRatB_toPreRat (S : Int) (q : ℚ) :
    scalePreRatB S (toPreRat q) = scaleRatExact S q := by
  unfold scalePreRatB toPreRat scaleRatExact
  dsimp only
  change (if intEqB (S % (q.den : Int)) 0 then
      match forceIntStrict (q.num * (S / (q.den : Int))) with | ⟨v⟩ => some v
    else none) = _
  rw [intEqB_eq]
  cases S % (q.den : Int) == 0 <;> simp

def scalePreTermsB (S : Int) : List (Fin d × PreRat) → Option (List (Fin d × Int))
  | [] => some []
  | (k, p) :: rest =>
    match scalePreRatB S p, scalePreTermsB S rest with
    | some m, some rest' => some ((k, m) :: rest')
    | _, _ => none

@[simp]
lemma scalePreTermsB_toPreTerms (S : Int) (ts : List (Fin d × ℚ)) :
    scalePreTermsB S (toPreTerms ts) = scaleTermsExact S ts := by
  induction ts with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, q⟩
    unfold toPreTerms scalePreTermsB scaleTermsExact
    rw [scalePreRatB_toPreRat, ih]
    cases scaleRatExact S q <;> cases scaleTermsExact S tl <;> rfl

def scalePreFormB (S : Int) (f : SparseAffineForm d PreRat) : Option (SparseAffineForm d Int) :=
  match scalePreRatB S f.const, scalePreTermsB S f.terms with
  | some c, some ts => some ⟨c, ts⟩
  | _, _ => none

@[simp]
lemma scalePreFormB_toPreForm (S : Int) (f : SparseAffineForm d ℚ) :
    scalePreFormB S (toPreForm f) = scaleFormExact S f := by
  rcases f with ⟨c, ts⟩
  unfold toPreForm scalePreFormB scaleFormExact
  dsimp only
  rw [scalePreRatB_toPreRat, scalePreTermsB_toPreTerms]
  cases scaleRatExact S c <;> cases scaleTermsExact S ts <;> rfl

def scalePreFormListB (S : Int) : List (SparseAffineForm d PreRat) → Option (List (SparseAffineForm d Int))
  | [] => some []
  | f :: fs =>
    match scalePreFormB S f, scalePreFormListB S fs with
    | some fi, some fsi => some (fi :: fsi)
    | _, _ => none

@[simp]
lemma scalePreFormListB_map (S : Int) (fs : List (SparseAffineForm d ℚ)) :
    scalePreFormListB S (fs.map toPreForm) = scaleFormListExact S fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons]
    unfold scalePreFormListB scaleFormListExact
    rw [scalePreFormB_toPreForm, ih]
    cases scaleFormExact S f <;> cases scaleFormListExact S fs <;> rfl

def scalePreFormMatB (S : Int) :
    List (List (SparseAffineForm d PreRat)) → Option (List (List (SparseAffineForm d Int)))
  | [] => some []
  | r :: rs =>
    match scalePreFormListB S r, scalePreFormMatB S rs with
    | some ri, some rsi => some (ri :: rsi)
    | _, _ => none

def scaleRatExactB (S : Int) (q : ℚ) : Option Int :=
  let d : Int := Int.ofNat q.den
  if intEqB (Int.emod S d) (Int.ofNat 0) then
    match forceIntStrict (Int.mul q.num (Int.ediv S d)) with
    | ⟨v⟩ => some v
  else none

@[simp]
lemma scaleRatExactB_eq (S : Int) (q : ℚ) : scaleRatExactB S q = scaleRatExact S q := by
  unfold scaleRatExactB scaleRatExact
  dsimp only
  change (if intEqB (S % (q.den : Int)) 0 = true then
      match forceIntStrict (q.num * (S / (q.den : Int))) with | ⟨v⟩ => some v
    else none) = _
  rw [intEqB_eq]
  cases S % (q.den : Int) == 0 <;> simp

def scaleTermsExactB (S : Int) : List (Fin d × ℚ) → Option (List (Fin d × Int))
  | [] => some []
  | (k, q) :: rest =>
    match scaleRatExactB S q, scaleTermsExactB S rest with
    | some m, some rest' => some ((k, m) :: rest')
    | _, _ => none

@[simp]
lemma scaleTermsExactB_eq (S : Int) (ts : List (Fin d × ℚ)) :
    scaleTermsExactB S ts = scaleTermsExact S ts := by
  induction ts with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, q⟩
    unfold scaleTermsExactB scaleTermsExact
    rw [scaleRatExactB_eq, ih]
    cases scaleRatExact S q <;> cases scaleTermsExact S tl <;> rfl

def scaleFormExactB (S : Int) (f : SparseAffineForm d ℚ) : Option (SparseAffineForm d Int) :=
  match scaleRatExactB S f.const, scaleTermsExactB S f.terms with
  | some c, some ts => some ⟨c, ts⟩
  | _, _ => none

@[simp]
lemma scaleFormExactB_eq (S : Int) (f : SparseAffineForm d ℚ) :
    scaleFormExactB S f = scaleFormExact S f := by
  unfold scaleFormExactB scaleFormExact
  rw [scaleRatExactB_eq, scaleTermsExactB_eq]
  cases scaleRatExact S f.const <;> cases scaleTermsExact S f.terms <;> rfl

def scaleFormListExactB (S : Int) : List (SparseAffineForm d ℚ) → Option (List (SparseAffineForm d Int))
  | [] => some []
  | f :: fs =>
    match scaleFormExactB S f, scaleFormListExactB S fs with
    | some fi, some fsi => some (fi :: fsi)
    | _, _ => none

@[simp]
lemma scaleFormListExactB_eq (S : Int) (fs : List (SparseAffineForm d ℚ)) :
    scaleFormListExactB S fs = scaleFormListExact S fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    unfold scaleFormListExactB scaleFormListExact
    rw [scaleFormExactB_eq, ih]
    cases scaleFormExact S f <;> cases scaleFormListExact S fs <;> rfl


/-- The strict form-list evaluator has the same exact scaling semantics. -/
lemma scaleFormListExactB_getD_sound {S : Int}
    (fs : List (SparseAffineForm d ℚ)) (fsi : List (SparseAffineForm d Int)) (i : Nat) (v : Fin d → ℝ)
    (h : scaleFormListExactB S fs = some fsi) (hi : i < fs.length) :
    ((fsi.getD i SparseAffineForm.zero).map (Int.cast : Int → ℝ)).eval v =
      (S : ℝ) * ((fs.getD i SparseAffineForm.zero).map (Rat.cast : ℚ → ℝ)).eval v :=
  scaleFormListExact_getD_sound fs fsi i v (by simpa only [scaleFormListExactB_eq] using h) hi


/-- Evaluation of the shared weighted coefficient traversal. The concrete
accumulator retains its own strict storage/update implementation. -/
lemma eval_foldl_scaledTerms {A : Type} (v : Fin d → ℝ) (E : A → ℝ)
    (update : A → Fin d → Int → A)
    (hupdate : ∀ a k z, E (update a k z) = E a + (z : ℝ) * v k)
    (w : Int) (ts : List (Fin d × Int)) (a : A) :
    E (ts.foldl (fun b p => update b p.1 (w * p.2)) a) =
      E a + (w : ℝ) * (ts.map (fun p => (p.2 : ℝ) * v p.1)).sum := by
  induction ts generalizing a with
  | nil => simp
  | cons p ts ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, hupdate]
    push_cast
    ring

end TruthMines.Core.Verification.MomentCertificateKernel
