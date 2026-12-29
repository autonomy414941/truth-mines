module

public import Mathlib.Data.Rat.Lemmas
public import TruthMines.Results.DirichletEigenvalueRatioBounds.MomentCertificateEngine

/-!
# Kernel-Reducible Rational Builders, Upper-Triangular Witnesses, and Batched Verification

In Lean 4.35, `Rat.add`, `Rat.mul`, and `Rat.inv` are marked `@[irreducible]`, which blocks kernel
`decide` reduction inside `buildRelaxedSystem (F := ℚ)`, whereas `mkRat` and integer arithmetic
reduce directly in the kernel. This module provides `mkRat`-based rational arithmetic and
`buildRelaxedSystemQ` proved definitionally/extensionally equal to `buildRelaxedSystem (F := ℚ)`,
along with compact upper-triangular `diagDomPDWitness` constructors and list-append batching
`certified_interval_of_batch`.
-/


@[expose] public section

set_option autoImplicit false

namespace TruthMines.DirichletEigenvalueRatioBounds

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

/-! ### Kernel-reducible `SparseForm ℚ` combinators and `buildRelaxedSystemQ` -/

def formZeroQ : SparseForm ℚ := { const := Rat.ofInt 0, terms := [] }

def formConstQ (c : ℚ) : SparseForm ℚ := { const := c, terms := [] }

def formVarQ (k : Fin 29) : SparseForm ℚ := { const := Rat.ofInt 0, terms := [(k, Rat.ofInt 1)] }

def formAddQ (a b : SparseForm ℚ) : SparseForm ℚ :=
  { const := ratAdd a.const b.const, terms := a.terms ++ b.terms }

def formSmulQ (s : ℚ) (a : SparseForm ℚ) : SparseForm ℚ :=
  { const := ratMul s a.const, terms := a.terms.map (fun p => (p.1, ratMul s p.2)) }

def formSubQ (a b : SparseForm ℚ) : SparseForm ℚ :=
  formAddQ a (formSmulQ (Rat.ofInt (-1)) b)

@[simp] lemma formZeroQ_eq : formZeroQ = (SparseForm.zero : SparseForm ℚ) := rfl
@[simp] lemma formConstQ_eq (c : ℚ) : formConstQ c = SparseForm.ofConst c := rfl
@[simp] lemma formVarQ_eq (k : Fin 29) : formVarQ k = (SparseForm.ofVar k : SparseForm ℚ) := rfl

@[simp]
lemma formAddQ_eq (a b : SparseForm ℚ) : formAddQ a b = a.add b := by
  simp [formAddQ, SparseForm.add]

@[simp]
lemma formSmulQ_eq (s : ℚ) (a : SparseForm ℚ) : formSmulQ s a = a.smul s := by
  simp [formSmulQ, SparseForm.smul]

@[simp]
lemma formSubQ_eq (a b : SparseForm ℚ) : formSubQ a b = a.sub b := by
  simp [formSubQ, SparseForm.sub]

def modeExpQ (beta : ℚ) (i : ModeIdx) : ℚ :=
  if i.val = 0 then Rat.ofInt 1 else beta

@[simp]
lemma modeExpQ_eq (beta : ℚ) (i : ModeIdx) : modeExpQ beta i = modeExp beta i := by
  unfold modeExpQ modeExp; split_ifs <;> rfl

def traceFactorQ (beta : ℚ) (i j : ModeIdx) : ℚ :=
  let ei := modeExpQ beta i
  let ej := modeExpQ beta j
  ratDiv (ratMul ei ej) (ratSub (ratAdd ei ej) (Rat.ofInt 1))

@[simp]
lemma traceFactorQ_eq (beta : ℚ) (i j : ModeIdx) : traceFactorQ beta i j = traceFactor beta i j := by
  simp [traceFactorQ, traceFactor]

def massFormQ (i j : ModeIdx) : SparseForm ℚ :=
  if i = j then formConstQ (Rat.ofInt 1) else formVarQ idxM

@[simp]
lemma massFormQ_eq (i j : ModeIdx) : massFormQ i j = massForm (F := ℚ) i j := by
  unfold massFormQ massForm; split_ifs <;> rfl

def derivFormQ (beta : ℚ) (i j : ModeIdx) (a b : FrameAxis) : SparseForm ℚ :=
  let xx := formVarQ (idxGxx i j)
  if a ≠ b then
    formVarQ (idxGxy i j)
  else
    match a with
    | .xAxis => xx
    | .yAxis => formSubQ (formSmulQ (traceFactorQ beta i j) (massFormQ i j)) xx

@[simp]
lemma derivFormQ_eq (beta : ℚ) (i j : ModeIdx) (a b : FrameAxis) :
    derivFormQ beta i j a b = derivForm (F := ℚ) beta i j a b := by
  unfold derivFormQ derivForm
  dsimp only
  split_ifs
  · rfl
  · cases a <;> simp

def chordFormQ (lo hi : ℚ) (form : SparseForm ℚ) : SparseForm ℚ :=
  formSubQ (formSmulQ (ratAdd lo hi) form) (formConstQ (ratMul lo hi))

@[simp]
lemma chordFormQ_eq (lo hi : ℚ) (form : SparseForm ℚ) :
    chordFormQ lo hi form = chordForm (F := ℚ) lo hi form := by
  simp [chordFormQ, chordForm]

def gramSlotFormQ (beta : ℚ) (x : ℚ) : GramSlot → GramSlot → SparseForm ℚ
  | .F i, .F j => massFormQ i j
  | .F i, .P j a | .P j a, .F i => formVarQ (idxX1 i j a)
  | .F _, .Q _ _ | .Q _ _, .F _ => formZeroQ
  | .F i, .U | .U, .F i => if i.val = 0 then formZeroQ else formVarQ idxC
  | .P i a, .P j b => formVarQ (idxX2 i j a b)
  | .P i a, .Q j b | .Q j b, .P i a =>
      if a = b then
        let coeff : ℚ := ratDiv (ratNeg (modeExpQ beta j)) (ratAdd (modeExpQ beta i) (modeExpQ beta j))
        formSmulQ coeff (massFormQ i j)
      else
        formZeroQ
  | .P i a, .U | .U, .P i a => formVarQ (idxR i a)
  | .Q i a, .Q j b => derivFormQ beta i j a b
  | .Q i a, .U | .U, .Q i a =>
      if i.val = 0 then
        formSmulQ (ratDiv (ratSub (Rat.ofInt 1) x) (Rat.ofInt 2)) (formVarQ (idxR ⟨0, by decide⟩ a))
      else
        formSmulQ (Rat.ofInt (-1)) (formVarQ (idxH a))
  | .U, .U => formConstQ (Rat.ofInt 1)

@[simp]
lemma gramSlotFormQ_eq (beta x : ℚ) (s1 s2 : GramSlot) :
    gramSlotFormQ beta x s1 s2 = gramSlotForm (F := ℚ) beta x s1 s2 := by
  cases s1 <;> cases s2 <;> simp [gramSlotFormQ, gramSlotForm, neg_div]

def shiftedEnergyFormQ (beta : ℚ) (w : ℚ × ℚ) (ax : FrameAxis) (shift : ℚ) : SparseForm ℚ :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  let term (i j : ModeIdx) (mult : ℚ) : SparseForm ℚ :=
    let wi := if i.val = 0 then w.1 else w.2
    let wj := if j.val = 0 then w.1 else w.2
    let weight : ℚ := ratMul (ratMul wi wj) mult
    let fac : ℚ := traceFactorQ beta i j
    let cst : ℚ := ratDiv (ratMul (Rat.ofInt 2) fac) (ratAdd (modeExpQ beta i) (modeExpQ beta j))
    formSmulQ weight
      (formAddQ
        (formSmulQ (ratSub fac shift) (formVarQ (idxX2 i j ax ax)))
        (formSmulQ cst (massFormQ i j)))
  formAddQ (formAddQ (term m0 m0 (Rat.ofInt 1)) (term m0 m1 (Rat.ofInt 2))) (term m1 m1 (Rat.ofInt 1))

@[simp]
lemma shiftedEnergyFormQ_eq (beta : ℚ) (w : ℚ × ℚ) (ax : FrameAxis) (shift : ℚ) :
    shiftedEnergyFormQ beta w ax shift = shiftedEnergyForm (F := ℚ) beta w ax shift := by
  unfold shiftedEnergyFormQ shiftedEnergyForm
  dsimp only
  simp

def buildRelaxedSystemQ
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (x t : ℚ) (C : RelaxedCell) :
    RelaxedSystemForms ℚ :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  let pForm : SparseForm ℚ :=
    formAddQ
      (formSmulQ gamma.1 (formVarQ (idxR m0 .xAxis)))
      (formSmulQ gamma.2 (formVarQ (idxR m1 .xAxis)))
  let mForm : SparseForm ℚ := formVarQ idxM
  let cForm : SparseForm ℚ := formVarQ idxC
  let eq0 : SparseForm ℚ :=
    formAddQ
      (formSmulQ alpha.1 (formVarQ (idxX1 m0 m0 .yAxis)))
      (formSmulQ alpha.2 (formVarQ (idxX1 m0 m1 .yAxis)))
  let eq1 : SparseForm ℚ :=
    formAddQ
      (formSmulQ alpha.1 (formVarQ (idxR m0 .yAxis)))
      (formSmulQ alpha.2 (formVarQ (idxR m1 .yAxis)))
  let eq2 : SparseForm ℚ :=
    formAddQ
      (formSmulQ gamma.1 (formVarQ (idxX1 m0 m0 .xAxis)))
      (formSmulQ gamma.2 (formVarQ (idxX1 m0 m1 .xAxis)))
  let ineqY : SparseForm ℚ := shiftedEnergyFormQ beta alpha .yAxis t
  let ineqX : SparseForm ℚ :=
    match C.pHi with
    | none => shiftedEnergyFormQ beta gamma .xAxis x
    | some ph =>
      formAddQ (shiftedEnergyFormQ beta gamma .xAxis t)
        (formSmulQ (ratSub t x) (chordFormQ C.pLo ph pForm))
  let ineqW : SparseForm ℚ :=
    formAddQ
      (formAddQ
        (formSmulQ (ratSub t (Rat.ofInt 1)) (chordFormQ C.mLo C.mHi mForm))
        (formSmulQ (ratSub t x) (chordFormQ C.cLo C.cHi cForm)))
      (formConstQ (ratSub (traceFactorQ beta m1 m1) t))
  let ineqPlo : SparseForm ℚ := formSubQ pForm (formConstQ C.pLo)
  let ineqMlo : SparseForm ℚ := formSubQ mForm (formConstQ C.mLo)
  let ineqMhi : SparseForm ℚ := formSubQ (formConstQ C.mHi) mForm
  let ineqClo : SparseForm ℚ := formSubQ cForm (formConstQ C.cLo)
  let ineqChi : SparseForm ℚ := formSubQ (formConstQ C.cHi) cForm
  let ineqList : List (SparseForm ℚ) :=
    match C.pHi with
    | none => [ineqY, ineqX, ineqW, ineqPlo, ineqMlo, ineqMhi, ineqClo, ineqChi]
    | some ph =>
      let ineqPhi := formSubQ (formConstQ ph) pForm
      [ineqY, ineqX, ineqW, ineqPlo, ineqPhi, ineqMlo, ineqMhi, ineqClo, ineqChi]
  { gram11 := fun r s => gramSlotFormQ beta x (decodeGramSlot r) (decodeGramSlot s)
    mixed3 := mixed3Entry
    grad2 := fun r s =>
      let axR := if r.val = 0 then FrameAxis.xAxis else FrameAxis.yAxis
      let axS := if s.val = 0 then FrameAxis.xAxis else FrameAxis.yAxis
      derivFormQ beta m0 m1 axR axS
    equations := fun i =>
      match i.val with
      | 0 => eq0
      | 1 => eq1
      | _ => eq2
    inequalities := ineqList }

theorem buildRelaxedSystemQ_eq
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (x t : ℚ) (C : RelaxedCell) :
    buildRelaxedSystemQ beta alpha gamma x t C =
      buildRelaxedSystem (F := ℚ) beta alpha gamma x t C := by
  unfold buildRelaxedSystemQ buildRelaxedSystem
  dsimp only
  congr 1
  · funext r s; unfold gram11Entry; exact gramSlotFormQ_eq beta x _ _
  · funext r s; unfold grad2Entry; dsimp only; exact derivFormQ_eq beta _ _ _ _
  · funext i; fin_cases i <;> simp
  · cases C.pHi <;> simp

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

private lemma map_val_finRange : ∀ (n : Nat), (List.finRange n).map Fin.val = List.range n
  | 0 => rfl
  | n + 1 => by
    rw [List.finRange_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    have hcomp : (Fin.val ∘ (Fin.succ : Fin n → Fin (n + 1))) = Nat.succ ∘ Fin.val := rfl
    rw [hcomp, ← List.map_map, map_val_finRange n]

private lemma all_finRange_val (n : Nat) (p : Nat → Bool) :
    (List.finRange n).all (fun i => p i.val) = (List.range n).all p := by
  rw [← map_val_finRange n, List.all_map]
  rfl

private lemma map_finRange_val {α : Type} (n : Nat) (f : Nat → α) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f := by
  rw [← map_val_finRange n, List.map_map]
  rfl

private lemma fin_beq_eq_natEqB {n : Nat} (a b : Fin n) :
    (a == b) = natEqB a.val b.val := by
  apply Bool.eq_iff_iff.mpr
  simp [natEqB, beq_iff_eq, Fin.ext_iff]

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

def forceTermsStrict : List (Fin 29 × Int) → StrictVal (List (Fin 29 × Int))
  | [] => ⟨[]⟩
  | (idx, v) :: ts =>
    match forceIntStrict v with
    | ⟨v'⟩ =>
      match forceTermsStrict ts with
      | ⟨ts'⟩ => ⟨(idx, v') :: ts'⟩

@[simp]
lemma forceTermsStrict_eq (ts : List (Fin 29 × Int)) : forceTermsStrict ts = ⟨ts⟩ := by
  induction ts with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨idx, v⟩; simp [forceTermsStrict, ih]

def forceFormStrict (f : SparseForm Int) : StrictVal (SparseForm Int) :=
  match forceIntStrict f.const with
  | ⟨c'⟩ =>
    match forceTermsStrict f.terms with
    | ⟨ts'⟩ => ⟨⟨c', ts'⟩⟩

@[simp]
lemma forceFormStrict_eq (f : SparseForm Int) : forceFormStrict f = ⟨f⟩ := by
  rcases f with ⟨c, ts⟩; simp [forceFormStrict]

def forceFormListStrict : List (SparseForm Int) → StrictVal (List (SparseForm Int))
  | [] => ⟨[]⟩
  | f :: fs =>
    match forceFormStrict f with
    | ⟨f'⟩ =>
      match forceFormListStrict fs with
      | ⟨fs'⟩ => ⟨f' :: fs'⟩

@[simp]
lemma forceFormListStrict_eq (fs : List (SparseForm Int)) : forceFormListStrict fs = ⟨fs⟩ := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [forceFormListStrict, ih]

def forceFormMatStrict : List (List (SparseForm Int)) → StrictVal (List (List (SparseForm Int)))
  | [] => ⟨[]⟩
  | r :: rs =>
    match forceFormListStrict r with
    | ⟨r'⟩ =>
      match forceFormMatStrict rs with
      | ⟨rs'⟩ => ⟨r' :: rs'⟩

@[simp]
lemma forceFormMatStrict_eq (rs : List (List (SparseForm Int))) :
    forceFormMatStrict rs = ⟨rs⟩ := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [forceFormMatStrict, ih]

def forceEndpointCertStrict (ep : EndpointCert) : StrictVal EndpointCert :=
  match forceIntStrict ep.certScale,
        forceIntStrict ep.z1.shift, forceMatStrict ep.z1.mRows, forceMatStrict ep.z1.lRows,
        forceIntStrict ep.z2.shift, forceMatStrict ep.z2.mRows, forceMatStrict ep.z2.lRows,
        forceIntStrict ep.z3.shift, forceMatStrict ep.z3.mRows, forceMatStrict ep.z3.lRows,
        forceRowStrict ep.mu, forceRowStrict ep.nu with
  | ⟨cs⟩, ⟨s1⟩, ⟨m1⟩, ⟨l1⟩, ⟨s2⟩, ⟨m2⟩, ⟨l2⟩, ⟨s3⟩, ⟨m3⟩, ⟨l3⟩, ⟨mu⟩, ⟨nu⟩ =>
    ⟨⟨cs, ⟨s1, m1, l1⟩, ⟨s2, m2, l2⟩, ⟨s3, m3, l3⟩, mu, nu⟩⟩

@[simp]
lemma forceEndpointCertStrict_eq (ep : EndpointCert) :
    forceEndpointCertStrict ep = ⟨ep⟩ := by
  rcases ep with ⟨cs, ⟨s1, m1, l1⟩, ⟨s2, m2, l2⟩, ⟨s3, m3, l3⟩, mu, nu⟩
  simp [forceEndpointCertStrict]

/-! ### Proof-free `(num, den)` pre-rational caching of cell-independent system blocks -/

abbrev PreRat := Int × Int

def toPreRat (q : ℚ) : PreRat := (q.num, (q.den : Int))

def forcePreRat (q : ℚ) : StrictVal PreRat :=
  match forceIntStrict q.num, forceIntStrict (q.den : Int) with
  | ⟨n⟩, ⟨d⟩ => ⟨(n, d)⟩

@[simp]
lemma forcePreRat_eq (q : ℚ) : forcePreRat q = ⟨toPreRat q⟩ := by
  simp [forcePreRat, toPreRat]

def toPreTerms : List (Fin 29 × ℚ) → List (Fin 29 × PreRat)
  | [] => []
  | (k, q) :: ts => (k, toPreRat q) :: toPreTerms ts

def forcePreTerms : List (Fin 29 × ℚ) → StrictVal (List (Fin 29 × PreRat))
  | [] => ⟨[]⟩
  | (k, q) :: ts =>
    match forcePreRat q, forcePreTerms ts with
    | ⟨p⟩, ⟨rest⟩ => ⟨(k, p) :: rest⟩

@[simp]
lemma forcePreTerms_eq (ts : List (Fin 29 × ℚ)) : forcePreTerms ts = ⟨toPreTerms ts⟩ := by
  induction ts with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨k, q⟩; simp [forcePreTerms, toPreTerms, ih]

def toPreForm (f : SparseForm ℚ) : SparseForm PreRat :=
  ⟨toPreRat f.const, toPreTerms f.terms⟩

def forcePreForm (f : SparseForm ℚ) : StrictVal (SparseForm PreRat) :=
  match forcePreRat f.const, forcePreTerms f.terms with
  | ⟨c⟩, ⟨ts⟩ => ⟨⟨c, ts⟩⟩

@[simp]
lemma forcePreForm_eq (f : SparseForm ℚ) : forcePreForm f = ⟨toPreForm f⟩ := by
  rcases f with ⟨c, ts⟩; simp [forcePreForm, toPreForm]

def forcePreFormList : List (SparseForm ℚ) → StrictVal (List (SparseForm PreRat))
  | [] => ⟨[]⟩
  | f :: fs =>
    match forcePreForm f, forcePreFormList fs with
    | ⟨p⟩, ⟨rest⟩ => ⟨p :: rest⟩

@[simp]
lemma forcePreFormList_eq (fs : List (SparseForm ℚ)) :
    forcePreFormList fs = ⟨fs.map toPreForm⟩ := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [forcePreFormList, ih]

def forcePreFormMat : List (List (SparseForm ℚ)) → StrictVal (List (List (SparseForm PreRat)))
  | [] => ⟨[]⟩
  | r :: rs =>
    match forcePreFormList r, forcePreFormMat rs with
    | ⟨pr⟩, ⟨prs⟩ => ⟨pr :: prs⟩

@[simp]
lemma forcePreFormMat_eq (rs : List (List (SparseForm ℚ))) :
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

def scalePreTermsB (S : Int) : List (Fin 29 × PreRat) → Option (List (Fin 29 × Int))
  | [] => some []
  | (k, p) :: rest =>
    match scalePreRatB S p, scalePreTermsB S rest with
    | some m, some rest' => some ((k, m) :: rest')
    | _, _ => none

@[simp]
lemma scalePreTermsB_toPreTerms (S : Int) (ts : List (Fin 29 × ℚ)) :
    scalePreTermsB S (toPreTerms ts) = scaleTermsExact S ts := by
  induction ts with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, q⟩
    unfold toPreTerms scalePreTermsB scaleTermsExact
    rw [scalePreRatB_toPreRat, ih]
    cases scaleRatExact S q <;> cases scaleTermsExact S tl <;> rfl

def scalePreFormB (S : Int) (f : SparseForm PreRat) : Option (SparseForm Int) :=
  match scalePreRatB S f.const, scalePreTermsB S f.terms with
  | some c, some ts => some ⟨c, ts⟩
  | _, _ => none

@[simp]
lemma scalePreFormB_toPreForm (S : Int) (f : SparseForm ℚ) :
    scalePreFormB S (toPreForm f) = scaleFormExact S f := by
  rcases f with ⟨c, ts⟩
  unfold toPreForm scalePreFormB scaleFormExact
  dsimp only
  rw [scalePreRatB_toPreRat, scalePreTermsB_toPreTerms]
  cases scaleRatExact S c <;> cases scaleTermsExact S ts <;> rfl

def scalePreFormListB (S : Int) : List (SparseForm PreRat) → Option (List (SparseForm Int))
  | [] => some []
  | f :: fs =>
    match scalePreFormB S f, scalePreFormListB S fs with
    | some fi, some fsi => some (fi :: fsi)
    | _, _ => none

@[simp]
lemma scalePreFormListB_map (S : Int) (fs : List (SparseForm ℚ)) :
    scalePreFormListB S (fs.map toPreForm) = scaleFormListExact S fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons]
    unfold scalePreFormListB scaleFormListExact
    rw [scalePreFormB_toPreForm, ih]
    cases scaleFormExact S f <;> cases scaleFormListExact S fs <;> rfl

def scalePreFormMatB (S : Int) :
    List (List (SparseForm PreRat)) → Option (List (List (SparseForm Int)))
  | [] => some []
  | r :: rs =>
    match scalePreFormListB S r, scalePreFormMatB S rs with
    | some ri, some rsi => some (ri :: rsi)
    | _, _ => none

private lemma scalePreFormMatB_goRows (n : Nat) (S : Int) (B : Fin n → Fin n → SparseForm ℚ) :
    ∀ (rs : List (Fin n)),
      scalePreFormMatB S ((rs.map (fun r => (List.finRange n).map (fun c => B r c))).map
        (List.map toPreForm)) =
        scaleMatrixFormsExact.goRows n S B rs
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons]
    unfold scalePreFormMatB scaleMatrixFormsExact.goRows
    rw [scalePreFormListB_map, scalePreFormMatB_goRows n S B rs]
    cases scaleFormListExact S ((List.finRange n).map (fun c => B r c)) <;>
      cases scaleMatrixFormsExact.goRows n S B rs <;> rfl

lemma scalePreFormMatB_eq (n : Nat) (S : Int) (B : Fin n → Fin n → SparseForm ℚ) :
    scalePreFormMatB S (((List.finRange n).map (fun r => (List.finRange n).map (fun c => B r c))).map
      (List.map toPreForm)) =
      scaleMatrixFormsExact n S B :=
  scalePreFormMatB_goRows n S B (List.finRange n)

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

def scaleTermsExactB (S : Int) : List (Fin 29 × ℚ) → Option (List (Fin 29 × Int))
  | [] => some []
  | (k, q) :: rest =>
    match scaleRatExactB S q, scaleTermsExactB S rest with
    | some m, some rest' => some ((k, m) :: rest')
    | _, _ => none

@[simp]
lemma scaleTermsExactB_eq (S : Int) (ts : List (Fin 29 × ℚ)) :
    scaleTermsExactB S ts = scaleTermsExact S ts := by
  induction ts with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, q⟩
    unfold scaleTermsExactB scaleTermsExact
    rw [scaleRatExactB_eq, ih]
    cases scaleRatExact S q <;> cases scaleTermsExact S tl <;> rfl

def scaleFormExactB (S : Int) (f : SparseForm ℚ) : Option (SparseForm Int) :=
  match scaleRatExactB S f.const, scaleTermsExactB S f.terms with
  | some c, some ts => some ⟨c, ts⟩
  | _, _ => none

@[simp]
lemma scaleFormExactB_eq (S : Int) (f : SparseForm ℚ) :
    scaleFormExactB S f = scaleFormExact S f := by
  unfold scaleFormExactB scaleFormExact
  rw [scaleRatExactB_eq, scaleTermsExactB_eq]
  cases scaleRatExact S f.const <;> cases scaleTermsExact S f.terms <;> rfl

def scaleFormListExactB (S : Int) : List (SparseForm ℚ) → Option (List (SparseForm Int))
  | [] => some []
  | f :: fs =>
    match scaleFormExactB S f, scaleFormListExactB S fs with
    | some fi, some fsi => some (fi :: fsi)
    | _, _ => none

@[simp]
lemma scaleFormListExactB_eq (S : Int) (fs : List (SparseForm ℚ)) :
    scaleFormListExactB S fs = scaleFormListExact S fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    unfold scaleFormListExactB scaleFormListExact
    rw [scaleFormExactB_eq, ih]
    cases scaleFormExact S f <;> cases scaleFormListExact S fs <;> rfl

/-! ### Proof-free `Acc30` operations, zero-skipping accumulation, and list peeling -/

def acc30AllVarsZeroB (a : Acc30) : Bool :=
  intEqB a.v0 0 && intEqB a.v1 0 && intEqB a.v2 0 && intEqB a.v3 0 && intEqB a.v4 0 &&
  intEqB a.v5 0 && intEqB a.v6 0 && intEqB a.v7 0 && intEqB a.v8 0 && intEqB a.v9 0 &&
  intEqB a.v10 0 && intEqB a.v11 0 && intEqB a.v12 0 && intEqB a.v13 0 && intEqB a.v14 0 &&
  intEqB a.v15 0 && intEqB a.v16 0 && intEqB a.v17 0 && intEqB a.v18 0 && intEqB a.v19 0 &&
  intEqB a.v20 0 && intEqB a.v21 0 && intEqB a.v22 0 && intEqB a.v23 0 && intEqB a.v24 0 &&
  intEqB a.v25 0 && intEqB a.v26 0 && intEqB a.v27 0 && intEqB a.v28 0

@[simp]
lemma acc30AllVarsZeroB_eq (a : Acc30) : acc30AllVarsZeroB a = a.allVarsZero := by
  simp [acc30AllVarsZeroB, Acc30.allVarsZero]

def acc30EqB (a b : Acc30) : Bool :=
  intEqB a.c b.c &&
  intEqB a.v0 b.v0 && intEqB a.v1 b.v1 && intEqB a.v2 b.v2 && intEqB a.v3 b.v3 &&
  intEqB a.v4 b.v4 && intEqB a.v5 b.v5 && intEqB a.v6 b.v6 && intEqB a.v7 b.v7 &&
  intEqB a.v8 b.v8 && intEqB a.v9 b.v9 && intEqB a.v10 b.v10 && intEqB a.v11 b.v11 &&
  intEqB a.v12 b.v12 && intEqB a.v13 b.v13 && intEqB a.v14 b.v14 && intEqB a.v15 b.v15 &&
  intEqB a.v16 b.v16 && intEqB a.v17 b.v17 && intEqB a.v18 b.v18 && intEqB a.v19 b.v19 &&
  intEqB a.v20 b.v20 && intEqB a.v21 b.v21 && intEqB a.v22 b.v22 && intEqB a.v23 b.v23 &&
  intEqB a.v24 b.v24 && intEqB a.v25 b.v25 && intEqB a.v26 b.v26 && intEqB a.v27 b.v27 &&
  intEqB a.v28 b.v28

@[simp]
lemma acc30EqB_eq (a b : Acc30) : acc30EqB a b = (a == b) := by
  rcases a; rcases b
  apply Bool.eq_iff_iff.mpr
  simp [acc30EqB, beq_iff_eq, and_assoc]

def addConstStrict (a : Acc30) (d : Int) : Acc30 :=
  if intEqB d (Int.ofNat 0) then a
  else
    match a with
    | ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
       v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩ =>
      match forceIntStrict (Int.add c d) with
      | ⟨c'⟩ =>
        ⟨c', v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
         v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩

@[simp]
lemma addConstStrict_eq (a : Acc30) (d : Int) : addConstStrict a d = a.addConst d := by
  rcases a
  unfold addConstStrict Acc30.addConst
  change (if intEqB d 0 then _ else _) = _
  rw [intEqB_eq]
  cases hd : (d == 0)
  · simp [Int.add_def]
  · simp only [beq_iff_eq] at hd; subst hd; simp

def addVarStrict (a : Acc30) (idx : Fin 29) (d : Int) : Acc30 :=
  match a with
  | ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14,
     v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩ =>
    match idx.val with
    | 0 => match forceIntStrict (Int.add v0 d) with | ⟨x⟩ => ⟨c, x, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 1 => match forceIntStrict (Int.add v1 d) with | ⟨x⟩ => ⟨c, v0, x, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 2 => match forceIntStrict (Int.add v2 d) with | ⟨x⟩ => ⟨c, v0, v1, x, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 3 => match forceIntStrict (Int.add v3 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, x, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 4 => match forceIntStrict (Int.add v4 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, x, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 5 => match forceIntStrict (Int.add v5 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, x, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 6 => match forceIntStrict (Int.add v6 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, x, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 7 => match forceIntStrict (Int.add v7 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, x, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 8 => match forceIntStrict (Int.add v8 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, x, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 9 => match forceIntStrict (Int.add v8' d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, x, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 10 => match forceIntStrict (Int.add v10 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', x, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 11 => match forceIntStrict (Int.add v11 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, x, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 12 => match forceIntStrict (Int.add v12 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, x, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 13 => match forceIntStrict (Int.add v13 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, x, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 14 => match forceIntStrict (Int.add v14 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, x, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 15 => match forceIntStrict (Int.add v15 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, x, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 16 => match forceIntStrict (Int.add v16 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, x, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 17 => match forceIntStrict (Int.add v17 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, x, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 18 => match forceIntStrict (Int.add v18 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, x, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 19 => match forceIntStrict (Int.add v19 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, x, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 20 => match forceIntStrict (Int.add v20 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, x, v21, v22, v23, v24, v25, v26, v27, v28⟩
    | 21 => match forceIntStrict (Int.add v21 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, x, v22, v23, v24, v25, v26, v27, v28⟩
    | 22 => match forceIntStrict (Int.add v22 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, x, v23, v24, v25, v26, v27, v28⟩
    | 23 => match forceIntStrict (Int.add v23 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, x, v24, v25, v26, v27, v28⟩
    | 24 => match forceIntStrict (Int.add v24 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, x, v25, v26, v27, v28⟩
    | 25 => match forceIntStrict (Int.add v25 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, x, v26, v27, v28⟩
    | 26 => match forceIntStrict (Int.add v26 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, x, v27, v28⟩
    | 27 => match forceIntStrict (Int.add v27 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, x, v28⟩
    | _ => match forceIntStrict (Int.add v28 d) with | ⟨x⟩ => ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v8', v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, x⟩

@[simp]
lemma addVarStrict_eq (a : Acc30) (idx : Fin 29) (d : Int) :
    addVarStrict a idx d = a.addVar idx d := by
  rcases a
  fin_cases idx <;> simp [addVarStrict, Acc30.addVar, Int.add_def]

def foldAccStrict {ι : Type} (step : Acc30 → ι → Acc30) : List ι → Acc30 → Acc30
  | [], a => a
  | x :: xs, a =>
    match step a x with
    | ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
       v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩ =>
      foldAccStrict step xs
        ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
         v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩

lemma foldAccStrict_eq {ι : Type} (step f : Acc30 → ι → Acc30)
    (hstep : ∀ a x, step a x = f a x) (xs : List ι) (a : Acc30) :
    foldAccStrict step xs a = xs.foldl f a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    unfold foldAccStrict
    simp only [List.foldl_cons, hstep a x]
    cases f a x
    dsimp only
    exact ih _

private lemma foldl_addVar_zero :
    ∀ (ts : List (Fin 29 × Int)) (a : Acc30),
      ts.foldl (fun b p => b.addVar p.1 0) a = a
  | [], a => rfl
  | (k, _) :: ts, a => by
    have h0 : a.addVar k 0 = a := by rcases a; fin_cases k <;> simp [Acc30.addVar]
    simp only [List.foldl_cons, h0]
    exact foldl_addVar_zero ts a

def addScaledFormStrict (a : Acc30) (w : Int) (f : SparseForm Int) : Acc30 :=
  if intEqB w (Int.ofNat 0) then a
  else
    match f.terms with
    | [] => addConstStrict a (Int.mul w f.const)
    | ts =>
      match addConstStrict a (Int.mul w f.const) with
      | ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
         v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩ =>
        foldAccStrict (fun acc p => addVarStrict acc p.1 (Int.mul w p.2)) ts
          ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
           v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩

@[simp]
lemma addScaledFormStrict_eq (a : Acc30) (w : Int) (f : SparseForm Int) :
    addScaledFormStrict a w f = a.addScaledForm w f := by
  unfold addScaledFormStrict Acc30.addScaledForm
  change (if intEqB w 0 then a else _) = _
  rw [intEqB_eq]
  cases hw : (w == 0)
  · dsimp only [Bool.false_eq_true, ↓reduceIte]
    have hmul : Int.mul w f.const = w * f.const := rfl
    rw [hmul, addConstStrict_eq]
    cases hts : f.terms with
    | nil => simp
    | cons hd tl =>
      cases a.addConst (w * f.const)
      exact foldAccStrict_eq _ _ (fun acc p => by simp [Int.mul_def]) (hd :: tl) _
  · simp only [beq_iff_eq] at hw
    subst hw
    have hc0 : a.addConst 0 = a := by rcases a; simp [Acc30.addConst]
    simp only [↓reduceIte, zero_mul, hc0]
    exact (foldl_addVar_zero f.terms a).symm

def ofFormStrict (f : SparseForm Int) : Acc30 :=
  addScaledFormStrict Acc30.zero 1 f

@[simp]
lemma ofFormStrict_eq (f : SparseForm Int) : ofFormStrict f = Acc30.ofForm f := by
  simp [ofFormStrict, Acc30.ofForm]

private lemma getD_zero_eq_headD {α : Type} (xs : List α) (d : α) :
    xs.getD 0 d = xs.headD d := by
  cases xs <;> rfl

private lemma getD_succ_eq_tail {α : Type} (xs : List α) (i : Nat) (d : α) :
    xs.getD (i + 1) d = xs.tail.getD i d := by
  cases xs <;> rfl

def accumListPeel : Nat → Acc30 → List Int → List (SparseForm Int) → Acc30
  | 0, acc, _, _ => acc
  | k + 1, acc, ws, fs =>
    match addScaledFormStrict acc (ws.headD 0) (fs.headD SparseForm.zero) with
    | ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
       v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩ =>
      accumListPeel k
        ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
         v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
        ws.tail fs.tail

@[simp]
lemma accumListPeel_eq (n : Nat) (acc : Acc30) (ws : List Int) (fs : List (SparseForm Int)) :
    accumListPeel n acc ws fs = accumListInt n acc ws fs := by
  unfold accumListInt
  induction n generalizing acc ws fs with
  | zero => rfl
  | succ k ih =>
    unfold accumListPeel
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
    simp only [Fin.val_zero, Fin.val_succ, getD_zero_eq_headD, getD_succ_eq_tail,
      addScaledFormStrict_eq]
    cases acc.addScaledForm (ws.headD 0) (fs.headD SparseForm.zero)
    exact ih _ ws.tail fs.tail

def accumMatrixPeel (cols : Nat) :
    Nat → Acc30 → List (List Int) → List (List (SparseForm Int)) → Acc30
  | 0, acc, _, _ => acc
  | k + 1, acc, mRows, fRows =>
    match accumListPeel cols acc (mRows.headD []) (fRows.headD []) with
    | ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
       v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩ =>
      accumMatrixPeel cols k
        ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
         v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩
        mRows.tail fRows.tail

@[simp]
lemma accumMatrixPeel_eq (n : Nat) (acc : Acc30) (mRows : List (List Int))
    (fRows : List (List (SparseForm Int))) :
    accumMatrixPeel n n acc mRows fRows = accumMatrixInt n acc mRows fRows := by
  unfold accumMatrixInt
  have hgen :
      ∀ (rows : Nat) (a : Acc30) (ms : List (List Int)) (fs : List (List (SparseForm Int))),
        accumMatrixPeel n rows a ms fs =
          (List.finRange rows).foldl (fun a0 r =>
            (List.finRange n).foldl (fun b c =>
              b.addScaledForm (matEntry ms r.val c.val)
                ((fs.getD r.val []).getD c.val SparseForm.zero)) a0) a := by
    intro rows
    induction rows with
    | zero => intros; rfl
    | succ k ih =>
      intro a ms fs
      unfold accumMatrixPeel
      rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
      simp only [accumListPeel_eq]
      unfold accumListInt matEntry
      simp only [Fin.val_zero, Fin.val_succ, getD_zero_eq_headD, getD_succ_eq_tail]
      cases (List.finRange n).foldl
        (fun b c => b.addScaledForm ((ms.headD []).getD c.val 0)
          ((fs.headD []).getD c.val SparseForm.zero)) a
      exact ih _ ms.tail fs.tail
  exact hgen n acc mRows fRows

def dotListStrict : List Int → List Int → StrictVal Int
  | a :: as, b :: bs =>
    match forceIntStrict (Int.mul a b), dotListStrict as bs with
    | ⟨p⟩, ⟨s⟩ => forceIntStrict (Int.add p s)
  | _, _ => ⟨Int.ofNat 0⟩

@[simp]
lemma dotListStrict_eq : ∀ (u v : List Int), dotListStrict u v = ⟨dotList u v⟩
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp [dotListStrict, dotList, dotListStrict_eq as bs, Int.mul_def, Int.add_def]

def subScaledRowStrict (s2 : Int) : List Int → List Int → StrictVal (List Int)
  | m :: ms, l :: ls =>
    match forceIntStrict (Int.sub (Int.mul s2 m) l), subScaledRowStrict s2 ms ls with
    | ⟨v⟩, ⟨vs⟩ => ⟨v :: vs⟩
  | _, _ => ⟨[]⟩

@[simp]
lemma subScaledRowStrict_eq (s2 : Int) :
    ∀ (ms ls : List Int), subScaledRowStrict s2 ms ls = ⟨subScaledRow s2 ms ls⟩
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | m :: ms, l :: ls => by
    unfold subScaledRowStrict subScaledRow
    have hsub : Int.sub (Int.mul s2 m) l = s2 * m - l := rfl
    rw [hsub, subScaledRowStrict_eq s2 ms ls]
    simp

def dotRowAgainstAllStrict (ri : List Int) : List (List Int) → StrictVal (List Int)
  | [] => ⟨[]⟩
  | rj :: rjs =>
    match dotListStrict ri rj, dotRowAgainstAllStrict ri rjs with
    | ⟨d⟩, ⟨ds⟩ => ⟨d :: ds⟩

@[simp]
lemma dotRowAgainstAllStrict_eq (ri : List Int) :
    ∀ (rjs : List (List Int)),
      dotRowAgainstAllStrict ri rjs = ⟨rjs.map (fun rj => dotList ri rj)⟩
  | [] => rfl
  | rj :: rjs => by
    simp [dotRowAgainstAllStrict, dotRowAgainstAllStrict_eq ri rjs]

def zipSubScaledStrict (s2 : Int) :
    List (List Int) → List (List Int) → List (List Int) → StrictVal (List (List Int))
  | mRow :: mRows, lRow :: lRows, allL =>
    match dotRowAgainstAllStrict lRow allL with
    | ⟨lltRow⟩ =>
      match subScaledRowStrict s2 mRow lltRow, zipSubScaledStrict s2 mRows lRows allL with
      | ⟨eRow⟩, ⟨eRest⟩ => ⟨eRow :: eRest⟩
  | _, _, _ => ⟨[]⟩

@[simp]
lemma zipSubScaledStrict_eq (s2 : Int) (allL : List (List Int)) :
    ∀ (ms ls : List (List Int)),
      zipSubScaledStrict s2 ms ls allL =
        ⟨List.zipWith (subScaledRow s2) ms (ls.map (fun ri => allL.map (fun rj => dotList ri rj)))⟩
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | mRow :: mRows, lRow :: lRows => by
    simp [zipSubScaledStrict, zipSubScaledStrict_eq s2 allL mRows lRows]

def buildErrorRowsStrict (shift : Int) (mRows lRows : List (List Int)) :
    StrictVal (List (List Int)) :=
  match forceIntStrict (Int.mul shift shift) with
  | ⟨s2⟩ => zipSubScaledStrict s2 mRows lRows lRows

@[simp]
lemma buildErrorRowsStrict_eq (shift : Int) (mRows lRows : List (List Int)) :
    buildErrorRowsStrict shift mRows lRows = ⟨buildErrorRows shift mRows lRows⟩ := by
  unfold buildErrorRowsStrict buildErrorRows
  simp [Int.mul_def]

def sumIntListStrict : List Int → StrictVal Int
  | [] => ⟨Int.ofNat 0⟩
  | x :: xs =>
    match sumIntListStrict xs with
    | ⟨s⟩ => forceIntStrict (Int.add x s)

@[simp]
lemma sumIntListStrict_eq : ∀ (xs : List Int), sumIntListStrict xs = ⟨xs.sum⟩
  | [] => rfl
  | x :: xs => by simp [sumIntListStrict, sumIntListStrict_eq xs, Int.add_def]

def intAbsFast (z : Int) : Int :=
  match z with
  | .ofNat n => .ofNat n
  | .negSucc n => .ofNat (Nat.succ n)

@[simp]
lemma intAbsFast_eq (z : Int) : intAbsFast z = intAbs z := by
  cases z <;> unfold intAbsFast intAbs <;>
    simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] <;> split_ifs <;> omega

def checkPDWitnessStrict (n : Nat) (w : PDWitness) : Bool :=
  match buildErrorRowsStrict w.shift w.mRows w.lRows with
  | ⟨eRows⟩ =>
    intLtB (Int.ofNat 0) w.shift &&
    natEqB w.mRows.length n &&
    w.mRows.all (fun row => natEqB row.length n) &&
    natEqB w.lRows.length n &&
    w.lRows.all (fun row => natEqB row.length n) &&
    (List.range n).all (fun r =>
      (List.range n).all (fun c =>
        intEqB (matEntry w.mRows r c) (matEntry w.mRows c r))) &&
    (List.range n).all (fun r =>
      match sumIntListStrict ((List.range n).map (fun c =>
        if natEqB c r then Int.ofNat 0 else intAbsFast (matEntry eRows r c))) with
      | ⟨offSum⟩ => intLtB offSum (matEntry eRows r r))

@[simp]
lemma checkPDWitnessStrict_eq (n : Nat) (w : PDWitness) :
    checkPDWitnessStrict n w = checkPDWitness n w := by
  unfold checkPDWitnessStrict checkPDWitness
  simp only [buildErrorRowsStrict_eq, sumIntListStrict_eq, intAbsFast_eq,
    intLtB_eq, intEqB_eq, fin_beq_eq_natEqB, Int.ofNat_eq_natCast, Nat.cast_zero]
  have hlen :
      natEqB w.mRows.length n = (w.mRows.length == n) ∧
      (w.mRows.all fun row => natEqB row.length n) = (w.mRows.all fun row => row.length == n) ∧
      natEqB w.lRows.length n = (w.lRows.length == n) ∧
      (w.lRows.all fun row => natEqB row.length n) = (w.lRows.all fun row => row.length == n) := by
    simp
  rw [hlen.1, hlen.2.1, hlen.2.2.1, hlen.2.2.2]
  have hsym :
      ((List.range n).all fun r =>
        (List.range n).all fun c => matEntry w.mRows r c == matEntry w.mRows c r) =
      ((List.finRange n).all fun r =>
        (List.finRange n).all fun c =>
          matEntry w.mRows r.val c.val == matEntry w.mRows c.val r.val) := by
    rw [← all_finRange_val n (fun r =>
      (List.range n).all fun c => matEntry w.mRows r c == matEntry w.mRows c r)]
    congr 1
    funext r
    exact (all_finRange_val n (fun c => matEntry w.mRows r.val c == matEntry w.mRows c r.val)).symm
  have hdiag :
      ((List.range n).all fun r =>
        decide (((List.range n).map fun c =>
          if natEqB c r = true then (0 : Int)
          else intAbs (matEntry (buildErrorRows w.shift w.mRows w.lRows) r c)).sum <
          matEntry (buildErrorRows w.shift w.mRows w.lRows) r r)) =
      ((List.finRange n).all fun r =>
        decide (((List.finRange n).map fun c =>
          if natEqB c.val r.val = true then (0 : Int)
          else intAbs (matEntry (buildErrorRows w.shift w.mRows w.lRows) r.val c.val)).sum <
          matEntry (buildErrorRows w.shift w.mRows w.lRows) r.val r.val)) := by
    rw [← all_finRange_val n (fun r =>
      decide (((List.range n).map fun c =>
        if natEqB c r = true then (0 : Int)
        else intAbs (matEntry (buildErrorRows w.shift w.mRows w.lRows) r c)).sum <
        matEntry (buildErrorRows w.shift w.mRows w.lRows) r r))]
    congr 1
    funext r
    congr 1
    rw [← map_finRange_val n (fun c =>
      if natEqB c r.val = true then (0 : Int)
      else intAbs (matEntry (buildErrorRows w.shift w.mRows w.lRows) r.val c))]
  rw [hsym, hdiag]

def checkEndpointScaledStrict (cert : EndpointCert) (sysI : ScaledSystemInt) : Bool :=
  intLtB 0 cert.certScale &&
  checkPDWitnessStrict 11 cert.z1 &&
  checkPDWitnessStrict 3 cert.z2 &&
  checkPDWitnessStrict 2 cert.z3 &&
  natEqB cert.mu.length 3 &&
  natEqB cert.nu.length sysI.inequalities.length &&
  cert.nu.all (fun w => intLeB 0 w) &&
  let a1 := accumMatrixPeel 11 11 Acc30.zero cert.z1.mRows sysI.gram11
  let a2 := accumMatrixPeel 3 3 a1 cert.z2.mRows sysI.mixed3
  let a3 := accumMatrixPeel 2 2 a2 cert.z3.mRows sysI.grad2
  let a4 := accumListPeel 3 a3 cert.mu sysI.equations
  let total := accumListPeel sysI.inequalities.length a4 cert.nu sysI.inequalities
  match total with
  | ⟨c, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
     v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28⟩ =>
    let t := Acc30.mk c v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
      v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28
    acc30AllVarsZeroB t && intLtB t.c 0

@[simp]
lemma checkEndpointScaledStrict_eq (cert : EndpointCert) (sysI : ScaledSystemInt) :
    checkEndpointScaledStrict cert sysI = checkEndpointScaled cert sysI := by
  unfold checkEndpointScaledStrict checkEndpointScaled accumDualInt
  simp only [intLtB_eq, checkPDWitnessStrict_eq, natEqB_eq, intLeB_eq,
    accumMatrixPeel_eq, accumListPeel_eq, acc30AllVarsZeroB_eq]

def checkListSharingPeel (sLo sHi : Int) :
    Nat → List Int → List (SparseForm Int) → List Int → List (SparseForm Int) → Bool
  | 0, _, _, _, _ => true
  | k + 1, wLo, fLo, wHi, fHi =>
    let qLo := fLo.headD SparseForm.zero
    let qHi := fHi.headD SparseForm.zero
    (acc30EqB (ofFormStrict qLo) (ofFormStrict qHi) ||
      intEqB (Int.mul (wLo.headD (Int.ofNat 0)) sHi) (Int.mul (wHi.headD (Int.ofNat 0)) sLo)) &&
    checkListSharingPeel sLo sHi k wLo.tail fLo.tail wHi.tail fHi.tail

@[simp]
lemma checkListSharingPeel_eq (n : Nat) (sLo : Int) (wLo : List Int) (fLo : List (SparseForm Int))
    (sHi : Int) (wHi : List Int) (fHi : List (SparseForm Int)) :
    checkListSharingPeel sLo sHi n wLo fLo wHi fHi =
      checkListSharing n sLo wLo fLo sHi wHi fHi := by
  unfold checkListSharing
  induction n generalizing wLo fLo wHi fHi with
  | zero => rfl
  | succ k ih =>
    unfold checkListSharingPeel
    rw [List.finRange_succ, List.all_cons, List.all_map]
    simp only [Function.comp_def, Fin.val_zero, Fin.val_succ, getD_zero_eq_headD,
      getD_succ_eq_tail, acc30EqB_eq, ofFormStrict_eq, intEqB_eq, Int.mul_def]
    rw [ih wLo.tail fLo.tail wHi.tail fHi.tail]
    rfl

def checkMatrixSharingPeel (cols : Nat) (sLo sHi : Int) :
    Nat → List (List Int) → List (List (SparseForm Int)) →
      List (List Int) → List (List (SparseForm Int)) → Bool
  | 0, _, _, _, _ => true
  | k + 1, mLo, fLo, mHi, fHi =>
    checkListSharingPeel sLo sHi cols (mLo.headD []) (fLo.headD [])
      (mHi.headD []) (fHi.headD []) &&
    checkMatrixSharingPeel cols sLo sHi k mLo.tail fLo.tail mHi.tail fHi.tail

@[simp]
lemma checkMatrixSharingPeel_eq (n : Nat) (sLo : Int) (mLo : List (List Int))
    (fLo : List (List (SparseForm Int)))
    (sHi : Int) (mHi : List (List Int)) (fHi : List (List (SparseForm Int))) :
    checkMatrixSharingPeel n sLo sHi n mLo fLo mHi fHi =
      checkMatrixSharing n sLo mLo fLo sHi mHi fHi := by
  unfold checkMatrixSharing
  have hgen :
      ∀ (rows : Nat) (ms0 : List (List Int)) (fs0 : List (List (SparseForm Int)))
        (ms1 : List (List Int)) (fs1 : List (List (SparseForm Int))),
        checkMatrixSharingPeel n sLo sHi rows ms0 fs0 ms1 fs1 =
          (List.finRange rows).all (fun r =>
            (List.finRange n).all (fun c =>
              let qLo := (fs0.getD r.val []).getD c.val SparseForm.zero
              let qHi := (fs1.getD r.val []).getD c.val SparseForm.zero
              (Acc30.ofForm qLo == Acc30.ofForm qHi) ||
                (matEntry ms0 r.val c.val * sHi == matEntry ms1 r.val c.val * sLo))) := by
    intro rows
    induction rows with
    | zero => intros; rfl
    | succ k ih =>
      intro ms0 fs0 ms1 fs1
      unfold checkMatrixSharingPeel
      rw [List.finRange_succ, List.all_cons, List.all_map, checkListSharingPeel_eq]
      unfold checkListSharing matEntry
      simp only [Function.comp_def, Fin.val_zero, Fin.val_succ, getD_zero_eq_headD,
        getD_succ_eq_tail]
      rw [ih ms0.tail fs0.tail ms1.tail fs1.tail]
      rfl
  exact hgen n mLo fLo mHi fHi

/-! ### Compact upper-triangular witnesses, proof-free tree/spec checkers, and batched checker -/

def upperTriFlatIdx (n r c : Nat) : Nat :=
  let i := min r c
  let j := max r c
  (i * (2 * n + 1 - i)) / 2 + (j - i)

def compactPDWitness (n : Nat) (shift : Int) (upperM lowerL : List Int) : PDWitness :=
  { shift := shift
    mRows := (List.range n).map (fun r =>
      (List.range n).map (fun c => upperM.getD (upperTriFlatIdx n r c) (Int.ofNat 0)))
    lRows := (List.range n).map (fun r =>
      (List.range n).map (fun c =>
        if Nat.ble c r then lowerL.getD ((r * (r + 1)) / 2 + c) (Int.ofNat 0) else Int.ofNat 0)) }

def checkIntervalSpecB (I : IntervalSpec) : Bool :=
  ratLeB (Rat.ofInt 1) I.xLo &&
  ratLtB I.xLo I.xHi &&
  ratLtB I.xLo I.tLo &&
  ratLtB I.xHi I.tHi &&
  ratLtB (Rat.ofInt 1) I.beta &&
  ratLtB (Rat.ofInt 0) I.alpha.1 &&
  ratLeB (Rat.ofInt 0) I.alpha.2 &&
  ratLtB (Rat.ofInt 0) I.gamma.1 &&
  ratLeB (Rat.ofInt 0) I.gamma.2

@[simp]
lemma checkIntervalSpecB_eq (I : IntervalSpec) : checkIntervalSpecB I = checkIntervalSpec I := by
  unfold checkIntervalSpecB checkIntervalSpec
  simp

def cellContainsBoxB (C box : RelaxedCell) : Bool :=
  ratLeB C.pLo box.pLo &&
  (match C.pHi, box.pHi with
   | none, _ => true
   | some cph, some bph => ratLeB bph cph
   | some _, none => false) &&
  ratLeB C.mLo box.mLo &&
  ratLeB box.mHi C.mHi &&
  ratLeB C.cLo box.cLo &&
  ratLeB box.cHi C.cHi

@[simp]
lemma cellContainsBoxB_eq (C box : RelaxedCell) :
    cellContainsBoxB C box = cellContainsBox C box := by
  unfold cellContainsBoxB cellContainsBox
  cases C.pHi <;> cases box.pHi <;> simp

def checkCoverTreeB (cells : List RelaxedCell) (box : RelaxedCell) : CoverTree → Bool
  | .leaf idx =>
    match cells[idx]? with
    | none => false
    | some C => cellContainsBoxB C box
  | .splitP cut lo hi =>
    checkCoverTreeB cells { box with pHi := some cut } lo &&
      checkCoverTreeB cells { box with pLo := cut } hi
  | .splitM cut lo hi =>
    checkCoverTreeB cells { box with mHi := cut } lo &&
      checkCoverTreeB cells { box with mLo := cut } hi
  | .splitC cut lo hi =>
    checkCoverTreeB cells { box with cHi := cut } lo &&
      checkCoverTreeB cells { box with cLo := cut } hi

@[simp]
lemma checkCoverTreeB_eq (cells : List RelaxedCell) (box : RelaxedCell) (tree : CoverTree) :
    checkCoverTreeB cells box tree = checkCoverTree cells box tree := by
  induction tree generalizing box with
  | leaf idx =>
    unfold checkCoverTreeB checkCoverTree
    cases cells[idx]? <;> simp
  | splitP cut lo hi ihLo ihHi => simp [checkCoverTreeB, checkCoverTree, ihLo, ihHi]
  | splitM cut lo hi ihLo ihHi => simp [checkCoverTreeB, checkCoverTree, ihLo, ihHi]
  | splitC cut lo hi ihLo ihHi => simp [checkCoverTreeB, checkCoverTree, ihLo, ihHi]

/-- Precomputed `(num, den)` matrices for the cell-independent blocks on an `IntervalSpec`. -/
structure PreBaseBlocks where
  g11Lo : List (List (SparseForm PreRat))
  g11Hi : List (List (SparseForm PreRat))
  m3 : List (List (SparseForm PreRat))
  d2 : List (List (SparseForm PreRat))
  eqs : List (SparseForm PreRat)

def buildCellIneqsQ (beta : ℚ) (alpha gamma : ℚ × ℚ) (x t : ℚ) (C : RelaxedCell) :
    List (SparseForm ℚ) :=
  (buildRelaxedSystemQ beta alpha gamma x t C).inequalities

def scaleSystemWithBaseB (S : Int) (g11 m3 d2 : List (List (SparseForm PreRat)))
    (eqs : List (SparseForm PreRat)) (ineqsQ : List (SparseForm ℚ)) :
    Option ScaledSystemInt :=
  match scalePreFormMatB S g11,
        scalePreFormMatB S m3,
        scalePreFormMatB S d2,
        scalePreFormListB S eqs,
        scaleFormListExactB S ineqsQ with
  | some g11I, some m3I, some d2I, some eqsI, some ineqsI =>
    match forceFormMatStrict g11I, forceFormMatStrict m3I, forceFormMatStrict d2I,
          forceFormListStrict eqsI, forceFormListStrict ineqsI with
    | ⟨g11S⟩, ⟨m3S⟩, ⟨d2S⟩, ⟨eqsS⟩, ⟨ineqsS⟩ =>
      some ⟨g11S, m3S, d2S, eqsS, ineqsS⟩
  | _, _, _, _, _ => none

def checkCellWithBaseB (I : IntervalSpec) (base : PreBaseBlocks) (cp : CellPairCert) : Bool :=
  intLtB 0 cp.sysScale &&
  ratLeB cp.cell.mLo cp.cell.mHi &&
  ratLeB cp.cell.cLo cp.cell.cHi &&
  (match cp.cell.pHi with | none => true | some ph => ratLeB cp.cell.pLo ph) &&
  let ineqLo := buildCellIneqsQ I.beta I.alpha I.gamma I.xLo I.tLo cp.cell
  let ineqHi := buildCellIneqsQ I.beta I.alpha I.gamma I.xHi I.tHi cp.cell
  match scaleSystemWithBaseB cp.sysScale base.g11Lo base.m3 base.d2 base.eqs ineqLo,
        scaleSystemWithBaseB cp.sysScale base.g11Hi base.m3 base.d2 base.eqs ineqHi with
  | some sysLoI, some sysHiI =>
    match forceEndpointCertStrict cp.lo, forceEndpointCertStrict cp.hi with
    | ⟨lo⟩, ⟨hi⟩ =>
      checkEndpointScaledStrict lo sysLoI &&
      checkEndpointScaledStrict hi sysHiI &&
      checkMatrixSharingPeel 11 lo.certScale hi.certScale 11 lo.z1.mRows sysLoI.gram11
        hi.z1.mRows sysHiI.gram11 &&
      checkMatrixSharingPeel 3 lo.certScale hi.certScale 3 lo.z2.mRows sysLoI.mixed3
        hi.z2.mRows sysHiI.mixed3 &&
      checkMatrixSharingPeel 2 lo.certScale hi.certScale 2 lo.z3.mRows sysLoI.grad2
        hi.z3.mRows sysHiI.grad2 &&
      checkListSharingPeel lo.certScale hi.certScale 3 lo.mu sysLoI.equations
        hi.mu sysHiI.equations &&
      checkListSharingPeel lo.certScale hi.certScale sysLoI.inequalities.length
        lo.nu sysLoI.inequalities hi.nu sysHiI.inequalities
  | _, _ => false

def buildPreBaseBlocks (I : IntervalSpec) : StrictVal PreBaseBlocks :=
  let dummy : RelaxedCell := fullParameterDomainBox
  let sysLo := buildRelaxedSystemQ I.beta I.alpha I.gamma I.xLo I.tLo dummy
  let sysHi := buildRelaxedSystemQ I.beta I.alpha I.gamma I.xHi I.tHi dummy
  let rawG11Lo := (List.finRange 11).map (fun r => (List.finRange 11).map (fun c => sysLo.gram11 r c))
  let rawG11Hi := (List.finRange 11).map (fun r => (List.finRange 11).map (fun c => sysHi.gram11 r c))
  let rawM3 := (List.finRange 3).map (fun r => (List.finRange 3).map (fun c => sysLo.mixed3 r c))
  let rawD2 := (List.finRange 2).map (fun r => (List.finRange 2).map (fun c => sysLo.grad2 r c))
  let rawEqs := (List.finRange 3).map sysLo.equations
  match forcePreFormMat rawG11Lo, forcePreFormMat rawG11Hi,
        forcePreFormMat rawM3, forcePreFormMat rawD2, forcePreFormList rawEqs with
  | ⟨g11Lo⟩, ⟨g11Hi⟩, ⟨m3⟩, ⟨d2⟩, ⟨eqs⟩ =>
    ⟨⟨g11Lo, g11Hi, m3, d2, eqs⟩⟩

private lemma scaleSystemWithBaseB_eq (I : IntervalSpec) (cp : CellPairCert) :
    ∀ (b : PreBaseBlocks),
      ⟨b⟩ = buildPreBaseBlocks I →
      scaleSystemWithBaseB cp.sysScale b.g11Lo b.m3 b.d2 b.eqs
          (buildCellIneqsQ I.beta I.alpha I.gamma I.xLo I.tLo cp.cell) =
        scaleSystemExact cp.sysScale
          (buildRelaxedSystem (F := ℚ) I.beta I.alpha I.gamma I.xLo I.tLo cp.cell) ∧
      scaleSystemWithBaseB cp.sysScale b.g11Hi b.m3 b.d2 b.eqs
          (buildCellIneqsQ I.beta I.alpha I.gamma I.xHi I.tHi cp.cell) =
        scaleSystemExact cp.sysScale
          (buildRelaxedSystem (F := ℚ) I.beta I.alpha I.gamma I.xHi I.tHi cp.cell) := by
  intro b hb
  unfold buildPreBaseBlocks at hb
  simp only [forcePreFormMat_eq, forcePreFormList_eq, StrictVal.mk.injEq] at hb
  subst hb
  have hLo_indep :
      let d := fullParameterDomainBox
      let s0 := buildRelaxedSystemQ I.beta I.alpha I.gamma I.xLo I.tLo d
      let sC := buildRelaxedSystemQ I.beta I.alpha I.gamma I.xLo I.tLo cp.cell
      s0.gram11 = sC.gram11 ∧ s0.mixed3 = sC.mixed3 ∧ s0.grad2 = sC.grad2 ∧
        s0.equations = sC.equations := ⟨rfl, rfl, rfl, rfl⟩
  have hHi_indep :
      let d := fullParameterDomainBox
      let s0 := buildRelaxedSystemQ I.beta I.alpha I.gamma I.xLo I.tLo d
      let s1 := buildRelaxedSystemQ I.beta I.alpha I.gamma I.xHi I.tHi d
      let sC := buildRelaxedSystemQ I.beta I.alpha I.gamma I.xHi I.tHi cp.cell
      s1.gram11 = sC.gram11 ∧ s0.mixed3 = sC.mixed3 ∧ s0.grad2 = sC.grad2 ∧
        s0.equations = sC.equations := ⟨rfl, rfl, rfl, rfl⟩
  constructor
  · rw [← buildRelaxedSystemQ_eq]
    unfold scaleSystemWithBaseB scaleSystemExact buildCellIneqsQ
    dsimp only
    rw [hLo_indep.1, hLo_indep.2.1, hLo_indep.2.2.1, hLo_indep.2.2.2]
    rw [scalePreFormMatB_eq, scalePreFormMatB_eq, scalePreFormMatB_eq,
      scalePreFormListB_map, scaleFormListExactB_eq]
    cases scaleMatrixFormsExact 11 cp.sysScale _ <;>
      cases scaleMatrixFormsExact 3 cp.sysScale _ <;>
      cases scaleMatrixFormsExact 2 cp.sysScale _ <;>
      cases scaleFormListExact cp.sysScale _ <;>
      cases scaleFormListExact cp.sysScale _ <;>
      simp
  · rw [← buildRelaxedSystemQ_eq]
    unfold scaleSystemWithBaseB scaleSystemExact buildCellIneqsQ
    dsimp only
    rw [hHi_indep.1, hHi_indep.2.1, hHi_indep.2.2.1, hHi_indep.2.2.2]
    rw [scalePreFormMatB_eq, scalePreFormMatB_eq, scalePreFormMatB_eq,
      scalePreFormListB_map, scaleFormListExactB_eq]
    cases scaleMatrixFormsExact 11 cp.sysScale _ <;>
      cases scaleMatrixFormsExact 3 cp.sysScale _ <;>
      cases scaleMatrixFormsExact 2 cp.sysScale _ <;>
      cases scaleFormListExact cp.sysScale _ <;>
      cases scaleFormListExact cp.sysScale _ <;>
      simp

lemma checkCellWithBaseB_eq (I : IntervalSpec) (b : PreBaseBlocks)
    (hb : ⟨b⟩ = buildPreBaseBlocks I) (cp : CellPairCert) :
    checkCellWithBaseB I b cp =
      checkCellPairCert I.beta I.alpha I.gamma I.xLo I.tLo I.xHi I.tHi cp := by
  obtain ⟨hLo, hHi⟩ := scaleSystemWithBaseB_eq I cp b hb
  unfold checkCellWithBaseB checkCellPairCert
  dsimp only
  rw [hLo, hHi]
  simp only [intLtB_eq, ratLeB_eq]
  cases cp.cell.pHi <;>
    cases scaleSystemExact cp.sysScale
      (buildRelaxedSystem (F := ℚ) I.beta I.alpha I.gamma I.xLo I.tLo cp.cell) <;>
    cases scaleSystemExact cp.sysScale
      (buildRelaxedSystem (F := ℚ) I.beta I.alpha I.gamma I.xHi I.tHi cp.cell) <;>
    simp [forceEndpointCertStrict_eq]

/-- Check a batch of `CellPairCert` records against an `IntervalSpec`, precomputing and forcing
the cell-independent `(num, den)` matrices once for the entire batch. -/
def checkCellBatch (I : IntervalSpec) (cps : List CellPairCert) : Bool :=
  match buildPreBaseBlocks I with
  | ⟨base⟩ => cps.all (checkCellWithBaseB I base)

lemma checkCellBatch_eq_all (I : IntervalSpec) (cps : List CellPairCert) :
    checkCellBatch I cps =
      cps.all (checkCellPairCert I.beta I.alpha I.gamma I.xLo I.tLo I.xHi I.tHi) := by
  unfold checkCellBatch
  cases hb : buildPreBaseBlocks I with
  | mk base =>
    dsimp only
    congr 1
    funext cp
    exact checkCellWithBaseB_eq I base hb.symm cp

lemma checkCellBatch_append {I : IntervalSpec} {a b : List CellPairCert}
    (ha : checkCellBatch I a = true) (hb : checkCellBatch I b = true) :
    checkCellBatch I (a ++ b) = true := by
  rw [checkCellBatch_eq_all] at ha hb ⊢
  rw [List.all_append, Bool.and_eq_true]
  exact ⟨ha, hb⟩

lemma hcells_of_checkCellBatch {I : IntervalSpec} {cps : List CellPairCert}
    (h : checkCellBatch I cps = true) :
    ∀ C ∈ cps.map CellPairCert.cell, ∃ cp : CellPairCert,
      cp.cell = C ∧ checkCellPairCert I.beta I.alpha I.gamma I.xLo I.tLo I.xHi I.tHi cp = true := by
  rw [checkCellBatch_eq_all, List.all_eq_true] at h
  intro C hC
  rw [List.mem_map] at hC
  rcases hC with ⟨cp, hcp_mem, rfl⟩
  exact ⟨cp, rfl, h cp hcp_mem⟩

/-- Direct wrapper around `certified_interval_excludes_all_cells` using proof-free `Bool` checkers
`checkIntervalSpecB`, `checkCoverTreeB`, and `checkCellBatch`. -/
theorem certified_interval_of_batch
    {I : IntervalSpec} (hI : checkIntervalSpecB I = true)
    {cps : List CellPairCert} {tree : CoverTree}
    (hcov : checkCoverTreeB (cps.map CellPairCert.cell) fullParameterDomainBox tree = true)
    (hbatch : checkCellBatch I cps = true)
    {x : ℝ} (hxLo : (I.xLo : ℝ) ≤ x) (hxHi : x ≤ (I.xHi : ℝ)) :
    (1 < I.beta ∧ 0 < I.alpha.1 ∧ 0 ≤ I.alpha.2 ∧ 0 < I.gamma.1 ∧ 0 ≤ I.gamma.2) ∧
    x < I.evalCurve x ∧
    I.evalCurve x ≤ max (I.tLo : ℝ) (I.tHi : ℝ) ∧
    x + I.evalCurve x ≤ max ((I.xLo : ℝ) + (I.tLo : ℝ)) ((I.xHi : ℝ) + (I.tHi : ℝ)) ∧
    ∀ (v : Fin 29 → ℝ) {p m c : ℝ},
      0 ≤ p → 0 ≤ m → m ≤ 1 → 0 ≤ c → c ≤ 1 →
      ∃ C ∈ cps.map CellPairCert.cell, C.Contains p m c ∧
        ¬ SatisfiesRelaxedSystem I.beta I.alpha I.gamma x (I.evalCurve x) C v := by
  rw [checkIntervalSpecB_eq] at hI
  rw [checkCoverTreeB_eq] at hcov
  exact certified_interval_excludes_all_cells hI hcov (hcells_of_checkCellBatch hbatch) hxLo hxHi

end TruthMines.DirichletEigenvalueRatioBounds
