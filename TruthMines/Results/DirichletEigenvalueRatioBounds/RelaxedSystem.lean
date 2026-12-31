module

public import TruthMines.Core.Verification.SparseAffineForm

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# The 29-Moment Relaxed Semidefinite System $\mathcal{S}(x, t; C)$

This module gives the exact shared specification of the 29-unknown affine moment relaxation
$\mathcal{S}(x, t; C)$ from `papers/dirichlet-eigenvalue-ratio-bounds/main.tex` (Section 3,
Table 1, Proposition 3.1, Lemma 3.2, Lemma 4.2, and Definition 4.3) and
`experiments/dirichlet-eigenvalue-ratio-bounds/independent_verify.py`.

Both the continuous PDE side (`VariationalMoments.lean`) and the exact certificate engine
(`MomentCertificateEngine.lean`) import this single specification.
-/


@[expose] public section

set_option autoImplicit false

open scoped BigOperators

open TruthMines.Core.Verification

namespace TruthMines.DirichletEigenvalueRatioBounds

/-- Planar frame axis index: `xAxis` corresponds to `X`, `yAxis` corresponds to `Y`. -/
inductive FrameAxis
  | xAxis
  | yAxis
  deriving DecidableEq, Repr

/-- Mode index `0` ($f_0 = u_1$) or `1` ($f_1 = u_1^\beta / \|u_1^\beta\|$). -/
abbrev ModeIdx := Fin 2

/-- Indexing of the 29 real moment unknowns matching `MOMENTS` in `independent_verify.py`:
* `0`: `m`
* `1`: `c`
* `2, 3`: `h_x, h_y`
* `4, 5`: `r_0_x, r_0_y`
* `6, 7`: `r_1_x, r_1_y`
* `8..14`: `(0,0)` block `x1_x, x1_y, x2_xx, x2_xy, x2_yy, g_xx, g_xy`
* `15..21`: `(0,1)` block `x1_x, x1_y, x2_xx, x2_xy, x2_yy, g_xx, g_xy`
* `22..28`: `(1,1)` block `x1_x, x1_y, x2_xx, x2_xy, x2_yy, g_xx, g_xy`. -/
def pairBlockOffset (i j : ModeIdx) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 8
  | 0, 1 => 15
  | 1, 0 => 15
  | _, _ => 22

lemma pairBlockOffset_symm (i j : ModeIdx) : pairBlockOffset i j = pairBlockOffset j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma pairBlockOffset_le (i j : ModeIdx) : pairBlockOffset i j ≤ 22 := by
  fin_cases i <;> fin_cases j <;> decide

def idxM : Fin 29 := ⟨0, by decide⟩
def idxC : Fin 29 := ⟨1, by decide⟩

def idxH (a : FrameAxis) : Fin 29 :=
  match a with
  | .xAxis => ⟨2, by decide⟩
  | .yAxis => ⟨3, by decide⟩

def idxR (i : ModeIdx) (a : FrameAxis) : Fin 29 :=
  match i.val, a with
  | 0, .xAxis => ⟨4, by decide⟩
  | 0, .yAxis => ⟨5, by decide⟩
  | _, .xAxis => ⟨6, by decide⟩
  | _, .yAxis => ⟨7, by decide⟩

def idxX1 (i j : ModeIdx) (a : FrameAxis) : Fin 29 :=
  let base := pairBlockOffset i j
  have hbase : base ≤ 22 := pairBlockOffset_le i j
  match a with
  | .xAxis => ⟨base, by omega⟩
  | .yAxis => ⟨base + 1, by omega⟩

def idxX2 (i j : ModeIdx) (a b : FrameAxis) : Fin 29 :=
  let base := pairBlockOffset i j
  have hbase : base ≤ 22 := pairBlockOffset_le i j
  match a, b with
  | .xAxis, .xAxis => ⟨base + 2, by omega⟩
  | .xAxis, .yAxis => ⟨base + 3, by omega⟩
  | .yAxis, .xAxis => ⟨base + 3, by omega⟩
  | .yAxis, .yAxis => ⟨base + 4, by omega⟩

def idxGxx (i j : ModeIdx) : Fin 29 :=
  let base := pairBlockOffset i j
  have hbase : base ≤ 22 := pairBlockOffset_le i j
  ⟨base + 5, by omega⟩

def idxGxy (i j : ModeIdx) : Fin 29 :=
  let base := pairBlockOffset i j
  have hbase : base ≤ 22 := pairBlockOffset_le i j
  ⟨base + 6, by omega⟩

/-! ### Cells and construction of $\mathcal{S}(x, t; C)$ -/

/-- A rational parameter box $C = [p_{\mathrm{lo}}, p_{\mathrm{hi}}] \times [m_{\mathrm{lo}}, m_{\mathrm{hi}}]
\times [c_{\mathrm{lo}}, c_{\mathrm{hi}}]$ (`pHi = some ph`) or tail box (`pHi = none`). -/
structure RelaxedCell where
  pLo : ℚ
  pHi : Option ℚ
  mLo : ℚ
  mHi : ℚ
  cLo : ℚ
  cHi : ℚ
  deriving DecidableEq, Repr

/-- Real membership `(p, m, c) ∈ C`. -/
def RelaxedCell.Contains (C : RelaxedCell) (p m c : ℝ) : Prop :=
  (C.pLo : ℝ) ≤ p ∧
  (match C.pHi with | none => True | some ph => p ≤ (ph : ℝ)) ∧
  (C.mLo : ℝ) ≤ m ∧ m ≤ (C.mHi : ℝ) ∧
  (C.cLo : ℝ) ≤ c ∧ c ≤ (C.cHi : ℝ)

/-- Positive semidefiniteness of a symmetric `n × n` real matrix. -/
def IsPSDMatrix (n : ℕ) (G : Fin n → Fin n → ℝ) : Prop :=
  (∀ r s : Fin n, G r s = G s r) ∧
  ∀ ξ : Fin n → ℝ, 0 ≤ ∑ r : Fin n, ∑ s : Fin n, ξ r * ξ s * G r s

/-- Bundle of affine forms defining $\mathcal{S}(x, t; C)$ over `F`. -/
structure RelaxedSystemForms (F : Type) where
  gram11 : Fin 11 → Fin 11 → SparseAffineForm 29 F
  mixed3 : Fin 3 → Fin 3 → SparseAffineForm 29 F
  grad2 : Fin 2 → Fin 2 → SparseAffineForm 29 F
  equations : Fin 3 → SparseAffineForm 29 F
  inequalities : List (SparseAffineForm 29 F)

def modeExp (beta : ℚ) (i : ModeIdx) : ℚ :=
  if i.val = 0 then 1 else beta

def traceFactor (beta : ℚ) (i j : ModeIdx) : ℚ :=
  let a := modeExp beta i
  let b := modeExp beta j
  a * b / (a + b - 1)

def massForm {F : Type} [Field F] (i j : ModeIdx) : SparseAffineForm 29 F :=
  if i = j then SparseAffineForm.ofConst 1 else SparseAffineForm.ofVar idxM

def derivForm {F : Type} [Field F] (beta : ℚ) (i j : ModeIdx) (a b : FrameAxis) : SparseAffineForm 29 F :=
  let xx : SparseAffineForm 29 F := SparseAffineForm.ofVar (idxGxx i j)
  if a ≠ b then
    SparseAffineForm.ofVar (idxGxy i j)
  else
    match a with
    | .xAxis => xx
    | .yAxis => SparseAffineForm.sub (SparseAffineForm.smul ((traceFactor beta i j : ℚ) : F) (massForm i j)) xx

def chordForm {F : Type} [Field F] (lo hi : ℚ) (form : SparseAffineForm 29 F) : SparseAffineForm 29 F :=
  SparseAffineForm.sub (SparseAffineForm.smul (((lo + hi : ℚ) : F)) form)
    (SparseAffineForm.ofConst (((lo * hi : ℚ) : F)))

/-- The eleven $L^2(\Omega)$ basis slots `[F_0, F_1, P_0^X, P_0^Y, P_1^X, P_1^Y, Q_0^X, Q_0^Y, Q_1^X, Q_1^Y, U]`. -/
inductive GramSlot
  | F (i : ModeIdx)
  | P (i : ModeIdx) (a : FrameAxis)
  | Q (i : ModeIdx) (a : FrameAxis)
  | U
  deriving DecidableEq, Repr

def decodeGramSlot (r : Fin 11) : GramSlot :=
  match r.val with
  | 0 => .F ⟨0, by decide⟩
  | 1 => .F ⟨1, by decide⟩
  | 2 => .P ⟨0, by decide⟩ .xAxis
  | 3 => .P ⟨0, by decide⟩ .yAxis
  | 4 => .P ⟨1, by decide⟩ .xAxis
  | 5 => .P ⟨1, by decide⟩ .yAxis
  | 6 => .Q ⟨0, by decide⟩ .xAxis
  | 7 => .Q ⟨0, by decide⟩ .yAxis
  | 8 => .Q ⟨1, by decide⟩ .xAxis
  | 9 => .Q ⟨1, by decide⟩ .yAxis
  | _ => .U

def gramSlotForm {F : Type} [Field F] (beta : ℚ) (x : F) : GramSlot → GramSlot → SparseAffineForm 29 F
  | .F i, .F j => massForm i j
  | .F i, .P j a | .P j a, .F i => SparseAffineForm.ofVar (idxX1 i j a)
  | .F _, .Q _ _ | .Q _ _, .F _ => SparseAffineForm.zero
  | .F i, .U | .U, .F i => if i.val = 0 then SparseAffineForm.zero else SparseAffineForm.ofVar idxC
  | .P i a, .P j b => SparseAffineForm.ofVar (idxX2 i j a b)
  | .P i a, .Q j b | .Q j b, .P i a =>
      if a = b then
        let coeff : ℚ := -modeExp beta j / (modeExp beta i + modeExp beta j)
        SparseAffineForm.smul (coeff : F) (massForm i j)
      else
        SparseAffineForm.zero
  | .P i a, .U | .U, .P i a => SparseAffineForm.ofVar (idxR i a)
  | .Q i a, .Q j b => derivForm beta i j a b
  | .Q i a, .U | .U, .Q i a =>
      if i.val = 0 then
        SparseAffineForm.smul ((1 - x) / 2) (SparseAffineForm.ofVar (idxR ⟨0, by decide⟩ a))
      else
        SparseAffineForm.smul (-1) (SparseAffineForm.ofVar (idxH a))
  | .U, .U => SparseAffineForm.ofConst 1

def gram11Entry {F : Type} [Field F] (beta : ℚ) (x : F) (r s : Fin 11) : SparseAffineForm 29 F :=
  gramSlotForm beta x (decodeGramSlot r) (decodeGramSlot s)

def mixed3Entry {F : Type} [Field F] (r s : Fin 3) : SparseAffineForm 29 F :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  match r.val, s.val with
  | 0, 0 => SparseAffineForm.ofVar idxM
  | 0, 1 | 1, 0 => SparseAffineForm.ofVar (idxX1 m0 m1 .xAxis)
  | 0, _ | _, 0 => SparseAffineForm.ofVar (idxX1 m0 m1 .yAxis)
  | 1, 1 => SparseAffineForm.ofVar (idxX2 m0 m1 .xAxis .xAxis)
  | 1, _ | _, 1 => SparseAffineForm.ofVar (idxX2 m0 m1 .xAxis .yAxis)
  | _, _ => SparseAffineForm.ofVar (idxX2 m0 m1 .yAxis .yAxis)

def grad2Entry {F : Type} [Field F] (beta : ℚ) (r s : Fin 2) : SparseAffineForm 29 F :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  let axR := if r.val = 0 then FrameAxis.xAxis else FrameAxis.yAxis
  let axS := if s.val = 0 then FrameAxis.xAxis else FrameAxis.yAxis
  derivForm beta m0 m1 axR axS

def shiftedEnergyForm {F : Type} [Field F] (beta : ℚ) (w : ℚ × ℚ) (ax : FrameAxis) (shift : F) :
    SparseAffineForm 29 F :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  let term (i j : ModeIdx) (mult : ℚ) : SparseAffineForm 29 F :=
    let wi := if i.val = 0 then w.1 else w.2
    let wj := if j.val = 0 then w.1 else w.2
    let weight : ℚ := wi * wj * mult
    let fac : ℚ := traceFactor beta i j
    let cst : ℚ := 2 * fac / (modeExp beta i + modeExp beta j)
    SparseAffineForm.smul (weight : F)
      (SparseAffineForm.add
        (SparseAffineForm.smul ((fac : F) - shift) (SparseAffineForm.ofVar (idxX2 i j ax ax)))
        (SparseAffineForm.smul (cst : F) (massForm i j)))
  SparseAffineForm.add (SparseAffineForm.add (term m0 m0 1) (term m0 m1 2)) (term m1 m1 1)

/-- Build all affine forms of $\mathcal{S}(x, t; C)$ in the exact order of `independent_verify.py`:
inequalities are ordered `[Y, X, W, p_lo, p_hi, m_lo, m_hi, c_lo, c_hi]` for a bounded cell, and
`[Y, X, W, p_lo, m_lo, m_hi, c_lo, c_hi]` for a tail cell. -/
def buildRelaxedSystem {F : Type} [Field F]
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (x t : F) (C : RelaxedCell) :
    RelaxedSystemForms F :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  let pForm : SparseAffineForm 29 F :=
    SparseAffineForm.add
      (SparseAffineForm.smul (gamma.1 : F) (SparseAffineForm.ofVar (idxR m0 .xAxis)))
      (SparseAffineForm.smul (gamma.2 : F) (SparseAffineForm.ofVar (idxR m1 .xAxis)))
  let mForm : SparseAffineForm 29 F := SparseAffineForm.ofVar idxM
  let cForm : SparseAffineForm 29 F := SparseAffineForm.ofVar idxC
  let eq0 : SparseAffineForm 29 F :=
    SparseAffineForm.add
      (SparseAffineForm.smul (alpha.1 : F) (SparseAffineForm.ofVar (idxX1 m0 m0 .yAxis)))
      (SparseAffineForm.smul (alpha.2 : F) (SparseAffineForm.ofVar (idxX1 m0 m1 .yAxis)))
  let eq1 : SparseAffineForm 29 F :=
    SparseAffineForm.add
      (SparseAffineForm.smul (alpha.1 : F) (SparseAffineForm.ofVar (idxR m0 .yAxis)))
      (SparseAffineForm.smul (alpha.2 : F) (SparseAffineForm.ofVar (idxR m1 .yAxis)))
  let eq2 : SparseAffineForm 29 F :=
    SparseAffineForm.add
      (SparseAffineForm.smul (gamma.1 : F) (SparseAffineForm.ofVar (idxX1 m0 m0 .xAxis)))
      (SparseAffineForm.smul (gamma.2 : F) (SparseAffineForm.ofVar (idxX1 m0 m1 .xAxis)))
  let ineqY : SparseAffineForm 29 F := shiftedEnergyForm beta alpha .yAxis t
  let ineqX : SparseAffineForm 29 F :=
    match C.pHi with
    | none => shiftedEnergyForm beta gamma .xAxis x
    | some ph =>
      SparseAffineForm.add (shiftedEnergyForm beta gamma .xAxis t)
        (SparseAffineForm.smul (t - x) (chordForm C.pLo ph pForm))
  let ineqW : SparseAffineForm 29 F :=
    SparseAffineForm.add
      (SparseAffineForm.add
        (SparseAffineForm.smul (t - 1) (chordForm C.mLo C.mHi mForm))
        (SparseAffineForm.smul (t - x) (chordForm C.cLo C.cHi cForm)))
      (SparseAffineForm.ofConst (((traceFactor beta m1 m1 : ℚ) : F) - t))
  let ineqPlo : SparseAffineForm 29 F := SparseAffineForm.sub pForm (SparseAffineForm.ofConst (C.pLo : F))
  let ineqMlo : SparseAffineForm 29 F := SparseAffineForm.sub mForm (SparseAffineForm.ofConst (C.mLo : F))
  let ineqMhi : SparseAffineForm 29 F := SparseAffineForm.sub (SparseAffineForm.ofConst (C.mHi : F)) mForm
  let ineqClo : SparseAffineForm 29 F := SparseAffineForm.sub cForm (SparseAffineForm.ofConst (C.cLo : F))
  let ineqChi : SparseAffineForm 29 F := SparseAffineForm.sub (SparseAffineForm.ofConst (C.cHi : F)) cForm
  let ineqList : List (SparseAffineForm 29 F) :=
    match C.pHi with
    | none => [ineqY, ineqX, ineqW, ineqPlo, ineqMlo, ineqMhi, ineqClo, ineqChi]
    | some ph =>
      let ineqPhi := SparseAffineForm.sub (SparseAffineForm.ofConst (ph : F)) pForm
      [ineqY, ineqX, ineqW, ineqPlo, ineqPhi, ineqMlo, ineqMhi, ineqClo, ineqChi]
  { gram11 := gram11Entry beta x
    mixed3 := mixed3Entry
    grad2 := grad2Entry beta
    equations := fun i =>
      match i.val with
      | 0 => eq0
      | 1 => eq1
      | _ => eq2
    inequalities := ineqList }

/-- Satisfaction of the relaxed system $\mathcal{S}(x, t; C)$ by a real vector `v : Fin 29 → ℝ`
(`main.tex`, Definition 4.3 (S1)–(S4)). -/
def SatisfiesRelaxedSystem
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (x t : ℝ) (C : RelaxedCell) (v : Fin 29 → ℝ) : Prop :=
  let sys := buildRelaxedSystem (F := ℝ) beta alpha gamma x t C
  IsPSDMatrix 11 (fun r s => (sys.gram11 r s).eval v) ∧
  IsPSDMatrix 3 (fun r s => (sys.mixed3 r s).eval v) ∧
  IsPSDMatrix 2 (fun r s => (sys.grad2 r s).eval v) ∧
  (∀ l : Fin 3, (sys.equations l).eval v = 0) ∧
  (∀ form ∈ sys.inequalities, 0 ≤ form.eval v)

end TruthMines.DirichletEigenvalueRatioBounds
