module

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

/-! ### Sparse 29-variable affine forms -/

/-- Sparse affine form `const + ∑ (k, c) ∈ terms, c * v_k` over a coefficient type `F`. -/
structure SparseForm (F : Type) where
  const : F
  terms : List (Fin 29 × F)
  deriving Repr

namespace SparseForm

def zero {F : Type} [Zero F] : SparseForm F := ⟨0, []⟩

def ofConst {F : Type} (c : F) : SparseForm F := ⟨c, []⟩

def ofVar {F : Type} [Zero F] [One F] (k : Fin 29) : SparseForm F := ⟨0, [(k, 1)]⟩

def add {F : Type} [Add F] (f g : SparseForm F) : SparseForm F :=
  ⟨f.const + g.const, f.terms ++ g.terms⟩

def smul {F : Type} [Mul F] (s : F) (f : SparseForm F) : SparseForm F :=
  ⟨s * f.const, f.terms.map (fun p => (p.1, s * p.2))⟩

def sub {F : Type} [Add F] [Neg F] [Mul F] [One F] (f g : SparseForm F) : SparseForm F :=
  add f (smul (-1) g)

def map {F G : Type} (φ : F → G) (f : SparseForm F) : SparseForm G :=
  ⟨φ f.const, f.terms.map (fun p => (p.1, φ p.2))⟩

/-- Evaluate a `SparseForm F` on a vector `v : Fin 29 → F`. -/
def eval {F : Type} [Semiring F] (f : SparseForm F) (v : Fin 29 → F) : F :=
  f.const + f.terms.foldr (fun p acc => p.2 * v p.1 + acc) 0

@[simp]
lemma eval_zero {F : Type} [Semiring F] (v : Fin 29 → F) :
    (zero : SparseForm F).eval v = 0 := by
  simp [zero, eval]

@[simp]
lemma eval_ofConst {F : Type} [Semiring F] (c : F) (v : Fin 29 → F) :
    (ofConst c).eval v = c := by
  simp [ofConst, eval]

@[simp]
lemma eval_ofVar {F : Type} [Semiring F] (k : Fin 29) (v : Fin 29 → F) :
    (ofVar k : SparseForm F).eval v = v k := by
  simp [ofVar, eval]

private lemma foldr_append_terms {F : Type} [CommSemiring F]
    (l1 l2 : List (Fin 29 × F)) (v : Fin 29 → F) :
    (l1 ++ l2).foldr (fun p acc => p.2 * v p.1 + acc) 0 =
      l1.foldr (fun p acc => p.2 * v p.1 + acc) 0 +
        l2.foldr (fun p acc => p.2 * v p.1 + acc) 0 := by
  induction l1 with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    ring

@[simp]
lemma eval_add {F : Type} [CommSemiring F] (f g : SparseForm F) (v : Fin 29 → F) :
    (f.add g).eval v = f.eval v + g.eval v := by
  unfold add eval
  dsimp only
  rw [foldr_append_terms]
  ring

private lemma foldr_map_smul {F : Type} [CommSemiring F]
    (s : F) (l : List (Fin 29 × F)) (v : Fin 29 → F) :
    (l.map (fun p => (p.1, s * p.2))).foldr (fun p acc => p.2 * v p.1 + acc) 0 =
      s * l.foldr (fun p acc => p.2 * v p.1 + acc) 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    ring

@[simp]
lemma eval_smul {F : Type} [CommSemiring F] (s : F) (f : SparseForm F) (v : Fin 29 → F) :
    (f.smul s).eval v = s * f.eval v := by
  unfold smul eval
  dsimp only
  rw [foldr_map_smul]
  ring

@[simp]
lemma eval_sub {F : Type} [CommRing F] (f g : SparseForm F) (v : Fin 29 → F) :
    (f.sub g).eval v = f.eval v - g.eval v := by
  unfold sub
  rw [eval_add, eval_smul]
  ring

lemma eval_map_ratCast (f : SparseForm ℚ) (v : Fin 29 → ℝ) :
    (f.map (Rat.cast : ℚ → ℝ)).eval v =
      (f.const : ℝ) + f.terms.foldr (fun p acc => (p.2 : ℝ) * v p.1 + acc) 0 := by
  unfold map eval
  dsimp only
  congr 1
  induction f.terms with
  | nil => simp
  | cons hd tl ih => simp [ih]

end SparseForm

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
  gram11 : Fin 11 → Fin 11 → SparseForm F
  mixed3 : Fin 3 → Fin 3 → SparseForm F
  grad2 : Fin 2 → Fin 2 → SparseForm F
  equations : Fin 3 → SparseForm F
  inequalities : List (SparseForm F)

def modeExp (beta : ℚ) (i : ModeIdx) : ℚ :=
  if i.val = 0 then 1 else beta

def traceFactor (beta : ℚ) (i j : ModeIdx) : ℚ :=
  let a := modeExp beta i
  let b := modeExp beta j
  a * b / (a + b - 1)

def massForm {F : Type} [Field F] (i j : ModeIdx) : SparseForm F :=
  if i = j then SparseForm.ofConst 1 else SparseForm.ofVar idxM

def derivForm {F : Type} [Field F] (beta : ℚ) (i j : ModeIdx) (a b : FrameAxis) : SparseForm F :=
  let xx : SparseForm F := SparseForm.ofVar (idxGxx i j)
  if a ≠ b then
    SparseForm.ofVar (idxGxy i j)
  else
    match a with
    | .xAxis => xx
    | .yAxis => SparseForm.sub (SparseForm.smul ((traceFactor beta i j : ℚ) : F) (massForm i j)) xx

def chordForm {F : Type} [Field F] (lo hi : ℚ) (form : SparseForm F) : SparseForm F :=
  SparseForm.sub (SparseForm.smul (((lo + hi : ℚ) : F)) form)
    (SparseForm.ofConst (((lo * hi : ℚ) : F)))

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

def gramSlotForm {F : Type} [Field F] (beta : ℚ) (x : F) : GramSlot → GramSlot → SparseForm F
  | .F i, .F j => massForm i j
  | .F i, .P j a | .P j a, .F i => SparseForm.ofVar (idxX1 i j a)
  | .F _, .Q _ _ | .Q _ _, .F _ => SparseForm.zero
  | .F i, .U | .U, .F i => if i.val = 0 then SparseForm.zero else SparseForm.ofVar idxC
  | .P i a, .P j b => SparseForm.ofVar (idxX2 i j a b)
  | .P i a, .Q j b | .Q j b, .P i a =>
      if a = b then
        let coeff : ℚ := -modeExp beta j / (modeExp beta i + modeExp beta j)
        SparseForm.smul (coeff : F) (massForm i j)
      else
        SparseForm.zero
  | .P i a, .U | .U, .P i a => SparseForm.ofVar (idxR i a)
  | .Q i a, .Q j b => derivForm beta i j a b
  | .Q i a, .U | .U, .Q i a =>
      if i.val = 0 then
        SparseForm.smul ((1 - x) / 2) (SparseForm.ofVar (idxR ⟨0, by decide⟩ a))
      else
        SparseForm.smul (-1) (SparseForm.ofVar (idxH a))
  | .U, .U => SparseForm.ofConst 1

def gram11Entry {F : Type} [Field F] (beta : ℚ) (x : F) (r s : Fin 11) : SparseForm F :=
  gramSlotForm beta x (decodeGramSlot r) (decodeGramSlot s)

def mixed3Entry {F : Type} [Field F] (r s : Fin 3) : SparseForm F :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  match r.val, s.val with
  | 0, 0 => SparseForm.ofVar idxM
  | 0, 1 | 1, 0 => SparseForm.ofVar (idxX1 m0 m1 .xAxis)
  | 0, _ | _, 0 => SparseForm.ofVar (idxX1 m0 m1 .yAxis)
  | 1, 1 => SparseForm.ofVar (idxX2 m0 m1 .xAxis .xAxis)
  | 1, _ | _, 1 => SparseForm.ofVar (idxX2 m0 m1 .xAxis .yAxis)
  | _, _ => SparseForm.ofVar (idxX2 m0 m1 .yAxis .yAxis)

def grad2Entry {F : Type} [Field F] (beta : ℚ) (r s : Fin 2) : SparseForm F :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  let axR := if r.val = 0 then FrameAxis.xAxis else FrameAxis.yAxis
  let axS := if s.val = 0 then FrameAxis.xAxis else FrameAxis.yAxis
  derivForm beta m0 m1 axR axS

def shiftedEnergyForm {F : Type} [Field F] (beta : ℚ) (w : ℚ × ℚ) (ax : FrameAxis) (shift : F) :
    SparseForm F :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  let term (i j : ModeIdx) (mult : ℚ) : SparseForm F :=
    let wi := if i.val = 0 then w.1 else w.2
    let wj := if j.val = 0 then w.1 else w.2
    let weight : ℚ := wi * wj * mult
    let fac : ℚ := traceFactor beta i j
    let cst : ℚ := 2 * fac / (modeExp beta i + modeExp beta j)
    SparseForm.smul (weight : F)
      (SparseForm.add
        (SparseForm.smul ((fac : F) - shift) (SparseForm.ofVar (idxX2 i j ax ax)))
        (SparseForm.smul (cst : F) (massForm i j)))
  SparseForm.add (SparseForm.add (term m0 m0 1) (term m0 m1 2)) (term m1 m1 1)

/-- Build all affine forms of $\mathcal{S}(x, t; C)$ in the exact order of `independent_verify.py`:
inequalities are ordered `[Y, X, W, p_lo, p_hi, m_lo, m_hi, c_lo, c_hi]` for a bounded cell, and
`[Y, X, W, p_lo, m_lo, m_hi, c_lo, c_hi]` for a tail cell. -/
def buildRelaxedSystem {F : Type} [Field F]
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (x t : F) (C : RelaxedCell) :
    RelaxedSystemForms F :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  let pForm : SparseForm F :=
    SparseForm.add
      (SparseForm.smul (gamma.1 : F) (SparseForm.ofVar (idxR m0 .xAxis)))
      (SparseForm.smul (gamma.2 : F) (SparseForm.ofVar (idxR m1 .xAxis)))
  let mForm : SparseForm F := SparseForm.ofVar idxM
  let cForm : SparseForm F := SparseForm.ofVar idxC
  let eq0 : SparseForm F :=
    SparseForm.add
      (SparseForm.smul (alpha.1 : F) (SparseForm.ofVar (idxX1 m0 m0 .yAxis)))
      (SparseForm.smul (alpha.2 : F) (SparseForm.ofVar (idxX1 m0 m1 .yAxis)))
  let eq1 : SparseForm F :=
    SparseForm.add
      (SparseForm.smul (alpha.1 : F) (SparseForm.ofVar (idxR m0 .yAxis)))
      (SparseForm.smul (alpha.2 : F) (SparseForm.ofVar (idxR m1 .yAxis)))
  let eq2 : SparseForm F :=
    SparseForm.add
      (SparseForm.smul (gamma.1 : F) (SparseForm.ofVar (idxX1 m0 m0 .xAxis)))
      (SparseForm.smul (gamma.2 : F) (SparseForm.ofVar (idxX1 m0 m1 .xAxis)))
  let ineqY : SparseForm F := shiftedEnergyForm beta alpha .yAxis t
  let ineqX : SparseForm F :=
    match C.pHi with
    | none => shiftedEnergyForm beta gamma .xAxis x
    | some ph =>
      SparseForm.add (shiftedEnergyForm beta gamma .xAxis t)
        (SparseForm.smul (t - x) (chordForm C.pLo ph pForm))
  let ineqW : SparseForm F :=
    SparseForm.add
      (SparseForm.add
        (SparseForm.smul (t - 1) (chordForm C.mLo C.mHi mForm))
        (SparseForm.smul (t - x) (chordForm C.cLo C.cHi cForm)))
      (SparseForm.ofConst (((traceFactor beta m1 m1 : ℚ) : F) - t))
  let ineqPlo : SparseForm F := SparseForm.sub pForm (SparseForm.ofConst (C.pLo : F))
  let ineqMlo : SparseForm F := SparseForm.sub mForm (SparseForm.ofConst (C.mLo : F))
  let ineqMhi : SparseForm F := SparseForm.sub (SparseForm.ofConst (C.mHi : F)) mForm
  let ineqClo : SparseForm F := SparseForm.sub cForm (SparseForm.ofConst (C.cLo : F))
  let ineqChi : SparseForm F := SparseForm.sub (SparseForm.ofConst (C.cHi : F)) cForm
  let ineqList : List (SparseForm F) :=
    match C.pHi with
    | none => [ineqY, ineqX, ineqW, ineqPlo, ineqMlo, ineqMhi, ineqClo, ineqChi]
    | some ph =>
      let ineqPhi := SparseForm.sub (SparseForm.ofConst (ph : F)) pForm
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
