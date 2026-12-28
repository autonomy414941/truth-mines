module

public import TruthMines.Results.DirichletEigenvalueRatioBounds.RelaxedSystem

/-!
# The 63-Moment Full 3D QR-Flag Semidefinite System $\mathcal{S}_{3\mathrm{D}}^{\mathrm{full}}(x, y, w; C)$

For Part II ($\lambda_4 / \lambda_1 < 323 / 100$ and $(\lambda_2 + \lambda_3 + \lambda_4) / \lambda_1 < 167 / 25$),
aligning an orthonormal frame $(e_X, e_Y, e_Z)$ on $\mathbb{R}^3$ with the 3-step QR flag
(`exists_qr_flag_orthonormal_triple3`) annihilates **six** first-moment overlaps simultaneously:
$$\langle Z f_{\alpha_Z}, u_1 \rangle = \langle Z f_{\alpha_Z}, u_2 \rangle = \langle Z f_{\alpha_Z}, u_3 \rangle = 0, \qquad
  \langle Y f_{\alpha_Y}, u_1 \rangle = \langle Y f_{\alpha_Y}, u_2 \rangle = 0, \qquad
  \langle X f_{\alpha_X}, u_1 \rangle = 0.$$
Consequently:
* $Z f_{\alpha_Z} \perp \operatorname{span}(u_1, u_2, u_3)$ enters the $\lambda_4$ Rayleigh quotient
  directly without overlap defects (`ineq Z`),
* $Y f_{\alpha_Y} \perp \operatorname{span}(u_1, u_2)$ enters the $\lambda_3$ Rayleigh quotient
  directly (`ineq Y`),
* $X f_{\alpha_X} \perp u_1$ enters the $\lambda_2$ Rayleigh quotient directly (`ineq X`), and
* $f_1 = c_\beta u_1^\beta$ enters the 3-mode shifted $\lambda_4$ Rayleigh quotient with compact
  overlap box $(m, c_2, c_3) \in [0, 1]^3$ (`ineq W`).

Both the continuous 3D PDE side (`Full3DVariational.lean`) and the 3-vertex triangle certificate
engine (`TriangleCertificateEngine3D.lean`) import this single specification.
-/


@[expose] public section

set_option autoImplicit false

open TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.ThreeDimDirichletEigenvalueRatios

/-- Coordinate axis in an adapted orthonormal frame `(eX, eY, eZ)` on `ℝ³`. -/
inductive Axis3D
  | xAxis
  | yAxis
  | zAxis
  deriving DecidableEq, Repr

def Axis3D.toIdx : Axis3D → Fin 3
  | .xAxis => ⟨0, by decide⟩
  | .yAxis => ⟨1, by decide⟩
  | .zAxis => ⟨2, by decide⟩

def Axis3D.ofIdx (k : Fin 3) : Axis3D :=
  match k.val with
  | 0 => .xAxis
  | 1 => .yAxis
  | _ => .zAxis

@[simp]
lemma Axis3D.toIdx_ofIdx (k : Fin 3) : (Axis3D.ofIdx k).toIdx = k := by
  fin_cases k <;> rfl

@[simp]
lemma Axis3D.ofIdx_toIdx (a : Axis3D) : Axis3D.ofIdx a.toIdx = a := by
  cases a <;> rfl

/-- Sparse affine form `const + ∑ (idx, coeff) * v[idx]` in `63` moment variables. -/
structure SparseForm63 (F : Type) where
  const : F
  terms : List (Fin 63 × F)
  deriving DecidableEq, Repr

namespace SparseForm63

def zero {F : Type} [Zero F] : SparseForm63 F :=
  { const := 0, terms := [] }

def ofConst {F : Type} (c : F) : SparseForm63 F :=
  { const := c, terms := [] }

def ofVar {F : Type} [Zero F] [One F] (idx : Fin 63) : SparseForm63 F :=
  { const := 0, terms := [(idx, 1)] }

def add {F : Type} [Add F] (a b : SparseForm63 F) : SparseForm63 F :=
  { const := a.const + b.const, terms := a.terms ++ b.terms }

def smul {F : Type} [Mul F] (s : F) (a : SparseForm63 F) : SparseForm63 F :=
  { const := s * a.const, terms := a.terms.map (fun p => (p.1, s * p.2)) }

def sub {F : Type} [Add F] [Mul F] [Neg F] [One F] (a b : SparseForm63 F) : SparseForm63 F :=
  a.add (b.smul (-1))

def map {F G : Type} (f : F → G) (a : SparseForm63 F) : SparseForm63 G :=
  { const := f a.const, terms := a.terms.map (fun p => (p.1, f p.2)) }

def eval {F : Type} [Add F] [Mul F] [Zero F] (a : SparseForm63 F) (v : Fin 63 → F) : F :=
  a.const + (a.terms.map (fun p => p.2 * v p.1)).sum

@[simp]
lemma eval_zero {F : Type} [Semiring F] (v : Fin 63 → F) :
    (zero : SparseForm63 F).eval v = 0 := by
  simp [zero, eval]

@[simp]
lemma eval_ofConst {F : Type} [Semiring F] (c : F) (v : Fin 63 → F) :
    (ofConst c).eval v = c := by
  simp [ofConst, eval]

@[simp]
lemma eval_ofVar {F : Type} [Semiring F] (k : Fin 63) (v : Fin 63 → F) :
    (ofVar k : SparseForm63 F).eval v = v k := by
  simp [ofVar, eval]

@[simp]
lemma eval_add {F : Type} [CommSemiring F] (a b : SparseForm63 F) (v : Fin 63 → F) :
    (a.add b).eval v = a.eval v + b.eval v := by
  simp [add, eval, List.map_append, List.sum_append]
  ring

@[simp]
lemma eval_smul {F : Type} [CommSemiring F] (s : F) (a : SparseForm63 F) (v : Fin 63 → F) :
    (a.smul s).eval v = s * a.eval v := by
  unfold smul eval
  dsimp only
  have hsum :
      ∀ ts : List (Fin 63 × F),
        ((ts.map (fun p => (p.1, s * p.2))).map (fun p => p.2 * v p.1)).sum =
          s * (ts.map (fun p => p.2 * v p.1)).sum := by
    intro ts
    induction ts with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [hsum]
  ring

@[simp]
lemma eval_sub {F : Type} [CommRing F] (a b : SparseForm63 F) (v : Fin 63 → F) :
    (a.sub b).eval v = a.eval v - b.eval v := by
  unfold sub
  rw [eval_add, eval_smul]
  ring

lemma eval_map_ratCast (a : SparseForm63 ℚ) (v : Fin 63 → ℝ) :
    (a.map (Rat.cast : ℚ → ℝ)).eval v =
      (a.const : ℝ) + (a.terms.map (fun p => (p.2 : ℝ) * v p.1)).sum := by
  simp [map, eval, List.map_map]
  rfl

lemma eval_map_intCast (a : SparseForm63 Int) (v : Fin 63 → ℝ) :
    (a.map (Int.cast : Int → ℝ)).eval v =
      (a.const : ℝ) + (a.terms.map (fun p => (p.2 : ℝ) * v p.1)).sum := by
  simp [map, eval, List.map_map]
  rfl

end SparseForm63

/-! ### Compact overlap cell `[mLo, mHi] × [c2Lo, c2Hi] × [c3Lo, c3Hi]` in `[0, 1]³` -/

/-- Rational box cell in `(m, c2, c3) ∈ [0, 1]³`. -/
structure CubeCell3D where
  mLo : ℚ
  mHi : ℚ
  c2Lo : ℚ
  c2Hi : ℚ
  c3Lo : ℚ
  c3Hi : ℚ
  deriving DecidableEq, Repr

/-- Real membership `(m, c2, c3) ∈ C`. -/
def CubeCell3D.Contains (C : CubeCell3D) (m c2 c3 : ℝ) : Prop :=
  (C.mLo : ℝ) ≤ m ∧ m ≤ (C.mHi : ℝ) ∧
  (C.c2Lo : ℝ) ≤ c2 ∧ c2 ≤ (C.c2Hi : ℝ) ∧
  (C.c3Lo : ℝ) ≤ c3 ∧ c3 ≤ (C.c3Hi : ℝ)

/-- Root parameter cube `[0, 1]³`. -/
def fullCubeDomain3D : CubeCell3D :=
  { mLo := 0, mHi := 1, c2Lo := 0, c2Hi := 1, c3Lo := 0, c3Hi := 1 }

/-! ### Canonical 63-moment variable indexing (`Fin 63`) -/

/-- Symmetric mode-pair index: `(0, 0) ↦ 0`, `(0, 1) / (1, 0) ↦ 1`, `(1, 1) ↦ 2`. -/
def modePairIdx3D (i j : ModeIdx) : Fin 3 :=
  if i.val = 0 ∧ j.val = 0 then ⟨0, by decide⟩
  else if i.val = 1 ∧ j.val = 1 then ⟨2, by decide⟩
  else ⟨1, by decide⟩

lemma modePairIdx3D_symm (i j : ModeIdx) : modePairIdx3D i j = modePairIdx3D j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Symmetric 3D axis-pair index in `('xx', 'xy', 'xz', 'yy', 'yz', 'zz')`. -/
def symAxisPairIdx3D : Axis3D → Axis3D → Fin 6
  | .xAxis, .xAxis => ⟨0, by decide⟩
  | .xAxis, .yAxis | .yAxis, .xAxis => ⟨1, by decide⟩
  | .xAxis, .zAxis | .zAxis, .xAxis => ⟨2, by decide⟩
  | .yAxis, .yAxis => ⟨3, by decide⟩
  | .yAxis, .zAxis | .zAxis, .yAxis => ⟨4, by decide⟩
  | .zAxis, .zAxis => ⟨5, by decide⟩

lemma symAxisPairIdx3D_symm (a b : Axis3D) : symAxisPairIdx3D a b = symAxisPairIdx3D b a := by
  cases a <;> cases b <;> rfl

/-- Independent gradient component index in `('xx', 'xy', 'xz', 'yy', 'yz')`, or `none` for `'zz'`. -/
def symAxisPair5_3D : Axis3D → Axis3D → Option (Fin 5)
  | .xAxis, .xAxis => some ⟨0, by decide⟩
  | .xAxis, .yAxis | .yAxis, .xAxis => some ⟨1, by decide⟩
  | .xAxis, .zAxis | .zAxis, .xAxis => some ⟨2, by decide⟩
  | .yAxis, .yAxis => some ⟨3, by decide⟩
  | .yAxis, .zAxis | .zAxis, .yAxis => some ⟨4, by decide⟩
  | .zAxis, .zAxis => none

lemma symAxisPair5_3D_symm (a b : Axis3D) : symAxisPair5_3D a b = symAxisPair5_3D b a := by
  cases a <;> cases b <;> rfl

/-- `0`: cross mass `m = M_{01}`. -/
def idxM63 : Fin 63 := ⟨0, by decide⟩

/-- `1..9`: first position moments `x1_{ij}_{a}`. -/
def idxX1_63 (i j : ModeIdx) (a : Axis3D) : Fin 63 :=
  ⟨1 + 3 * (modePairIdx3D i j).val + a.toIdx.val, by
    have h1 := (modePairIdx3D i j).isLt
    have h2 := a.toIdx.isLt
    omega⟩

/-- `10..27`: second position moments `x2_{ij}_{ab}`. -/
def idxX2_63 (i j : ModeIdx) (a b : Axis3D) : Fin 63 :=
  ⟨10 + 6 * (modePairIdx3D i j).val + (symAxisPairIdx3D a b).val, by
    have h1 := (modePairIdx3D i j).isLt
    have h2 := (symAxisPairIdx3D a b).isLt
    omega⟩

/-- `28..42`: independent gradient moments `g_{ij}_{ab}` for `ab ∈ ('xx', 'xy', 'xz', 'yy', 'yz')`. -/
def idxG_63 (i j : ModeIdx) (s : Fin 5) : Fin 63 :=
  ⟨28 + 5 * (modePairIdx3D i j).val + s.val, by
    have h1 := (modePairIdx3D i j).isLt
    have h2 := s.isLt
    omega⟩

/-- `43`: overlap `c2 = ⟨f_1, u_2⟩`. -/
def idxC2_63 : Fin 63 := ⟨43, by decide⟩

/-- `44..49`: coordinate overlaps `r2_{i}_{a} = ⟨X_a f_i, u_2⟩`. -/
def idxR2_63 (i : ModeIdx) (a : Axis3D) : Fin 63 :=
  ⟨44 + 3 * i.val + a.toIdx.val, by
    have h1 := i.isLt
    have h2 := a.toIdx.isLt
    omega⟩

/-- `50..52`: normalized derivative overlaps `h2_{a} = -⟨∂̃_a f_1, u_2⟩`. -/
def idxH2_63 (a : Axis3D) : Fin 63 :=
  ⟨50 + a.toIdx.val, by
    have h2 := a.toIdx.isLt
    omega⟩

/-- `53`: overlap `c3 = ⟨f_1, u_3⟩`. -/
def idxC3_63 : Fin 63 := ⟨53, by decide⟩

/-- `54..59`: coordinate overlaps `r3_{i}_{a} = ⟨X_a f_i, u_3⟩`. -/
def idxR3_63 (i : ModeIdx) (a : Axis3D) : Fin 63 :=
  ⟨54 + 3 * i.val + a.toIdx.val, by
    have h1 := i.isLt
    have h2 := a.toIdx.isLt
    omega⟩

/-- `60..62`: normalized derivative overlaps `h3_{a} = -⟨∂̃_a f_1, u_3⟩`. -/
def idxH3_63 (a : Axis3D) : Fin 63 :=
  ⟨60 + a.toIdx.val, by
    have h2 := a.toIdx.isLt
    omega⟩

lemma idxX1_63_symm (i j : ModeIdx) (a : Axis3D) : idxX1_63 i j a = idxX1_63 j i a := by
  simp [idxX1_63, modePairIdx3D_symm]

lemma idxX2_63_symm (i j : ModeIdx) (a b : Axis3D) :
    idxX2_63 i j a b = idxX2_63 j i b a := by
  simp [idxX2_63, modePairIdx3D_symm, symAxisPairIdx3D_symm]

lemma idxX2_63_axis_symm (i j : ModeIdx) (a b : Axis3D) :
    idxX2_63 i j a b = idxX2_63 i j b a := by
  simp [idxX2_63, symAxisPairIdx3D_symm]

lemma idxG_63_symm (i j : ModeIdx) (s : Fin 5) : idxG_63 i j s = idxG_63 j i s := by
  simp [idxG_63, modePairIdx3D_symm]

/-! ### Core affine forms, 16-slot Gram matrix, 4×4 mixed block, 3×3 gradient block -/

def massForm63 {F : Type} [Field F] (i j : ModeIdx) : SparseForm63 F :=
  if i = j then SparseForm63.ofConst 1 else SparseForm63.ofVar idxM63

lemma massForm63_symm {F : Type} [Field F] (i j : ModeIdx) :
    massForm63 (F := F) i j = massForm63 j i := by
  unfold massForm63
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

/-- 3D gradient inner-product form `⟨∂̃_a f_i, ∂̃_b f_j⟩` with `zz` eliminated by the 3D trace
relation `g_{ij}^{zz} = traceFactor(β, i, j) * M_{ij} - g_{ij}^{xx} - g_{ij}^{yy}`. -/
def derivForm63 {F : Type} [Field F] (beta : ℚ) (i j : ModeIdx) (a b : Axis3D) :
    SparseForm63 F :=
  match symAxisPair5_3D a b with
  | some s => SparseForm63.ofVar (idxG_63 i j s)
  | none =>
    SparseForm63.sub
      (SparseForm63.sub
        (SparseForm63.smul ((traceFactor beta i j : ℚ) : F) (massForm63 i j))
        (SparseForm63.ofVar (idxG_63 i j ⟨0, by decide⟩)))
      (SparseForm63.ofVar (idxG_63 i j ⟨3, by decide⟩))

lemma traceFactor_symm3D (beta : ℚ) (i j : ModeIdx) :
    traceFactor beta i j = traceFactor beta j i := by
  fin_cases i <;> fin_cases j <;> simp [traceFactor, mul_comm, add_comm]

lemma derivForm63_symm {F : Type} [Field F] (beta : ℚ) (i j : ModeIdx) (a b : Axis3D) :
    derivForm63 (F := F) beta i j a b = derivForm63 beta j i b a := by
  unfold derivForm63
  rw [symAxisPair5_3D_symm a b]
  cases symAxisPair5_3D b a with
  | some s => simp [idxG_63_symm]
  | none => simp [traceFactor_symm3D, massForm63_symm, idxG_63_symm]

/-- The 16 Gram slots `(F0, F1, P0x, P0y, P0z, P1x, P1y, P1z, Q0x, Q0y, Q0z, Q1x, Q1y, Q1z, U2, U3)`. -/
inductive GramSlot3D
  | F : ModeIdx → GramSlot3D
  | P : ModeIdx → Axis3D → GramSlot3D
  | Q : ModeIdx → Axis3D → GramSlot3D
  | U2 : GramSlot3D
  | U3 : GramSlot3D
  deriving DecidableEq, Repr

def decodeGramSlot3D (r : Fin 16) : GramSlot3D :=
  match r.val with
  | 0 => .F ⟨0, by decide⟩
  | 1 => .F ⟨1, by decide⟩
  | 2 => .P ⟨0, by decide⟩ .xAxis
  | 3 => .P ⟨0, by decide⟩ .yAxis
  | 4 => .P ⟨0, by decide⟩ .zAxis
  | 5 => .P ⟨1, by decide⟩ .xAxis
  | 6 => .P ⟨1, by decide⟩ .yAxis
  | 7 => .P ⟨1, by decide⟩ .zAxis
  | 8 => .Q ⟨0, by decide⟩ .xAxis
  | 9 => .Q ⟨0, by decide⟩ .yAxis
  | 10 => .Q ⟨0, by decide⟩ .zAxis
  | 11 => .Q ⟨1, by decide⟩ .xAxis
  | 12 => .Q ⟨1, by decide⟩ .yAxis
  | 13 => .Q ⟨1, by decide⟩ .zAxis
  | 14 => .U2
  | _ => .U3

def gramSlotForm63 {F : Type} [Field F] (beta : ℚ) (x y : F) :
    GramSlot3D → GramSlot3D → SparseForm63 F
  | .F i, .F j => massForm63 i j
  | .F i, .P j a | .P j a, .F i => SparseForm63.ofVar (idxX1_63 i j a)
  | .F _, .Q _ _ | .Q _ _, .F _ => SparseForm63.zero
  | .F i, .U2 | .U2, .F i => if i.val = 0 then SparseForm63.zero else SparseForm63.ofVar idxC2_63
  | .F i, .U3 | .U3, .F i => if i.val = 0 then SparseForm63.zero else SparseForm63.ofVar idxC3_63
  | .P i a, .P j b => SparseForm63.ofVar (idxX2_63 i j a b)
  | .P i a, .Q j b | .Q j b, .P i a =>
      if a = b then
        let coeff : ℚ := -modeExp beta j / (modeExp beta i + modeExp beta j)
        SparseForm63.smul (coeff : F) (massForm63 i j)
      else
        SparseForm63.zero
  | .P i a, .U2 | .U2, .P i a => SparseForm63.ofVar (idxR2_63 i a)
  | .P i a, .U3 | .U3, .P i a => SparseForm63.ofVar (idxR3_63 i a)
  | .Q i a, .Q j b => derivForm63 beta i j a b
  | .Q i a, .U2 | .U2, .Q i a =>
      if i.val = 0 then
        SparseForm63.smul ((1 - x) / 2) (SparseForm63.ofVar (idxR2_63 ⟨0, by decide⟩ a))
      else
        SparseForm63.smul (-1) (SparseForm63.ofVar (idxH2_63 a))
  | .Q i a, .U3 | .U3, .Q i a =>
      if i.val = 0 then
        SparseForm63.smul ((1 - y) / 2) (SparseForm63.ofVar (idxR3_63 ⟨0, by decide⟩ a))
      else
        SparseForm63.smul (-1) (SparseForm63.ofVar (idxH3_63 a))
  | .U2, .U2 => SparseForm63.ofConst 1
  | .U3, .U3 => SparseForm63.ofConst 1
  | .U2, .U3 | .U3, .U2 => SparseForm63.zero

def gram16Entry3D {F : Type} [Field F] (beta : ℚ) (x y : F) (r s : Fin 16) : SparseForm63 F :=
  gramSlotForm63 beta x y (decodeGramSlot3D r) (decodeGramSlot3D s)

def decodeMixed4Slot3D (r : Fin 4) : Option Axis3D :=
  match r.val with
  | 0 => none
  | 1 => some .xAxis
  | 2 => some .yAxis
  | _ => some .zAxis

def mixed4Entry3D {F : Type} [Field F] (r s : Fin 4) : SparseForm63 F :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  match decodeMixed4Slot3D r, decodeMixed4Slot3D s with
  | none, none => SparseForm63.ofVar idxM63
  | none, some a => SparseForm63.ofVar (idxX1_63 m0 m1 a)
  | some a, none => SparseForm63.ofVar (idxX1_63 m0 m1 a)
  | some a, some b => SparseForm63.ofVar (idxX2_63 m0 m1 a b)

def grad3Entry3D {F : Type} [Field F] (beta : ℚ) (r s : Fin 3) : SparseForm63 F :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  derivForm63 beta m0 m1 (Axis3D.ofIdx r) (Axis3D.ofIdx s)

def chordForm63 {F : Type} [Field F] (lo hi : ℚ) (form : SparseForm63 F) : SparseForm63 F :=
  SparseForm63.sub
    (SparseForm63.smul (((lo + hi : ℚ) : F)) form)
    (SparseForm63.ofConst (((lo * hi : ℚ) : F)))

def shiftedEnergyForm63 {F : Type} [Field F] (beta : ℚ) (w : ℚ × ℚ) (ax : Axis3D) (shift : F) :
    SparseForm63 F :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  let term (i j : ModeIdx) (mult : ℚ) : SparseForm63 F :=
    let wi := if i.val = 0 then w.1 else w.2
    let wj := if j.val = 0 then w.1 else w.2
    let weight : F := (((wi * wj * mult : ℚ) : F))
    let fac : ℚ := traceFactor beta i j
    let cst : ℚ := 2 * fac / (modeExp beta i + modeExp beta j)
    SparseForm63.smul weight
      (SparseForm63.add
        (SparseForm63.smul (((fac : ℚ) : F) - shift) (SparseForm63.ofVar (idxX2_63 i j ax ax)))
        (SparseForm63.smul ((cst : ℚ) : F) (massForm63 i j)))
  SparseForm63.add (SparseForm63.add (term m0 m0 1) (term m0 m1 2)) (term m1 m1 1)

/-- Full 63-moment 3D QR-flag system forms (`16×16` Gram, `4×4` mixed, `3×3` gradient,
`6` QR-flag equations, `10` Rayleigh–Ritz / box inequalities). -/
structure Full3DSystemForms (F : Type) where
  gram16 : Fin 16 → Fin 16 → SparseForm63 F
  mixed4 : Fin 4 → Fin 4 → SparseForm63 F
  grad3 : Fin 3 → Fin 3 → SparseForm63 F
  equations : Fin 6 → SparseForm63 F
  inequalities : List (SparseForm63 F)

/-- Build $\mathcal{S}_{3\mathrm{D}}^{\mathrm{full}}(x, y, w; C)$ at weights `alZ, alY, alX : ℚ × ℚ`. -/
def buildFull3DSystem {F : Type} [Field F]
    (beta : ℚ) (alZ alY alX : ℚ × ℚ) (x y w : F) (C : CubeCell3D) :
    Full3DSystemForms F :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  let mForm : SparseForm63 F := SparseForm63.ofVar idxM63
  let c2Form : SparseForm63 F := SparseForm63.ofVar idxC2_63
  let c3Form : SparseForm63 F := SparseForm63.ofVar idxC3_63
  let overlapU1 (al : ℚ × ℚ) (ax : Axis3D) : SparseForm63 F :=
    SparseForm63.add
      (SparseForm63.smul ((al.1 : ℚ) : F) (SparseForm63.ofVar (idxX1_63 m0 m0 ax)))
      (SparseForm63.smul ((al.2 : ℚ) : F) (SparseForm63.ofVar (idxX1_63 m0 m1 ax)))
  let overlapU2 (al : ℚ × ℚ) (ax : Axis3D) : SparseForm63 F :=
    SparseForm63.add
      (SparseForm63.smul ((al.1 : ℚ) : F) (SparseForm63.ofVar (idxR2_63 m0 ax)))
      (SparseForm63.smul ((al.2 : ℚ) : F) (SparseForm63.ofVar (idxR2_63 m1 ax)))
  let overlapU3 (al : ℚ × ℚ) (ax : Axis3D) : SparseForm63 F :=
    SparseForm63.add
      (SparseForm63.smul ((al.1 : ℚ) : F) (SparseForm63.ofVar (idxR3_63 m0 ax)))
      (SparseForm63.smul ((al.2 : ℚ) : F) (SparseForm63.ofVar (idxR3_63 m1 ax)))
  let eq0 := overlapU1 alZ .zAxis
  let eq1 := overlapU2 alZ .zAxis
  let eq2 := overlapU3 alZ .zAxis
  let eq3 := overlapU1 alY .yAxis
  let eq4 := overlapU2 alY .yAxis
  let eq5 := overlapU1 alX .xAxis
  let ineqZ := shiftedEnergyForm63 beta alZ .zAxis w
  let ineqY := shiftedEnergyForm63 beta alY .yAxis y
  let ineqX := shiftedEnergyForm63 beta alX .xAxis x
  let ineqW :=
    SparseForm63.add
      (SparseForm63.add
        (SparseForm63.add
          (SparseForm63.smul (w - 1) (chordForm63 C.mLo C.mHi mForm))
          (SparseForm63.smul (w - x) (chordForm63 C.c2Lo C.c2Hi c2Form)))
        (SparseForm63.smul (w - y) (chordForm63 C.c3Lo C.c3Hi c3Form)))
      (SparseForm63.ofConst (((traceFactor beta m1 m1 : ℚ) : F) - w))
  let ineqMlo := SparseForm63.sub mForm (SparseForm63.ofConst ((C.mLo : ℚ) : F))
  let ineqMhi := SparseForm63.sub (SparseForm63.ofConst ((C.mHi : ℚ) : F)) mForm
  let ineqC2lo := SparseForm63.sub c2Form (SparseForm63.ofConst ((C.c2Lo : ℚ) : F))
  let ineqC2hi := SparseForm63.sub (SparseForm63.ofConst ((C.c2Hi : ℚ) : F)) c2Form
  let ineqC3lo := SparseForm63.sub c3Form (SparseForm63.ofConst ((C.c3Lo : ℚ) : F))
  let ineqC3hi := SparseForm63.sub (SparseForm63.ofConst ((C.c3Hi : ℚ) : F)) c3Form
  { gram16 := gram16Entry3D beta x y
    mixed4 := mixed4Entry3D
    grad3 := grad3Entry3D beta
    equations := fun l =>
      match l.val with
      | 0 => eq0
      | 1 => eq1
      | 2 => eq2
      | 3 => eq3
      | 4 => eq4
      | _ => eq5
    inequalities :=
      [ineqZ, ineqY, ineqX, ineqW, ineqMlo, ineqMhi, ineqC2lo, ineqC2hi, ineqC3lo, ineqC3hi] }

/-- Real satisfaction of the 63-moment 3D QR-flag relaxation $\mathcal{S}_{3\mathrm{D}}^{\mathrm{full}}(x, y, w; C)$. -/
def SatisfiesFull3DSystem
    (beta : ℚ) (alZ alY alX : ℚ × ℚ) (x y w : ℝ) (C : CubeCell3D) (v : Fin 63 → ℝ) : Prop :=
  let sys := buildFull3DSystem (F := ℝ) beta alZ alY alX x y w C
  IsPSDMatrix 16 (fun r s => (sys.gram16 r s).eval v) ∧
  IsPSDMatrix 4 (fun r s => (sys.mixed4 r s).eval v) ∧
  IsPSDMatrix 3 (fun r s => (sys.grad3 r s).eval v) ∧
  (∀ l : Fin 6, (sys.equations l).eval v = 0) ∧
  (∀ form ∈ sys.inequalities, 0 ≤ form.eval v)

end TruthMines.ThreeDimDirichletEigenvalueRatios
