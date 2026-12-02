import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis

/-!
# Core Definitions for Odd-Characteristic `PGL(2, q)`-Invariant Near-MDS Codes

This module defines the projective line `PG(1, F)`, the Möbius action of `GL(2, F)` and
`PGL(2, F)`, monomial `PGL(2, F)`-actions inducing the natural action on `PG(1, F)`, twisted
homogeneous-function actions `M_d`, coding-theoretic and `t`-design predicates, diagonal-rescaling
and monomial equivalence, the canonical `[10, 6]` code over `𝔽_9`, and the base-`p` digit partial
order `DigitLe`.
-/

set_option autoImplicit false

namespace OddNearMdsPglCodes

open scoped BigOperators MatrixGroups

/-- The projective line `PG(1, F)`, with `none` representing `∞` and `some t` representing `t`. -/
abbrev ProjLine (F : Type*) := Option F

/-- The general linear group `GL(2, F)`. -/
abbrev GLTwo (F : Type*) [Field F] := Matrix.GeneralLinearGroup (Fin 2) F

/-- The projective general linear group `PGL(2, F) = GL(2, F) / Z(GL(2, F))`. -/
abbrev PGLTwo (F : Type*) [Field F] := Matrix.ProjGenLinGroup (Fin 2) F

/-- Base-`base` digitwise order: every base-`base` digit of `low` is at most that of `high`. -/
def DigitLe (base low high : ℕ) : Prop :=
  ∀ idx : ℕ, (low / base ^ idx) % base ≤ (high / base ^ idx) % base

section HomogeneousCoords

variable {F : Type*} [Field F]

/-- Projectivize a pair `(u, v)` to `PG(1, F)`: `(u, 0) ↦ ∞`, `(u, v) ↦ u / v` for `v ≠ 0`. -/
noncomputable def projOfVec (u v : F) : ProjLine F := by
  classical
  exact if v = 0 then none else some (u / v)

/-- Canonical homogeneous lift of a point of `PG(1, F)` to `F^2 \ {0}`. -/
def vecOfProj : ProjLine F → (Fin 2 → F)
  | none => ![1, 0]
  | some t => ![t, 1]

/-- Canonical nonzero scaling coordinate of a vector in `F^2 \ {0}`. -/
noncomputable def scaleOfVec (vec : Fin 2 → F) : F := by
  classical
  exact if vec 1 = 0 then vec 0 else vec 1

lemma vecOfProj_ne_zero (pt : ProjLine F) : vecOfProj pt ≠ 0 := by
  cases pt with
  | none =>
      intro hzero
      have hfst := congr_fun hzero 0
      simp [vecOfProj] at hfst
  | some t =>
      intro hzero
      have hsnd := congr_fun hzero 1
      simp [vecOfProj] at hsnd

lemma scaleOfVec_ne_zero_of_ne_zero {vec : Fin 2 → F} (hne : vec ≠ 0) :
    scaleOfVec vec ≠ 0 := by
  classical
  unfold scaleOfVec
  split_ifs with hsnd
  · intro hfst
    apply hne
    ext idx
    fin_cases idx
    · simpa using hfst
    · simpa using hsnd
  · exact hsnd

@[simp]
lemma scaleOfVec_vecOfProj (pt : ProjLine F) : scaleOfVec (vecOfProj pt) = 1 := by
  classical
  cases pt <;> simp [scaleOfVec, vecOfProj]

lemma scaleOfVec_smul {scalar : F} (hscalar : scalar ≠ 0) (vec : Fin 2 → F) :
    scaleOfVec (scalar • vec) = scalar * scaleOfVec vec := by
  classical
  unfold scaleOfVec
  by_cases hsnd : vec 1 = 0
  · simp [hsnd]
  · have hmul : scalar * vec 1 ≠ 0 := mul_ne_zero hscalar hsnd
    simp [hsnd, hmul]

lemma projOfVec_smul {scalar : F} (hscalar : scalar ≠ 0) (u v : F) :
    projOfVec (scalar * u) (scalar * v) = projOfVec u v := by
  classical
  unfold projOfVec
  by_cases hv : v = 0
  · simp [hv]
  · have hmul : scalar * v ≠ 0 := mul_ne_zero hscalar hv
    simp [hv, hmul, mul_div_mul_left _ _ hscalar]

lemma vec_eq_scaleOfVec_smul_vecOfProj (vec : Fin 2 → F) :
    vec = scaleOfVec vec • vecOfProj (projOfVec (vec 0) (vec 1)) := by
  classical
  unfold scaleOfVec projOfVec
  by_cases hsnd : vec 1 = 0
  · simp only [hsnd, ↓reduceIte, vecOfProj]
    ext idx
    fin_cases idx
    · simp
    · simp [hsnd]
  · simp only [hsnd, ↓reduceIte, vecOfProj]
    ext idx
    fin_cases idx
    · simp [mul_div_cancel₀ _ hsnd]
    · simp

/-- Natural Möbius action of `GL(2, F)` on `PG(1, F)`. -/
noncomputable def mobiusAct (mat : GLTwo F) (pt : ProjLine F) : ProjLine F :=
  let img := mat.val.mulVec (vecOfProj pt)
  projOfVec (img 0) (img 1)

/-- Cocycle factor satisfying
`mat.val.mulVec (vecOfProj pt) = cocycleVal mat pt • vecOfProj (mobiusAct mat pt)`. -/
noncomputable def cocycleVal (mat : GLTwo F) (pt : ProjLine F) : F :=
  scaleOfVec (mat.val.mulVec (vecOfProj pt))

lemma mulVec_vecOfProj_ne_zero (mat : GLTwo F) (pt : ProjLine F) :
    mat.val.mulVec (vecOfProj pt) ≠ 0 := by
  intro hzero
  have hinv := congr_arg (mat⁻¹.val.mulVec) hzero
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact vecOfProj_ne_zero pt hinv

lemma cocycleVal_ne_zero (mat : GLTwo F) (pt : ProjLine F) : cocycleVal mat pt ≠ 0 :=
  scaleOfVec_ne_zero_of_ne_zero (mulVec_vecOfProj_ne_zero mat pt)

lemma mulVec_vecOfProj_eq (mat : GLTwo F) (pt : ProjLine F) :
    mat.val.mulVec (vecOfProj pt) = cocycleVal mat pt • vecOfProj (mobiusAct mat pt) :=
  vec_eq_scaleOfVec_smul_vecOfProj (mat.val.mulVec (vecOfProj pt))

@[simp]
lemma mobiusAct_one (pt : ProjLine F) : mobiusAct (1 : GLTwo F) pt = pt := by
  classical
  cases pt <;> simp [mobiusAct, vecOfProj, projOfVec]

@[simp]
lemma cocycleVal_one (pt : ProjLine F) : cocycleVal (1 : GLTwo F) pt = 1 := by
  simp [cocycleVal]

lemma mobiusAct_mul (matLeft matRight : GLTwo F) (pt : ProjLine F) :
    mobiusAct (matLeft * matRight) pt = mobiusAct matLeft (mobiusAct matRight pt) := by
  conv_lhs => unfold mobiusAct
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, mulVec_vecOfProj_eq matRight pt,
    Matrix.mulVec_smul]
  exact projOfVec_smul (cocycleVal_ne_zero matRight pt)
    ((matLeft.val.mulVec (vecOfProj (mobiusAct matRight pt))) 0)
    ((matLeft.val.mulVec (vecOfProj (mobiusAct matRight pt))) 1)

lemma cocycleVal_mul (matLeft matRight : GLTwo F) (pt : ProjLine F) :
    cocycleVal (matLeft * matRight) pt =
      cocycleVal matRight pt * cocycleVal matLeft (mobiusAct matRight pt) := by
  conv_lhs => unfold cocycleVal
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, mulVec_vecOfProj_eq matRight pt,
    Matrix.mulVec_smul, scaleOfVec_smul (cocycleVal_ne_zero matRight pt)]
  rfl

@[simp]
lemma mobiusAct_scalar (unit : Fˣ) (pt : ProjLine F) :
    mobiusAct (Matrix.GeneralLinearGroup.scalar (Fin 2) unit) pt = pt := by
  conv_lhs => unfold mobiusAct
  have hmul : (Matrix.GeneralLinearGroup.scalar (Fin 2) unit).val.mulVec (vecOfProj pt) =
      (unit : F) • vecOfProj pt := by
    ext idx
    fin_cases idx <;> simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.mulVec, dotProduct]
  rw [hmul]
  have hproj := projOfVec_smul unit.ne_zero (vecOfProj pt 0) (vecOfProj pt 1)
  exact hproj.trans (by simpa [mobiusAct] using mobiusAct_one pt)

@[simp]
lemma cocycleVal_scalar (unit : Fˣ) (pt : ProjLine F) :
    cocycleVal (Matrix.GeneralLinearGroup.scalar (Fin 2) unit) pt = (unit : F) := by
  unfold cocycleVal
  have hmul : (Matrix.GeneralLinearGroup.scalar (Fin 2) unit).val.mulVec (vecOfProj pt) =
      (unit : F) • vecOfProj pt := by
    ext idx
    fin_cases idx <;> simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.mulVec, dotProduct]
  rw [hmul, scaleOfVec_smul unit.ne_zero, scaleOfVec_vecOfProj, mul_one]

/-- Möbius action of `GL(2, F)` as a group homomorphism into permutations of `PG(1, F)`. -/
noncomputable def mobiusPermHom : GLTwo F →* Equiv.Perm (ProjLine F) where
  toFun mat :=
    { toFun := mobiusAct mat
      invFun := mobiusAct mat⁻¹
      left_inv := fun pt => by rw [← mobiusAct_mul, inv_mul_cancel, mobiusAct_one]
      right_inv := fun pt => by rw [← mobiusAct_mul, mul_inv_cancel, mobiusAct_one] }
  map_one' := Equiv.ext fun pt => mobiusAct_one pt
  map_mul' matLeft matRight := Equiv.ext fun pt => mobiusAct_mul matLeft matRight pt

/-- Möbius action of `PGL(2, F)` as a group homomorphism into permutations of `PG(1, F)`. -/
noncomputable def pglMobiusHom : PGLTwo F →* Equiv.Perm (ProjLine F) :=
  Matrix.ProjGenLinGroup.lift mobiusPermHom <|
    MonoidHom.ext fun unit => Equiv.ext fun pt => mobiusAct_scalar unit pt

/-- Natural Möbius action of `PGL(2, F)` on `PG(1, F)`. -/
noncomputable def pglMobiusAct (elem : PGLTwo F) (pt : ProjLine F) : ProjLine F :=
  pglMobiusHom elem pt

@[simp]
lemma pglMobiusAct_mk (mat : GLTwo F) (pt : ProjLine F) :
    pglMobiusAct (Matrix.ProjGenLinGroup.mk mat) pt = mobiusAct mat pt := rfl

@[simp]
lemma pglMobiusAct_one (pt : ProjLine F) : pglMobiusAct (1 : PGLTwo F) pt = pt := by
  simp [pglMobiusAct]

lemma pglMobiusAct_mul (elemLeft elemRight : PGLTwo F) (pt : ProjLine F) :
    pglMobiusAct (elemLeft * elemRight) pt = pglMobiusAct elemLeft (pglMobiusAct elemRight pt) := by
  simp [pglMobiusAct, map_mul]

@[simp]
lemma pglMobiusAct_inv_mul (elem : PGLTwo F) (pt : ProjLine F) :
    pglMobiusAct elem⁻¹ (pglMobiusAct elem pt) = pt := by
  rw [← pglMobiusAct_mul, inv_mul_cancel, pglMobiusAct_one]

@[simp]
lemma pglMobiusAct_mul_inv (elem : PGLTwo F) (pt : ProjLine F) :
    pglMobiusAct elem (pglMobiusAct elem⁻¹ pt) = pt := by
  rw [← pglMobiusAct_mul, mul_inv_cancel, pglMobiusAct_one]

end HomogeneousCoords

section StandardGenerators

variable {F : Type*} [Field F]

/-- Diagonal matrix `[[alpha, 0], [0, 1]]` in `GL(2, F)`. -/
def diagMat (alpha : Fˣ) : GLTwo F where
  val := !![(alpha : F), 0; 0, 1]
  inv := !![((alpha⁻¹ : Fˣ) : F), 0; 0, 1]
  val_inv := by
    ext row col
    fin_cases row <;> fin_cases col <;> simp [Matrix.mul_apply]
  inv_val := by
    ext row col
    fin_cases row <;> fin_cases col <;> simp [Matrix.mul_apply]

/-- Upper-triangular translation matrix `[[1, shift], [0, 1]]` in `GL(2, F)`. -/
def transMat (shift : F) : GLTwo F where
  val := !![1, shift; 0, 1]
  inv := !![1, -shift; 0, 1]
  val_inv := by
    ext row col
    fin_cases row <;> fin_cases col <;> simp [Matrix.mul_apply]
  inv_val := by
    ext row col
    fin_cases row <;> fin_cases col <;> simp [Matrix.mul_apply]

/-- Involution matrix `[[0, 1], [1, 0]]` in `GL(2, F)`. -/
def swapMat (F : Type*) [Field F] : GLTwo F where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by
    ext row col
    fin_cases row <;> fin_cases col <;> simp [Matrix.mul_apply]
  inv_val := by
    ext row col
    fin_cases row <;> fin_cases col <;> simp [Matrix.mul_apply]

@[simp]
lemma diagMat_one : diagMat (1 : Fˣ) = 1 := by
  ext row col
  fin_cases row <;> fin_cases col <;> simp [diagMat]

lemma diagMat_mul (alpha beta : Fˣ) : diagMat (alpha * beta) = diagMat alpha * diagMat beta := by
  ext row col
  fin_cases row <;> fin_cases col <;> simp [diagMat, Matrix.mul_apply]

lemma diagMat_inv (alpha : Fˣ) : (diagMat alpha)⁻¹ = diagMat alpha⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← diagMat_mul, mul_inv_cancel, diagMat_one]

@[simp]
lemma det_diagMat (alpha : Fˣ) : (diagMat alpha).det = alpha := by
  ext
  simp [diagMat, Matrix.det_fin_two]

@[simp]
lemma transMat_zero : transMat (0 : F) = 1 := by
  ext row col
  fin_cases row <;> fin_cases col <;> simp [transMat]

lemma transMat_add (shiftLeft shiftRight : F) :
    transMat (shiftLeft + shiftRight) = transMat shiftLeft * transMat shiftRight := by
  ext row col
  fin_cases row <;> fin_cases col <;> simp [transMat, Matrix.mul_apply, add_comm]

lemma transMat_inv (shift : F) : (transMat shift)⁻¹ = transMat (-shift) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← transMat_add, add_neg_cancel, transMat_zero]

@[simp]
lemma det_transMat (shift : F) : (transMat shift).det = 1 := by
  ext
  simp [transMat, Matrix.det_fin_two]

@[simp]
lemma swapMat_inv : (swapMat F)⁻¹ = swapMat F := by
  ext row col
  fin_cases row <;> fin_cases col <;> rfl

@[simp]
lemma swapMat_mul_self : swapMat F * swapMat F = 1 := by
  ext row col
  fin_cases row <;> fin_cases col <;> simp [swapMat, Matrix.mul_apply]

@[simp]
lemma det_swapMat : ((swapMat F).det : F) = -1 := by
  simp [swapMat, Matrix.det_fin_two]

lemma diagMat_transMat_commutator (alpha : Fˣ) (shift : F) :
    diagMat alpha * transMat shift * (diagMat alpha)⁻¹ * (transMat shift)⁻¹ =
      transMat (((alpha : F) - 1) * shift) := by
  rw [diagMat_inv, transMat_inv]
  ext row col
  fin_cases row <;> fin_cases col <;>
    (simp [diagMat, transMat, Matrix.mul_apply]; try ring)

@[simp]
lemma mobiusAct_diagMat_none (alpha : Fˣ) : mobiusAct (diagMat alpha) none = none := by
  classical
  simp [mobiusAct, diagMat, vecOfProj, projOfVec, Matrix.mulVec, dotProduct]

@[simp]
lemma mobiusAct_diagMat_some (alpha : Fˣ) (elem : F) :
    mobiusAct (diagMat alpha) (some elem) = some ((alpha : F) * elem) := by
  classical
  simp [mobiusAct, diagMat, vecOfProj, projOfVec, Matrix.mulVec, dotProduct]

@[simp]
lemma cocycleVal_diagMat_none (alpha : Fˣ) :
    cocycleVal (diagMat alpha) none = (alpha : F) := by
  classical
  simp [cocycleVal, diagMat, vecOfProj, scaleOfVec, Matrix.mulVec, dotProduct]

@[simp]
lemma cocycleVal_diagMat_some (alpha : Fˣ) (elem : F) :
    cocycleVal (diagMat alpha) (some elem) = 1 := by
  classical
  simp [cocycleVal, diagMat, vecOfProj, scaleOfVec, Matrix.mulVec, dotProduct]

@[simp]
lemma mobiusAct_transMat_none (shift : F) : mobiusAct (transMat shift) none = none := by
  classical
  simp [mobiusAct, transMat, vecOfProj, projOfVec, Matrix.mulVec, dotProduct]

@[simp]
lemma mobiusAct_transMat_some (shift elem : F) :
    mobiusAct (transMat shift) (some elem) = some (elem + shift) := by
  classical
  simp [mobiusAct, transMat, vecOfProj, projOfVec, Matrix.mulVec, dotProduct]

@[simp]
lemma cocycleVal_transMat_none (shift : F) : cocycleVal (transMat shift) none = 1 := by
  classical
  simp [cocycleVal, transMat, vecOfProj, scaleOfVec, Matrix.mulVec, dotProduct]

@[simp]
lemma cocycleVal_transMat_some (shift elem : F) :
    cocycleVal (transMat shift) (some elem) = 1 := by
  classical
  simp [cocycleVal, transMat, vecOfProj, scaleOfVec, Matrix.mulVec, dotProduct]

@[simp]
lemma mobiusAct_swapMat_none : mobiusAct (swapMat F) none = some 0 := by
  classical
  simp [mobiusAct, swapMat, vecOfProj, projOfVec, Matrix.mulVec, dotProduct]

@[simp]
lemma mobiusAct_swapMat_some_zero : mobiusAct (swapMat F) (some 0) = none := by
  classical
  simp [mobiusAct, swapMat, vecOfProj, projOfVec, Matrix.mulVec, dotProduct]

lemma mobiusAct_swapMat_some_ne_zero {elem : F} (hne : elem ≠ 0) :
    mobiusAct (swapMat F) (some elem) = some elem⁻¹ := by
  classical
  simp [mobiusAct, swapMat, vecOfProj, projOfVec, Matrix.mulVec, dotProduct, hne]

@[simp]
lemma cocycleVal_swapMat_none : cocycleVal (swapMat F) none = 1 := by
  classical
  simp [cocycleVal, swapMat, vecOfProj, scaleOfVec, Matrix.mulVec, dotProduct]

@[simp]
lemma cocycleVal_swapMat_some_zero : cocycleVal (swapMat F) (some 0) = 1 := by
  classical
  simp [cocycleVal, swapMat, vecOfProj, scaleOfVec, Matrix.mulVec, dotProduct]

lemma cocycleVal_swapMat_some_ne_zero {elem : F} (hne : elem ≠ 0) :
    cocycleVal (swapMat F) (some elem) = elem := by
  classical
  simp [cocycleVal, swapMat, vecOfProj, scaleOfVec, Matrix.mulVec, dotProduct, hne]

/-- Standard element of `GL(2, F)` mapping `∞` to `pt`. -/
def glToPoint : ProjLine F → GLTwo F
  | none => 1
  | some elem => transMat elem * swapMat F

@[simp]
lemma mobiusAct_glToPoint_none (pt : ProjLine F) : mobiusAct (glToPoint pt) none = pt := by
  cases pt with
  | none => simp [glToPoint]
  | some elem => simp [glToPoint, mobiusAct_mul]

/-- Bruhat decomposition: every element of `GL(2, F)` is generated by `scalar`, `diagMat`,
`transMat`, and `swapMat`. -/
lemma glTwo_bruhat (mat : GLTwo F) :
    ∃ (unit alpha : Fˣ) (shiftLeft shiftRight : F),
      mat = Matrix.GeneralLinearGroup.scalar (Fin 2) unit * diagMat alpha * transMat shiftLeft ∨
      mat = Matrix.GeneralLinearGroup.scalar (Fin 2) unit * transMat shiftLeft * diagMat alpha *
        swapMat F * transMat shiftRight := by
  by_cases hc : mat.val 1 0 = 0
  · have hdet : mat.val 0 0 * mat.val 1 1 ≠ 0 := by
      have hd := mat.det_ne_zero
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
      exact hd
    have ha : mat.val 0 0 ≠ 0 := left_ne_zero_of_mul hdet
    have hd : mat.val 1 1 ≠ 0 := right_ne_zero_of_mul hdet
    let unit : Fˣ := Units.mk0 (mat.val 1 1) hd
    let alpha : Fˣ := Units.mk0 (mat.val 0 0 / mat.val 1 1) (div_ne_zero ha hd)
    refine ⟨unit, alpha, mat.val 0 1 / mat.val 0 0, 0, Or.inl ?_⟩
    ext row col
    fin_cases row <;> fin_cases col
    · simp [unit, alpha, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        diagMat, transMat, Matrix.mul_apply, mul_div_cancel₀ _ hd]
    · simp [unit, alpha, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        diagMat, transMat, Matrix.mul_apply, mul_div_cancel₀ _ hd, mul_div_cancel₀ _ ha]
    · simp [unit, alpha, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        diagMat, transMat, Matrix.mul_apply, hc]
    · simp [unit, alpha, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        diagMat, transMat, Matrix.mul_apply]
  · have hdet : mat.val 0 0 * mat.val 1 1 - mat.val 0 1 * mat.val 1 0 ≠ 0 := by
      have hd := mat.det_ne_zero
      rwa [Matrix.det_fin_two] at hd
    let unit : Fˣ := Units.mk0 (mat.val 1 0) hc
    let alphaVal : F := (mat.val 0 1 * mat.val 1 0 - mat.val 0 0 * mat.val 1 1) / (mat.val 1 0 ^ 2)
    have halpha : alphaVal ≠ 0 := by
      refine div_ne_zero ?_ (pow_ne_zero 2 hc)
      intro hzero
      apply hdet
      linear_combination -hzero
    let alpha : Fˣ := Units.mk0 alphaVal halpha
    refine ⟨unit, alpha, mat.val 0 0 / mat.val 1 0, mat.val 1 1 / mat.val 1 0, Or.inr ?_⟩
    ext row col
    fin_cases row <;> fin_cases col
    · simp [unit, alpha, alphaVal, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        diagMat, transMat, swapMat, Matrix.mul_apply]
      field_simp [hc]
    · simp [unit, alpha, alphaVal, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        diagMat, transMat, swapMat, Matrix.mul_apply]
      field_simp [hc]
      ring
    · simp [unit, alpha, alphaVal, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        diagMat, transMat, swapMat, Matrix.mul_apply]
    · simp [unit, alpha, alphaVal, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        diagMat, transMat, swapMat, Matrix.mul_apply]
      field_simp [hc]

end StandardGenerators

section ActionsAndMonomials

/-- A monomial representation of `PGL(2, F)` on `ProjLine F → F` inducing its natural Möbius
action on `PG(1, F)` (Section 7.2 of Baek–Kim). -/
structure PglMonomialAction (F : Type*) [Field F] where
  act : PGLTwo F →* ((ProjLine F → F) ≃ₗ[F] (ProjLine F → F))
  monomial : ∀ (elem : PGLTwo F) (pt : ProjLine F),
    ∃ scalar : Fˣ, ∀ vec : ProjLine F → F,
      act elem vec pt = (scalar : F) * vec (pglMobiusAct elem⁻¹ pt)

/-- A linear code `code` is invariant under a `PGL(2, F)` monomial action `action`. -/
def IsPglInvariant {F : Type*} [Field F] (action : PglMonomialAction F)
    (code : Submodule F (ProjLine F → F)) : Prop :=
  ∀ (elem : PGLTwo F) {vec : ProjLine F → F}, vec ∈ code → action.act elem vec ∈ code

/-- Canonical degree-`deg` evaluation of the monomial `t ^ exp` on `PG(1, F)`:
evaluates to `t ^ exp` at `some t`, and to `1` at `∞` iff `exp = deg`. -/
def monomEval {F : Type*} [Field F] (deg exp : ℕ) : ProjLine F → F
  | none => if exp = deg then 1 else 0
  | some elem => elem ^ exp

/-- Twisted degree-`deg`, determinant-weight-`detPow` action of `GL(2, F)` on `ProjLine F → F`. -/
noncomputable def twistedFun {F : Type*} [Field F] (deg detPow : ℕ) (mat : GLTwo F)
    (vec : ProjLine F → F) (pt : ProjLine F) : F :=
  ((mat.det : F) ^ detPow) * (cocycleVal mat⁻¹ pt) ^ deg * vec (mobiusAct mat⁻¹ pt)

lemma twistedFun_one {F : Type*} [Field F] (deg detPow : ℕ) (vec : ProjLine F → F) :
    twistedFun deg detPow (1 : GLTwo F) vec = vec := by
  ext pt
  simp [twistedFun]

lemma twistedFun_mul {F : Type*} [Field F] (deg detPow : ℕ)
    (matLeft matRight : GLTwo F) (vec : ProjLine F → F) :
    twistedFun deg detPow (matLeft * matRight) vec =
      twistedFun deg detPow matLeft (twistedFun deg detPow matRight vec) := by
  ext pt
  unfold twistedFun
  rw [map_mul, Units.val_mul, mul_pow, mul_inv_rev, cocycleVal_mul, mul_pow, mobiusAct_mul]
  ring

/-- The twisted `GL(2, F)` action as a linear equivalence of `ProjLine F → F`. -/
noncomputable def twistedLinearEquiv {F : Type*} [Field F] (deg detPow : ℕ) (mat : GLTwo F) :
    (ProjLine F → F) ≃ₗ[F] (ProjLine F → F) where
  toFun := twistedFun deg detPow mat
  invFun := twistedFun deg detPow mat⁻¹
  map_add' vecLeft vecRight := by
    ext pt
    simp [twistedFun, mul_add]
  map_smul' scalar vec := by
    ext pt
    simp [twistedFun]
    ring
  left_inv vec := by
    rw [← twistedFun_mul, inv_mul_cancel, twistedFun_one]
  right_inv vec := by
    rw [← twistedFun_mul, mul_inv_cancel, twistedFun_one]

/-- The twisted `GL(2, F)` action as a group homomorphism into `GL(ProjLine F → F)`. -/
noncomputable def twistedActionHom {F : Type*} [Field F] (deg detPow : ℕ) :
    GLTwo F →* ((ProjLine F → F) ≃ₗ[F] (ProjLine F → F)) where
  toFun := twistedLinearEquiv deg detPow
  map_one' := by
    ext vec pt
    exact congr_fun (twistedFun_one deg detPow vec) pt
  map_mul' matLeft matRight := by
    ext vec pt
    exact congr_fun (twistedFun_mul deg detPow matLeft matRight vec) pt

lemma twistedActionHom_scalar {F : Type*} [Field F] [Fintype F]
    (deg detPow : ℕ) (hmod : 2 * detPow ≡ deg [MOD Fintype.card F - 1]) (unit : Fˣ) :
    twistedActionHom deg detPow (Matrix.GeneralLinearGroup.scalar (Fin 2) unit) = 1 := by
  classical
  ext vec pt
  change twistedFun deg detPow (Matrix.GeneralLinearGroup.scalar (Fin 2) unit) vec pt = vec pt
  unfold twistedFun
  rw [← map_inv, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
    cocycleVal_scalar, mobiusAct_scalar]
  have hpow : ((unit : F) ^ 2) ^ detPow * ((unit⁻¹ : Fˣ) : F) ^ deg = 1 := by
    have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
    have hunit : unit ^ (2 * detPow) = unit ^ deg := by
      rcases le_total deg (2 * detPow) with hle | hle
      · obtain ⟨quot, hquot⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
        have heq : 2 * detPow = deg + Fintype.card Fˣ * quot := by
          rw [hcard]
          omega
        rw [heq, pow_add, pow_mul unit (Fintype.card Fˣ) quot, pow_card_eq_one, one_pow, mul_one]
      · obtain ⟨quot, hquot⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
        have heq : deg = 2 * detPow + Fintype.card Fˣ * quot := by
          rw [hcard]
          omega
        rw [heq, pow_add, pow_mul unit (Fintype.card Fˣ) quot, pow_card_eq_one, one_pow, mul_one]
    have hval : (unit : F) ^ (2 * detPow) = (unit : F) ^ deg := by
      exact_mod_cast congr_arg Units.val hunit
    rw [← pow_mul, hval, Units.val_inv_eq_inv_val, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ unit.ne_zero)]
  rw [Units.val_pow_eq_pow_val, hpow, one_mul]

/-- The canonical `PGL(2, F)` monomial action of degree `deg` and determinant weight `detPow`,
valid whenever `2 * detPow ≡ deg [MOD q - 1]`. -/
noncomputable def canonicalPglAction {F : Type*} [Field F] [Fintype F]
    (deg detPow : ℕ) (hmod : 2 * detPow ≡ deg [MOD Fintype.card F - 1]) :
    PglMonomialAction F where
  act := Matrix.ProjGenLinGroup.lift (twistedActionHom deg detPow) <|
    MonoidHom.ext fun unit => twistedActionHom_scalar deg detPow hmod unit
  monomial := by
    intro elem pt
    induction elem using Matrix.ProjGenLinGroup.induction_on with
    | mk mat =>
        let coeff : F := ((mat.det : F) ^ detPow) * (cocycleVal mat⁻¹ pt) ^ deg
        have hcoeff : coeff ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ mat.det.ne_zero) (pow_ne_zero _ (cocycleVal_ne_zero mat⁻¹ pt))
        refine ⟨Units.mk0 coeff hcoeff, fun vec => ?_⟩
        change twistedFun deg detPow mat vec pt =
          coeff * vec (pglMobiusAct (Matrix.ProjGenLinGroup.mk mat)⁻¹ pt)
        rw [← map_inv, pglMobiusAct_mk]
        rfl

/-- Canonical `[10, 6]` near-MDS `PGL(2, 9)`-invariant code over any field `F` (used for `|F| = 9`). -/
def canonicalCodeNine (F : Type*) [Field F] : Submodule F (ProjLine F → F) :=
  Submodule.span F
    ({monomEval 4 0, monomEval 4 1, monomEval 4 2,
      monomEval 4 3, monomEval 4 4, monomEval 4 6} : Set (ProjLine F → F))

end ActionsAndMonomials

section CodingAndDesigns

variable {F ι : Type*} [Field F]

/-- Pointwise nonzero diagonal coordinate rescaling on `ι → F`. -/
def diagRescaleMap (scale : ι → Fˣ) : (ι → F) ≃ₗ[F] (ι → F) where
  toFun vec pt := (scale pt : F) * vec pt
  invFun vec pt := ((scale pt)⁻¹ : Fˣ) * vec pt
  map_add' _ _ := by ext pt; simp [mul_add]
  map_smul' _ _ := by ext pt; simp [mul_left_comm]
  left_inv _ := by ext pt; simp
  right_inv _ := by ext pt; simp

/-- Two linear codes on `ι` are equivalent by diagonal coordinate rescaling. -/
def IsDiagRescaleEquiv (codeLeft codeRight : Submodule F (ι → F)) : Prop :=
  ∃ scale : ι → Fˣ, Submodule.map (diagRescaleMap scale).toLinearMap codeLeft = codeRight

/-- Monomial linear equivalence (coordinate permutation combined with diagonal rescaling). -/
def monomialEquivMap (perm : Equiv.Perm ι) (scale : ι → Fˣ) : (ι → F) ≃ₗ[F] (ι → F) where
  toFun vec pt := (scale pt : F) * vec (perm⁻¹ pt)
  invFun vec pt := ((scale (perm pt))⁻¹ : Fˣ) * vec (perm pt)
  map_add' _ _ := by ext pt; simp [mul_add]
  map_smul' _ _ := by ext pt; simp [mul_left_comm]
  left_inv _ := by ext pt; simp
  right_inv _ := by ext pt; simp

/-- Two linear codes on `ι` are monomially equivalent. -/
def IsMonomialEquiv (codeLeft codeRight : Submodule F (ι → F)) : Prop :=
  ∃ (perm : Equiv.Perm ι) (scale : ι → Fˣ),
    Submodule.map (monomialEquivMap perm scale).toLinearMap codeLeft = codeRight

lemma isDiagRescaleEquiv_imp_isMonomialEquiv {codeLeft codeRight : Submodule F (ι → F)}
    (heq : IsDiagRescaleEquiv codeLeft codeRight) :
    IsMonomialEquiv codeLeft codeRight := by
  obtain ⟨scale, hmap⟩ := heq
  exact ⟨1, scale, by simpa [diagRescaleMap, monomialEquivMap] using hmap⟩

lemma isDiagRescaleEquiv_refl (code : Submodule F (ι → F)) :
    IsDiagRescaleEquiv code code := by
  refine ⟨fun _ => 1, ?_⟩
  ext vec
  simp [diagRescaleMap]

lemma isDiagRescaleEquiv_symm {codeLeft codeRight : Submodule F (ι → F)}
    (heq : IsDiagRescaleEquiv codeLeft codeRight) :
    IsDiagRescaleEquiv codeRight codeLeft := by
  obtain ⟨scale, hmap⟩ := heq
  refine ⟨fun pt => (scale pt)⁻¹, ?_⟩
  rw [← hmap, ← Submodule.map_comp]
  have hcomp :
      (diagRescaleMap (fun pt => (scale pt)⁻¹)).toLinearMap.comp
        (diagRescaleMap scale).toLinearMap = LinearMap.id := by
    ext vec pt
    simp [diagRescaleMap]
  rw [hcomp, Submodule.map_id]

lemma isDiagRescaleEquiv_trans {codeLeft codeMid codeRight : Submodule F (ι → F)}
    (hLeft : IsDiagRescaleEquiv codeLeft codeMid)
    (hRight : IsDiagRescaleEquiv codeMid codeRight) :
    IsDiagRescaleEquiv codeLeft codeRight := by
  obtain ⟨scaleLeft, hmapLeft⟩ := hLeft
  obtain ⟨scaleRight, hmapRight⟩ := hRight
  refine ⟨fun pt => scaleRight pt * scaleLeft pt, ?_⟩
  rw [← hmapRight, ← hmapLeft, ← Submodule.map_comp]
  congr 1
  ext vec pt
  simp [diagRescaleMap, mul_assoc]

lemma isDiagRescaleEquiv_finrank {codeLeft codeRight : Submodule F (ι → F)}
    (heq : IsDiagRescaleEquiv codeLeft codeRight) :
    Module.finrank F codeLeft = Module.finrank F codeRight := by
  obtain ⟨scale, hmap⟩ := heq
  rw [← hmap]
  exact ((diagRescaleMap scale).submoduleMap codeLeft).finrank_eq

variable [Fintype ι]

/-- Support of a codeword `vec : ι → F`. -/
noncomputable def codeSupport (vec : ι → F) : Finset ι := by
  classical
  exact Finset.univ.filter (fun pt => vec pt ≠ 0)

/-- Hamming weight of a codeword `vec : ι → F`. -/
noncomputable def hammingWeight (vec : ι → F) : ℕ :=
  (codeSupport vec).card

lemma mem_codeSupport {vec : ι → F} {pt : ι} :
    pt ∈ codeSupport vec ↔ vec pt ≠ 0 := by
  classical
  simp [codeSupport]

lemma hammingWeight_pos_iff {vec : ι → F} :
    0 < hammingWeight vec ↔ vec ≠ 0 := by
  classical
  unfold hammingWeight codeSupport
  rw [Finset.card_pos, Finset.Nonempty]
  constructor
  · rintro ⟨pt, hpt⟩ hzero
    simp [hzero] at hpt
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    ext pt
    specialize hall pt
    simpa using hall

/-- Orthogonal complement (dual code) with respect to the standard dot product. -/
def dualCode (code : Submodule F (ι → F)) : Submodule F (ι → F) where
  carrier := {dualVec | ∀ vec ∈ code, ∑ pt : ι, dualVec pt * vec pt = 0}
  add_mem' {leftVec rightVec} hLeft hRight vec hvec := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hLeft vec hvec, hRight vec hvec, add_zero]
  zero_mem' vec _ := by simp
  smul_mem' scalar dualVec hDual vec hvec := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hDual vec hvec, mul_zero]

lemma mem_dualCode {code : Submodule F (ι → F)} {dualVec : ι → F} :
    dualVec ∈ dualCode code ↔ ∀ vec ∈ code, ∑ pt : ι, dualVec pt * vec pt = 0 := Iff.rfl

/-- Evaluation map from `ι → F` to the linear dual of `code` via the standard dot product. -/
def dotDualMap (code : Submodule F (ι → F)) : (ι → F) →ₗ[F] Module.Dual F code where
  toFun dualVec :=
    { toFun := fun vec => ∑ pt : ι, dualVec pt * vec.val pt
      map_add' := fun vecLeft vecRight => by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun scalar vec => by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        calc
          ∑ pt : ι, dualVec pt * (scalar * vec.val pt)
              = ∑ pt : ι, scalar * (dualVec pt * vec.val pt) := by
                refine Finset.sum_congr rfl fun pt _ => by ring
          _ = scalar * ∑ pt : ι, dualVec pt * vec.val pt := by rw [← Finset.mul_sum] }
  map_add' leftVec rightVec := by
    ext vec
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' scalar dualVec := by
    ext vec
    simp [mul_assoc, ← Finset.mul_sum]

lemma ker_dotDualMap (code : Submodule F (ι → F)) :
    LinearMap.ker (dotDualMap code) = dualCode code := by
  ext dualVec
  simp only [LinearMap.mem_ker, mem_dualCode]
  constructor
  · intro hker vec hvec
    exact congr_fun (congr_arg DFunLike.coe hker) ⟨vec, hvec⟩
  · intro hdual
    ext ⟨vec, hvec⟩
    exact hdual vec hvec

lemma surjective_dotDualMap [DecidableEq ι] (code : Submodule F (ι → F)) :
    Function.Surjective (dotDualMap code) := by
  intro func
  obtain ⟨proj, hproj⟩ := code.exists_isCompl
  let extFunc : Module.Dual F (ι → F) := func.comp (Submodule.projectionOnto code proj hproj)
  refine ⟨fun pt => extFunc (Pi.single pt 1), ?_⟩
  ext ⟨vec, hvec⟩
  have hdecomp : vec = ∑ pt : ι, vec pt • Pi.single pt (1 : F) := by
    ext idx
    simp [Finset.sum_apply, Pi.single_apply]
  have hprojSelf : Submodule.projectionOnto code proj hproj vec = ⟨vec, hvec⟩ :=
    Submodule.projectionOnto_apply_left hproj ⟨vec, hvec⟩
  calc
    dotDualMap code (fun pt => extFunc (Pi.single pt 1)) ⟨vec, hvec⟩
        = ∑ pt : ι, extFunc (Pi.single pt 1) * vec pt := rfl
    _ = ∑ pt : ι, vec pt * extFunc (Pi.single pt 1) := by
          refine Finset.sum_congr rfl fun pt _ => mul_comm _ _
    _ = extFunc (∑ pt : ι, vec pt • Pi.single pt 1) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun pt _ => by simp
    _ = extFunc vec := by rw [← hdecomp]
    _ = func ⟨vec, hvec⟩ := by simp [extFunc, hprojSelf]

/-- Dimension formula `dim(C⊥) + dim(C) = |ι|`. -/
lemma finrank_dualCode_add_finrank (code : Submodule F (ι → F)) :
    Module.finrank F (dualCode code) + Module.finrank F code = Fintype.card ι := by
  classical
  have hrk := LinearMap.finrank_range_add_finrank_ker (dotDualMap code)
  rw [LinearMap.range_eq_top.mpr (surjective_dotDualMap code), finrank_top, ker_dotDualMap,
    Subspace.dual_finrank_eq, Module.finrank_pi_fintype] at hrk
  simpa [add_comm] using hrk

/-- Double dual equals the original code. -/
lemma dualCode_dualCode (code : Submodule F (ι → F)) :
    dualCode (dualCode code) = code := by
  have hle : code ≤ dualCode (dualCode code) := by
    intro vec hvec dualVec hdual
    calc
      ∑ pt : ι, vec pt * dualVec pt = ∑ pt : ι, dualVec pt * vec pt := by
        refine Finset.sum_congr rfl fun pt _ => mul_comm _ _
      _ = 0 := hdual vec hvec
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hfirst := finrank_dualCode_add_finrank code
  have hsecond := finrank_dualCode_add_finrank (dualCode code)
  omega

/-- Minimum Hamming distance of a linear code equals `dist`. -/
def HasMinDist (code : Submodule F (ι → F)) (dist : ℕ) : Prop :=
  (∀ vec ∈ code, vec ≠ 0 → dist ≤ hammingWeight vec) ∧
  (∃ vec ∈ code, vec ≠ 0 ∧ hammingWeight vec = dist)

/-- A linear code is almost MDS (AMDS) if its minimum distance equals `n - k`. -/
def IsAlmostMds (code : Submodule F (ι → F)) : Prop :=
  HasMinDist code (Fintype.card ι - Module.finrank F code)

/-- A linear code is near-MDS (NMDS) if both `code` and `dualCode code` are almost MDS. -/
def IsNearMds (code : Submodule F (ι → F)) : Prop :=
  IsAlmostMds code ∧ IsAlmostMds (dualCode code)

/-- Set of distinct supports of weight-`wt` codewords in `code`. -/
noncomputable def weightShell (code : Submodule F (ι → F)) (wt : ℕ) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter (fun supp => ∃ vec ∈ code, codeSupport vec = supp ∧ supp.card = wt)

/-- Number of blocks in `blocks` containing the subset `sub`. -/
noncomputable def blockCountContaining (blocks : Finset (Finset ι)) (sub : Finset ι) : ℕ := by
  classical
  exact (blocks.filter (fun blk => sub ⊆ blk)).card

omit [Fintype ι] in
lemma blockCountContaining_eq [DecidableEq ι] (blocks : Finset (Finset ι)) (sub : Finset ι) :
    blockCountContaining blocks sub = (blocks.filter (fun blk => sub ⊆ blk)).card := by
  unfold blockCountContaining
  congr 1
  ext blk
  simp

/-- A block family `blocks` of `blockSize`-subsets of `ι` forms a simple `tVal`-design. -/
def IsTDesign (tVal blockSize : ℕ) (blocks : Finset (Finset ι)) : Prop :=
  (∀ blk ∈ blocks, blk.card = blockSize) ∧
  ∃ lam : ℕ, ∀ sub : Finset ι, sub.card = tVal →
    blockCountContaining blocks sub = lam

/-- The complete design of all `blockSize`-subsets of `ι`. -/
def IsCompleteDesign (blockSize : ℕ) (blocks : Finset (Finset ι)) : Prop :=
  blocks = Finset.powersetCard blockSize Finset.univ

/-- A nontrivial simple `tVal`-design: nonempty and not complete. -/
def IsNontrivialTDesign (tVal blockSize : ℕ) (blocks : Finset (Finset ι)) : Prop :=
  IsTDesign tVal blockSize blocks ∧ blocks.Nonempty ∧ ¬ IsCompleteDesign blockSize blocks

lemma codeSupport_diagRescaleMap (scale : ι → Fˣ) (vec : ι → F) :
    codeSupport (diagRescaleMap scale vec) = codeSupport vec := by
  ext pt
  simp [mem_codeSupport, diagRescaleMap, Units.ne_zero]

lemma hammingWeight_diagRescaleMap (scale : ι → Fˣ) (vec : ι → F) :
    hammingWeight (diagRescaleMap scale vec) = hammingWeight vec := by
  simp [hammingWeight, codeSupport_diagRescaleMap]

lemma isDiagRescaleEquiv_weightShell {codeLeft codeRight : Submodule F (ι → F)}
    (heq : IsDiagRescaleEquiv codeLeft codeRight) (wt : ℕ) :
    weightShell codeLeft wt = weightShell codeRight wt := by
  classical
  obtain ⟨scale, hmap⟩ := heq
  ext supp
  simp only [weightShell, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨vec, hvec, hsupp, hcard⟩
    refine ⟨diagRescaleMap scale vec, ?_, ?_, hcard⟩
    · rw [← hmap]
      exact ⟨vec, hvec, rfl⟩
    · rwa [codeSupport_diagRescaleMap]
  · rintro ⟨vec, hvec, hsupp, hcard⟩
    rw [← hmap] at hvec
    obtain ⟨preVec, hpre, rfl⟩ := hvec
    refine ⟨preVec, hpre, ?_, hcard⟩
    simpa [codeSupport_diagRescaleMap] using hsupp

lemma isDiagRescaleEquiv_dualCode {codeLeft codeRight : Submodule F (ι → F)}
    (heq : IsDiagRescaleEquiv codeLeft codeRight) :
    IsDiagRescaleEquiv (dualCode codeLeft) (dualCode codeRight) := by
  obtain ⟨scale, hmap⟩ := heq
  refine ⟨fun pt => (scale pt)⁻¹, ?_⟩
  ext dualVec
  constructor
  · rintro ⟨preDual, hpre, rfl⟩ vec hvec
    rw [← hmap] at hvec
    obtain ⟨preVec, hpreVec, rfl⟩ := hvec
    have hsum :
        ∑ pt : ι, (diagRescaleMap (fun pt => (scale pt)⁻¹)).toLinearMap preDual pt *
          (diagRescaleMap scale).toLinearMap preVec pt =
        ∑ pt : ι, preDual pt * preVec pt := by
      refine Finset.sum_congr rfl fun pt _ => ?_
      change ((scale pt)⁻¹ : Fˣ) * preDual pt * ((scale pt : F) * preVec pt) = preDual pt * preVec pt
      calc
        ((scale pt)⁻¹ : Fˣ) * preDual pt * ((scale pt : F) * preVec pt)
            = (((scale pt)⁻¹ : Fˣ) * (scale pt : F)) * (preDual pt * preVec pt) := by ring
        _ = preDual pt * preVec pt := by simp
    rw [hsum]
    exact hpre preVec hpreVec
  · intro hdual
    refine ⟨diagRescaleMap scale dualVec, ?_, ?_⟩
    · intro preVec hpreVec
      have hmem : diagRescaleMap scale preVec ∈ codeRight := by
        rw [← hmap]
        exact ⟨preVec, hpreVec, rfl⟩
      have hzero := hdual (diagRescaleMap scale preVec) hmem
      have hsum :
          ∑ pt : ι, (diagRescaleMap scale dualVec) pt * preVec pt =
          ∑ pt : ι, dualVec pt * (diagRescaleMap scale preVec) pt := by
        refine Finset.sum_congr rfl fun pt _ => ?_
        simp [diagRescaleMap]
        ring
      rw [hsum]
      exact hzero
    · ext pt
      simp [diagRescaleMap]

lemma isDiagRescaleEquiv_hasMinDist {codeLeft codeRight : Submodule F (ι → F)}
    (heq : IsDiagRescaleEquiv codeLeft codeRight) {dist : ℕ} :
    HasMinDist codeLeft dist ↔ HasMinDist codeRight dist := by
  obtain ⟨scale, hmap⟩ := heq
  subst hmap
  constructor
  · rintro ⟨hge, ⟨vec, hvec, hne, hwt⟩⟩
    refine ⟨?_, ⟨diagRescaleMap scale vec, ⟨vec, hvec, rfl⟩, ?_, ?_⟩⟩
    · rintro _ ⟨preVec, hpre, rfl⟩ hne'
      change dist ≤ hammingWeight (diagRescaleMap scale preVec)
      rw [hammingWeight_diagRescaleMap]
      apply hge preVec hpre
      intro hzero
      apply hne'
      simp [hzero]
    · intro hzero
      apply hne
      exact (diagRescaleMap scale).injective (by simpa using hzero)
    · rwa [hammingWeight_diagRescaleMap]
  · rintro ⟨hge, ⟨_, ⟨vec, hvec, rfl⟩, hne, hwt⟩⟩
    refine ⟨?_, ⟨vec, hvec, ?_, ?_⟩⟩
    · intro preVec hpre hne'
      have hne'' : (diagRescaleMap scale).toLinearMap preVec ≠ 0 := by
        intro hzero
        exact hne' ((diagRescaleMap scale).injective (by simpa using hzero))
      simpa [hammingWeight_diagRescaleMap] using hge _ ⟨preVec, hpre, rfl⟩ hne''
    · intro hzero
      apply hne
      simp [hzero]
    · simpa [hammingWeight_diagRescaleMap] using hwt

lemma isDiagRescaleEquiv_isNearMds {codeLeft codeRight : Submodule F (ι → F)}
    (heq : IsDiagRescaleEquiv codeLeft codeRight) :
    IsNearMds codeLeft ↔ IsNearMds codeRight := by
  have hdual := isDiagRescaleEquiv_dualCode heq
  have hrank := isDiagRescaleEquiv_finrank heq
  have hdualRank := isDiagRescaleEquiv_finrank hdual
  unfold IsNearMds IsAlmostMds
  rw [hrank, hdualRank, isDiagRescaleEquiv_hasMinDist heq, isDiagRescaleEquiv_hasMinDist hdual]

end CodingAndDesigns

end OddNearMdsPglCodes
