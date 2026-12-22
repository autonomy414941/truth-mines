module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Accumulation
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Matrix-polynomial evaluation with distinct product costs

Use the existing arithmetic DAG. The variable `none` is a supplied matrix; each
`some j` is a supplied real coefficient, interpreted as a scalar matrix. The
noncommuting matrix ring needs no multivariate evaluation machinery: first
specialize the coefficients in the ordinary real polynomial ring, then use
Mathlib's evaluation at the supplied matrix. Each binary gate still has its
ordinary matrix operation semantics.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.PatersonStockmeyer

open scoped BigOperators

/-- Matrix input and the finite family of supplied real coefficient inputs. -/
abbrev Inputs (n : ℕ) := Option (Fin n)

variable {n t : ℕ}

/-- An operand that can actually be supplied as a scalar, without reading any
previous matrix-valued gate. The flag is syntactic, not a promise about an
arbitrary computed wire. -/
def scalarOperand : WireRef ℝ (Inputs n) t → Bool
  | .inl (some _) | .inr (.inl _) => true
  | _ => false

/-- Actual count of multiplication instructions for which neither operand is
a numerical scalar input. All other instructions are addition, subtraction,
or multiplication by a scalar input (or scalar literal). -/
def matrixProducts : {t : ℕ} → CircuitDag ℝ (Inputs n) t → ℕ
  | _, .nil => 0
  | _, .snoc prev op l r =>
    matrixProducts prev + if op = .mul ∧ scalarOperand l = false ∧
      scalarOperand r = false then 1 else 0

/-- Keep the one indeterminate and plug in the supplied real coefficients. -/
noncomputable def specialize (coeff : Fin n → ℝ) :
    MvPolynomial (Inputs n) ℝ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval (fun o => o.elim Polynomial.X (Polynomial.C ∘ coeff))

@[simp] lemma specialize_matrixInput (coeff : Fin n → ℝ) :
    specialize coeff (MvPolynomial.X none) = Polynomial.X := by
  simp [specialize]

@[simp] lemma specialize_scalarInput (coeff : Fin n → ℝ) (i : Fin n) :
    specialize coeff (MvPolynomial.X (some i)) = Polynomial.C (coeff i) := by
  simp [specialize]

@[simp] lemma specialize_literal (coeff : Fin n → ℝ) (r : ℝ) :
    specialize coeff (MvPolynomial.C r) = Polynomial.C r := by
  simp [specialize, Polynomial.algebraMap_eq]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Read a wire at the given real matrix and real scalar coefficients. -/
noncomputable def suppliedWire (A : Matrix I I ℝ) (coeff : Fin n → ℝ)
    (D : CircuitDag ℝ (Inputs n) t) (w : WireRef ℝ (Inputs n) t) :
    Matrix I I ℝ :=
  Polynomial.aeval A (specialize coeff (evalWire D w))

/-- Read the physical output port of the arithmetic DAG. -/
noncomputable def suppliedValue (A : Matrix I I ℝ) (coeff : Fin n → ℝ)
    (C : ArithmeticCircuit ℝ (Inputs n)) : Matrix I I ℝ :=
  suppliedWire A coeff C.dag C.output

/-- The newest wire is evaluated by the corresponding native matrix operation. -/
theorem suppliedWire_last (A : Matrix I I ℝ) (coeff : Fin n → ℝ)
    (D : CircuitDag ℝ (Inputs n) t) (op : GateOp)
    (l r : WireRef ℝ (Inputs n) t) :
    suppliedWire A coeff (.snoc D op l r) (.inr (.inr (Fin.last t))) =
      match op with
      | .add => suppliedWire A coeff D l + suppliedWire A coeff D r
      | .sub => suppliedWire A coeff D l - suppliedWire A coeff D r
      | .mul => suppliedWire A coeff D l * suppliedWire A coeff D r := by
  unfold suppliedWire
  rw [evalWire_last]
  cases op <;> simp [GateOp.applyPoly]

/-- Every uncharged multiplication operand so designated is really a
supplied coefficient or literal scalar, embedded as a scalar matrix. -/
theorem suppliedWire_scalar (A : Matrix I I ℝ) (coeff : Fin n → ℝ)
    (D : CircuitDag ℝ (Inputs n) t) (w : WireRef ℝ (Inputs n) t)
    (h : scalarOperand w = true) :
    ∃ r : ℝ, suppliedWire A coeff D w = algebraMap ℝ (Matrix I I ℝ) r := by
  rcases w with (_ | i) | (r | i)
  · cases h
  · exact ⟨coeff i, by simp [suppliedWire]⟩
  · exact ⟨r, by simp [suppliedWire]⟩
  · cases h

/-- Accordingly an uncharged product is genuinely one matrix scale. -/
theorem mul_eq_scalar_action (A : Matrix I I ℝ) (coeff : Fin n → ℝ)
    (D : CircuitDag ℝ (Inputs n) t) (l r : WireRef ℝ (Inputs n) t)
    (h : scalarOperand l = true ∨ scalarOperand r = true) :
    (∃ a : ℝ, suppliedWire A coeff D l * suppliedWire A coeff D r =
      a • suppliedWire A coeff D r) ∨
    (∃ a : ℝ, suppliedWire A coeff D l * suppliedWire A coeff D r =
      a • suppliedWire A coeff D l) := by
  rcases h with h | h
  · obtain ⟨a, ha⟩ := suppliedWire_scalar A coeff D l h
    exact Or.inl ⟨a, by rw [ha, Algebra.smul_def]⟩
  · obtain ⟨a, ha⟩ := suppliedWire_scalar A coeff D r h
    exact Or.inr ⟨a, by rw [ha, ← Algebra.commutes, ← Algebra.smul_def]⟩

/-- Paterson–Stockmeyer (1973), §3.2 Algorithm B, in its matrix interpretation.
The same DAG works for every supplied coefficient vector and every finite
square matrix, of any dimension. This denotes the exact draft goal. -/
def SuppliedMatrixPolynomial : Prop :=
  ∀ (d k : ℕ), 0 < k →
    ∃ C : ArithmeticCircuit ℝ (Inputs (d + 1)),
      matrixProducts C.dag ≤ (k - 1) + d / k ∧
      C.size ≤ (k - 1) + 2 * k * (d / k + 1) + 2 * (d / k) ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I]
        (A : Matrix I I ℝ) (coeff : Fin (d + 1) → ℝ),
        suppliedValue A coeff C =
          Polynomial.aeval A
            (∑ i : Fin (d + 1), Polynomial.C (coeff i) * Polynomial.X ^ (i : ℕ))

end TruthMines.Core.Complexity.DivisionFree.PatersonStockmeyer
