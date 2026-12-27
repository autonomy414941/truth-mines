module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The reduced chiral system and its Hermitian form

All equations are in the two real coordinate derivatives. No positivity,
nonvanishing Weyl component, or uniqueness conclusion is part of the input. -/
@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent
open Complex
open scoped ComplexConjugate
/-- The coefficient of the first square-free diagonal term. -/
def k₁ (n₂ : ℝ) (A C β : ℂ) : ℝ :=
  18 * n₂ - 3 * Complex.normSq β - Complex.normSq (2 * A - conj C) / 20

/-- The coefficient of the second square-free diagonal term. -/
def k₂ (n₂ : ℝ) (A C β : ℂ) : ℝ :=
  15 * n₂ / 2 - 5 * Complex.normSq β / 4 -
    Complex.normSq (3 * C / 2 - 4 * conj A) / 48

/-- The off-diagonal coefficient, twice the Hermitian matrix entry. -/
def cross (L A C β : ℂ) : ℂ :=
  L * (16 * conj A + 6 * C) / 2 + conj β * (conj C / 4 + A)
/-- Real Fréchet derivatives in a complex coordinate.  Use `d I` for ∂̄
and `d (-I)` for ∂. The complex-valued fields need not be holomorphic. -/
def d (s : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 + s * fderiv ℝ f z I) / 2
def leftCurrent (w P T U A C : ℂ) : ℂ := w*(12*P*conj T-U*conj T*(4*A+conj C))

def rightCurrent (w Q U : ℂ) : ℂ := w*(5*Q*conj U)

/-- Ordinary Cartesian components of a pair of chiral currents. -/
def flux (F G : ℂ → ℂ) : Fin 2 → (ℝ×ℝ) → ℝ
  | 0, p => (F (equivRealProdCLM.symm p)).re+(G (equivRealProdCLM.symm p)).re
  | 1, p => -(F (equivRealProdCLM.symm p)).im+(G (equivRealProdCLM.symm p)).im
/-- Input fields and their coordinate currents; no derivatives or positivity
facts are built into the definition. -/
structure Fields where
  w : ℂ→ℝ
  T : ℂ→ℂ
  U : ℂ→ℂ
  P : ℂ→ℂ
  Q : ℂ→ℂ
  A : ℂ→ℂ
  C : ℂ→ℂ
  L : ℂ→ℂ
  B : ℂ→ℂ
  n₂ : ℂ→ℝ

def Fields.left (b : Fields) (z : ℂ) := leftCurrent (b.w z) (b.P z) (b.T z) (b.U z) (b.A z) (b.C z)

def Fields.right (b : Fields) (z : ℂ) := rightCurrent (b.w z) (b.Q z) (b.U z)

/-- The two second-order reduced chiral equations, equivalently obtained by
the first-order elimination in `eliminate_chiral`. -/
structure Jet (b : Fields) (z : ℂ) : Prop where
  dw : DifferentiableAt ℝ (fun x => (b.w x:ℂ)) z
  dt : DifferentiableAt ℝ b.T z
  du : DifferentiableAt ℝ b.U z
  dp : DifferentiableAt ℝ b.P z
  dq : DifferentiableAt ℝ b.Q z
  da : DifferentiableAt ℝ b.A z
  dc : DifferentiableAt ℝ b.C z
  wp : d I (fun x => (b.w x:ℂ)) z = conj (b.L z)*(b.w z)/2
  wm : d (-I) (fun x => (b.w x:ℂ)) z = b.L z*(b.w z)/2
  tp : d (-I) b.T z=b.P z
  uq : d I b.U z=b.Q z
  connectionA : d I b.A z = -conj (b.B z)*b.A z-(conj (b.L z)*b.A z+b.L z*conj (b.A z))/2
  connectionC : d (-I) b.C z = b.B z*b.C z-(b.L z*b.C z+conj (b.L z)*conj (b.C z))/2
  bianchiP : d I b.P z = -(conj (b.B z)+conj (b.L z)/2)*b.P z+
    (b.A z*b.Q z+b.L z*conj (b.A z)*b.U z+3*(b.n₂ z:ℂ)*b.T z)/2
  bianchiQ : d (-I) b.Q z = (b.B z-b.L z/2)*b.Q z+
    (b.C z*b.P z+conj (b.L z)*conj (b.C z)*b.T z+3*(b.n₂ z:ℂ)*b.U z)/2
end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent
