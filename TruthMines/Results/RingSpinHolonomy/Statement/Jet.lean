module

public import TruthMines.Results.RingSpinHolonomy.Statement.Frames
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Restriction of a smooth finite-order spin connection to a point fixed by both spatial rotations. -/
@[expose] public noncomputable section
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace TruthMines.Results.RingSpinHolonomy

/-- The two diagonal half-Weyl tensors, encoded by their half-sum and
half-difference along the three complementary pairs of coordinate planes. -/
abbrev Pair := ℝ × ℝ
abbrev Weyl := Fin 3 → Pair

/-- The two shift rates, the Ricci eigenvalue on the first plane and the
two independent conformal curvature components. -/
abbrev Data := Pair × ℝ × Pair
abbrev Extra (n : ℕ) := Fin n → ℝ

/-- The last two entries give higher tensor values and transverse
derivatives. They have independent coefficients. -/
abbrev Test (n : ℕ) := Data × Extra n × Extra n

/-- Tensor arguments fixed by the two plane rotations at an axis intersection.
The Weyl slot also accommodates permuting the axes of a diagonal tensor. -/
abbrev Base (n : ℕ) := (Pair × ℝ × Weyl) × Extra n

/-- Columns of covector arguments, starting with the shift and d log N.
Extra copies allow all higher covariant tensors differentiated in the
four directions. -/
abbrev Columns (n : ℕ) := Ix → Pair × Extra n
abbrev Jet (n : ℕ) := Base n × Columns n

/-- A local connection differs from the spin connection by a one-form
with arbitrary complex endomorphism values. -/
abbrev Law (n : ℕ) := Jet n → Form

variable {n : ℕ}

/-- A diagonal trace-free tensor with equal eigenvalues on the two mixed
directions. Each component acts on one half of the two-forms after taking
the sum and difference of the pair. -/
def axial (w : Pair) : Weyl := ![w, (-1/2 : ℝ) • w, (-1/2 : ℝ) • w]

def base (p : Test n) : Base n :=
  ((p.1.1, p.1.2.1, axial p.1.2.2), p.2.1)

def pureW (n : ℕ) (w : Weyl) : Base n := ((0, 0, w), 0)

def center (p : Test n) : Jet n := (base p, 0)

/-- The covariant shift derivative at the simultaneous fixed point.
The rate in each plane is measured in an orthonormal frame. -/
def skew (u : Pair) : Ix → V :=
  ![![0, u.1, 0, 0], ![-u.1, 0, 0, 0], ![0, 0, 0, u.2], ![0, 0, -u.2, 0]]

/-- On these data the Hessian of log N agrees with the spatial Ricci tensor. -/
def diagRic (h : ℝ) : V := ![h, h, -h, -h]

/-- Tangent to the covariant jet in a parallel frame. Scalar slots have
zero derivative. In the vector slots we use DX, Hess log N and a free family
of higher tensor derivatives. -/
def column (p : Test n) (i : Ix) : Columns n := fun j =>
  ((skew p.1.1 i j, if i = j then diagRic p.1.2.1 i else 0),
      if i = j then p.2.2 else 0)

def velocity (p : Test n) (i : Ix) : Jet n := (0, column p i)

/-- Exterior covariant derivative plus the quadratic correction. No
restriction to metric connections or to a particular torsion is imposed. -/
def delta (A : Law n) (p : Test n) (i j : Ix) : EndS :=
  fderiv ℝ (fun z => A z j) (center p) (velocity p i) -
  fderiv ℝ (fun z => A z i) (center p) (velocity p j) +
  (A (center p) i * A (center p) j - A (center p) j * A (center p) i)

/-- Spin curvature on the mixed 02 plane. For the convention
Rᵢⱼₖₗ = ⟨R(eₖ,eₗ)eⱼ,eᵢ⟩ the two nonzero rows on that plane are
R₀₂₀₂ = -C/2 and R₁₃₀₂ = D/2. -/
def spin02 (w : Pair) : EndS := (w.1 / 4) • mixed - (w.2 / 4) • flipLift

def curvature (A : Law n) (p : Test n) : EndS :=
  spin02 p.1.2.2 + delta A p 0 2

def curvature12 (A : Law n) (p : Test n) : EndS :=
  plane₁ * spin02 p.1.2.2 + delta A p 1 2

end TruthMines.Results.RingSpinHolonomy
