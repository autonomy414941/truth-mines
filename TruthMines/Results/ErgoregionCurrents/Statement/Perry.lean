module

public import TruthMines.Results.ErgoregionCurrents.Statement.Jet
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Actual two-spin first jets. Coordinates are t, x = r², z = sin² θ,
φ₁, φ₂ in this order. The metric is Myers, arXiv:1111.1903, Appendix B,
(1.66)–(1.68). The alternating derivative is computed from the metric. -/
@[expose] public noncomputable section
namespace TruthMines.Results.ErgoregionCurrents

def basisVec (i : I) : Vec := Pi.single i 1

def pair (u v : Vec) : ℝ := ∑ i, sign i * u i * v i

def evaluate (F : Two) (u v : Vec) : ℝ :=
  ∑ i, ∑ j, u i * v j * F i j

structure Perry where
  a : ℝ
  b : ℝ
  μ : ℝ
  x : ℝ
  z : ℝ

namespace Perry

def sigma (p : Perry) (x z : ℝ) : ℝ := x + p.a^2 * (1-z) + p.b^2 * z
def delta (p : Perry) (x : ℝ) : ℝ := (x+p.a^2)*(x+p.b^2)-p.μ*x

/-- Strict subextremality, the exterior side of both roots, and open
polar interval, with positive distinct rotations. -/
def exterior (p : Perry) : Prop :=
  0 < p.b ∧ p.b < p.a ∧ (p.a+p.b)^2 < p.μ ∧ p.a*p.b < p.x ∧
  0 < p.delta p.x ∧ 0 < p.z ∧ p.z < 1

def angular (p : Perry) (z : ℝ) (u : Vec) : ℝ :=
  u 0 + p.a * z * u 3 + p.b * (1-z) * u 4

def metric (p : Perry) (x z : ℝ) (u v : Vec) : ℝ :=
  let S := p.sigma x z;
  -(u 0 * v 0) + p.μ / S * p.angular z u * p.angular z v +
    S / (4*p.delta x) * u 1 * v 1 + S / (4*z*(1-z)) * u 2 * v 2 +
    (x+p.a^2)*z * u 3 * v 3 + (x+p.b^2)*(1-z) * u 4 * v 4

def directional (p : Perry) (u v : Vec) : ℝ :=
  deriv (fun t => p.metric (p.x + t*u 1) (p.z + t*u 2) (basisVec 0) v) 0

def papapetrou (p : Perry) (u v : Vec) : ℝ :=
  (p.directional u v - p.directional v u) / 2

end Perry

/-- Pull back both tensors by a coframe taking the stationary coordinate
field to s e₄. There is no chosen coframe or assumption of a second symmetry
in the formal jet test. -/
def fromPerry (s : ℝ) (F : Two) : Prop :=
  ∃ (p : Perry) (L : Vec ≃ₗ[ℝ] Vec), p.exterior ∧ L (basisVec 0) = value s ∧
    (∀ u v, pair (L u) (L v) = p.metric p.x p.z u v) ∧
    (∀ u v, evaluate F (L u) (L v) = p.papapetrou u v)

def altPart (F : Two) : Two := fun i j => (F i j - F j i) / 2

/-- Interior in the ten skew coordinates, expressed by the pullback
under the canonical projection onto alternating matrices. -/
def perryPatch (s : ℝ) : Set Two := interior {G | fromPerry s (altPart G)}

end TruthMines.Results.ErgoregionCurrents
