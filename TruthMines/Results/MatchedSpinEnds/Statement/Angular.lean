module

public import TruthMines.Results.MatchedSpinEnds.Statement.Ray
public import Mathlib.Topology.Order.Basic

/-! Angular dependence of stationary tensor data at the first order which sees a gravitational quadrupole. -/
@[expose] public noncomputable section
open Complex Filter Set
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

/-- Components of the ADM rotation two-form in an adapted real frame.
For U = e₀ + i e₁, V = e₂ + i e₃ use (J₀₁,J₂₃), J(U,V), J(RU,RV),
with R the reflection normal to e₀. These are six real coordinates. -/
abbrev Modes := (ℝ × ℝ) × ℂ × ℂ

def turn (p : Modes) : Modes := (p.1, I*p.2.1, I*p.2.2)

/-- The leading derivative of the higher odd tensors depends at most
quadratically on the angular momentum. The three allowed terms include
a monopole, a current dipole and a symmetric product of dipoles. -/
structure Angular (n : ℕ) where
  constant : Top n
  linear : Modes →ₗ[ℝ] Top n
  bilinear : Modes →ₗ[ℝ] Modes →ₗ[ℝ] Top n

variable {m n : ℕ}

def Angular.eval (p : Angular n) (x : Modes) : Top n :=
  p.constant + p.linear x + p.bilinear x x

/-- The radial derivative tensor is rotated along with its arguments.
This action also rotates the derivative index. -/
def Intertwines (p : Angular n) (g : Action m n) : Prop :=
  ∀ x i, p.eval (turn x) i =
    (second g.e₂ g.o₂).sign i • g.o₂ (p.eval x ((second g.e₂ g.o₂).back i))

/-- The chiral part with nonzero limit has been aligned with spin weight
zero. At the chosen rays the reflected angular component takes the
values 0 and ±a. Only the unreflected component k needs to be the same
on the three rays. -/
def RayTest (A : Law m n) (p : Angular n) (k j : ℂ) (w : ℝ) : Prop :=
  ∃ (axis : ℝ × ℝ) (r : Ray m n) (y₁ y₂ R : ℝ → ℂ),
    r.Regular ∧ r.w 0 = p.eval (axis,k,j) ∧
    HasDerivAt y₁ 0 0 ∧ HasDerivAt y₂ 0 0 ∧ ContinuousAt R 0 ∧ R 0 = (w:ℂ) ∧
    ∃ᶠ s in 𝓝[>] (0:ℝ), Ray.lastRow A r y₁ y₂ R s = 0

/-- An end with a null-plane curvature coefficient 3λ on the two
outer rays and zero on the central ray. -/
def Compatible (A : Law m n) (p : Angular n) (a value : ℝ) : Prop :=
  ∃ k : ℂ, RayTest A p k 0 0 ∧ RayTest A p k a (3*value) ∧ RayTest A p k (-a) (3*value)

end TruthMines.Results.MatchedSpinEnds
