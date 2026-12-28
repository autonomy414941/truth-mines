module
public import TruthMines.Results.VacuumCharacteristicRigidity.Statement.Spin

/-! # Smooth scaled null frames and the actual covariant derivative -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

/-- Gram matrix in a normalized null pair and its orthonormal screen. -/
def nullGram : Fin 4 → Fin 4 → ℝ :=
  ![![0,-2,0,0], ![-2,0,0,0], ![0,0,1,0], ![0,0,0,1]]

/-- A moving frame with the prescribed connection on a neighborhood
of one point. We need no global trivialization of the screen.
The normalization E₀ = rR and E₁ = rL is imposed below. -/
structure Frame (g : LorentzianMetric I₄ M) (D : Conn) (r : M → ℝ) (p : M) where
  E : Fin 4 → Fld
  c : Spin (M → ℝ)
  W : Set M
  op : IsOpen W
  mem : p ∈ W
  smooth : ∀ i, ContMDiffOn I₄ (I₄).tangent ∞ (T% (E i)) W
  regular : c.every (fun f => MDifferentiableAt I₄ 𝓘(ℝ,ℝ) f p)
  basis : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)
  basis_eq : ∀ i, basis i = E i p
  gram : ∀ i j, ∀ᶠ y in 𝓝 p, g.form y (E i y) (E j y) = r y ^ 2 * nullGram i j
  connection : ∀ i j, ∀ᶠ y in 𝓝 p,
    D (E j) y (E i y) = ∑ t, ((c.map (fun f => f y)).Γ 1 i j t) • E t y

namespace Frame

variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {r : M → ℝ} {p : M} (B : Frame g D r p)

def val : Spin ℝ := B.c.map (fun f => f p)
def rate (i : Fin 4) (f : M → ℝ) : ℝ := mvfderiv I₄ f p (B.E i p)
def jet (i : Fin 4) : Spin ℝ := B.c.map (B.rate i)

end Frame

end TruthMines.Results.VacuumCharacteristicRigidity
