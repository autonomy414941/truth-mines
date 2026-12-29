module

public import TruthMines.Results.VacuumCurvatureContinuation.Statement.Scales

/-! # A scale invariant curvature criterion at a shrinking vacuum end -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

abbrev Tetrad := V → Idx → Col

/-- A frame transported on the coordinate time lines. Only its boost relative
to the normal is bounded. There is no bound on its spatial derivatives. -/
structure Transport (g : Tensor) (E : Tetrad) (R Λ : ℝ) where
  domain : Set V
  opens : IsOpen domain
  covers : cone R ⊆ domain
  smooth : ∀ a i, ContDiffOn ℝ ∞ (fun p => E p a i) domain
  ortho : ∀ p ∈ cone R, ∀ a b,
    dotProduct (E p a) ((g p).mulVec (E p b)) =
      if a = b then (if a = 0 then -1 else 1) else 0
  along : ∀ p ∈ cone R, ∀ a i,
    dx 0 (fun q => E q a i) p +
      ∑ j, Coordinate.christoffel dx g p i 0 j * E p a j = 0
  boost : ∀ p ∈ cone R, -dotProduct (E p 0) ((g p).mulVec (normal (g p))) ∈ Icc 1 Λ

/-- The central time line is causal. The differential of `t + |x|`
has a uniform positive lower bound on forward causal velocities
normalized by `dt = 1`, on the lateral wall. -/
def clearance (g : Tensor) (R Λ : ℝ) :=
  (∀ p ∈ cone R, space p = 0 → g p 0 0 ≤ 0) ∧
    ∀ p ∈ cone R, ‖space p‖ = -p 0 →
      ∀ v : V, 0 < v 0 → dotProduct (fun i => v i) ((g p).mulVec (fun i => v i)) ≤ 0 →
        Λ⁻¹ * v 0 ≤ v 0 + inner ℝ (‖space p‖⁻¹ • space p) (space v)

/-- Contract every covariant slot of a pair of arrays with H. -/
def pair (H : Idx → Idx → ℝ) :
    {r : ℕ} → ((Fin r → Idx) → ℝ) → ((Fin r → Idx) → ℝ) → ℝ
  | 0, A, B => A Fin.elim0 * B Fin.elim0
  | _+1, A, B => ∑ i, ∑ j, H i j *
      pair H (fun I => A (Fin.cons i I)) (fun I => B (Fin.cons j I))

/-- Length of the fully covariant Riemann tensor in the observer
metric. The inverse observer metric is g⁻¹ + 2u ⊗ u, u the time leg. -/
def size (g : Tensor) (E : Tetrad) (p : V) : ℝ :=
  let u := E p 0
  let Rm := Coordinate.riemann dx (Coordinate.christoffel dx g)
  let A := fun I : Fin 4 → Idx => ∑ i, g p (I 0) i * Rm p i (I 1) (I 2) (I 3)
  Real.sqrt (pair (fun i j => (g p)⁻¹ i j + 2 * u i * u j) A A)

/-- Integrate the concentration over physical radii up to twice the remaining
time, then in time. Both the ball and the radial variable in `scales`
are rescaled by 1/(-t). There is no loss of a power at the critical scale. -/
def finiteCurvature (g : Tensor) (E : Tetrad) (R : ℝ) : Prop :=
  ∃ C : ℝ, ∀ a ∈ Ioc (0:ℝ) R,
    (∫ t in (-R)..(-a), (-t)*scales (fun x => size g E (event t ((-t) • x)))) ≤ C

namespace Claim

/-- Critical integral curvature control forces a regular tip in the
original maximal globally hyperbolic development. -/
def curvatureContinuation.{u} : Prop :=
  ∀ Λ : ℝ, 2 ≤ Λ →
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ConnectedSpace X] (P : Presentation X) (S₀ : Set X), maximal P S₀ →
    ∀ R : ℝ, 0 < R → ∀ Φ : V → X, Window P S₀ R Λ Φ →
      clearance (form P Φ) R Λ → ∀ E : Tetrad, Transport (form P Φ) E R Λ →
      finiteCurvature (form P Φ) E R →
      ∃ x : X, ∀ O ∈ 𝓝 x, ∃ a : ℝ, 0 < a ∧ ∀ q ∈ cone R, -a < q 0 → Φ q ∈ O

end Claim

end TruthMines.Results.VacuumCurvatureContinuation
