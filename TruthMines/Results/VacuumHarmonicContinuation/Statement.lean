module

public import TruthMines.Results.VacuumCumulativeContinuation.Statement.Window
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # One-sided breakdown criterion in harmonic time -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

/-- The larger ball is used for the local estimates. Continuation is
asked on the full smaller closed cone of the imported window. -/
def outer (R : ℝ) : Set V :=
  {q | -R ≤ q 0 ∧ q 0 < 0 ∧ ‖space q‖ ≤ 2 * (-q 0)}

def waveTime (m : Tensor) (U : Set V) : Prop :=
  ∀ q ∈ U, (∑ i, ∑ j, (m q)⁻¹ i j * Coordinate.christoffel dx m q 0 i j) = 0

def causal (m : Mat) (v : Col) : Prop :=
  0 ≤ v 0 ∧ dotProduct v (m.mulVec v) ≤ 0

def spatialFrame (m : Mat) (e : Fin 3 → Col) : Prop :=
  (∀ i, e i 0 = 0) ∧
    ∀ i j, dotProduct (e i) (m.mulVec (e j)) = if i = j then 1 else 0

/-- Minus lapse squared times the spacetime Hessian of the time coordinate.
On spatial arguments this is minus the lapse times the second fundamental
form in the sign convention of Burtscher, Grant and LeFloch. -/
def clockForm (m : Tensor) (p : V) (x y : Col) : ℝ :=
  lapse (m p)^2 * ∑ i, x i * ∑ j, y j * Coordinate.christoffel dx m p 0 i j

def quadratic (A : Fin 3 → Fin 3 → ℝ) (r : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ((∑ i, A i i) + r) * (∑ i, x i ^ 2) - 2 * ∑ i, ∑ j, x i * A i j * x j

def alternating (a u v : Fin 3 → ℝ) : ℝ :=
  a 0 * (u 1 * v 2 - u 2 * v 1) + a 1 * (u 2 * v 0 - u 0 * v 2) +
    a 2 * (u 0 * v 1 - u 1 * v 0)

/-- The quadratic form of rI minus the symmetric block matrix in
Burtscher--Grant--LeFloch Proposition 2.5 is nonnegative. The block matrix's largest
eigenvalue is the critical root of their Definition 2.3. -/
def blockBound (A : Fin 3 → Fin 3 → ℝ) (a : Fin 3 → ℝ) (r : ℝ) : Prop :=
  ∀ u v : Fin 3 → ℝ, 0 ≤ quadratic A r u + quadratic A r v + 2 * alternating a u v

def criticalBound (m : Tensor) (p : V) (r : ℝ) : Prop :=
  ∀ e : Fin 3 → Col, spatialFrame (m p) e →
    blockBound (fun i j => clockForm m p (e i) (e j))
      (fun i => clockForm m p (e i) (normal (m p))) r

def integrated (m : Tensor) (R : ℝ) : Prop :=
  ∃ b : ℝ → ℝ, ContinuousOn b (Ico (-R) 0) ∧
    (∀ t ∈ Ico (-R) 0, 0 ≤ b t) ∧
    (∃ C : ℝ, ∀ t ∈ Ico (-R) 0, (∫ s in (-R)..t, b s) ≤ C) ∧
    ∀ q ∈ outer R, criticalBound m q (b (q 0))

def velocity (v : Col) : Space :=
  WithLp.toLp 2 (fun i => v i.succ)

/-- Two uniform coordinate speed bounds and bounded ADM coefficients. -/
structure Margin (m : Tensor) (R Λ : ℝ) : Prop where
  positive : ∀ q ∈ outer R, (spatial (m q)).PosDef
  clock : ∀ q ∈ outer R, Λ⁻¹ ≤ lapse (m q) ∧ lapse (m q) ≤ Λ
  lengths : ∀ q ∈ outer R, ∀ x : Space,
    let a := dotProduct (fun i => x i) ((spatial (m q)).mulVec fun i => x i)
    Λ⁻¹ * ‖x‖ ^ 2 ≤ a ∧ a ≤ Λ * ‖x‖ ^ 2
  slow : ∀ q ∈ outer R, ∀ v : Col, 0 ≤ v 0 → ‖velocity v‖ ≤ Λ⁻¹ * v 0 → causal (m q) v
  fast : ∀ q ∈ outer R, ∀ v : Col, causal (m q) v → ‖velocity v‖ ≤ v 0

namespace Claim

/-- No missing vacuum tip under one-sided integrable control in harmonic time. -/
def harmonicContinuation.{u} : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ConnectedSpace X] (P : Presentation X) (S₀ : Set X), maximal P S₀ →
    ∀ R Λ : ℝ, 0 < R → 2 ≤ Λ → ∀ Φ : V → X, ∀ W : Window P S₀ R Λ Φ,
      Margin (form P Φ) R Λ →
      (∃ U : Set V, IsOpen U ∧ outer R ⊆ U ∧ U ⊆ W.chart.target ∧
        waveTime (form P Φ) U) →
      integrated (form P Φ) R →
      ∃ x : X, ∀ O ∈ 𝓝 x, ∃ a : ℝ, 0 < a ∧
        ∀ q ∈ cone R, -a < q 0 → Φ q ∈ O

end Claim

end TruthMines.Results.VacuumHarmonicContinuation
