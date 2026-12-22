module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Local Cauchy problem for a smooth quasilinear wave system

The unknown has an arbitrary positive finite number of real components on an actual
four-dimensional spacetime chart. The principal coefficients are shared across components;
they may depend on spacetime and the unknown. The source depends also on the first jet.
The Euclidean coordinate choices are definitionally those of the downstream geometric caller.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear

local notation "Spacetime" => EuclideanSpace ℝ (Fin 4)
local notation "Slice" => EuclideanSpace ℝ (Fin 3)
local notation "Field" => EuclideanSpace ℝ

/-- Embed the initial spatial slice at time zero. -/
def initialSlice (y : Slice) : Spacetime := WithLp.toLp 2 (Fin.cons 0 y.ofLp)

/-- All first coordinate derivatives of a field, using the genuine Fréchet derivative. -/
def chartJet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Spacetime → F) (x : Spacetime) (a : Fin 4) : F :=
  fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))

/-- The scalar component of the nondivergence-form principal operator. -/
def principalValue (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Spacetime → ℝ) (x : Spacetime) : ℝ :=
  ∑ a, ∑ b, A a b * chartJet (fun y => chartJet v y b) x a

/-- Common principal coefficients as functions of spacetime and the unknown. -/
abbrev Principal (m : ℕ) := (Spacetime × Field (Fin m)) → Matrix (Fin 4) (Fin 4) ℝ

/-- Source as a function of spacetime, the unknown and all four first derivatives. -/
abbrev Source (m : ℕ) := (Spacetime × Field (Fin m) × (Fin 4 → Field (Fin m))) → Field (Fin m)

/-- Every component satisfies the original second-order, quasilinear wave system. -/
def WaveEquation {m : ℕ} (A : Principal m) (F : Source m)
    (u : Spacetime → Field (Fin m)) (x : Spacetime) : Prop :=
  ∀ i, principalValue (A (x,u x)) (fun y => u y i) x = F (x,u x,chartJet u x) i

/-- A classical Cauchy solution on an open neighborhood. No extraneous global regularity,
finite-energy or compact-support restriction is imposed on a competing solution. -/
def IsSolution {m : ℕ} (A : Principal m) (F : Source m) (Ω : Set Slice)
    (W : Set (Spacetime × Field (Fin m))) (u₀ u₁ : Slice → Field (Fin m))
    (N : Set Spacetime) (u : Spacetime → Field (Fin m)) : Prop :=
  IsOpen N ∧ ContDiffOn ℝ ∞ u N ∧
  (∀ x ∈ N, (x,u x) ∈ W ∧ WaveEquation A F u x) ∧
  ∀ y ∈ Ω, initialSlice y ∈ N → u (initialSlice y) = u₀ y ∧ chartJet u (initialSlice y) 0 = u₁ y

/-- Local uniform convergence of every order of genuine Fréchet derivatives. On an open
Euclidean chart this is the usual smooth compact-open convergence. -/
def ConvergesSmoothlyOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set E) (v : ℕ → E → F) (u : E → F) : Prop :=
  ∀ k : ℕ, TendstoLocallyUniformlyOn (fun i => iteratedFDeriv ℝ k (v i))
    (iteratedFDeriv ℝ k u) atTop Ω

/-- Smooth dependence as germs: every smoothly converging sequence of smooth Cauchy data
has solutions on one common smaller neighborhood, eventually, converging there locally
in every derivative. The neighborhood may shrink; no global uniqueness is asserted. -/
def DataDependence {m : ℕ} (A : Principal m) (F : Source m) (Ω : Set Slice)
    (W : Set (Spacetime × Field (Fin m))) (p : Slice) (u₀ u₁ : Slice → Field (Fin m))
    (N : Set Spacetime) (u : Spacetime → Field (Fin m)) : Prop :=
  ∀ (d₀ d₁ : ℕ → Slice → Field (Fin m)),
    (∀ n, ContDiffOn ℝ ∞ (d₀ n) Ω ∧ ContDiffOn ℝ ∞ (d₁ n) Ω) →
    ConvergesSmoothlyOn Ω d₀ u₀ → ConvergesSmoothlyOn Ω d₁ u₁ →
    ∃ (O : Set Spacetime) (v : ℕ → Spacetime → Field (Fin m)),
      IsOpen O ∧ initialSlice p ∈ O ∧ O ⊆ N ∧
      (∀ᶠ n in atTop, IsSolution A F Ω W (d₀ n) (d₁ n) O (v n)) ∧ ConvergesSmoothlyOn O v u

/-- Full target of the local Cauchy package: existence, germ uniqueness against any smooth
solution, and smooth continuous dependence. At the actual initial state the time-time
coefficient is negative and the spatial block is positive definite; mixed entries are allowed.
This is a target statement, not yet a theorem of this module. -/
def smoothQuasilinearWaveLocalCauchy : Prop :=
  ∀ (m : ℕ) [NeZero m] (A : Principal m) (F : Source m)
    (Ω : Set Slice) (W : Set (Spacetime × Field (Fin m))) (p : Slice)
    (u₀ u₁ : Slice → Field (Fin m)),
    IsOpen Ω → p ∈ Ω → IsOpen W → (initialSlice p,u₀ p) ∈ W →
    ContDiffOn ℝ ∞ u₀ Ω → ContDiffOn ℝ ∞ u₁ Ω →
    (∀ a b, ContDiffOn ℝ ∞ (fun z => A z a b) W) →
    ContDiffOn ℝ ∞ F {z | (z.1,z.2.1) ∈ W} →
    (∀ z ∈ W, (A z).IsSymm) → A (initialSlice p,u₀ p) 0 0 < 0 →
    (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, A (initialSlice p,u₀ p) i.succ j.succ * v i * v j) →
    ∃ (N : Set Spacetime) (u : Spacetime → Field (Fin m)),
      initialSlice p ∈ N ∧ IsSolution A F Ω W u₀ u₁ N u ∧
      (∀ (N' : Set Spacetime) (u' : Spacetime → Field (Fin m)), initialSlice p ∈ N' →
        IsSolution A F Ω W u₀ u₁ N' u' →
        ∃ O : Set Spacetime, IsOpen O ∧ initialSlice p ∈ O ∧ O ⊆ N ∩ N' ∧ EqOn u u' O) ∧
      DataDependence A F Ω W p u₀ u₁ N u

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
