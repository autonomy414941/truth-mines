module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.ChartJet
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.SmoothJetTopology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric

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

/-- One common open spacetime neighborhood and one solution map on a bona fide finite-jet
neighborhood of the initial data. Every nearby smooth datum has a solution on this *same*
domain, and the solution map is sequentially continuous in all derivatives at every such
datum. Neither the domain nor the map may depend on the sequence. -/
def DataDependence {m : ℕ} (A : Principal m) (F : Source m) (Ω : Set Slice)
    (W : Set (Spacetime × Field (Fin m))) (p : Slice) (u₀ u₁ : Slice → Field (Fin m))
    (N : Set Spacetime) (u : Spacetime → Field (Fin m)) : Prop :=
  ∃ (K : Set Slice) (r : ℕ) (ε : ℝ) (O : Set Spacetime)
      (S : (Slice → Field (Fin m)) → (Slice → Field (Fin m)) → Spacetime → Field (Fin m)),
    IsCompact K ∧ K ⊆ Ω ∧ p ∈ interior K ∧ 0 < ε ∧ IsOpen O ∧ initialSlice p ∈ O ∧ O ⊆ N ∧
    EqOn (S u₀ u₁) u O ∧
    ∀ (b₀ b₁ : Slice → Field (Fin m)),
      ContDiffOn ℝ ∞ b₀ Ω → ContDiffOn ℝ ∞ b₁ Ω →
      JetClose K r ε u₀ b₀ → JetClose K r ε u₁ b₁ →
      IsSolution A F Ω W b₀ b₁ O (S b₀ b₁) ∧
      ∀ (d₀ d₁ : ℕ → Slice → Field (Fin m)),
        (∀ n, ContDiffOn ℝ ∞ (d₀ n) Ω ∧ ContDiffOn ℝ ∞ (d₁ n) Ω) →
        ConvergesSmoothlyOn Ω d₀ b₀ → ConvergesSmoothlyOn Ω d₁ b₁ →
        ConvergesSmoothlyOn O (fun n => S (d₀ n) (d₁ n)) (S b₀ b₁)


/-- Full target of the local Cauchy package: existence, germ uniqueness against any smooth
solution, and smooth continuous dependence. At the actual initial state the time-time
coefficient is negative and the spatial block is positive definite; mixed entries are allowed.
The full theorem is proved as `WaveEvolution.smooth_quasilinear_wave_local_cauchy` in WaveWellPosed.lean. -/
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
