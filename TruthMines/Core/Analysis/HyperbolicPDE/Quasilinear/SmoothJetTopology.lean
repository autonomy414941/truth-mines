module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Local convergence and finite neighborhoods in the smooth compact-open topology -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear

/-- Local uniform convergence of every order of genuine Fréchet derivatives. On an open
Euclidean chart this is the usual smooth compact-open convergence. -/
def ConvergesSmoothlyOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set E) (v : ℕ → E → F) (u : E → F) : Prop :=
  ∀ k : ℕ, TendstoLocallyUniformlyOn (fun i => iteratedFDeriv ℝ k (v i))
    (iteratedFDeriv ℝ k u) atTop Ω


/-- A finite-jet neighborhood of one datum on a compact subset of the initial slice.
Using one radius for finitely many seminorms gives a basic smooth compact-open neighborhood. -/
def JetClose {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set E) (r : ℕ) (ε : ℝ)
    (base other : E → F) : Prop :=
  ∀ k ∈ Finset.range (r+1), ∀ x ∈ K,
    dist (iteratedFDeriv ℝ k base x) (iteratedFDeriv ℝ k other x) < ε

/-- Smooth local convergence eventually enters every specified finite-jet neighborhood
on every compact subset of the domain, even though the convergence assumption is local. -/
theorem ConvergesSmoothlyOn.eventually_jetClose {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω K : Set E} {v : ℕ → E → F} {u : E → F} (h : ConvergesSmoothlyOn Ω v u)
    (hK : IsCompact K) (sub : K ⊆ Ω) (r : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in atTop, JetClose K r ε u (v i) := by
  apply (eventually_all_finset (Finset.range (r+1))).2
  intro k _
  exact Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp ((h k).mono sub)) ε pos

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
