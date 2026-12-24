module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Scaling
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Prime
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Split
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Period

/-!
# Comparison at the odd ramified prime eleven

The first form has two nonsplit even Clifford components at eleven.
The second has a rational totally isotropic plane. The equivalence
of Chern span membership holds with unchanged base classes.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology
open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open TruthMines.MixedRamification.Graph
open scoped TensorProduct
open Module

attribute [local instance] torusChartedSpace torus_isRealManifold
attribute [local instance] closedGroup

variable {T X : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace X] [ChartedSpace T X] [IsManifold 𝓘(ℝ, T) ∞ X] [FiniteDimensional ℝ T]
variable {I S : Type} [Fintype I] [Fintype S]
  (P : Coordinates I X) (β : S → DR T X 2) (z : S → Six)
attribute [local instance] finite_even

abbrev firstForm := form ℚ initial
abbrev secondForm := form ℚ target

theorem at_eleven :
    Spin.Ramified 11 418 initial ∧
    (∃ f : (Fin 2 → ℚ) →ₗ[ℚ] Six, Function.Injective f ∧ ∀ z, secondForm (f z) = 0) ∧
    ∀ (v w : Six), firstForm v ≠ 0 → secondForm w ≠ 0 →
    ∀ (x y : ℝ ⊗[ℚ] Six) (t : ℝ), t^2 = 5 →
      D.baseChange ℝ x = t • x → D.baseChange ℝ y = t • y → UnitPlane firstForm x y →
    ∃ c : ℝ, 0 < c ∧ UnitPlane secondForm (c • x) (c • y) ∧
      Nonempty (Marking (H firstForm) (rotation firstForm x y)) ∧
      Nonempty (Marking (H secondForm) (rotation secondForm (c • x) (c • y))) ∧
      ∀ (M : Marking (H firstForm) (rotation firstForm x y))
        (N : Marking (H secondForm) (rotation secondForm (c • x) (c • y))),
      Represents M P β (fun i => κ firstForm v (z i)) ↔
        Represents N P β (fun i => κ secondForm w (z i)) := by
  refine ⟨ramified_eleven,witt_plane,?_⟩
  intro v w hv hw x y t ht hx hy hxy
  obtain ⟨b⟩ := initial_basis
  exact trace_twists.period P β z hv hw (by push_cast;exact ht) hx hy hxy (b.polarizable hxy)

end

end TruthMines.ElevenTwist
