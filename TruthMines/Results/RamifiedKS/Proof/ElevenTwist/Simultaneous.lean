module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Extension
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.TwoPrimes
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Period
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Scaling

/-!
# Fixed-base comparison at simultaneous ramification over three and eleven

The two statements of Chern-span membership still have the same
underlying surface. These are internal comparisons of the tensors.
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
namespace Bend

theorem twists : Twists (form ℚ resonant) (form ℚ cleared) D C B 5 := by
  apply twists_of_equations <;> apply Entries.ext <;>
    simp only [Entries.product_eval] <;> decide +kernel

theorem basis : Nonempty (SignatureBasis (form ℚ resonant)) :=
  signature_of_normal (by norm_num) (by norm_num) (diagonalize ℚ)

abbrev firstForm := form ℚ resonant
abbrev secondForm := form ℚ cleared

theorem simultaneous :
    Extension resonant eight ∧ Extension cleared scaled ∧
    Spin.Ramified 3 66 resonant ∧ Spin.Ramified 11 66 resonant ∧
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
  refine ⟨original,modified,atThree,atEleven,witt_plane,?_⟩
  intro v w hv hw x y t ht hx hy hxy
  obtain ⟨b⟩ := basis
  exact twists.period P β z hv hw (by push_cast;exact ht) hx hy hxy (b.polarizable hxy)

end Bend

end

end TruthMines.ElevenTwist
