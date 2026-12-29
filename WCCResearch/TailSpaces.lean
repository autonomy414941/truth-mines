module
public import WCCResearch.DataBaire
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# A second countable model for weighted jet differences that vanish at infinity

A countable product suffices after the tail is fixed. No countability assertion
on all bounded continuous functions is used.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

open ZeroAtInfty ZeroAtInftyContinuousMap OnePoint TopologicalSpace

theorem compactification_second : SecondCountableTopology (OnePoint Space) := by
  have h : Module.finrank ℝ Space + 1 = Fintype.card (Fin 4) := by simp [Space]
  exact (onePointEquivSphereOfFinrankEq h).isEmbedding.secondCountableTopology

theorem zeroExtension_isometry (F : Type) [MetricSpace F] [Zero F] :
    Isometry (toOnePoint : C₀(Space, F) → C(OnePoint Space, F)) := by
  refine isometry_iff_dist_eq.mpr ?_
  intro f g
  rw [← (isometry_toBCF (α := Space) (β := F)).dist_eq f g]
  apply le_antisymm
  · rw [ContinuousMap.dist_le dist_nonneg]
    intro z
    induction z using OnePoint.rec with
    | infty => simp
    | coe x =>
      exact (BoundedContinuousFunction.dist_le (f := f.toBCF) (g := g.toBCF) dist_nonneg).mp le_rfl x
  · rw [BoundedContinuousFunction.dist_le dist_nonneg]
    intro x
    exact ContinuousMap.dist_apply_le_dist (f := f.toOnePoint) (g := g.toOnePoint)
      (x : OnePoint Space)

theorem zeroAtInfty_second (F : Type) [MetricSpace F] [Zero F] [SecondCountableTopology F] :
    SecondCountableTopology C₀(Space, F) := by
  let _ := compactification_second
  exact (zeroExtension_isometry F).isEmbedding.secondCountableTopology

theorem finite_jets (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (n : ℕ) : FiniteDimensional ℝ (FieldDerivative F n) := by
  induction n with
  | zero => exact (continuousMultilinearCurryFin0 ℝ Space F).toLinearEquiv.symm.finiteDimensional
  | succ n ih =>
    let _ : FiniteDimensional ℝ (FieldDerivative F n) := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n+1) => Space) F).toLinearEquiv.symm.finiteDimensional

theorem jets_second (n : ℕ) : SecondCountableTopology (J n) := by
  let _ : FiniteDimensional ℝ (J n) := finite_jets Form n
  let _ := FiniteDimensional.proper ℝ (J n)
  infer_instance

abbrev SmallBlock (n : ℕ) := C₀(Space, J n) × C₀(Space, J n)
abbrev SmallJets := ∀ n : ℕ, SmallBlock n

theorem smallBlock_second (n : ℕ) : SecondCountableTopology (SmallBlock n) := by
  let _ := jets_second n
  let _ := zeroAtInfty_second (J n)
  infer_instance

theorem smallJets_second : SecondCountableTopology SmallJets := by
  let _ := smallBlock_second
  exact inferInstanceAs (SecondCountableTopology (∀ n, SmallBlock n))

def includeBlock (n : ℕ) : SmallBlock n → Block n :=
  Prod.map toBCF toBCF

def includeJets : SmallJets → Jets := Pi.map includeBlock

theorem pair_embedding (F : Type) [MetricSpace F] [Zero F] :
    IsEmbedding (Prod.map toBCF toBCF :
      C₀(Space, F) × C₀(Space, F) → (Space →ᵇ F) × (Space →ᵇ F)) := by
  have h : IsEmbedding (toBCF : C₀(Space, F) → Space →ᵇ F) :=
    (isometry_toBCF (α := Space) (β := F)).isEmbedding
  exact h.prodMap h

theorem includeBlock_embedding (n : ℕ) : IsEmbedding (includeBlock n) :=
  pair_embedding (J n)

theorem includeJets_embedding : IsEmbedding includeJets :=
  IsEmbedding.piMap includeBlock_embedding

theorem small_range {F : Type} [MetricSpace F] [Zero F] (f : Space →ᵇ F) :
    f ∈ range (toBCF : C₀(Space, F) → Space →ᵇ F) ↔ Tendsto f (cocompact Space) (𝓝 0) := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ZeroAtInftyContinuousMapClass.zero_at_infty g
  · intro h
    exact ⟨⟨⟨f,f.continuous⟩,h⟩, rfl⟩

theorem small_closed (F : Type) [MetricSpace F] [Zero F] :
    IsClosed {f : Space →ᵇ F | Tendsto f (cocompact Space) (𝓝 0)} := by
  convert (isClosed_range_toBCF (α := Space) (β := F)) using 1
  exact Set.ext (fun f => (small_range f).symm)


end Weighted
end TruthMines.Results.WeakCosmicCensorship
