module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Compact `SU(N)` Bi-Invariant Probability Haar Measure

Compactness, topological group structure, and normalized bi-invariant Borel probability Haar
measure `sunHaar N` on `SUN N := Matrix.specialUnitaryGroup (Fin N) ℂ`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-- The special unitary gauge group `SU(N)` of `N × N` complex unitary matrices of determinant `1`. -/
abbrev SUN (N : ℕ) := Matrix.specialUnitaryGroup (Fin N) ℂ

/-! ## Section 1: Compactness and Bi-Invariant Probability Haar Measure on `SU(N)` -/

instance instCompactSpaceSUN (N : ℕ) : CompactSpace (SUN N) := by
  have hclosed : IsClosed (Matrix.specialUnitaryGroup (Fin N) ℂ :
      Set (Matrix (Fin N) (Fin N) ℂ)) := by
    have heq : (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) =
        (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) ∩
          Matrix.det ⁻¹' {1} := by
      ext A
      simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Matrix.mem_specialUnitaryGroup_iff]
    rw [heq]
    exact isClosed_unitary.inter (isClosed_singleton.preimage continuous_id.matrix_det)
  let box : Set (Matrix (Fin N) (Fin N) ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hsub : (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) ⊆ box := by
    intro A hA i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entry_norm_bound_of_unitary
      ((Matrix.mem_specialUnitaryGroup_iff.mp hA).1) i j
  exact isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hclosed hsub)

instance instIsTopologicalGroupSUN (N : ℕ) : IsTopologicalGroup (SUN N) where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

noncomputable instance instMeasurableSpaceSUN (N : ℕ) : MeasurableSpace (SUN N) := borel (SUN N)

instance instBorelSpaceSUN (N : ℕ) : BorelSpace (SUN N) := ⟨rfl⟩

instance instSecondCountableMatrixComplex (N : ℕ) :
    SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
  change SecondCountableTopology (Fin N → Fin N → ℂ)
  infer_instance

instance instSecondCountableSUN (N : ℕ) : SecondCountableTopology (SUN N) :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- The full compact group `SU(N)` as a `PositiveCompacts` normalization set. -/
noncomputable def sunUniv (N : ℕ) : TopologicalSpace.PositiveCompacts (SUN N) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- Normalized bi-invariant Borel probability Haar measure on `SU(N)`. -/
noncomputable def sunHaar (N : ℕ) : Measure (SUN N) :=
  Measure.haarMeasure (sunUniv N)

theorem sunHaar_univ (N : ℕ) : sunHaar N Set.univ = 1 :=
  Measure.haarMeasure_self

instance instIsProbabilityMeasureSUNHaar (N : ℕ) : IsProbabilityMeasure (sunHaar N) :=
  ⟨sunHaar_univ N⟩

instance instIsHaarMeasureSUNHaar (N : ℕ) : Measure.IsHaarMeasure (sunHaar N) :=
  Measure.isHaarMeasure_haarMeasure (sunUniv N)

instance instIsMulRightInvariantSUNHaar (N : ℕ) : Measure.IsMulRightInvariant (sunHaar N) where
  map_mul_right_eq_self g := by
    let _ := (sunHaar N).isFiniteMeasure_map (· * g)
    symm
    change Measure.haarMeasure (sunUniv N) = (sunHaar N).map (· * g)
    apply (Measure.haarMeasure_eq_iff (sunUniv N) ((sunHaar N).map (· * g))).2
    change (sunHaar N).map (· * g) Set.univ = 1
    rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ, sunHaar_univ]

instance instIsInvInvariantSUNHaar (N : ℕ) : Measure.IsInvInvariant (sunHaar N) where
  inv_eq_self := by
    symm
    change Measure.haarMeasure (sunUniv N) = (sunHaar N).inv
    apply (Measure.haarMeasure_eq_iff (sunUniv N) ((sunHaar N).inv)).2
    change (Measure.map Inv.inv (sunHaar N)) Set.univ = 1
    rw [Measure.map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ, sunHaar_univ]

namespace CompactGraph

/-- Restriction of the actual unitary matrix representation to the
canonical special unitary gauge group. -/
def sunUnitaryInclusion (N : ℕ) : SUN N →* Matrix.unitaryGroup (Fin N) ℂ where
  toFun g := ⟨g.1, (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_sunUnitaryInclusion (N : ℕ) : Continuous (sunUnitaryInclusion N) :=
  continuous_subtype_val.subtype_mk _

theorem injective_sunUnitaryInclusion (N : ℕ) : Function.Injective (sunUnitaryInclusion N) :=
  fun _ _ h => Subtype.ext (congrArg (fun g : Matrix.unitaryGroup (Fin N) ℂ => g.1) h)

end CompactGraph

end TruthMines.Core.MeasureTheory.GaugeTheory
