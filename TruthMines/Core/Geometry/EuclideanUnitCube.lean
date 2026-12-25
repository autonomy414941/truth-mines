module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The Euclidean open unit cube and its Lebesgue volume, shared by
lattice counting and quantitative Fourier cell estimates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set MeasureTheory

namespace TruthMines.Core.Geometry

/-- The open unit cube `(0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def openUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, 0 < x k ∧ x k < 1}

theorem isOpen_openUnitCube (d : ℕ) : IsOpen (openUnitCube d) := by
  have heq : openUnitCube d = ⋂ k : Fin d,
      {x : EuclideanSpace ℝ (Fin d) | 0 < x k} ∩ {x : EuclideanSpace ℝ (Fin d) | x k < 1} := by
    ext x
    simp [openUnitCube]
  rw [heq]
  refine isOpen_iInter_of_finite fun k => ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => x k) :=
    PiLp.continuous_apply 2 (fun _ => ℝ) k
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

theorem measurableSet_openUnitCube (d : ℕ) : MeasurableSet (openUnitCube d) :=
  (isOpen_openUnitCube d).measurableSet

theorem volume_openUnitCube (d : ℕ) : volume (openUnitCube d) = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage (measurableSet_openUnitCube d).nullMeasurableSet]
  have he : (WithLp.toLp 2 ⁻¹' openUnitCube d) = Set.pi Set.univ (fun _ : Fin d => Ioo (0:ℝ) 1) := by
    ext x
    simp [openUnitCube,Set.mem_pi]
  rw [he]
  exact (Real.volume_pi_Ioo (a := (0 : Fin d → ℝ)) (b := 1)).trans (by simp)

end TruthMines.Core.Geometry
