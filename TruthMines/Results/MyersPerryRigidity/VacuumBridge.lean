module
public import TruthMines.Results.MyersPerryRigidity.Statement
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.Statement
import Mathlib.Analysis.Matrix.Order

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian
open Matrix Set
namespace TruthMines.Results.MyersPerryRigidity

def coords : Vec5 ≃L[ℝ] E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)

theorem coords_basis (i : I) : coords (basisVec5 i) = e i := by
  ext j
  change (EuclideanSpace.single i (1 : ℝ)) j = (Pi.single i (1 : ℝ) : E) j
  simp [PiLp.single_apply, Pi.single_apply]

theorem partial_coords (i : I) (f : E → ℝ) (x : Vec5) :
    pderiv5 i (f ∘ coords) x = D i f (coords x) := by
  unfold pderiv5 Coordinate.partialAlong
  rw [coords.comp_right_fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (coords x) (coords (basisVec5 i)) = _
  rw [coords_basis]
  rfl

theorem christoffel_coords (g : MetricField) (x : Vec5) (a i j : I) :
    christoffel5 (g ∘ coords) x a i j = Coordinate.christoffel D g (coords x) a i j := by
  have h (i j k : I) :
      pderiv5 i (fun y => g (coords y) j k) x =
      D i (fun y => g y j k) (coords x) := partial_coords i (fun y => g y j k) x
  simp only [christoffel5, Coordinate.christoffel, h, Function.comp_apply]

theorem ricci_coords (g : MetricField) (x : Vec5) (i j : I) :
    ricci5 (g ∘ coords) x i j =
      Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D g)) (coords x) i j := by
  have h (l a b c : I) :
      pderiv5 l (fun y => Coordinate.christoffel D g (coords y) a b c) x =
      D l (fun y => Coordinate.christoffel D g y a b c) (coords x) :=
    partial_coords l (fun y => Coordinate.christoffel D g y a b c) x
  simp only [ricci5, riemann5, Coordinate.ricci, Coordinate.riemann, christoffel_coords, h]

theorem StationaryVacuum.toIK {g : MetricField} {U : Set E} (h : StationaryVacuum g U) :
    SatisfiesEinsteinVacuum5 (g ∘ coords) (coords ⁻¹' U) where
  isOpen_domain := h.domain.preimage coords.continuous
  smooth i j := (h.smooth i j).comp coords.contDiff.contDiffOn (fun _ hx => hx)
  ricci_zero x hx i j := (ricci_coords g x i j).trans (h.vacuum _ hx i j)
  lorentzian := by
    intro x hx
    change coords x ∈ U at hx
    refine ⟨h.symmetric _ hx, h.determinant _ hx, ?_, ?_⟩
    · by_contra hn
      push Not at hn
      apply (h.determinant _ hx).not_ge
      apply Matrix.PosSemidef.det_nonneg
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      constructor
      · unfold Matrix.IsHermitian
        simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
        exact h.symmetric _ hx
      · intro y
        have hy : 0 ≤ form (g (coords x)) y y := hn (coords.symm y)
        simpa [form, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm,
          mul_assoc] using hy
    · refine ⟨fun i => basisVec5 i.succ, ?_⟩
      intro c hc
      apply h.spatial _ hx (coords (∑ i : Fin 4, c i • basisVec5 i.succ))
      · simp [map_sum, coords_basis, e]
      · obtain ⟨i, hi⟩ := hc
        intro he
        apply hi
        simpa [map_sum, coords_basis, e, Pi.single_apply] using congrFun he i.succ

end TruthMines.Results.MyersPerryRigidity
