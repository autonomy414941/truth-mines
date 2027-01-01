module

public import TruthMines.Core.Analysis.FluidKinetic.CollisionOperator
public import TruthMines.Core.MeasureTheory.SphereMeasure
public import TruthMines.Core.MeasureTheory.OrthogonalHaar

/-!
# Euclidean symmetries of the collision operator

The Boltzmann collision operator commutes with translations of velocity space (Galilean invariance)
and with linear isometries (isotropy). Through the action of `O(d)` from
`TruthMines.Core.MeasureTheory.OrthogonalHaar`, which is transitive on spheres, the operator maps
isotropic densities to isotropic functions.

## References

* C. Cercignani, *The Boltzmann Equation and Its Applications*, Section II.4.
* C. Villani, *A review of mathematical topics in collisional kinetic theory*, Section 1.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped RealInnerProductSpace Pointwise

namespace TruthMines.Core.Analysis.FluidKinetic

open TruthMines.Core.MeasureTheory.SphereMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

namespace CollisionKernel

variable (K : CollisionKernel)

/-- **Galilean invariance** of the collision operator. -/
theorem collisionOperator_comp_add (f : E → ℝ) (u v : E) :
    K.collisionOperator (fun z => f (z + u)) v = K.collisionOperator f (v + u) := by
  have hmp : MeasurePreserving ((MeasurableEquiv.addRight u).prodCongr
      (MeasurableEquiv.refl (sphere (0 : E) 1)))
      ((volume : Measure E).prod (volume : Measure E).toSphere)
      ((volume : Measure E).prod (volume : Measure E).toSphere) :=
    (measurePreserving_add_right volume u).prod (MeasurePreserving.id _)
  unfold collisionOperator
  rw [← hmp.integral_comp' fun y => K.netFlux f ((v + u, y.1), y.2)]
  congr 1 with y
  change _ = K.netFlux f ((v + u, y.1 + u), y.2)
  have e : v + u - (y.1 + u) = v - y.1 := by abel
  refine (K.netFlux_eq (fun z => f (z + u)) v y.1 y.2).trans ?_
  rw [netFlux_eq, e, add_right_comm y.1 u, add_sub_right_comm v u]

/-- **Isotropy** of the collision operator: it commutes with linear isometries. -/
theorem collisionOperator_comp_isometry (f : E → ℝ) (R : E ≃ₗᵢ[ℝ] E) (v : E) :
    K.collisionOperator (f ∘ R) v = K.collisionOperator f (R v) := by
  have hmp : MeasurePreserving (R.toMeasurableEquiv.prodCongr (sphereEquiv R))
      ((volume : Measure E).prod (volume : Measure E).toSphere)
      ((volume : Measure E).prod (volume : Measure E).toSphere) :=
    R.measurePreserving.prod (measurePreserving_sphereEquiv R)
  unfold collisionOperator
  rw [← hmp.integral_comp' fun y => K.netFlux f ((R v, y.1), y.2)]
  congr 1 with y
  change _ = K.netFlux f ((R v, R y.1), sphereMap R y.2)
  refine (K.netFlux_eq (f ∘ R) v y.1 y.2).trans ?_
  rw [netFlux_eq, coe_sphereMap, ← map_sub, R.norm_map, R.inner_map_map, ← R.map_smul, ← map_sub,
    ← map_add]
  rfl

/-- The collision operator maps isotropic densities on `ℝ^d` to isotropic functions. -/
theorem collisionOperator_isotropic {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ v w, ‖v‖ = ‖w‖ → f v = f w) (v w : EuclideanSpace ℝ (Fin d)) (hvw : ‖v‖ = ‖w‖) :
    K.collisionOperator f v = K.collisionOperator f w := by
  obtain ⟨g, hg⟩ : ∃ g : TruthMines.Core.MeasureTheory.OrthogonalHaar.Orth d, TruthMines.Core.MeasureTheory.OrthogonalHaar.orthApply g v = w := by
    rcases eq_or_ne v 0 with rfl | hv
    · have hw : w = 0 := by simpa using hvw.symm
      exact ⟨1, by rw [TruthMines.Core.MeasureTheory.OrthogonalHaar.orthApply_one, hw]⟩
    · have hw : w ≠ 0 := fun h => hv (by simpa [h] using hvw)
      obtain ⟨g, hg⟩ := TruthMines.Core.MeasureTheory.OrthogonalHaar.exists_orth_apply_eq (norm_smul_inv_norm (𝕜 := ℝ) hv)
        (norm_smul_inv_norm (𝕜 := ℝ) hw)
      refine ⟨g, ?_⟩
      rw [TruthMines.Core.MeasureTheory.OrthogonalHaar.orthApply_smul] at hg
      have hn : ‖w‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hw)
      exact smul_right_injective _ hn (by simpa [hvw] using hg)
  have hR := K.collisionOperator_comp_isometry f (TruthMines.Core.MeasureTheory.OrthogonalHaar.orthToLinearIsometryEquiv g) v
  rw [TruthMines.Core.MeasureTheory.OrthogonalHaar.orthToLinearIsometryEquiv_apply, hg] at hR
  rw [← hR]
  congr 1
  funext z
  exact hf _ _ (TruthMines.Core.MeasureTheory.OrthogonalHaar.norm_orthApply g z).symm

end CollisionKernel

end TruthMines.Core.Analysis.FluidKinetic
