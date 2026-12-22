module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Top
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.DenseSpectrum

/-!
# Vacuum spectral interval below a distinguished eigenvalue
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

/-- Restriction to the orthogonal complement does not require that the
transfer be divided by its largest eigenvalue. -/
theorem vacuum_interval (i : T.Index) {r : ℝ} (hr : 0 ≤ r)
    (hrest : ∀ j, j ≠ i → T.value j ≤ r) :
    spectrum ℝ (vacuumRestriction T.op (T.basis i)) ⊆ Set.Icc 0 r := by
  let K := vacuumOrthogonal (T.basis i)
  refine (real_spectrum_subset_iff_norm_le (vacuumRestriction T.op (T.basis i))
    (T.positive.orthogonalProjectionOnto_comp K) hr).mpr ?_
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun x => ?_
  have horth : ⟪T.basis i, (x : H)⟫_ℂ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property
  have h : ‖T.op (x : H)‖ ≤ r * ‖(x : H)‖ := by
    refine T.norm_op_le x hr fun j hj => hrest j ?_
    intro hji
    exact hj (hji.symm ▸ horth)
  change ‖K.orthogonalProjectionOnto (T.op (x : H))‖ ≤ _
  exact (K.norm_projection_orthogonal_le _).trans h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
