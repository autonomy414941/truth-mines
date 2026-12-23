module

public import TruthMines.ThermalPressure.Factor
public import TruthMines.ThermalPressure.Trace

/-!
# Continuous physical Wilson rows representing the thermal trace
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- Kernel at coupling β before projection. -/
def bareKernel (β : ℝ) (U V : Slice L) : ℝ := (bare L (Real.sqrt β)).K U V

theorem bare_positive (β : ℝ) (U V : Slice L) : 0 < bareKernel β U V :=
  (bare _ _).pos U V

theorem bare_symm (β : ℝ) (U V : Slice L) : bareKernel β U V = bareKernel β V U :=
  (bare _ _).sym U V

theorem bare_continuous (L : ℕ) [NeZero L] (β : ℝ) :
    Continuous (Function.uncurry (bareKernel (L := L) β)) :=
  (bare _ _).cont

def bareRows (L : ℕ) [NeZero L] (β : ℝ) : C(Slice L, C(Slice L, ℂ)) :=
  ContinuousMap.curry ⟨fun p => (bareKernel β p.1 p.2 : ℂ),
    Complex.continuous_ofReal.comp (bare_continuous L β)⟩

/-- Projection is on the open end of a row, so its argument can be
any physical vector. -/
def rows (L : ℕ) [NeZero L] (β : ℝ) : C(Slice L, State L) :=
  ⟨fun U => (gaugeFixed (S := cube L) (N := 2)).orthogonalProjectionOnto
    (sliceToLp (bareRows L β U)), (gaugeFixed (S := cube L) (N := 2)).orthogonalProjectionOnto.continuous.comp
      (sliceToLp.continuous.comp (bareRows L β).continuous)⟩

theorem rows_lp (β : ℝ) (U : Slice L) :
    (rows L β U).1 = sliceToLp (gaussContinuous (bareRows L β U)) := by
  rw [← gaussProjection_toLp, gaussProjection_eq_starProjection]
  rfl

theorem rows_inner (β : ℝ) (U : Slice L) (v : State L) :
    ⟪rows L β U, v⟫_ℂ = output (Real.sqrt β) v U := by
  unfold rows
  rw [ContinuousMap.coe_mk, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    L2.inner_def, output_eq]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞))
    (law L) (𝕜 := ℂ) (bareRows L β U)] with V hv
  change sliceToLp (bareRows L β U) V = (bareKernel β U V : ℂ) at hv
  rw [hv, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  rfl

theorem transfer_ae {β : ℝ} (hβ : 0 ≤ β) (v : State L) :
    ⇑((transfer 2 (cube L) hβ).op v).1 =ᵐ[law L] ⇑(output (Real.sqrt β) v) := by
  rw [op_eq]
  have h := physical_output (Real.sqrt β) v
  rwa [Real.sq_sqrt hβ] at h

theorem rows_pair {β : ℝ} (hβ : 0 ≤ β) (u v : State L) :
    ∫ U, ⟪u, rows L β U⟫_ℂ * ⟪rows L β U, v⟫_ℂ ∂law L =
      ⟪(transfer 2 (cube L) hβ).op u, (transfer 2 (cube L) hβ).op v⟫_ℂ := by
  let T := transfer 2 (cube L) hβ
  change _ = ⟪(T.op u).1, (T.op v).1⟫_ℂ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [transfer_ae hβ u, transfer_ae hβ v] with U hu hv
  change (T.op u).1 U = _ at hu
  change (T.op v).1 U = _ at hv
  rw [RCLike.inner_apply, hu, hv, ← rows_inner, ← rows_inner]
  exact (congrArg (fun z : ℂ => z * ⟪rows L β U, v⟫_ℂ)
    (inner_conj_symm u (rows L β U) (𝕜 := ℂ)).symm).trans (mul_comm _ _)

theorem slice_trace {β : ℝ} (hβ : 0 ≤ β) (A : Op L) {n : ℕ} (hn : 0 < n) :
    (transfer 2 (cube L) hβ).insertTrace (n+2) A =
      ∫ U, ⟪rows L β U, A (((transfer 2 (cube L) hβ).op^n) (rows L β U))⟫_ℂ ∂law L :=
  trace_integral _ _ _ (rows_pair hβ) A hn

end TruthMines.ThermalPressure
