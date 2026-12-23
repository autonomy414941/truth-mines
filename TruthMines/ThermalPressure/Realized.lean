module

public import TruthMines.ThermalPressure.Weighted

/-!
# Real representatives and the double commutator
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

/-- A real representative of a physical vector. -/
def Realized (v : State L) (g : Slice L → ℝ) : Prop :=
  ⇑v.1 =ᵐ[law L] fun U => (g U : ℂ)

namespace Realized

variable {v w : State L} {g k : Slice L → ℝ}

theorem add (hv : Realized v g) (hw : Realized w k) :
    Realized (v+w) (fun U => g U + k U) := by
  unfold Realized at *
  refine (Lp.coeFn_add v.1 w.1).trans ?_
  filter_upwards [hv, hw] with U h j
  rw [Pi.add_apply, h, j, Complex.ofReal_add]

theorem sub (hv : Realized v g) (hw : Realized w k) :
    Realized (v-w) (fun U => g U - k U) := by
  unfold Realized at *
  refine (Lp.coeFn_sub v.1 w.1).trans ?_
  filter_upwards [hv, hw] with U h j
  rw [Pi.sub_apply, h, j, Complex.ofReal_sub]

theorem multiply (hv : Realized v g) (f : Face L) :
    Realized ((loop f).M v) (fun U => magnetic f U * g U) := by
  unfold Realized at *
  refine (observable_apply (loop f) v).trans ?_
  filter_upwards [hv] with U h
  rw [h, Complex.ofReal_mul]
  rfl

theorem step (hv : Realized v g) {β : ℝ} (hβ : 0 ≤ β) :
    Realized ((transfer 2 (cube L) hβ).op v)
      (fun U => ∫ V, bareKernel β U V * g V ∂law L) :=
  (transfer_ae hβ v).trans (Filter.Eventually.of_forall (output_rep hv))

end Realized

/-- The double commutator has kernel proportional to the square of the
difference of two adjacent plaquettes. -/
def oscillation (A T : Op L) : Op L :=
  A*A*T + T*(A*A) - (A*T*A + A*T*A)

theorem oscillation_rep {β : ℝ} (hβ : 0 ≤ β) (f : Face L)
    {v : State L} {g : C(Slice L, ℝ)} (hv : Realized v g) :
    Realized (oscillation (loop f).M (transfer 2 (cube L) hβ).op v) (fun U =>
      ∫ V, (magnetic f U - magnetic f V)^2 * (bareKernel β U V * g V) ∂law L) := by
  let t₀ := ((hv.step hβ).multiply f).multiply f
  let t₁ := ((hv.multiply f).step hβ).multiply f
  let t₂ := ((hv.multiply f).multiply f).step hβ
  unfold Realized
  refine Filter.EventuallyEq.trans ((t₀.add t₂).sub (t₁.add t₁)) ?_
  refine Filter.Eventually.of_forall fun U => ?_
  dsimp only
  have h0 := bare_row_cont β U
  have h1 := (magnetic f).continuous
  have h2 := g.continuous
  have i0 : Integrable (fun V => magnetic f U * (magnetic f U * (bareKernel β U V * g V)))
      (law L) := compact_int (continuous_const.mul (continuous_const.mul (h0.mul h2)))
  have i1 : Integrable (fun V => magnetic f U * (bareKernel β U V * (magnetic f V * g V)))
      (law L) := compact_int (continuous_const.mul (h0.mul (h1.mul h2)))
  have i2 : Integrable (fun V => bareKernel β U V * (magnetic f V * (magnetic f V * g V)))
      (law L) := compact_int (h0.mul (h1.mul (h1.mul h2)))
  simp only [← integral_const_mul]
  rw [← integral_add i0 i2, ← integral_add i1 i1]
  erw [← integral_sub (i0.add i2) (i1.add i1)]
  apply congrArg Complex.ofReal
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only [Pi.add_apply]
  ring

end TruthMines.ThermalPressure
