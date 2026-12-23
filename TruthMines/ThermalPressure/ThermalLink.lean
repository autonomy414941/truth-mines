module

public import TruthMines.ThermalPressure.Compare
public import TruthMines.ThermalPressure.Concentrate

/-!
# An approximate identity uniform in period and volume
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

theorem inner_real_law (u v : State L) :
    (⟪u, v⟫_ℂ).re = ∫ U, (⟪u.1 U, v.1 U⟫_ℂ).re ∂law L := by
  change (⟪u.1, v.1⟫_ℂ).re = _
  rw [L2.inner_def, integral_real (L2.integrable_inner (𝕜 := ℂ) _ _)]

theorem inner_majorant {u v : State L} {f g : C(Slice L, ℝ)} {β : ℝ}
    (hu : Regular β u f) (hv : Regular β v g) (A : Op L) (c : ℝ)
    (h1 : ∀ᵐ U ∂law L, ‖(A u).1 U‖ ≤ c * f U)
    (h2 : ∀ᵐ U ∂law L, ‖(A v).1 U‖ ≤ c * g U) :
    (⟪u, (star A * A) v⟫_ℂ).re ≤ c^2 * (⟪u,v⟫_ℂ).re := by
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_real_law, inner_real_law, ← integral_const_mul]
  refine integral_mono_ae (L2.integrable_inner (𝕜 := ℂ) (A u).1 (A v).1).re
    ((L2.integrable_inner (𝕜 := ℂ) u.1 v.1).re.const_mul _) ?_
  filter_upwards [hu.ae, hv.ae, h1, h2] with U ha hb hs ht
  change (⟪(A u).1 U, (A v).1 U⟫_ℂ).re ≤ _ * (⟪u.1 U, v.1 U⟫_ℂ).re
  change u.1 U = _ at ha
  change v.1 U = _ at hb
  apply (Complex.re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul hs ht (norm_nonneg _) ((norm_nonneg _).trans hs)).trans_eq
  rw [ha, hb, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- One-link control in the thermal norm. The period does not enter
the bound, and the norm of the inverse filter does not occur. -/
theorem thermal_link {β δ : ℝ} (hβ : 0 ≤ β) {p : ℕ} (hp : 3 ≤ p)
    (e : Edge L) {q : LinkFn} (hq : Central q) (ha : Near δ q) :
    thermalSq (transfer 2 (cube L) hβ) p (linkOp e hq - 1) ≤
      ((1+modulus β)*δ)^2 := by
  let T := transfer 2 (cube L) hβ
  let A := linkOp e hq - 1
  apply le_of_mul_le_mul_right _ (T.pos p (by omega))
  rw [pair_zero_Z _ (by omega)]
  have ht := trace_bound hβ hp (star A * A) 1 (((1+modulus β)*δ)^2)
    (fun _ _ _ _ hu hv => inner_majorant hu hv A _ (hu.link_ae_bound e hq ha)
      (hv.link_ae_bound e hq ha))
  rwa [trace_identity, Complex.ofReal_re] at ht

end TruthMines.ThermalPressure
