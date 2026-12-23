module

public import TruthMines.ThermalPressure.Realized
public import TruthMines.ThermalPressure.ThermalLink

/-!
# An adjacent-time fluctuation for every physical plaquette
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

theorem oscillation_bound {β : ℝ} (hβ : 0 ≤ β) (hL : 2 ≤ L) (f : Face L)
    {u v : State L} {k g : C(Slice L, ℝ)} (hu : Regular β u k) (hv : Regular β v g) :
    fluctuation β * (⟪u, (transfer 2 (cube L) hβ).op v⟫_ℂ).re ≤
      (⟪u, oscillation (loop f).M (transfer 2 (cube L) hβ).op v⟫_ℂ).re := by
  let T := transfer 2 (cube L) hβ
  let B := oscillation (loop f).M T.op
  have hv' : Realized v g := hv.ae
  have h1 := hv'.step hβ
  have h2 := oscillation_rep hβ f hv'
  unfold Realized at h1 h2
  rw [inner_real_law, inner_real_law, ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℂ) u.1 (T.op v).1).re.const_mul _)
    (L2.integrable_inner (𝕜 := ℂ) u.1 (B v).1).re ?_
  filter_upwards [hu.ae,h1,h2] with U h j l
  change fluctuation β * (⟪u.1 U,(T.op v).1 U⟫_ℂ).re ≤ (⟪u.1 U,(B v).1 U⟫_ℂ).re
  change u.1 U = _ at h
  change (T.op v).1 U = _ at j
  change (B v).1 U = _ at l
  rw [RCLike.inner_apply, RCLike.inner_apply, h, j, l, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (variance_weighted hβ hL f hv U (magnetic f U)) (hu.pos U)

set_option maxHeartbeats 650000 in
theorem thermal_oscillation {β : ℝ} (hβ : 0 ≤ β) (hL : 2 ≤ L)
    {p : ℕ} (hp : 4 ≤ p) (f : Face L) :
    let T := transfer 2 (cube L) hβ
    let A := (loop f).M
    fluctuation β ≤ 2 * (thermalSq T p A - (T.pair p 0 1 A).re) := by
  let T := transfer 2 (cube L) hβ
  let A := (loop f).M
  have hs : star A = A := loop_star f
  have hn : 0 < p-1 := by omega
  have hp' : 0 < p := by omega
  have ha := trace_bound hβ (p := p-1) (by omega) T.op (oscillation A T.op) (fluctuation β)⁻¹
    (fun _ _ _ _ hu hv => (le_inv_mul_iff₀ (fluctuation_pos _)).mpr
      (oscillation_bound hβ hL f hu hv))
  have hb : T.insertTrace (p-1) T.op = ↑(T.Z p) := by
    simpa only [one_mul, Nat.sub_add_cancel hp', trace_identity] using trace_right T (p-1) 1
  rw [le_inv_mul_iff₀ (fluctuation_pos _), hb, Complex.ofReal_re, oscillation,
    trace_sub _ hn, trace_add _ hn, trace_add _ hn, trace_right, trace_left,
    Nat.sub_add_cancel hp', Complex.sub_re, Complex.add_re, Complex.add_re] at ha
  change fluctuation β ≤ 2 * (thermalSq T p A - (T.pair p 0 1 A).re)
  apply le_of_mul_le_mul_right _ (T.pos p hp')
  rw [mul_assoc, sub_mul, pair_zero_Z _ hp', pair_one_Z _ hp', hs]
  linarith

end TruthMines.ThermalPressure
