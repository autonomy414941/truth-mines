module

public import TruthMines.ThermalPressure.Accuracy
public import TruthMines.ThermalPressure.Oscillation

/-!
# Operator commutators from one-link variations of a multiplier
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

theorem turn_ae (e : Edge L) (x : Spin) (v : All L) :
    ⇑(turn e x v) =ᵐ[law L] (fun U => v (move e x U)) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_mul_right (law L) (Pi.mulSingle e x))

theorem full_multiplier (F : Obs L) (v : State L) :
    (F.M v).1 = continuousL2Multiplier (law L) F.1 v.1 := by
  apply Lp.ext
  exact (observable_apply _ _).trans (continuousL2Multiplier_ae _ _ _).symm

private theorem turn_error (e : Edge L) (x : Spin) (F : Obs L)
    {b : ℝ} (hb : 0 ≤ b) (hf : ∀ U, ‖F.1 (move e x U) - F.1 U‖ ≤ b) (v : State L) :
    ‖turn e x (F.M v).1 - continuousL2Multiplier (law L) F.1 (turn e x v.1)‖ ≤ b * ‖v‖ := by
  have hn : ‖b • turn e x v.1‖ = b * ‖v‖ := by
    rw [norm_smul, turn_norm, Real.norm_of_nonneg hb]; rfl
  rw [← hn]
  apply Lp.norm_le_norm_of_ae_le
  have hm : MeasurePreserving (move e x) (law L) (law L) :=
    measurePreserving_mul_right (law L) (Pi.mulSingle e x)
  have hu := hm.quasiMeasurePreserving.ae_eq_comp (observable_apply F v)
  filter_upwards [Lp.coeFn_sub (turn e x (F.M v).1)
    (continuousL2Multiplier (law L) F.1 (turn e x v.1)), turn_ae e x (F.M v).1,
    hu, turn_ae e x v.1, continuousL2Multiplier_ae (law L) F.1 (turn e x v.1),
    Lp.coeFn_smul b (turn e x v.1)] with U hs h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h2
  rw [hs, Pi.sub_apply, h1, h2, h4, h5, Pi.smul_apply, h3, ← sub_mul, norm_mul,
    norm_smul, Real.norm_of_nonneg hb]
  exact mul_le_mul_of_nonneg_right (hf U) (norm_nonneg _)

theorem link_commutator (e : Edge L) {q : LinkFn} (hq : Central q)
    (F : Obs L) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x U, ‖F.1 (move e x U) - F.1 U‖ ≤ b * chord x 1) :
    ‖linkOp e hq * F.M - F.M * linkOp e hq‖ ≤ b * moment q := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hb (moment_nonneg q)) fun v => ?_
  let B := continuousL2Multiplier (law L) F.1
  change ‖(linkOp e hq (F.M v)).1 - (F.M (linkOp e hq v)).1‖ ≤ _
  rw [linkOp_apply, full_multiplier F (linkOp e hq v), linkOp_apply,
    convolve_apply, convolve_apply, ← B.integral_comp_comm (turn_integrable e q v.1)]
  have hi : Integrable (fun x => B (q x • turn e x v.1)) linkHaar :=
    compact_int (B.continuous.comp (q.continuous.smul (turn_continuous e v.1)))
  rw [← integral_sub (turn_integrable e q (F.M v).1) hi]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hj : Integrable (fun x => b * (‖q x‖ * chord x 1) * ‖v‖) linkHaar :=
    compact_int ((continuous_const.mul (q.continuous.norm.mul chord_continuous)).mul
      continuous_const)
  rw [moment, ← integral_const_mul, ← integral_mul_const]
  apply integral_mono ((turn_integrable e q (F.M v).1).sub hi).norm hj
  intro x
  dsimp only [Pi.sub_apply]
  rw [map_smul, ← smul_sub, norm_smul]
  apply (mul_le_mul_of_nonneg_left (turn_error e x F (mul_nonneg hb (chord_nonneg _ _))
    (hf x) v) (norm_nonneg _)).trans_eq
  ring

theorem link_commute_of_fixed (e : Edge L) {q : LinkFn} (hq : Central q)
    (F : Obs L) (hf : ∀ x U, F.1 (move e x U) = F.1 U) :
    Commute (linkOp e hq) F.M := by
  have h := link_commutator e hq F (le_refl 0) (fun x U => by rw [hf]; simp)
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end TruthMines.ThermalPressure
