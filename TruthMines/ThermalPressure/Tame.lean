module

public import TruthMines.ThermalPressure.Inside

/-!
# Volume-independent bounds for local words
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- A simultaneous bound for the norm and all one-link commutators.
There is no volume in this bound. -/
structure Tame (A : Op L) (b : ℝ) : Prop where
  base : 1 ≤ b
  norm_le : ‖A‖ ≤ b
  error : ∀ e {q : LinkFn} (hq : Central q),
    ‖linkOp e hq * A - A * linkOp e hq‖ ≤ b * moment q

namespace Tame

variable {A B : Op L} {a b : ℝ}

theorem nonneg (h : Tame A a) : 0 ≤ a := zero_le_one.trans h.base

theorem enlarge (h : Tame A a) (hab : a ≤ b) : Tame A b :=
  ⟨h.base.trans hab, h.norm_le.trans hab, fun e _ hq =>
    (h.error e hq).trans (mul_le_mul_of_nonneg_right hab (moment_nonneg _))⟩

private theorem trivial_error {E : Type*} [NormedRing E] (a : E) : ‖a - a‖ = 0 := by
  rw [sub_self, norm_zero]

theorem one : Tame (1 : Op L) 1 := by
  refine ⟨le_rfl, ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v => by simp), fun e q _ => ?_⟩
  rw [mul_one, one_mul, one_mul, trivial_error (linkOp e ‹Central q›)]
  exact moment_nonneg q

private theorem product_norm {E : Type*} [NormedRing E] (x y : E) {a b : ℝ}
    (ha : ‖x‖ ≤ a) (hb : ‖y‖ ≤ b) : ‖x*y‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg y) ((norm_nonneg x).trans ha))

theorem commutator_mul {E : Type*} [NormedRing E] (x y z : E) {a b d : ℝ}
    (ha : ‖x‖ ≤ a) (hb : ‖y‖ ≤ b) (hu : ‖z*x-x*z‖ ≤ a*d)
    (hv : ‖z*y-y*z‖ ≤ b*d) : ‖z*(x*y)-x*y*z‖ ≤ 2*a*b*d := by
  have he : z * (x*y) - x*y*z = (z*x - x*z) * y + x * (z*y - y*z) := by
    simp only [sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel]
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (product_norm _ _ hu hb)
    (product_norm _ _ ha hv)).trans_eq (by ring))

theorem mul (ha : Tame A a) (hb : Tame B b) : Tame (A * B) (2 * a * b) := by
  have hab : 1 ≤ a*b := one_le_mul_of_one_le_of_one_le ha.base hb.base
  refine ⟨by linarith, (product_norm A B ha.norm_le hb.norm_le).trans (by linarith),
    fun e q hq => ?_⟩
  exact commutator_mul A B (linkOp e hq) ha.norm_le hb.norm_le (ha.error e hq) (hb.error e hq)

theorem link (e : Edge L) {q : LinkFn} (hq : Central q) :
    Tame (linkOp e hq) (1 + size q) := by
  have hp := size_nonneg q
  refine ⟨by linarith, (linkOp_bound e hq).trans (by linarith), ?_⟩
  intro f d hd
  rw [(linkOp_commute f e hd hq).eq, trivial_error (linkOp e hq * linkOp f hd)]
  exact mul_nonneg (by linarith) (moment_nonneg d)

theorem kinetic (s : Finset (Edge L)) {q : LinkFn} (hq : Central q) :
    Tame (layer s hq) ((2 * (1 + size q))^s.card) := by
  induction s using Finset.induction_on with
  | empty => rw [layer_empty, Finset.card_empty, pow_zero]; exact one
  | @insert e s he ih =>
    rw [layer_insert he, Finset.card_insert_of_notMem he, pow_succ']
    exact (link e hq).mul ih

theorem plaquette (f : Face L) : Tame (loop f).M 8 := by
  refine ⟨by norm_num, (loop_bound f).trans (by norm_num),
    fun e _ hq => link_commutator e hq _ (by norm_num) ?_⟩
  intro x U
  have h := face_move e x U f
  rw [faceDefect, faceDefect, sub_sub_sub_cancel_left, abs_sub_comm] at h
  simp only [loop, ContinuousMap.coe_mk, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h

end Tame

end TruthMines.ThermalPressure
