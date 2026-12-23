module

public import TruthMines.ThermalPressure.Rows
public import TruthMines.ThermalPressure.WallBound

/-!
# Uniform local comparison for Wilson kernel columns
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- Independent of the spatial period. The constant accounts for the
incident half weights and a single temporal term. -/
def rate (β : ℝ) : ℝ := 322 * |β|

theorem rate_nonneg (β : ℝ) : 0 ≤ rate β := by unfold rate; positivity

private theorem moving_move (e : Edge L) (x : Spin) (U V : Slice L) :
    |moving (move e x U) V - moving U V| ≤ 2 * chord x 1 := by
  rw [moving_comm, moving_comm U, moving, moving, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single e]
  · rw [sub_sub_sub_cancel_left, abs_sub_comm]
    refine (trace_lip _ _).trans ?_
    rw [chord_right]
    exact mul_le_mul_of_nonneg_left (chord_move e e x U) (by norm_num)
  · intro i _ hi
    rw [fixed hi, sub_self]
  simp

theorem bare_formula {β : ℝ} (hβ : 0 ≤ β) (U V : Slice L) :
    bareKernel β U V = Real.exp (-(β * moving U V +
      spatialActionOnSlice β (sliceLift U)/2 + spatialActionOnSlice β (sliceLift V)/2)) := by
  rw [bareKernel, bare_eq, Real.sq_sqrt hβ]

theorem bare_move {β : ℝ} (hβ : 0 ≤ β) (e : Edge L) (x : Spin) (U V : Slice L) :
    bareKernel β (move e x U) V ≤
      Real.exp (rate β * chord x 1) * bareKernel β U V := by
  rw [bare_formula hβ, bare_formula hβ, ← Real.exp_add, Real.exp_le_exp, rate]
  have ha := action_move e x U β
  have hm := moving_move e x U V
  rw [abs_of_nonneg hβ] at ha ⊢
  linarith [(abs_le.mp ha).1, mul_le_mul_of_nonneg_left (abs_le.mp hm).1 hβ]

theorem bare_move_right {β : ℝ} (hβ : 0 ≤ β) (e : Edge L) (x : Spin) (U V : Slice L) :
    bareKernel β U (move e x V) ≤
      Real.exp (rate β * chord x 1) * bareKernel β U V := by
  rw [bare_symm, bare_symm β U V]
  exact bare_move hβ e x V U

theorem move_gauge (e : Edge L) (x : Spin) (g : Gauge L) (U : Slice L) :
    sliceGauge g (move e x U) =
      move e (g (sliceGraphTarget e) * x * (g (sliceGraphTarget e))⁻¹) (sliceGauge g U) := by
  funext i
  rw [sliceGauge_apply]
  by_cases h : i = e
  · subst i
    rw [moved, moved, sliceGauge_apply]
    unfold sliceGraphTarget
    group
  rw [fixed h, fixed h, sliceGauge_apply]

omit [NeZero L] in
theorem move_inverse (e : Edge L) (x : Spin) (U : Slice L) :
    move e x⁻¹ (move e x U) = U := by
  simp only [move, Pi.mulSingle_inv, mul_inv_cancel_right]

theorem inverse_chord (x : Spin) : chord x⁻¹ 1 = chord x 1 := by
  simpa only [inv_one] using chord_inverse x 1

/-- A comparison for the nonnegative continuous representatives of all
transfer columns, including powers. -/
structure Regular (β : ℝ) (v : State L) (f : C(Slice L, ℝ)) : Prop where
  ae : ⇑v.1 =ᵐ[law L] fun U => (f U : ℂ)
  pos : ∀ U, 0 ≤ f U
  ratio : ∀ e x U, f (move e x U) ≤ Real.exp (rate β * chord x 1) * f U

def modulus (β : ℝ) : ℝ := Real.exp (2 * rate β) * rate β

theorem modulus_nonneg (β : ℝ) : 0 ≤ modulus β :=
  mul_nonneg (Real.exp_pos _).le (rate_nonneg β)

theorem Regular.variation {β : ℝ} {v : State L} {f : C(Slice L, ℝ)} (h : Regular β v f)
    (e : Edge L) (x : Spin) (U : Slice L) :
    |f (move e x U) - f U| ≤ (modulus β * chord x 1) * f U := by
  let a := rate β * chord x 1
  have ha : 0 ≤ a := mul_nonneg (rate_nonneg β) (chord_nonneg _ _)
  have h1 : Real.exp a - 1 ≤ modulus β * chord x 1 := by
    have hb := exp_difference (x := a) (y := 0) (c := 2 * rate β)
      (by unfold a; nlinarith [mul_le_mul_of_nonneg_left (chord_le_two x 1) (rate_nonneg β)])
      (mul_nonneg (by norm_num) (rate_nonneg β))
    rw [sub_zero, abs_of_nonneg ha, Real.exp_zero] at hb
    exact (le_abs_self _).trans (hb.trans_eq (by unfold a modulus; ring))
  have h2 : f U ≤ Real.exp a * f (move e x U) := by
    have hh := h.ratio e x⁻¹ (move e x U)
    rwa [move_inverse, inverse_chord] at hh
  have h3 : f (move e x U) ≤ Real.exp a * f U := h.ratio _ _ _
  rw [abs_le]
  have hu := mul_le_mul_of_nonneg_right h1 (h.pos U)
  have hl : f U - f (move e x U) ≤ (Real.exp a - 1) * f U := by
    rcases le_total (f (move e x U)) (f U) with hv|hv
    · linarith [mul_le_mul_of_nonneg_left hv
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ha))]
    linarith [mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ha)) (h.pos U)]
  constructor <;> linarith

end TruthMines.ThermalPressure
