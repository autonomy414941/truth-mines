module

public import TruthMines.ThermalPressure.Positive

/-!
# A volume-independent Haar variance in each ordinary spatial plaquette
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

open scoped Quaternion

/-- Haar mean square. Only strict positivity is needed. -/
def spread : ℝ := ∫ x, (halfTrace x)^2 ∂linkHaar

theorem spread_pos : 0 < spread := by
  have hc : Continuous (fun x : Spin => (halfTrace x)^2) := continuous_halfTrace.pow 2
  exact integral_pos_of_integrable_nonneg_nonzero (x := (1 : Spin)) hc (compact_int hc)
    (fun _ => sq_nonneg _) (by simp [halfTrace_eq])

theorem trace_variance (a : ℝ) :
    spread ≤ ∫ x, (a - halfTrace x)^2 ∂linkHaar := by
  let y := unquat (-1 : ℍ) (by simp)
  have he (x : Spin) : halfTrace (y*x) = -halfTrace x := by
    simp only [halfTrace_eq, y, quat_mul, quat_unquat, neg_one_mul, Quaternion.re_neg]
  let F (x : Spin) := (a - halfTrace x)^2
  have hc : Continuous F := (continuous_const.sub continuous_halfTrace).pow _
  have hd : Continuous (fun x : Spin => F (y*x)) := hc.comp (continuous_const.mul continuous_id)
  have h : 2 * spread ≤ (∫ x, F (y*x) ∂linkHaar) + ∫ x, F x ∂linkHaar := by
    rw [spread, ← integral_const_mul, ← integral_add (compact_int hd) (compact_int hc)]
    refine integral_mono (compact_int (continuous_const.mul (continuous_halfTrace.pow 2)))
      (compact_int (hd.add hc)) fun x => ?_
    dsimp only [Pi.add_apply, F]
    rw [he]
    nlinarith [sq_nonneg a]
  rw [integral_mul_left_eq_self] at h
  change spread ≤ ∫ x, F x ∂linkHaar
  linarith

/-- Real-valued plaquette multiplier before embedding into complex L². -/
def magnetic (f : Face L) : C(Slice L, ℝ) :=
  ⟨fun V => halfTrace (plaquetteHolonomy (sliceLift V) f.1),
    continuous_halfTrace.comp ((continuous_plaquetteHolonomy f.1).comp continuous_sliceLift)⟩

omit [NeZero L] in
private theorem shifted (hL : 2 ≤ L) (a : Point L) (j : Fin 4) (hj : j ≠ 0) :
    shiftSite a j ≠ a := by
  intro he
  have h := congrFun he j
  rw [shiftSite, Function.update_self, add_eq_left] at h
  have : Fact (1 < L) := ⟨hL⟩
  have hn : (1 : ZMod (sliceLengths (cube L) j)) ≠ 0 := by
    revert hj
    refine Fin.cases ?_ (fun k _ => ?_) j
    · exact fun h0 => (h0 rfl).elim
    exact one_ne_zero (α := ZMod L)
  exact hn h

omit [NeZero L] in
theorem magnetic_variance (hL : 2 ≤ L) (f : Face L) (U : Slice L) (a : ℝ) :
    spread ≤ ∫ x, (a - magnetic f (move (first f) x U))^2 ∂linkHaar := by
  have hb : second f ≠ first f :=
    fun he => f.1.2.ne (congrArg (fun e : Edge L => e.1.2) he).symm
  have hc : third f ≠ first f :=
    fun he => shifted hL _ _ (both_ne L f) (congrArg (fun e : Edge L => e.1.1) he)
  have hd : fourth f ≠ first f :=
    fun he => f.1.2.ne (congrArg (fun e : Edge L => e.1.2) he).symm
  let b := U (first f)
  let c := U (second f) * ((U (third f))⁻¹ * (U (fourth f))⁻¹)
  have he (x : Spin) : magnetic f (move (first f) x U) = halfTrace (b*x*c) := by
    simp only [magnetic, ContinuousMap.coe_mk, face_formula, moved, fixed hb, fixed hc, fixed hd,
      b, c, mul_assoc]
  simp only [he]
  rw [integral_mul_left_eq_self (fun x => (a - halfTrace (x*c))^2),
    integral_mul_right_eq_self (fun x => (a - halfTrace x)^2)]
  exact trace_variance a

end TruthMines.ThermalPressure
