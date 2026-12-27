module

public import TruthMines.Results.RingSpinMoments.BaseEntries
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Differentiating the angular scale without an inverse series or a division by a vanishing coefficient. -/
@[expose] public noncomputable section
open PowerSeries
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


variable {r : RingData} {H : SymmetricField} {B : MatFn} {x d : FieldFn} {n : Vec}

lemma jet_w (ε : Bool) : jet (direction ε) w = X^2 := by
  simp [w,jet_coord,direction]

lemma jet_w_ne (ε : Bool) : jet (direction ε) w ≠ 0 := by
  rw [jet_w]
  exact pow_ne_zero _ X_ne_zero

lemma jet_w_diff (ε : Bool) :
    derivative (jet (direction ε) w) = 2 * (X : Series) := by
  rw [jet_w,pow_two,Derivation.leibniz,smul_eq_mul,derivative_X]
  ring

lemma jet_w_diff_ne (ε : Bool) : derivative (jet (direction ε) w) ≠ 0 := by
  rw [jet_w_diff]
  have h : (2 : Series) ≠ 0 := by
    intro he
    have hh := congrArg constantCoeff he
    rw [map_ofNat,map_zero] at hh
    exact two_ne_zero hh
  exact mul_ne_zero h X_ne_zero

lemma RingEnd.G_ne (h : RingEnd r H B x d) (ε : Bool) :
    Polynomial.aeval (jet (direction ε) x) r.G ≠ 0 := by
  have he := h.axis (direction_null ε)
  intro hz
  rw [hz,mul_zero] at he
  exact mul_ne_zero (jet_w_ne ε) (pow_ne_zero 2 (jet_ne_of_start h.scale _)) he

lemma RingEnd.axis_derivative (h : RingEnd r H B x d) (ε : Bool) :
    let J := jet (direction ε)
    J d * Polynomial.aeval (J x) (Polynomial.derivative r.G) * J (euler x) =
      2 * Polynomial.aeval (J x) r.G * (J d + J (euler d)) := by
  let J := jet (direction ε)
  let c := algebraMap ℂ Series r.axisFactor
  have he : J w * J d ^ 2 = c * Polynomial.aeval (J x) r.G := h.axis (direction_null ε)
  have hd := congrArg (derivative (R := ℂ)) he
  have hc : c ≠ 0 := by simpa [c] using r.axis_ne
  have hc' : derivative c = 0 := Derivation.map_algebraMap _ _
  rw [Derivation.leibniz, Derivation.leibniz, hc', Derivation.map_aeval,
    show derivative (J w) = 2 * X from jet_w_diff ε] at hd
  rw [pow_two, Derivation.leibniz _ (J d) (J d)] at hd
  simp only [smul_eq_mul] at hd
  have hw : J w = X^2 := jet_w ε
  rw [hw] at he hd
  dsimp only
  rw [jet_euler,jet_euler]
  apply mul_left_cancel₀ hc
  change c * (J d * Polynomial.aeval (J x) (Polynomial.derivative r.G) *
    (X * derivative (J x))) =
    c * (2 * Polynomial.aeval (J x) r.G * (J d + X * derivative (J d)))
  linear_combination -X * J d * hd + 2 * (J d + X * derivative (J d)) * he

end Kelvin

end TruthMines.Results.RingSpinMoments
