module

public import TruthMines.Results.WilsonWeakCoupling.Circle
public import TruthMines.Results.WilsonWeakCoupling.Cube

/-!
# Approximation by a single circle via the largest vector part
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel
open scoped Quaternion
open Real

private theorem norm_sq (a : ℍ) : ‖a‖^2 =
    a.re^2 + a.imI^2 + a.imJ^2 + a.imK^2 := by
  rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def]
  simp
  ring

private theorem comm_sq (a b : ℍ) :
    ‖a*b-b*a‖^2 = 4*(‖a.im‖^2*‖b.im‖^2 - (inner ℝ a.im b.im)^2) := by
  rw [norm_sq, norm_sq, norm_sq, Quaternion.inner_def]
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

private theorem Pole.approx_angle (e : Pole) (U : SUN 2) :
    ∃ t : ℝ, |t| ≤ 4 ∧ chord U (e.atAngle t)^2 ≤
      2 * (‖(quat U).im‖^2 - (inner ℝ e.u (quat U).im)^2) := by
  obtain ⟨s,hs,hc,hd⟩ := angle_data U
  let a := (quat U).im
  let d := inner ℝ e.u a
  have hl : |d| ≤ ‖a‖ := by
    simpa only [e.unit, one_mul] using abs_real_inner_le_norm e.u a
  have hi : ∃ t, |t| ≤ 4 ∧ cos t = (quat U).re ∧ sin t ^ 2 = ‖a‖^2 ∧
      sin t * d = ‖a‖ * |d| := by
    rcases le_total 0 d with h|h
    · exact ⟨s,hs,hc,congrArg (· ^2) hd,by rw [hd, abs_of_nonneg h]⟩
    · refine ⟨-s,by rw [abs_neg]; exact hs, by rw [cos_neg, hc], ?_, ?_⟩
      · rw [sin_neg, neg_sq, hd]
      · rw [sin_neg, hd, abs_of_nonpos h, mul_neg, neg_mul]
  obtain ⟨t, ht, h₁, h₂, h₃⟩ := hi
  refine ⟨t,ht,?_⟩
  rw [chord_comm, chord, e.coords, h₁]
  have hq : (quat U).re • (1:ℍ) + sin t • e.u - quat U = sin t • e.u - a := by
    unfold a
    exact sub_eq_sub_iff_add_eq_add.mpr (by
      rw [add_right_comm, decompose, add_comm])
  rw [hq, norm_sub_sq_real, real_inner_smul_left, norm_smul, e.unit, mul_one,
    Real.norm_eq_abs, sq_abs, h₂]
  change ‖a‖ ^ 2 - 2 * (sin t * d) + ‖a‖^2 ≤ 2 * (‖a‖^2 - d^2)
  rw [h₃]
  have he := mul_le_mul_of_nonneg_right hl (abs_nonneg d)
  rw [← pow_two, sq_abs] at he
  linarith only [he]

/-- Use the imaginary axis of a group element V. Every U whose vector
part is no longer than that of V lies within the square root of its
commutation error of the corresponding circle. This includes central V. -/
private theorem circle_control (V : SUN 2) :
    ∃ e : Pole, ∀ U : SUN 2, ‖(quat U).im‖ ≤ ‖(quat V).im‖ →
      ∃ t : ℝ, |t| ≤ 4 ∧ chord U (e.atAngle t)^2 ≤ chord (V*U) (U*V) := by
  let a := (quat V).im
  obtain ⟨e,he⟩ := polar a (Quaternion.re_im _)
  refine ⟨e, fun U hu => ?_⟩
  obtain ⟨t,ht,hd⟩ := e.approx_angle U
  let b := (quat U).im
  let d := inner ℝ e.u b
  let p := ‖b‖^2 - d^2
  have hp : 0 ≤ p := by change chord U (e.atAngle t)^2 ≤ 2*p at hd; nlinarith
  have hm : p ≤ ‖a‖^2 :=
    (sub_le_self _ (sq_nonneg d)).trans (pow_le_pow_left₀ (norm_nonneg _) hu 2)
  have hid : chord (V*U) (U*V)^2 = 4 * (‖a‖^2 * p) := by
    have hdot : inner ℝ a b = ‖a‖ * d := (congrArg (fun x => inner ℝ x b) he).trans
      (real_inner_smul_left e.u b ‖a‖)
    rw [chord, quat_mul, quat_mul, comm_sq]
    change 4 * (‖a‖^2 * ‖b‖^2 - (inner ℝ a b)^2) = _
    rw [hdot]
    unfold p
    ring
  refine ⟨t,ht,hd.trans (le_of_sq_le_sq ?_ (chord_nonneg _ _))⟩
  change (2*p)^2 ≤ chord (V*U) (U*V)^2
  rw [hid]
  linarith only [mul_le_mul_of_nonneg_right hm hp]

theorem common_circle (P : Directions) :
    ∃ (k : Fin 3) (e : Pole) (t : Fin 3 → ℝ), (∀ i, |t i| ≤ 4) ∧
      ∀ i, chord (P i) (e.atAngle (t i))^2 ≤ chord (P k * P i) (P i * P k) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j => ‖(quat (P j)).im‖)
    Finset.univ_nonempty
  obtain ⟨e,he⟩ := circle_control (P k)
  choose t ht hu using fun i => he (P i) (hk i (Finset.mem_univ i))
  exact ⟨k,e,t,ht,hu⟩

end TruthMines.WilsonWeakCoupling
