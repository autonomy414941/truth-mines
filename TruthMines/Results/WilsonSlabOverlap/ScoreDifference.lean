module

public import TruthMines.Results.WilsonSlabOverlap.SquareEstimate
public import TruthMines.Results.WilsonSlabOverlap.Line
public import TruthMines.Results.WilsonSlabOverlap.Relative

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion
variable {n : ℕ} [NeZero n]

def arm (U : Field n) (x : Site n) (a c : Fin 4) :=
  score U (upper x a) + rot (U (upper x a)) (score U (upper (shiftSite x a) c))

theorem arm_change (hn : 2 ≤ n) (U W : Field n) {x : Site n} (hx : x 0 = 0)
    {a c : Fin 4} (ha : 0 < a) (hc : 0 < c) :
    arm U x a c - arm (refresh U W) x a c = stairSum U x a c - stairSum (refresh U W) x a c := by
  have hy : shiftSite x a 0 = 0 := (shift_other x ha.ne').trans hx
  rw [arm,arm,stairSum,stairSum,refresh_upper U W x ha]
  have h (p q s t : ℍ) : p + q - (s+t) = (p-s)+(q-t) := by abel
  rw [h,← rot_sub,score_change hn U W hx ha,score_change hn U W hy hc]
  unfold imag
  rw [rot_sub]
  abel

def contrast (U : Field n) (x : Site n) (a c : Fin 4) (Q : G) :=
  rot Q (arm U x a c - arm U x c a)

theorem contrast_change (hn : 2 ≤ n) (U W : Field n) {x : Site n} (hx : x 0 = 0)
    {a c : Fin 4} (ha : 0 < a) (hc : 0 < c) (Q : G) :
    contrast U x a c Q - contrast (refresh U W) x a c Q =
      rot Q (observed U x a c - observed (refresh U W) x a c) := by
  rw [contrast,contrast,← rot_sub]
  congr 1
  rw [show ∀ p q s t : ℍ, p - q - (s-t) = p - s - (q-t) by intros; abel,
    arm_change hn U W hx ha hc,arm_change hn U W hx hc ha]
  unfold observed
  abel

omit [NeZero n] in
theorem change_anchor {k r : ℝ} (P Q A u v : G)
    (h : chord (Q * v⁻¹) (u⁻¹ * P) ≤ k * r) (hA : chord A 1 ≤ r) :
    ‖rot Q (toAnchor v A) - rot u⁻¹ (rot P (imag A))‖ ≤ 2*k*r^2 := by
  rw [toAnchor,← rot_mul,← rot_mul]
  refine (rot_close _ _ _).trans ?_
  rw [← chord_def]
  have hr := (chord_nonneg A 1).trans hA
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num))
    ((imag_le A).trans hA) (norm_nonneg _) (by linarith [chord_nonneg (Q*v⁻¹) (u⁻¹*P)])).trans_eq
    (by ring)

theorem transported_contrast (hn : 2 ≤ n) (U W : Field n) {a c : Fin 4}
    (ha : 0 < a) (hc : 0 < c) (z x : Site n) (hx : x 0 = 0) (P Q : G) {k r : ℝ}
    (h : ClearCell U x a c r) (h' : ClearCell (refresh U W) x a c r)
    (hp : chord (Q * (timeLink U x)⁻¹) ((timeLink U z)⁻¹ * P) ≤ k*r)
    (hp' : chord (Q * (timeLink (refresh U W) x)⁻¹) ((timeLink (refresh U W) z)⁻¹ * P) ≤ k*r) :
    ‖contrast U x a c Q - contrast (refresh U W) x a c Q -
      delta (timeLink U z) (timeLink (refresh U W) z) (rot P (imag (square U x a c)))‖
      ≤ (12 + 4*k)*r^2 := by
  let V := refresh U W
  let A := square U x a c
  let R := rot Q (observed U x a c - observed V x a c)
  let f (T : Field n) := rot Q (toAnchor (timeLink T x) A)
  let g (T : Field n) := rot (timeLink T z)⁻¹ (rot P (imag A))
  have h₁ : ‖R - (f U - f V)‖ ≤ 12*r^2 := by
    unfold f R
    rw [← rot_sub,← rot_sub,rot_norm]
    exact cell_difference ha hc h h'
  have h₂ : ‖(f U - g U) - (f V - g V)‖ ≤ 2*k*r^2 + 2*k*r^2 :=
    (norm_sub_le _ _).trans (add_le_add (change_anchor _ _ _ _ _ hp h.lower)
      (change_anchor _ _ _ _ _ hp' h.lower))
  rw [contrast_change hn U W hx ha hc Q,delta_apply]
  change ‖R - (g U - g V)‖ ≤ _
  rw [show R - (g U - g V) = R - (f U - f V) + ((f U - g U) - (f V - g V)) by abel]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end TruthMines.Results.WilsonSlabOverlap
