module

public import TruthMines.Results.WilsonSlabOverlap.Square

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion
variable {n : ℕ} {x : Site n} {a c : Fin 4} {r : ℝ}

/-- Short holonomies required on the six faces of one small cell. -/
structure ClearCell (U : Field n) (x : Site n) (a c : Fin 4) (r : ℝ) : Prop where
  lower : chord (square U x a c) 1 ≤ r
  upper : chord (square U (shiftSite x 0) a c) 1 ≤ r
  left : chord (ribbon U x a) 1 ≤ r
  left' : chord (ribbon U (shiftSite x a) c) 1 ≤ r
  right : chord (ribbon U x c) 1 ≤ r
  right' : chord (ribbon U (shiftSite x c) a) 1 ≤ r

theorem four_errors (a b c d : ℍ) :
    ‖a+b-c-d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ :=
  (norm_sub_le _ _).trans (add_le_add_left
    ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)

def observed (U : Field n) (x : Site n) (a c : Fin 4) :=
  stairSum U x a c - stairSum U x c a

theorem observed_estimate {U : Field n} (h : ClearCell U x a c r) :
    ‖observed U x a c -
      (rot (timeLink U x)⁻¹ (imag (square U x a c)) - imag (square U (shiftSite x 0) a c))‖
      ≤ 6 * r ^ 2 := by
  let T := wrap (timeLink U x)⁻¹ (square U x a c)
  let B := square U (shiftSite x 0) a c
  let F := stair U x a c
  let H := stair U x c a
  let P := stairSum U x a c
  let Q := stairSum U x c a
  have hr := (chord_nonneg _ _).trans h.lower
  have hT : chord T 1 ≤ r := by unfold T; rw [chord_wrap]; exact h.lower
  have he : F * B = T * H := stair_square U x a c
  have ⟨hF,hP⟩ := stair_bounds U x a c h.left h.left'
  have ⟨hH,hQ⟩ := stair_bounds U x c a h.right h.right'
  have h₁ := (imag_product F B).trans
    (mul_le_mul hF h.upper (chord_nonneg _ _) (by positivity))
  have h₂ := (imag_product T H).trans (mul_le_mul hT hH (chord_nonneg _ _) hr)
  rw [← imag_wrap]
  change ‖P - Q - (imag T - imag B)‖ ≤ _
  have hi : P - Q - (imag T - imag B) =
      (imag H - Q) + (imag (T * H) - (imag T + imag H)) -
      (imag F - P) - (imag (F * B) - (imag F + imag B)) := by rw [he]; abel
  rw [hi]
  refine (four_errors _ _ _ _).trans ((add_le_add (add_le_add (add_le_add hQ h₂)
    hP) h₁).trans_eq ?_)
  ring

def toAnchor (s : G) (A : G) := rot s⁻¹ (imag A)

theorem cell_difference {U W : Field n} (ha : 0 < a) (hc : 0 < c)
    (h : ClearCell U x a c r) (h' : ClearCell (refresh U W) x a c r) :
    ‖(observed U x a c - observed (refresh U W) x a c) -
      (toAnchor (timeLink U x) (square U x a c) -
        toAnchor (timeLink (refresh U W) x) (square U x a c))‖ ≤ 12 * r ^ 2 := by
  have h₂ := observed_estimate h'
  rw [square_refresh U W x ha hc,square_refresh U W _ ha hc] at h₂
  have hy := (norm_sub_le _ _).trans (add_le_add (observed_estimate h) h₂)
  rw [show 12*r^2 = 6*r^2 + 6*r^2 by ring]
  refine le_trans (le_of_eq ?_) hy
  unfold toAnchor
  congr 1
  abel

end TruthMines.Results.WilsonSlabOverlap
