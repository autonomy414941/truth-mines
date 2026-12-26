module

public import TruthMines.Results.WilsonSlabOverlap.Temporal

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace

def imag (g : G) : ℍ := (quat g).im
def wrap (g h : G) := g * h * g⁻¹

theorem chord_def (g h : G) : chord g h = ‖quat g - quat h‖ := rfl

theorem chord_one (g : G) : chord g 1 = ‖quat g - 1‖ := by rw [chord_def,quat_one]

theorem chord_product (g h : G) : chord (g*h) 1 ≤ chord g 1 + chord h 1 := by
  simpa using chord_mul g 1 h 1

theorem chord_right_cancel (g h : G) : chord (g*h⁻¹) 1 = chord g h := by
  simpa using chord_right h⁻¹ g h

theorem imag_wrap (g h : G) : imag (wrap g h) = rot g (imag h) := by
  rw [imag,imag,rot_im,rot,wrap,quat_mul,quat_mul,quat_inv]

theorem chord_wrap (g h : G) : chord (wrap g h) 1 = chord h 1 := by
  rw [wrap,chord_right_cancel]
  simpa using chord_left g h 1

theorem imag_le (g : G) : ‖imag g‖ ≤ chord g 1 := by
  rw [chord_one]
  exact norm_im_le_dist _

theorem imag_product (g h : G) :
    ‖imag (g*h) - (imag g + imag h)‖ ≤ chord g 1 * chord h 1 := by
  rw [chord_one,chord_one,← norm_mul]
  refine le_trans ?_ (norm_im_le _)
  rw [sub_mul,mul_sub,one_mul,mul_one]
  simp only [imag,quat_mul,Quaternion.im_sub,Quaternion.im_one]
  apply le_of_eq
  congr 1
  abel

variable {n : ℕ}

def clear (U : Field n) (p : Face n) (r : ℝ) := chord (plaquetteHolonomy U p) 1 ≤ r

theorem clear_iff (U : Field n) (p : Face n) {r : ℝ} (hr : 0 ≤ r) :
    clear U p r ↔ 1 - ((plaquetteHolonomy U p).1.trace.re) / 2 ≤ r^2/2 := by
  have h := chord_sq (plaquetteHolonomy U p) 1
  rw [inv_one,mul_one,SU2WilsonBessel.halfTrace] at h
  unfold clear
  constructor
  · intro he
    nlinarith [pow_le_pow_left₀ (chord_nonneg _ _) he 2]
  · intro he
    exact le_of_sq_le_sq (by linarith) hr

theorem chord_ribbon (U : Field n) (x : Site n) {a : Fin 4} (ha : 0 < a) :
    chord (ribbon U x a) 1 = chord (plaquetteHolonomy U (timeFace x a ha)) 1 := by
  apply le_antisymm <;> apply le_of_sq_le_sq _ (chord_nonneg _ _)
  all_goals
    rw [chord_sq,chord_sq,inv_one,mul_one,mul_one,
      TruthMines.WilsonWeakCoupling.halfTrace_eq,TruthMines.WilsonWeakCoupling.halfTrace_eq,
      ← ribbon_cycle _ _ ha,cycle_re]

theorem edge_transport (U : Field n) (x : Site n) (a : Fin 4) :
    chord (U (upper x a) * (timeLink U (shiftSite x a))⁻¹)
      ((timeLink U x)⁻¹ * U (x,a)) = chord (ribbon U x a) 1 := by
  let A := (timeLink U x)⁻¹ * U (x,a)
  let B := U (upper x a) * (timeLink U (shiftSite x a))⁻¹
  have h : ribbon U x a = A * B⁻¹ := by unfold A B ribbon; group
  rw [h,chord_right_cancel]
  exact TruthMines.WilsonWeakCoupling.chord_comm B A

end TruthMines.Results.WilsonSlabOverlap
