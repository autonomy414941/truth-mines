module

public import TruthMines.WilsonWeakCoupling.Cube
public import Mathlib.Tactic.Group

/-!
# Covariant shifts of frames on the three-torus
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel

variable {L : ℕ} [NeZero L]

/-- The squared deviation of a square from flatness is twice its Wilson defect. -/
def bend (U : Field L) (i j : Fin 3) (x : Site L) : ℝ :=
  chord (U i x * U j (x + axis L i)) (U j x * U i (x + axis L j))

/-- Transport a frame from the next site and compare with a constant flat field Q. -/
def move (U : Field L) (Q : Directions) (i : Fin 3) (F : Frame L) : Frame L :=
  fun x => Q i * F (x + axis L i) * (U i x)⁻¹

def back (U : Field L) (Q : Directions) (i : Fin 3) (F : Frame L) : Frame L :=
  fun x => (Q i)⁻¹ * F (x - axis L i) * U i (x - axis L i)

variable (U : Field L) (Q : Directions) (i j : Fin 3)

omit [NeZero L] in
theorem move_back : Function.RightInverse (back U Q i) (move U Q i) := by
  intro F
  funext x
  simp only [move, back, add_sub_cancel_right]
  group

omit [NeZero L] in
theorem back_move : Function.LeftInverse (back U Q i) (move U Q i) := by
  intro F
  funext x
  simp only [move, back, sub_add_cancel]
  group

theorem move_motion : IsMotion (move U Q i) := by
  intro F G
  unfold delta
  simp only [move, chord_right, chord_left]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight (axis L i)) (fun x => chord (F x) (G x) ^ 2)

theorem back_motion : IsMotion (back U Q i) := by
  intro F G
  rw [← move_motion U Q i, move_back U Q i F, move_back U Q i G]

omit [NeZero L] in
theorem move_edge (F : Frame L) (x : Site L) :
    chord (F x) (move U Q i F x) =
      chord (F x * U i x) (Q i * F (x + axis L i)) := by
  rw [← chord_right (U i x) (F x), move, inv_mul_cancel_right]

omit [NeZero L] in
theorem move_switch (h : Q i * Q j = Q j * Q i) (F : Frame L) (x : Site L) :
    chord (move U Q i (move U Q j F) x) (move U Q j (move U Q i F) x) = bend U i j x := by
  have he (a b : Fin 3) :
      move U Q a (move U Q b F) x =
        (Q a * Q b * F (x + axis L a + axis L b)) *
          (U a x * U b (x + axis L a))⁻¹ := by
    unfold move
    group
  rw [he, he j, h, add_right_comm x, chord_left, chord_inverse]
  rfl

/-- Curvature control and commutation of the comparison field. -/
structure Control (R : ℝ) : Prop where
  comm : ∀ i j, Q i * Q j = Q j * Q i
  bend_sq : ∀ i j, ∑ x, bend U i j x ^ 2 ≤ R ^ 2
  nonneg : 0 ≤ R

variable {U Q i j} {R : ℝ}

theorem Control.swap (h : Control U Q R) (i j : Fin 3) (F : Frame L) :
    delta (move U Q i (move U Q j F)) (move U Q j (move U Q i F)) ≤ R := by
  apply le_of_sq_le_sq _ h.nonneg
  simpa only [delta_sq, move_switch U Q i j (h.comm i j)] using h.bend_sq i j

theorem Control.back_swap (h : Control U Q R) (i j : Fin 3) (F : Frame L) :
    delta (back U Q i (move U Q j F)) (move U Q j (back U Q i F)) ≤ R :=
  swap_inverse (move_motion U Q i) (h.swap i j) (move_back U Q i) F

variable (U Q i)

omit [NeZero L] in
theorem move_iter (F : Frame L) (n : ℕ) (x : Site L) :
    (move U Q i)^[n] F x =
      Q i ^ n * F (x + n • axis L i) * (move U 1 i)^[n] 1 x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (move U 1 i)]
    unfold move at *
    rw [ih, succ_nsmul, add_comm (n • axis L i), ← add_assoc, pow_succ', Pi.one_apply]
    group

def loop (U : Field L) (i : Fin 3) : Frame L := (move U 1 i)^[L] 1

omit [NeZero L] in
theorem move_loop (F : Frame L) (x : Site L) :
    (move U Q i)^[L] F x = Q i ^ L * F x * loop U i x := by
  rw [move_iter, axis_period, add_zero, loop]

omit [NeZero L] in
theorem loop_motion (F G : Frame L) (x : Site L) :
    chord ((move U Q i)^[L] F x) ((move U Q i)^[L] G x) = chord (F x) (G x) := by
  rw [move_loop, move_loop, chord_right, chord_left]

omit [NeZero L] in
theorem coordinate_loop (F : Frame L) (x : Site L) :
    (move U 1 i)^[L] F x = F x * loop U i x := by
  rw [move_loop, Pi.one_apply, one_pow, one_mul]

end TruthMines.WilsonWeakCoupling
