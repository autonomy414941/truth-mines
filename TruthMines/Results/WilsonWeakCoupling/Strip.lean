module

public import TruthMines.Results.WilsonWeakCoupling.Cuts

/-!
# Joining transported boundary frames along a cyclic strip
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel

namespace Cut

variable {L r : ℕ} [NeZero L] (P : Cut L r) (U : Field L) (Q : Directions)
  (i : Fin 3) (F : Frame L)

def left (d : ZMod L) : Frame L := (back U Q i)^[P.a d] F

def right (d : ZMod L) : Frame L := (move U Q i)^[P.b d] F

def interpolate (z : ZMod L) (R : SUN 2) (x : Site L) : SUN 2 :=
  let d := x i + z
  join R (P.left U Q i F d x) (P.right U Q i F d x) (P.point d)

omit [NeZero L] in
theorem interpolate_along (z : ZMod L) (R : SUN 2) (x : Site L) :
    let d := x i + z
    let A := P.left U Q i F d x
    let B := P.right U Q i F d x
    P.interpolate U Q i F z R (x + axis L i) =
      join R ((Q i)⁻¹ * A * U i x) ((Q i)⁻¹ * B * U i x) (P.point d + P.rate d) := by
  let d := x i + z
  have hd : (x + axis L i) i + z = d+1 := by
    rw [Pi.add_apply, axis_apply, add_right_comm]
  change join R (P.left U Q i F ((x + axis L i) i + z) _) _ _ = _
  simp only [hd]
  rcases P.next d with ⟨ha,hb⟩|⟨ha,hb⟩
  · have h₀ : P.point (d+1) = 0 := by simp [point, ha]
    have h₁ : P.point d + P.rate d = 1 := by
      unfold point rate
      rw [hb, Nat.cast_one, ← add_one_mul]
      exact mul_inv_cancel₀ (by positivity)
    rw [h₀, h₁, join_zero, join_one, left, ha, Function.iterate_zero_apply, right, hb,
      Function.iterate_one]
    unfold move
    group
  · have h₁ : P.point d + P.rate d = P.point (d+1) := by
      unfold point rate
      rw [ha, ← hb, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_right_comm
        (P.a d : ℝ) 1, ← add_assoc, ← add_one_mul]
    have he : P.left U Q i F (d+1) (x+axis L i) =
        (Q i)⁻¹ * P.left U Q i F d x * U i x := by
      rw [left, ha, Function.iterate_succ_apply']
      simp [back, left]
    have he' : P.right U Q i F (d+1) (x+axis L i) =
        (Q i)⁻¹ * P.right U Q i F d x * U i x := by
      rw [right, right, ← hb, Function.iterate_succ_apply', move]
      group
    rw [h₁, he, he']

omit [NeZero L] in
theorem interpolate_across (z : ZMod L) (R : SUN 2) (x : Site L)
    {j : Fin 3} (hne : j ≠ i) :
    let d := x i + z
    P.interpolate U Q i F z R (x + axis L j) =
      join R (P.left U Q i F d (x + axis L j)) (P.right U Q i F d (x + axis L j))
        (P.point d) := by
  simp only [interpolate, Pi.add_apply, axis_ne hne.symm, add_zero]

theorem mismatch (d : ZMod L) :
    delta (P.left U Q i F d) (P.right U Q i F d) =
      delta F ((move U Q i)^[P.a d + P.b d] F) := by
  rw [← (move_motion U Q i).iter (P.a d), left, right,
    (move_back U Q i).iterate (P.a d) F, Function.iterate_add_apply]

omit [NeZero L] in
theorem cycle_error (z : ZMod L) (R : SUN 2) (x : Site L) (j : Fin 3) :
    let d := x i + z
    let G := P.interpolate U Q i F z R
    let A := P.left U Q i F d
    let B := P.right U Q i F d
    chord (G x) ((move U Q j)^[L] G x)^2 ≤
      128 * chord (A x) (B x)^2 + 2 * chord (A x) ((move U Q j)^[L] A x)^2 := by
  intro d G A B
  have h : chord (A x) (G x) ≤ 4 * chord (A x) (B x) :=
    join_close R (A x) (B x) (P.point_mem d)
  have e := chord_tri (G x) (A x) ((move U Q j)^[L] G x)
  have e' := chord_tri (A x) ((move U Q j)^[L] A x) ((move U Q j)^[L] G x)
  rw [loop_motion] at e'
  rw [chord_comm (G x) (A x)] at e
  have hu : chord (G x) ((move U Q j)^[L] G x) ≤
      8 * chord (A x) (B x) + chord (A x) ((move U Q j)^[L] A x) := by linarith only [e,e',h]
  apply (pow_le_pow_left₀ (chord_nonneg _ _) hu 2).trans
  linarith only [sq_nonneg (8 * chord (A x) (B x) - chord (A x) ((move U Q j)^[L] A x))]

end Cut

end TruthMines.WilsonWeakCoupling
