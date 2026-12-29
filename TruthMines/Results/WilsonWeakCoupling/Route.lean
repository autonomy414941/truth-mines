module

public import TruthMines.Results.WilsonWeakCoupling.Transport

/-!
# Cycle holonomies and transport to a common basepoint
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel

variable {L : ℕ} [NeZero L]

variable {U : Field L} {R : ℝ}

/-- Transport to a common site, using at most three straight segments. -/
def route (U : Field L) (z : Site L) (F : Frame L) : Frame L :=
  (move U 1 0)^[(z 0).val] ((move U 1 1)^[(z 1).val] ((move U 1 2)^[(z 2).val] F))

private theorem displacement (z : Site L) :
    (z 0).val • axis L 0 + (z 1).val • axis L 1 + (z 2).val • axis L 2 = z := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply]
  fin_cases i <;> simp [axis, nsmul_eq_mul]

theorem route_apply (U : Field L) (z : Site L) (F : Frame L) (x : Site L) :
    route U z F x = F (x+z) * route U z 1 x := by
  unfold route
  let a := (z 0).val
  let b := (z 1).val
  let c := (z 2).val
  have aux (i : Fin 3) (n : ℕ) (G : Frame L) (y : Site L) :
      (move U 1 i)^[n] G y =
        G (y+n • axis L i) * (move U 1 i)^[n] 1 y := by
    rw [move_iter, Pi.one_apply, one_pow, one_mul]
  rw [aux 0 a, aux 1 b, aux 2 c, aux 0 a ((move U 1 1)^[b] ((move U 1 2)^[c] 1)),
    aux 1 b ((move U 1 2)^[c] 1)]
  simp only [mul_assoc]
  have he : x+a • axis L 0 + b • axis L 1 + c • axis L 2 = x+z := by
    rw [add_assoc x, add_assoc x, displacement]
  rw [he]

private theorem extend_path {P T : Frame L → Frame L} (hP : IsMotion P)
    (h : ∀ F, delta (P (T F)) (T (P F)) ≤ R)
    (n : ℕ) (F G : Frame L) :
    delta (P^[n] F) (T (P^[n] G)) ≤ delta F (T G) + n * R := by
  apply (delta_tri _ (P^[n] (T G)) _).trans
  rw [hP.iter n]
  exact add_le_add le_rfl (swap_power hP h n G)

theorem route_swap (h : Control U 1 R) (i : Fin 3) (z : Site L) (F : Frame L) :
    delta ((move U 1 i)^[L] (route U z F)) (route U z ((move U 1 i)^[L] F)) ≤
      3*L*(L*R) := by
  let T := (move U 1 i)^[L]
  have h₁ (j : Fin 3) (G : Frame L) :
      delta (move U 1 j (T G)) (T (move U 1 j G)) ≤ L*R := by
    rw [delta_comm]
    exact swap_power (move_motion U 1 i) (h.swap i j) L G
  have h₂ (j : Fin 3) (A B : Frame L) :
      delta ((move U 1 j)^[(z j).val] A) (T ((move U 1 j)^[(z j).val] B)) ≤
        delta A (T B) + L*(L*R) := by
    refine (extend_path (move_motion U 1 j) (h₁ j) (z j).val A B).trans ?_
    have hn : ((z j).val : ℝ) ≤ L := by exact_mod_cast (z j).val_lt.le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hn
      (mul_nonneg (Nat.cast_nonneg _) h.nonneg))
  rw [delta_comm]
  unfold route
  apply (h₂ 0 _ _).trans
  apply (add_le_add (h₂ 1 _ _) le_rfl).trans
  apply (add_le_add (add_le_add (h₂ 2 _ _) le_rfl) le_rfl).trans
  rw [delta_self]
  exact le_of_eq (by ring)

theorem loop_commutator (h : Control U 1 R) (i j : Fin 3) :
    ∑ x, chord (loop U i x * loop U j x) (loop U j x * loop U i x)^2 ≤ (L*(L*R))^2 := by
  have hc := pow_le_pow_left₀ (delta_nonneg _ _) (swap_powers (move_motion U 1 j)
    (move_motion U 1 i) (h.swap j i) L L 1) 2
  rw [delta_sq] at hc
  simp only [coordinate_loop, Pi.one_apply, one_mul] at hc
  exact hc

end TruthMines.WilsonWeakCoupling
