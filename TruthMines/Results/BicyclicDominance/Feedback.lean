module

public import TruthMines.Results.BicyclicDominance.Statement

/-!
# A shift with one feedback row over a possibly noncommutative ring
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicDominance

open Finset TruthMines.Results.BicyclicCoinvariants
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

variable {m : ℕ} {R : Type} [Ring R]

open Matrix

abbrev Square (R : Type) (m : ℕ) := Matrix (Fin m) (Fin m) R

/-- All but the last row read the following coordinate. -/
def Shift (S : Square R (m+1)) : Prop :=
  ∀ (i : Fin m) (j : Fin (m+1)), S i.castSucc j = (1 : Square R (m+1)) i.succ j

private def close (B C : R) (u v : Fin (m+1)) : Square R (m+1) :=
  Matrix.of fun i j ↦ Fin.lastCases
    ((1 : Square R (m+1)) 0 j - B * (1 : Square R (m+1)) u j -
      C * (1 : Square R (m+1)) v j)
    (fun k ↦ (1 : Square R (m+1)) k.succ j) i

private theorem shift_close (B C : R) (u v : Fin (m+1)) : Shift (close B C u v) := by
  intro i j
  simp [close]

private theorem last_close (B C : R) (u v j : Fin (m+1)) :
    close B C u v (Fin.last m) j =
      (1 : Square R (m+1)) 0 j - B * (1 : Square R (m+1)) u j -
        C * (1 : Square R (m+1)) v j := by
  simp [close]

private theorem comm_close {B C A : R} (h : Commute A B) (g : Commute A C)
    (u v : Fin (m+1)) : Commute (scalar _ A) (close B C u v) := by
  show _ * _ = _ * _
  ext i j
  rw [scalar_apply, diagonal_mul, mul_diagonal]
  induction i using Fin.lastCases with
  | cast i =>
    rw [shift_close B C u v i]
    simp [Matrix.one_apply, mul_ite, ite_mul]
  | last =>
    rw [last_close]
    simp only [mul_sub, sub_mul, ← mul_assoc A B, ← mul_assoc A C, h.eq, g.eq]
    simp [Matrix.one_apply, mul_ite, ite_mul]

private theorem shift_mul {S : Square R (m+1)} (hs : Shift S)
    (T : Square R (m+1)) (i : Fin m) (j : Fin (m+1)) :
    (S*T) i.castSucc j = T i.succ j := by
  simp [Matrix.mul_apply, hs i, Matrix.one_apply]

private theorem first_row {S : Square R (m+1)} (hs : Shift S)
    (i j : Fin (m+1)) : (S ^ i.val) 0 j = (1 : Square R (m+1)) i j := by
  induction i using Fin.induction generalizing j with
  | zero => simp
  | succ i ih =>
    rw [Fin.val_succ, pow_succ, Matrix.mul_apply]
    change ∑ k, (S ^ i.castSucc.val) 0 k * S k j = _
    simp_rw [ih]
    simpa only [← Matrix.mul_apply, Matrix.one_mul] using
      (show ((1 : Square R (m+1))*S) i.castSucc j = _ by rw [one_mul, hs i])

private theorem close_equation {B C : R} (h : Commute B C) (u v : Fin (m+1)) :
    let S := close B C u v
    S^(m+1) + scalar _ B * S^u.val + scalar _ C * S^v.val = 1 := by
  intro S
  let D := S^(m+1) + scalar _ B * S^u.val + scalar _ C * S^v.val
  have hc : Commute D S :=
    (((Commute.refl S).pow_left _).add_left
      ((comm_close (Commute.refl B) h u v).mul_left ((Commute.refl S).pow_left _))).add_left
      ((comm_close h.symm (Commute.refl C) u v).mul_left ((Commute.refl S).pow_left _))
  have hs : Shift S := shift_close _ _ _ _
  have he (j : Fin (m+1)) : (S^(m+1)) 0 j = S (Fin.last m) j := by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [show m = (Fin.last m).val from rfl, first_row hs]
    rw [← Matrix.mul_apply, Matrix.one_mul]
  change D = 1
  ext i j
  induction i using Fin.induction generalizing j with
  | zero =>
    unfold D
    rw [Matrix.add_apply, Matrix.add_apply, he, scalar_apply, scalar_apply,
      diagonal_mul, diagonal_mul, first_row hs, first_row hs]
    unfold S
    rw [last_close]
    abel
  | succ i ih =>
    rw [← shift_mul hs D i, ← hc.eq, Matrix.mul_apply]
    simp_rw [ih]
    rw [← Matrix.mul_apply, Matrix.one_mul, hs i]

/-- Closing a chain to make the perturbed linear term invertible. -/
theorem linear_shift (A : R) (m : ℕ) :
    ∃ S : Square R (m+1), Shift S ∧ (scalar _ A + S)*S^m = 1 := by
  let u : Fin (m+1) := Fin.last m
  refine ⟨close A 0 u u, shift_close _ _ _ _, ?_⟩
  rw [add_mul, ← pow_succ', add_comm (scalar _ A * _)]
  simpa [u] using close_equation (Commute.zero_right A) u u

/-- Closing a chain so that after reduction modulo p the new slope
has no eigenvalue in the prime field. -/
theorem pencil_shift (H : R) (k m : ℕ) (hk : 2 ≤ k) (hm : k ≤ m+1) :
    ∃ S : Square R (m+1), Shift S ∧ Commute (scalar _ H) S ∧
      (S^k + scalar _ (H^k-H) - S)*S^(m+1-k) = 1 := by
  let u : Fin (m+1) := ⟨m+1-k, by omega⟩
  let v : Fin (m+1) := ⟨m+1-k+1, by omega⟩
  have h : Commute H (H^k-H) := ((Commute.refl H).pow_right _).sub_right (Commute.refl H)
  refine ⟨close (H^k-H) (-1) u v, shift_close _ _ _ _,
    comm_close h (Commute.one_right _).neg_right u v, ?_⟩
  rw [sub_mul, add_mul, ← pow_add, Nat.add_sub_of_le hm, ← pow_succ']
  simpa only [map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg] using
    close_equation (Commute.one_right (H^k-H)).neg_right u v

end TruthMines.Results.BicyclicDominance
