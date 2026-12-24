module

public import TruthMines.OddRadon.TwoSheets
public import Mathlib.Tactic.Ring

/-!
# All rectangular multiplication pairings have maximal rank

For fixed flags we interpolate their products with a kernel vector.
For moving flags we interpolate the quotient. The degree bounds differ
by one, just as for the two successive symmetric powers.
-/

@[expose] public section


namespace TruthMines.OddRadon

noncomputable section

open Polynomial Finset

variable {K : Type*} [Field K] [DecidableEq K] {s : Finset K}
  {a b : ℕ} {w r : K → K} {z : K} {A B : K[X]}

theorem left_kernel (hcard : b + 2 ≤ #s)
    (h : ∀ P : K[X], P.natDegree ≤ b → test s w (A * P) = 0) :
    ∃ Q : K[X], Q.natDegree ≤ #s - b - 2 ∧
      ∀ t ∈ s, Q.eval t = w t * A.eval t := by
  refine annihilator hcard (fun t => w t * A.eval t) ?_
  intro P hp
  simpa only [test, eval_mul, mul_assoc] using h P hp

theorem fixed_separates (hr : ∀ t ∈ s, r t ^ 2 = t)
    (hn : #s = a + b + 3) (hab : a ≤ b) :
    Separates s r a b := by
  intro A ha h
  obtain ⟨Q, hq, he⟩ := left_kernel (by omega : b + 2 ≤ #s) h
  refine (square_on_nodes (A := Q) (B := A) (s := s) (by omega) (by omega) ?_).2
  intro t ht
  rw [he t ht, mul_pow, hr t ht]

theorem moving_separates (hr : ∀ t ∈ s, r t ^ 2 = t)
    (hz : ∀ t ∈ s, r t + z ≠ 0)
    (hn : #s = a + b + 2) (hab : a ≤ b) :
    Separates s (moving r z) a b := by
  intro A ha h
  obtain ⟨Q, hq, he⟩ := left_kernel (by omega : b + 2 ≤ #s) h
  have hw : (A - C z * Q).natDegree ≤ a :=
    natDegree_sub_le _ _ |>.trans (max_le ha ((natDegree_C_mul_le _ _).trans (by omega)))
  have hR : ∀ t ∈ s, (A - C z * Q).eval t = r t * Q.eval t := by
    intro t ht
    have hx : (r t + z) * Q.eval t = A.eval t := by
      rw [he t ht, moving, mul_inv_cancel_left₀ (hz t ht)]
    rw [eval_sub, eval_mul, eval_C, ← hx]
    ring
  have hzero := square_on_nodes (A := A - C z * Q) (B := Q) (s := s)
    (by omega) (by omega) (fun t ht => by rw [hR t ht, mul_pow, hr t ht])
  simpa [hzero.2] using hzero.1

theorem insert_identity (hr : ∀ t ∈ s, r t ^ 2 = t)
    (hz : ∀ t ∈ s, r t + z ≠ 0) (hA : A.natDegree + 2 ≤ #s) :
    test s (moving r z) ((X - C (z ^ 2)) * A) = test s r A := by
  have hsum := residue (s := s) (A := A) (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < #s - 1)] at hsum
  have hm : ∀ t ∈ s, moving r z t * (t - z^2) = r t - z := by
    intro t ht
    have he : t - z ^ 2 = (r t + z) * (r t - z) := by
      calc
        _ = r t ^ 2 - z ^ 2 := by rw [hr t ht]
        _ = _ := by ring
    rw [moving, he, inv_mul_cancel_left₀ (hz t ht)]
  unfold test
  rw [← sub_zero (∑ t ∈ s, r t * A.eval t / ∏ u ∈ s.erase t, (t-u)),
    ← mul_zero z, ← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [eval_mul, eval_sub, eval_X, eval_C, ← mul_assoc, hm t ht]
  ring

end

end TruthMines.OddRadon
