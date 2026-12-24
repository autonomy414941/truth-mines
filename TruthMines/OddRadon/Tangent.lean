module

public import TruthMines.OddRadon.Strata

/-!
# The flag at a simple pole of the moving hyperplane

Its tangent functional is the fixed pairing with precisely one sheet
exchanged. The resulting rank tests are independent of this choice.
-/

@[expose] public section


namespace TruthMines.OddRadon

noncomputable section

open Polynomial Finset

variable {K : Type*} [Field K] [DecidableEq K] {s : Finset K}
  {a b : ℕ} {w r : K → K} {z : K} {A B : K[X]}

def reverseAt (r : K → K) (c t : K) : K :=
  if t = c then -r t else r t

theorem square_reverse (hr : ∀ t ∈ s, r t ^ 2 = t) (c : K) :
    ∀ t ∈ s, reverseAt r c t ^ 2 = t := by
  intro t ht
  unfold reverseAt
  split <;> simp [hr t ht]

theorem tangent (hr : ∀ t ∈ s, r t ^ 2 = t) {c : K} (hc : c ∈ s)
    (hA : A.natDegree + 2 ≤ #s) :
    test s (moving r (-r c)) ((X - C c) * A) = test s (reverseAt r c) A := by
  have hsum := residue (s := s) (A := A) (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < #s - 1)] at hsum
  have hm : ∀ t ∈ s, moving r (-r c) t * (t - c) = reverseAt r c t + r c := by
    intro t ht
    by_cases heq : t = c
    · simp [heq, reverseAt]
    have hne : r t + -r c ≠ 0 := by
      rw [← sub_eq_add_neg]
      refine sub_ne_zero.mpr fun he => heq ?_
      calc
        t = r t ^ 2 := (hr t ht).symm
        _ = c := by rw [he, hr c hc]
    have he : t - c = (r t + -r c) * (r t + r c) := by
      calc
        _ = r t ^ 2 - r c ^ 2 := by rw [hr t ht, hr c hc]
        _ = _ := by ring
    rw [moving, he, inv_mul_cancel_left₀ hne, reverseAt, ite_eq_right heq]
  unfold test
  rw [← add_zero (∑ t ∈ s, reverseAt r c t * A.eval t / ∏ u ∈ s.erase t, (t-u)),
    ← mul_zero (r c), ← hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [eval_mul, eval_sub, eval_X, eval_C, ← mul_assoc, hm t ht]
  ring


theorem pole_strata {d : ℕ} (hn : #s = d + 3) (hr : ∀ t ∈ s, r t ^ 2 = t)
    (c : K) : FullOn s (reverseAt r c) d := by
  intro J hj a b hab hd A ha h
  have hc := Finset.card_sdiff_of_subset hj
  apply fixed_separates (s := s \ J) (r := reverseAt r c) (a := a) (b := b)
    (fun t ht => square_reverse hr c t (mem_sdiff.mp ht).1) (by omega) hab A ha
  intro B hb
  rw [← remove hj]
  exact h B hb

theorem infinity_separates (hr : ∀ t ∈ s, r t ^ 2 = t)
    (hn : #s = a + b + 2) (hab : a ≤ b) :
    Separates s r a b := by
  intro A ha h
  obtain ⟨Q, hq, he⟩ := left_kernel (by omega : b + 2 ≤ #s) h
  refine (square_on_nodes (A := Q) (B := A) (s := s) (by omega) (by omega) ?_).2
  intro t ht
  rw [he t ht, mul_pow, hr t ht]

theorem infinity_strata {d : ℕ} (hn : #s = d + 2) (hr : ∀ t ∈ s, r t ^ 2 = t) :
    FullOn s r d := by
  intro J hj a b hab hd A ha h
  have hc := Finset.card_sdiff_of_subset hj
  apply infinity_separates (s := s \ J) (r := r) (a := a) (b := b)
    (fun t ht => hr t (mem_sdiff.mp ht).1) (by omega) hab A ha
  intro B hb
  rw [← remove hj]
  exact h B hb

end

end TruthMines.OddRadon
