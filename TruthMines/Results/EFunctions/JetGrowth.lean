module

public import TruthMines.Results.EFunctions.Clearing
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Height cost of a polynomial connection

A fixed polynomial factor consumes only a fixed power of the degree
bound. Bounding a general binomial convolution by an exponential in
the degree at *each* differentiation would be too expensive.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Polynomial Matrix Finset

variable {B H : ℝ} {M n Q : ℕ}

private lemma jet_poly_mul {a : Poly} {b : Series} (hn : n < Q)
    (hd : a.natDegree ≤ M) (hH : 1 ≤ H) (hB : 0 ≤ B)
    (ha : ∀ i, ‖jet i a‖ ≤ H) (hb : ∀ i, ‖jet i b‖ ≤ B) :
    ‖jet n (↑a*b)‖ ≤ (Q : ℝ)^(M+1) * H * B := by
  rw [jet_mul]
  let U := (Q : ℝ)^M * H * B
  have he (m : ℕ) : ‖(n.choose m : ℚ) * jet m a * jet (n-m) b‖ ≤ U := by
    by_cases hm : m ≤ M
    · have h : (n.choose m : ℝ) ≤ (Q : ℝ)^M := by
        exact_mod_cast ((Nat.choose_le_pow n m).trans
          ((Nat.pow_le_pow_left hn.le _).trans (Nat.pow_le_pow_right (by omega) hm)))
      rw [norm_mul, norm_mul, norm_nat]
      unfold U
      gcongr
      · exact ha m
      · exact hb _
    · rw [jet_poly (hd.trans_lt (lt_of_not_ge hm)), mul_zero, zero_mul, norm_zero]
      unfold U; positivity
  refine (norm_sum_le_of_le _ (fun i (_ : i ∈ range (n+1)) => he i)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, pow_succ']
  have hu : 0 ≤ U := by unfold U; positivity
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : ((n+1 : ℕ) : ℝ) ≤ Q) hu).trans
    (le_of_eq (by unfold U; ring))

variable {I : Type} [Fintype I] {g : Poly} {A : Matrix I I Poly} {p : I → Poly}

lemma Small.step (h : Small p B) (hf : Small (factors g A) H) (hd : StepDegree g A M)
    (hH : 1 ≤ H) (hB : 0 ≤ B)
    (hQ : ∀ i, ((Connection.coordinates g A).op p i).natDegree < Q) :
    Small ((Connection.coordinates g A).op p)
      (((Fintype.card I : ℝ) + 1) * Q^(M+1) * H * B) := by
  intro i n
  by_cases hn : n < Q
  · rw [coordinates_op, Polynomial.coe_add, Polynomial.coe_mul, ← PowerSeries.derivative_coe,
      poly_sum, map_add, map_sum]
    have h₁ (m : ℕ) : ‖jet m (PowerSeries.derivative (p i : Series))‖ ≤ B := by
      rw [jet_derivative]; exact h i _
    have h₂ (j : I) : ‖jet n ↑(A i j * p j)‖ ≤ (Q : ℝ)^(M+1) * H * B := by
      rw [Polynomial.coe_mul]
      exact jet_poly_mul hn (hd.2 i j) hH hB (hf (some (i,j))) (h j)
    refine (norm_add_le _ _).trans ((add_le_add (jet_poly_mul hn hd.1 hH hB (hf none) h₁)
      (norm_sum_le_of_le _ (fun j (_ : j ∈ univ) => h₂ j))).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  · rw [jet_poly ((hQ i).trans_le (le_of_not_gt hn)), norm_zero]
    positivity

lemma Small.iterate {k N : ℕ} (h : Small p B) (hf : Small (factors g A) H)
    (hd : StepDegree g A M) (hH : 1 ≤ H) (hB : 0 ≤ B)
    (hn : DegreeBound p N) (hQ : N+k*M < Q) :
    Small ((Connection.coordinates g A).op^[k] p)
      ((((Fintype.card I : ℝ) + 1) * Q^(M+1) * H)^k * B) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply']
    have h' : N+k*M < Q := by rw [Nat.succ_mul] at hQ; omega
    apply (ih h').step hf hd hH (by positivity)
    intro i
    rw [← Function.iterate_succ_apply' (Connection.coordinates g A).op k p]
    exact (hd.iterate hn _ i).trans_lt hQ

end TruthMines.EFunctions
