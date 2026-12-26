module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Weighted diagonal dominance for an incidence matrix

A rational sum-of-squares proof of the rank criterion in Horsley,
*Generalising Fisher's inequality to coverings and packings*, Lemma 6.
-/

@[expose] public section

namespace TruthMines.Results.PairCoveringBounds

open Finset

variable {I : Type} [Fintype I]

private lemma cross_nonneg (A : I → I → ℚ) (sym : ∀ i j, A i j = A j i)
    (nn : ∀ i j, 0 ≤ A i j) (u : I → ℚ) :
    0 ≤ (∑ i, u i * (∑ j, A i j * u j)) + ∑ i, (∑ j, A i j) * (u i)^2 := by
  have H : 0 ≤ ∑ i, ∑ j, (A i j * (u i)^2 + A i j * (u j)^2 +
      2 * (u i * (A i j * u j))) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    convert mul_nonneg (nn i j) (sq_nonneg (u i + u j)) using 1
    ring
  have hsym : (∑ i, ∑ j, A i j * (u j)^2) = ∑ i, ∑ j, A i j * (u i)^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym j i]
  simp only [sum_add_distrib, hsym, ← mul_sum, ← sum_mul] at H
  linarith

private lemma gram_independent [DecidableEq I] {b : ℕ} (X : I → Fin b → ℚ)
    (A : I → I → ℚ) (diag w : I → ℚ) (lam : ℚ) (hlam : 0 ≤ lam)
    (sym : ∀ i j, A i j = A j i) (nn : ∀ i j, 0 ≤ A i j)
    (dom : ∀ i, ∑ j, A i j < diag i)
    (gram : ∀ i j, ∑ k, X i k * X j k =
      A i j + (if i = j then diag i else 0) + lam * w i * w j) :
    LinearIndependent ℚ X := by
  rw [Fintype.linearIndependent_iff]
  intro u hu z
  by_contra hz
  have col (k : Fin b) : ∑ j, u j * X j k = 0 := by
    simpa [Finset.sum_apply] using congrFun hu k
  have row (i : I) :
      ∑ j, A i j * u j + diag i * u i + lam * w i * (∑ j, w j * u j) = 0 := by
    calc
      _ = ∑ j, (A i j + (if i = j then diag i else 0) + lam * w i * w j) * u j := by
        simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq,
          mem_univ, ite_true, mul_assoc, mul_sum]
      _ = ∑ k, X i k * ∑ j, u j * X j k := by
        simp only [← gram, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
      _ = 0 := by simp [col]
  have total : (∑ i, u i * (∑ j, A i j * u j)) + (∑ i, diag i * (u i)^2) +
      lam * (∑ j, w j * u j)^2 = 0 := by
    calc
      _ = ∑ i, u i * ((∑ j, A i j * u j) + diag i * u i +
            lam * w i * (∑ j, w j * u j)) := by
        rw [sq (∑ j, w j * u j), ← mul_assoc, mul_sum,
          ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = 0 := by simp [row]
  have gap : (∑ i, (∑ j, A i j) * (u i)^2) < ∑ i, diag i * (u i)^2 := by
    refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (dom i).le (sq_nonneg _))
      ⟨z, mem_univ _, mul_lt_mul_of_pos_right (dom z) (sq_pos_of_ne_zero hz)⟩
  linarith only [gap, total, cross_nonneg A sym nn u,
    mul_nonneg hlam (sq_nonneg (∑ j, w j * u j))]

/-- On a subset of points, strict weighted diagonal dominance after
subtracting a constant from the Gram matrix forces at least as many blocks. -/
theorem rank_bound {V : Type} [DecidableEq V] {b : ℕ} (s : Finset V)
    (X : V → Fin b → ℕ) (E : V → V → ℕ) (diag w : V → ℕ) (lam : ℕ)
    (sym : ∀ i j, E i j = E j i)
    (dom : ∀ i ∈ s, ∑ j ∈ s, E i j * w j < diag i * w i)
    (gram : ∀ i j, ∑ k, X i k * X j k =
      E i j + (if i = j then diag i else 0) + lam) : s.card ≤ b := by
  let Y : s → Fin b → ℚ := fun i k => (w i : ℚ) * X i k
  let A : s → s → ℚ := fun i j => (w i : ℚ) * (E i j * (w j : ℚ))
  have hli : LinearIndependent ℚ Y := by
    apply gram_independent Y A (fun i => (w i : ℚ) * (diag i * (w i : ℚ)))
      (fun i => (w i : ℚ)) lam (Nat.cast_nonneg _)
    · intro i j
      dsimp [A]
      rw [sym i j]
      ring
    · intro i j
      dsimp [A]
      positivity
    · intro i
      dsimp [A]
      rw [← mul_sum]
      have h := dom i i.property
      rw [sum_subtype s (fun j => Iff.rfl)] at h
      have hw : 0 < w i := Nat.pos_of_ne_zero fun he => by simp [he] at h
      exact mul_lt_mul_of_pos_left (by exact_mod_cast h) (by exact_mod_cast hw)
    · intro i j
      have g : (∑ k, (X i k : ℚ) * X j k) =
          (E i j : ℚ) + (if (i : V) = (j : V) then (diag i : ℚ) else 0) + lam := by
        exact_mod_cast gram i j
      calc
        _ = (w i : ℚ) * w j * ∑ k, (X i k : ℚ) * X j k := by
          rw [mul_sum]
          exact sum_congr rfl fun k _ => by dsimp [Y]; ring
        _ = _ := by
          rw [g]
          dsimp [A]
          by_cases h : i = j
          · subst j
            simp only [ite_true]
            ring
          · simp only [ite_eq_right h, ite_eq_right (mt Subtype.ext h)]
            ring
  simpa [Module.finrank_pi] using hli.fintype_card_le_finrank

end TruthMines.Results.PairCoveringBounds
