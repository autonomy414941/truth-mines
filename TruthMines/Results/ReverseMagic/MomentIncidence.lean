module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incidence estimates for the imaginary-time argument

For a finite family of functions let M be their componentwise maximum norm
over an interval. The first family starts at a and its derivative couples
only neighboring probes. The second ends at zero and couples to the first
via the incidence matrix of the probe supports. These two estimates avoid
coloring the intersection graph of the supports.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ReverseMagic.Moment

open Finset

variable {ι J : Type} [Fintype ι] [Fintype J]

theorem incidence (S : J → Finset ι) (f : ι → ℝ) (k : ℝ) (hf : ∀ i, 0 ≤ f i)
    [DecidableEq ι] (hk : ∀ i, ((univ.filter fun j => i ∈ S j).card : ℝ) ≤ k) :
    (∑ j, ∑ i ∈ S j, f i) ≤ k * ∑ i, f i := by
  calc
    _ = ∑ j, ∑ i, if i ∈ S j then f i else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      simp
    _ ≤ _ := by
      rw [sum_comm, Finset.mul_sum]
      apply sum_le_sum
      intro i _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hk i) (hf i)

omit [Fintype J] in
theorem probe_envelope [DecidableEq ι] (N : ι → Finset ι) (M a : ι → ℝ)
    (d t : ℝ) (ht : 0 ≤ t) (hdt : d * t ≤ 1/100)
    (hd : ∀ i, ((N i).card : ℝ) ≤ d)
    (hsymm : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (hm : ∀ i, 0 ≤ M i)
    (h : ∀ i, M i ≤ a i + 2 * t * ∑ j ∈ N i, (M i + M j)) :
    (∑ i, M i ^ 2) ≤ 4 * ∑ i, a i ^ 2 := by
  have hc : ∀ i, ((univ.filter fun j => i ∈ N j).card : ℝ) ≤ d := by
    intro i
    have e : (univ.filter fun j => i ∈ N j) = N i := by
      ext j
      simp [hsymm i j]
    rw [e]
    exact hd i
  have hin := incidence N (fun i => M i ^ 2) d (fun i => sq_nonneg _) hc
  have step (i : ι) :
      M i ^ 2 ≤ (1/2) * (a i ^ 2 + M i ^ 2) +
        t * (3 * d * M i ^ 2 + ∑ j ∈ N i, M j ^ 2) := by
    have hb : 2 * M i * (∑ j ∈ N i, (M i + M j)) ≤
        3 * d * M i ^ 2 + ∑ j ∈ N i, M j ^ 2 := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ j ∈ N i, (3 * M i ^ 2 + M j ^ 2) := by
          apply sum_le_sum
          intro j _
          nlinarith [sq_nonneg (M i - M j)]
        _ ≤ _ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
          linarith only [mul_le_mul_of_nonneg_right (hd i) (sq_nonneg (M i))]
    linarith only [mul_le_mul_of_nonneg_right (h i) (hm i),
      mul_le_mul_of_nonneg_left hb ht, sq_nonneg (M i - a i)]
  have hsum := sum_le_sum (s := univ) (fun i _ => step i)
  simp only [sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith only [hsum, mul_le_mul_of_nonneg_left hin ht,
    mul_le_mul_of_nonneg_right hdt (show 0 ≤ ∑ i, M i ^ 2 by positivity),
    show 0 ≤ ∑ i, M i ^ 2 by positivity]

theorem input_envelope [DecidableEq ι] (S : J → Finset ι) (M : ι → ℝ) (Q : J → ℝ)
    (r k t : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r) (hrt : r * t ≤ 1/100)
    (hs : ∀ j, ((S j).card : ℝ) ≤ r)
    (hk : ∀ i, ((univ.filter fun j => i ∈ S j).card : ℝ) ≤ k)
    (hq : ∀ j, 0 ≤ Q j)
    (h : ∀ j, Q j ≤ 2 * t * ∑ i ∈ S j, (Q j + M i)) :
    (∑ j, Q j ^ 2) ≤ 16 * t^2 * r * k * ∑ i, M i ^ 2 := by
  have step (j : J) : Q j ^ 2 ≤ 16 * t^2 * r * ∑ i ∈ S j, M i ^ 2 := by
    have h₁ := h j
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h₁
    have h₂ : Q j ≤ 4 * t * ∑ i ∈ S j, M i := by
      linarith only [h₁, hq j, mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (hs j) ht).trans hrt) (hq j)]
    have h₃ := sum_mul_sq_le_sq_mul_sq (S j) (fun _ => (1:ℝ)) M
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h₃
    have h₄ := h₃.trans (mul_le_mul_of_nonneg_right (hs j)
      (show 0 ≤ ∑ i ∈ S j, M i ^ 2 by positivity))
    linarith only [pow_le_pow_left₀ (hq j) h₂ 2,
      mul_le_mul_of_nonneg_left h₄ (sq_nonneg t)]
  have hsum := sum_le_sum (s := univ) (fun j _ => step j)
  rw [← Finset.mul_sum] at hsum
  have hi := incidence S (fun i => M i ^ 2) k (fun i => sq_nonneg _) hk
  linarith only [hsum, mul_le_mul_of_nonneg_left hi (show 0 ≤ 16 * t^2 * r by positivity)]

end TruthMines.Results.ReverseMagic.Moment
