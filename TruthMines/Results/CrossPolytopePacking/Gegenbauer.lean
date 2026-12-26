module

public import TruthMines.Results.CrossPolytopePacking.Recursion
import Mathlib.Tactic.LinearCombination

/-!
# Positive semidefiniteness of the monic Gegenbauer kernels in all degrees

If the feature vector in degree k is v, use the entries
`xᵢ vₐ(x) - (‖x‖² / (n + 2k - 2)) ∂ᵢ vₐ(x)` for the next feature vector.
Three derivative contractions show that the result has exactly the desired
inner products. This gives a finite sums-of-squares proof in every degree.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking

variable {ι : Type} [Fintype ι]

def axis (n k : ℕ) : ℝ := n + 2 * (k : ℝ) - 2

def beta (n k : ℕ) : ℝ :=
  (k : ℝ) * (n + (k : ℝ) - 3) / ((axis n k - 2) * axis n k)

lemma axis_gt {n : ℕ} (hn : 5 ≤ n) (k : ℕ) : 2 < axis n k := by
  have h : (5 : ℝ) ≤ n := by exact_mod_cast hn
  unfold axis
  linarith [(Nat.cast_nonneg (α := ℝ) k)]

lemma beta_nonneg {n : ℕ} (hn : 5 ≤ n) (k : ℕ) : 0 ≤ beta n k := by
  have h : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have a := axis_gt hn k
  unfold beta
  exact div_nonneg (mul_nonneg (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) k)]))
    (mul_nonneg (by linarith) (by linarith))

lemma axis_succ (n k : ℕ) : axis n (k + 1) = axis n k + 2 := by
  unfold axis
  push_cast
  ring

lemma beta_succ {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    axis n (k + 1) * beta n (k + 1) = 1 + (axis n k - 2) * beta n k := by
  have a := axis_gt hn k
  have h : 0 < axis n k := by linarith
  have hh : 0 < axis n k - 2 := by linarith
  unfold beta
  rw [axis_succ, add_sub_cancel_right]
  push_cast
  field_simp
  unfold axis
  ring

namespace Kernel

private lemma gram_step {P Q : Kernel ι} {A b : ℝ} (hA : 0 < A) (hP : P.Gram)
    (hl : ∀ x y, P.lower x y = A * b * inner x x * Q.val x y)
    (ht : ∀ x y, P.trace x y = A * (A * b) * Q.val x y) :
    (step P Q b).Gram := by
  obtain ⟨α, ha, v, hv, hp⟩ := hP
  let f (z : ι × α) (x : ι → ℝ) :=
    x z.1 * v z.2 x - A⁻¹ * inner x x * partialD (v z.2) z.1 x
  refine ⟨ι × α, inferInstance, f, ?_, ?_⟩
  · intro z
    exact ((Regular.coord z.1).mul (hv z.2)).sub
      (((Regular.const A⁻¹).mul regular_inner).mul ((hv z.2).partialD z.1))
  intro x y
  symm
  calc
    _ = inner x y * P.val x y - A⁻¹ * inner y y * P.lower x y -
        A⁻¹ * inner x x * P.lower y x + A⁻¹^2 * inner x x * inner y y * P.trace x y := by
      rw [Fintype.sum_prod_type, show inner x y * P.val x y =
        ∑ i, x i * y i * P.val x y from (sum_mul ..)]
      unfold lower trace
      simp only [hp, grad_eq hv hp, mixed_eq hv hp, mul_sum, ← sum_sub_distrib,
        ← sum_add_distrib, f]
      exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
    _ = _ := by
      rw [hl, hl, ht, Q.symm y x]
      simp only [step]
      field_simp
      ring

/-- Two consecutive degrees, with the contractions that enter the next step. -/
private structure Valid (k : ℕ) (P Q : Kernel ι) : Prop where
  gram : P.Gram
  e : ∀ x y, P.euler x y = k * P.val x y
  eq : ∀ x y, Q.euler x y = ((k : ℝ) - 1) * Q.val x y
  l : ∀ x y, P.lower x y = axis (Fintype.card ι) k * beta (Fintype.card ι) k *
    inner x x * Q.val x y
  tr : ∀ x y, P.trace x y = axis (Fintype.card ι) k *
    (axis (Fintype.card ι) k * beta (Fintype.card ι) k) * Q.val x y
  lq : 0 < k → ∀ x y, inner y y * Q.lower x y = (axis (Fintype.card ι) k - 2) *
    (inner x y * Q.val x y - P.val x y)
  tq : 0 < k → ∀ x y, inner x x * inner y y * Q.trace x y = (axis (Fintype.card ι) k - 2)^2 *
    (inner x y * Q.val x y - P.val x y)

private lemma valid_zero : Valid 0 (const (ι := ι) 1) (const 0) := by
  refine ⟨⟨Unit, inferInstance, fun _ _ => 1, fun _ => .const _, by simp [const]⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [const, euler, lower, trace]

private lemma valid_step {k : ℕ} {P Q : Kernel ι} (hn : 5 ≤ Fintype.card ι)
    (h : Valid k P Q) : Valid (k + 1) (step P Q (beta (Fintype.card ι) k)) P := by
  have ha := axis_gt hn k
  refine ⟨gram_step (by linarith : 0 < axis (Fintype.card ι) k) h.gram h.l h.tr,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [euler_step, h.e, h.eq]
    simp only [step, Nat.cast_add, Nat.cast_one]
    ring
  · intro x y
    simpa using h.e x y
  · intro x y
    rw [lower_step, h.l, beta_succ hn]
    by_cases hk : 0 < k
    · rw [h.lq hk]
      ring
    · have h₀ : beta (Fintype.card ι) k = 0 := by simp [beta, show k = 0 by omega]
      rw [h₀]
      ring
  · intro x y
    rw [trace_step, h.e, h.e, P.symm y x, h.tr, beta_succ hn, axis_succ]
    have hr : (Fintype.card ι : ℝ) + 2 * k = axis (Fintype.card ι) k + 2 := by
      unfold axis
      ring
    by_cases hk : 0 < k
    · rw [mul_assoc 2 (inner y y), h.lq hk, mul_assoc 2 (inner x x), h.lq hk,
        inner_comm y x, Q.symm y x, P.symm y x, h.tq hk]
      linear_combination P.val x y * hr
    · have h₀ : beta (Fintype.card ι) k = 0 := by simp [beta, show k = 0 by omega]
      rw [h₀]
      linear_combination P.val x y * hr
  · intro _ x y
    rw [h.l, axis_succ]
    simp only [step]
    ring
  · intro _ x y
    rw [h.tr, axis_succ]
    simp only [step]
    ring

end Kernel

def pair (ι : Type) [Fintype ι] : ℕ → Kernel ι × Kernel ι
  | 0 => (.const 1, .const 0)
  | k + 1 => let p := pair ι k
             (p.1.step p.2 (beta (Fintype.card ι) k), p.1)

def zonal (ι : Type) [Fintype ι] (k : ℕ) : Kernel ι := (pair ι k).1

lemma zonal_gram (hn : 5 ≤ Fintype.card ι) (k : ℕ) : (zonal ι k).Gram := by
  suffices Kernel.Valid k (pair ι k).1 (pair ι k).2 from this.gram
  induction k with
  | zero => exact Kernel.valid_zero
  | succ k ih => exact Kernel.valid_step hn ih

lemma zonal_zero (x y : ι → ℝ) : (zonal ι 0).val x y = 1 := rfl

lemma zonal_one (x y : ι → ℝ) : (zonal ι 1).val x y = inner x y := by
  simp [zonal, pair, Kernel.const, Kernel.step]

lemma zonal_succ {x y : ι → ℝ} (hx : inner x x = 1) (hy : inner y y = 1) (k : ℕ) :
    (zonal ι (k + 2)).val x y = inner x y * (zonal ι (k + 1)).val x y -
      beta (Fintype.card ι) (k + 1) * (zonal ι k).val x y := by
  change _ - _ * (inner x x * (inner y y * (zonal ι k).val x y)) = _
  rw [hx, hy, one_mul, one_mul]
  rfl

end TruthMines.Results.CrossPolytopePacking
