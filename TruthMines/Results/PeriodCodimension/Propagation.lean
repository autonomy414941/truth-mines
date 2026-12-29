module

public import TruthMines.Results.PeriodCodimension.Statement
public import TruthMines.Results.PeriodCodimension.Duality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Relative product bounds and the full period-rank recurrence. -/

public section

namespace TruthMines.Results.PeriodCodimension

open MvPolynomial Finset Function

variable {σ K : Type*} [Fintype σ] [Field K]

variable [Nonempty σ]

theorem size_positive (σ K : Type*) [Fintype σ] [Nonempty σ] [Field K] (n : ℕ) :
    0 < size σ K n := by
  rw [size_eq_card]
  exact layer_pos n

private theorem reverse (a : ℕ) {U V : Submodule K (MvPolynomial σ K)}
    (h : U ≤ V) (hv : V ≤ homogeneousSubmodule σ K a) :
    gap a V ≤ gap a U := by
  let _ := finite_forms hv
  unfold gap cost
  apply div_le_div_of_nonneg_right _ (size_positive σ K a).le
  apply sub_le_sub_left
  exact_mod_cast Submodule.finrank_mono h

/-- Use the remaining degree to make a product of the complementary
degree. Exchanging the slots gives the bound in the original degree. -/
theorem pad_bound (φ : MvPolynomial σ K →ₗ[K] K) (a d n : ℕ)
    {U : Submodule K (MvPolynomial σ K)} (hn : d+a ≤ n)
    (hu : U ≤ slice φ d (n-d)) :
    cost a (slice φ a (n-a)) ≤ size σ K (n-a) * gap d U := by
  let r := n - a - d
  have eq : d+r = n-a := by unfold r; omega
  have hmul : U * homogeneousSubmodule σ K r ≤ slice φ (d+r) a := by
    apply le_trans _ (extend_slice φ)
    apply Submodule.mul_le.mpr
    intro x hx y hy
    rw [show r+a = n-d by unfold r; omega]
    exact Submodule.mul_mem_mul (hu hx) hy
  have h := product_gap (hu.trans (slice_le _ _ _)) (le_refl (homogeneousSubmodule σ K r))
  have hg : gap r (homogeneousSubmodule σ K r) = 0 := by simp [gap, cost, size]
  rw [hg, add_zero] at h
  have hb := (reverse _ hmul (slice_le _ _ _)).trans h
  rw [eq, gap, div_le_iff₀ (size_positive σ K (n-a)), mul_comm (gap d U)] at hb
  rw [cost_swap]
  exact hb

theorem base_bound (a d N : ℕ) (T : Submodule K (MvPolynomial σ K))
    (φ : MvPolynomial σ K →ₗ[K] K) (hd : d+a ≤ N)
    (ht : T ≤ slice φ d (N-d)) :
    cost a (slice φ a (N-a)) ≤ factor σ K a d N 0 * cost d T := by
  apply (pad_bound φ a d N hd ht).trans
  rw [factor, gap]
  exact le_of_eq (by ring)

theorem next_bound (a d N i : ℕ) (T W : Submodule K (MvPolynomial σ K))
    (φ : MvPolynomial σ K →ₗ[K] K) (hN : 3*a ≤ N)
    (ht : T ≤ homogeneousSubmodule σ K d) (hw : W ≤ homogeneousSubmodule σ K a)
    (hp : T * W * W ≤ slice φ (d+a+a) (N+i*d-2*a))
    (h : cost a W ≤ factor σ K a d N i * cost d T) :
    cost a (slice φ a (N+(i+1)*d-a)) ≤ factor σ K a d N (i+1) * cost d T := by
  have he : N+i*d-2*a = N+(i+1)*d-(d+a+a) := by rw [Nat.add_mul]; omega
  rw [he] at hp
  have hn : d+a+a+a ≤ N+(i+1)*d := by rw [Nat.add_mul]; omega
  have h₁ := product_gap ht hw
  have h₂ := product_gap (products_homogeneous ht hw) hw
  have hg : gap (d+a+a) (T*W*W) ≤ gap d T + 2 * gap a W := by linarith
  have hw' := div_le_div_of_nonneg_right h (size_positive σ K a).le
  apply (pad_bound φ a (d+a+a) _ hn hp).trans
  calc
    _ ≤ size σ K (N+(i+1)*d-a) *
        (gap d T + 2 * (factor σ K a d N i * cost d T / size σ K a)) := by
      refine mul_le_mul_of_nonneg_left (hg.trans ?_) (size_positive _ _ _).le
      unfold gap
      linarith
    _ = _ := by rw [factor, gap]; ring

end TruthMines.Results.PeriodCodimension
