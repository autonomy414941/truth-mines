module

public import TruthMines.Results.RepeatedSites.Statement
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.RepeatedSites

open Finset
open scoped BigOperators Classical

variable {I J : Type} [Fintype I] [Fintype J]

theorem mean_le {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    (𝔼 i, f i) ≤ 𝔼 i, g i := expect_le_expect fun i _ => h i

theorem mean_eq (f g : I → ℝ) (h : ∀ i, f i = g i) :
    (𝔼 i, f i) = 𝔼 i, g i := congrArg (fun u : I → ℝ => 𝔼 x, u x) (funext h)

/-- The covariance off the diagonal is nonpositive for a centred population
sampled without replacement. Swapping the second slot suffices. -/
theorem covariance (z : I → ℝ) (hz : ∑ i, z i = 0) {i j : I} (hij : i ≠ j) :
    (𝔼 π : Equiv.Perm I, z (π i) * z (π j)) ≤ 0 := by
  let C : I → ℝ := fun k => 𝔼 π : Equiv.Perm I, z (π i) * z (π k)
  have he : ∀ k, i ≠ k → C j = C k := by
    intro k hik
    refine Fintype.expect_equiv (Equiv.mulRight (Equiv.swap j k)) _ _ ?_
    intro π
    change _ = z ((π * Equiv.swap j k) i) * z ((π * Equiv.swap j k) k)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hik,
      Equiv.swap_apply_right]
  have hs : (∑ k, C k) = 0 := by
    unfold C
    rw [← expect_sum_comm]
    simp only [← mul_sum, Equiv.sum_comp _ z, hz, mul_zero, Fintype.expect_const]
  change C j ≤ 0
  by_contra! h
  have ha : 0 ≤ C i := expect_nonneg fun _ _ => mul_self_nonneg _
  apply ne_of_gt _ hs
  apply sum_pos'
  · intro k _
    by_cases hi : i = k
    · rwa [← hi]
    exact (he k hi) ▸ h.le
  exact ⟨j, mem_univ _, h⟩

theorem partial_second (z : I → ℝ) (hz : ∑ i, z i = 0) (U : Finset I) :
    (𝔼 π : Equiv.Perm I, (∑ i ∈ U, z (π i)) ^ 2) ≤
      ∑ i ∈ U, 𝔼 π : Equiv.Perm I, z (π i) ^ 2 := by
  simp only [sq, sum_mul, mul_sum, expect_sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_erase_add _ _ hi]
  exact add_le_of_nonpos_left (sum_nonpos fun j hj => covariance z hz (mem_erase.mp hj).1)

/-- Grouped, centred totals. -/
def balance (g : I → J) (z : I → ℝ) (j : J) : ℝ :=
  ∑ i with g i = j, z i

theorem variance (g : I → J) (z : I → ℝ) (hz : ∑ i, z i = 0) :
    (𝔼 π : Equiv.Perm I, ∑ j, balance g (z ∘ π) j ^ 2) ≤ ∑ i, z i ^ 2 := by
  rw [expect_sum_comm]
  refine (sum_le_sum (s := univ) (fun j _ =>
    partial_second z hz (univ.filter (fun i => g i = j)))).trans_eq ?_
  rw [sum_fiberwise univ g (fun i => 𝔼 π : Equiv.Perm I, z (π i) ^ 2), ← expect_sum_comm]
  exact (mean_eq _ (fun _ => ∑ i, z i ^ 2) fun π =>
    Equiv.sum_comp π (fun i => z i ^ 2)).trans (Fintype.expect_const _)

/-- The remaining estimate on the first absolute moment uses just two
applications of Cauchy–Schwarz. -/
theorem first_moment (g : I → J) (z : I → ℝ) (hz : ∑ i, z i = 0)
    (hz2 : (∑ i, z i ^ 2) ≤ Fintype.card I / (4:ℝ)) :
    (𝔼 π : Equiv.Perm I, ∑ j, |balance g (z ∘ π) j|) ≤
      √((Fintype.card I : ℝ) * Fintype.card J) / 2 := by
  let u : Equiv.Perm I → ℝ := fun π => ∑ j, |balance g (z ∘ π) j|
  have hu : (𝔼 π, u π) ^ 2 ≤ 𝔼 π, u π ^ 2 := by
    simpa using expect_mul_sq_le_sq_mul_sq univ u (fun _ => (1:ℝ))
  have hv : (𝔼 π, u π ^ 2) ≤
      𝔼 π : Equiv.Perm I, (∑ j, balance g (z ∘ π) j ^ 2) * (Fintype.card J : ℝ) := by
    refine mean_le fun π => ?_
    simpa [u] using sum_mul_sq_le_sq_mul_sq univ
      (fun j => |balance g (z ∘ π) j|) (fun _ => (1:ℝ))
  rw [← expect_mul] at hv
  have hv' := mul_le_mul_of_nonneg_right ((variance g z hz).trans hz2)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
  have ht := hu.trans (hv.trans hv')
  change (𝔼 π, u π) ≤ _
  have h : 0 ≤ 𝔼 π, u π := expect_nonneg fun π _ => sum_nonneg fun _ _ => abs_nonneg _
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), Real.le_sqrt (by positivity) (by positivity)]
  linarith

theorem center [Nonempty I] (x : I → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    ∃ (μ : ℝ) (z : I → ℝ), (∀ i, x i = μ + z i) ∧ ∑ i, z i = 0 ∧
      (∑ i, z i ^ 2) ≤ Fintype.card I / (4:ℝ) := by
  let μ : ℝ := 𝔼 i, x i
  let z : I → ℝ := fun i => x i - μ
  have h : ∑ i, z i = 0 := by
    simp only [z, sum_sub_distrib, sum_const, nsmul_eq_mul, μ, card_mul_expect, sub_self]
  refine ⟨μ, z, fun i => by simp only [z]; ring, h, ?_⟩
  have he : (∑ i, (x i - 1 / 2) ^ 2) =
      (∑ i, z i ^ 2) + (Fintype.card I : ℝ) * (μ - 1 / 2) ^ 2 := by
    calc
      _ = ∑ i, (z i ^ 2 + z i * (2 * (μ - 1 / 2)) + (μ - 1 / 2) ^ 2) :=
        sum_congr rfl fun i _ => by dsimp [z]; ring
      _ = _ := by simp only [sum_add_distrib, ← sum_mul, h, zero_mul, add_zero, sum_const,
        card_univ, nsmul_eq_mul]
  have ht : (∑ i, (x i - 1 / 2) ^ 2) ≤ ∑ _i : I, (1 / 4 : ℝ) := by
    refine sum_le_sum fun i _ => ?_
    nlinarith [(hx i).1, (hx i).2]
  rw [he, sum_const, card_univ, nsmul_eq_mul] at ht
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) (sq_nonneg (μ - 1 / 2))]

end TruthMines.Results.RepeatedSites
