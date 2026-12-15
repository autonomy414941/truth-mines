/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.GoodTypes
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Closed-Cone Pigeonhole Lifting of Complete `EFX₀` from Integer to Real Valuations

Because strong zero-tolerant `IsEFX0` (`∀ i j, ∀ g ∈ X j, v_i(X_j \ {g}) ≤ v_i(X_i)`) imposes no
strictly positive antecedent `0 < v_i(g)`, the set of real valuation profiles admitting a fixed
complete bundle allocation `X` is a closed polyhedral cone. Approximating any nonnegative real
typed profile `w : ι → Fin t → ℝ` (`0 ≤ w i k`) by integer floor truncations
`w_N i k = ⌊((N + 1 : ℕ) : ℝ) * w i k⌋` and applying the infinite pigeonhole principle over the
finite space of item-to-agent assignments `G → ι` lifts complete `EFX₀` existence from `ℤ` to `ℝ`
without loss of generality.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section RealTypedEFX

/-- **Integer-to-Real Typed `EFX₀` Lifting Theorem (`exists_complete_efx0_typed_real_of_int`)**:
If complete `IsEFX0` bundle allocations exist for all nonnegative integer `t`-type profiles
`w_Z : ι → Fin t → ℤ` on `(ι, G, τ)`, then complete `IsEFX0` bundle allocations exist for all
nonnegative real `t`-type profiles `w : ι → Fin t → ℝ`. -/
theorem exists_complete_efx0_typed_real_of_int
    {ι G : Type*} [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G]
    {t : ℕ} (τ : G → Fin t)
    (hint : ∀ {w_Z : ι → Fin t → ℤ}, IsNonnegTypeProfile w_Z →
      ∃ X : ι → Finset G, IsCompleteAllocation X ∧ IsEFX0 (fun i g => w_Z i (τ g)) X)
    {w : ι → Fin t → ℝ} (hw : ∀ i : ι, ∀ k : Fin t, 0 ≤ w i k) :
    ∃ X : ι → Finset G, IsCompleteAllocation X ∧ IsEFX0 (fun i g => w i (τ g)) X := by
  let wZ : ℕ → ι → Fin t → ℤ := fun N i k => ⌊((N + 1 : ℕ) : ℝ) * w i k⌋
  have hwZ_nn : ∀ N : ℕ, IsNonnegTypeProfile (wZ N) := by
    intro N i k
    exact Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (hw i k))
  have hex_a : ∀ N : ℕ, ∃ a : G → ι,
      IsEFX0 (fun i g => wZ N i (τ g)) (allocOfAssign a) := by
    intro N
    rcases hint (hwZ_nn N) with ⟨X, hXcomp, hXefx⟩
    rcases exists_assign_of_isCompleteAllocation hXcomp with ⟨a, rfl⟩
    exact ⟨a, hXefx⟩
  choose aSeq haSeq using hex_a
  obtain ⟨aStar, haStar_infI⟩ := Finite.exists_infinite_fiber aSeq
  have haStar_inf : {N : ℕ | aSeq N = aStar}.Infinite :=
    Set.infinite_coe_iff.mp (by simpa [Set.preimage] using haStar_infI)
  refine ⟨allocOfAssign aStar, isCompleteAllocation_allocOfAssign aStar, ?_⟩
  intro i j g hg
  let A : Finset G := (allocOfAssign aStar j).erase g
  let B : Finset G := allocOfAssign aStar i
  change bundleVal (fun x => w i (τ x)) A ≤ bundleVal (fun x => w i (τ x)) B
  by_contra hgt
  push Not at hgt
  let Δ : ℝ := bundleVal (fun x => w i (τ x)) A - bundleVal (fun x => w i (τ x)) B
  have hΔ_pos : 0 < Δ := sub_pos.mpr hgt
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, (A.card : ℝ) / Δ < (N₀ : ℝ) := exists_nat_gt ((A.card : ℝ) / Δ)
  have hdiff_ne : ({N : ℕ | aSeq N = aStar} \ (Finset.range (N₀ + 1) : Set ℕ)).Nonempty :=
    (haStar_inf.sdiff (Finset.finite_toSet (Finset.range (N₀ + 1)))).nonempty
  rcases hdiff_ne with ⟨N, hN_mem, hN_not_lt⟩
  have hN_gt : N₀ < N := by
    have : N ∉ Finset.range (N₀ + 1) := hN_not_lt
    rw [Finset.mem_range] at this
    omega
  have haN : aSeq N = aStar := hN_mem
  have hefxN : bundleVal (fun x => wZ N i (τ x)) A ≤ bundleVal (fun x => wZ N i (τ x)) B := by
    have h1 := haSeq N i j g (by simpa [haN] using hg)
    simpa [A, B, haN] using h1
  have hefxR : (∑ x ∈ A, (wZ N i (τ x) : ℝ)) ≤ ∑ x ∈ B, (wZ N i (τ x) : ℝ) := by
    unfold bundleVal at hefxN
    exact_mod_cast hefxN
  let s : ℝ := ((N + 1 : ℕ) : ℝ)
  have hA_lb : s * bundleVal (fun x => w i (τ x)) A - (A.card : ℝ) ≤
      ∑ x ∈ A, (wZ N i (τ x) : ℝ) := by
    unfold bundleVal
    have hcard : (A.card : ℝ) = ∑ _x ∈ A, (1 : ℝ) := by simp
    rw [Finset.mul_sum, hcard, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun x _ => ?_)
    dsimp [wZ, s]
    exact le_of_lt (Int.sub_one_lt_floor (((N + 1 : ℕ) : ℝ) * w i (τ x)))
  have hB_ub : (∑ x ∈ B, (wZ N i (τ x) : ℝ)) ≤
      s * bundleVal (fun x => w i (τ x)) B := by
    unfold bundleVal
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun x _ => ?_)
    dsimp [wZ, s]
    exact Int.floor_le (((N + 1 : ℕ) : ℝ) * w i (τ x))
  have hcomb : s * Δ ≤ (A.card : ℝ) := by
    dsimp [Δ]
    linarith
  have hN_lt : (N₀ : ℝ) < s := by
    dsimp [s]
    exact_mod_cast (by omega : N₀ < N + 1)
  have hN₀_mul : (A.card : ℝ) < (N₀ : ℝ) * Δ := (div_lt_iff₀ hΔ_pos).mp hN₀
  have hmul_lt : (N₀ : ℝ) * Δ < s * Δ :=
    mul_lt_mul_of_pos_right hN_lt hΔ_pos
  linarith

end RealTypedEFX

end TruthMines.AdditiveEFX
