module

public import TruthMines.Results.RuzsaTypical.Correlations
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# An exceptional-set estimate

We sum products of centered indicators over squarefree moduli at most `Z`.
At a point missing every local class the sum is exactly the truncated
Euler product `mass`. The cost of the incomplete squares in the second
moment is at most `2 N Z^4`.
-/

open Finset

@[expose] public noncomputable section

namespace TruthMines.Results.RuzsaTypical

def supports (P : Finset ℕ) (Z : ℕ) := P.powerset.filter fun U ↦ modulus U ≤ Z

def mass (P : Finset ℕ) (Z : ℕ) (μ : ℕ → ℝ) :=
  ∑ U ∈ supports P Z, ∏ p ∈ U, μ p

variable {P : Finset ℕ} {Z N : ℕ} {G : Classes}

theorem mem_supports {U : Finset ℕ} : U ∈ supports P Z ↔ U ⊆ P ∧ modulus U ≤ Z := by
  simp only [supports, mem_filter, mem_powerset]

private theorem card_supports (hP : ∀ p ∈ P, Nat.Prime p) :
    (supports P Z).card ≤ Z := by
  have hh (U) (hU : U ∈ supports P Z) : ∀ p ∈ U, Nat.Prime p :=
    fun p hp ↦ hP p ((mem_supports.mp hU).1 hp)
  have he : Set.InjOn modulus (supports P Z : Set (Finset ℕ)) := by
    intro U hU V hV h
    exact (Nat.primeFactors_prod (hh U hU)).symm.trans
      ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (hh V hV)))
  rw [← card_image_of_injOn he]
  suffices (supports P Z).image modulus ⊆ Icc 1 Z by simpa using card_le_card this
  exact image_subset_iff.mpr fun U hU ↦ mem_Icc.mpr
    ⟨modulus_pos (hh U hU), (mem_supports.mp hU).2⟩

private theorem one_le_mass (hZ : 1 ≤ Z) : 1 ≤ mass P Z (density G) := by
  have hem : ∅ ∈ supports P Z := mem_supports.mpr ⟨empty_subset _, by simpa [modulus]⟩
  have h := single_le_sum (f := fun U ↦ ∏ p ∈ U, density G p)
    (fun U _ ↦ prod_nonneg fun p _ ↦ density_nonneg G p) hem
  rw [prod_empty] at h
  exact h

private theorem second_moment (hP : ∀ p ∈ P, Nat.Prime p) (hG : ∀ p ∈ P, G p ⊆ square p)
    (hZN : Z ^ 4 ≤ N) :
    ∑ x ∈ square N, (∑ U ∈ supports P Z, test G U x) ^ 2 ≤
      (N : ℝ) ^ 2 * mass P Z (density G) + 2 * (N : ℝ) ^ 2 := by
  let L := supports P Z
  calc
    _ = ∑ U ∈ L, ∑ V ∈ L, ∑ x ∈ square N, test G U x * test G V x := by
      simp only [sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ U ∈ L, ∑ V ∈ L, ((N : ℝ) ^ 2 *
        (if U = V then ∏ p ∈ U, density G p else 0) + 2 * N * (Z : ℝ) ^ 2) := by
      refine sum_le_sum fun U hU ↦ sum_le_sum fun V hV ↦ ?_
      obtain ⟨hU₁, hU₂⟩ := mem_supports.mp hU
      obtain ⟨hV₁, hV₂⟩ := mem_supports.mp hV
      have hsub := union_subset hU₁ hV₁
      exact correlation_bound (fun p hp ↦ hP p (hsub hp)) (fun p hp ↦ hG p (hsub hp))
        hU₂ hV₂ N
    _ = (N : ℝ) ^ 2 * mass P Z (density G) + (L.card : ℝ) ^ 2 * (2 * N * (Z : ℝ) ^ 2) := by
      simp_rw [sum_add_distrib, ← mul_sum, sum_ite_eq, sum_const, nsmul_eq_mul]
      rw [mass]
      congr 1
      · congr 1
        exact sum_congr rfl fun U hU ↦ ite_eq_left hU
      · ring
    _ ≤ _ := by
      have hL : (L.card : ℝ) ≤ Z := by exact_mod_cast (card_supports (Z := Z) hP)
      have hZ : (Z : ℝ) ^ 4 ≤ N := by exact_mod_cast hZN
      apply add_le_add le_rfl
      calc
        _ ≤ (Z : ℝ) ^ 2 * (2 * N * (Z : ℝ) ^ 2) := by gcongr
        _ = 2 * N * (Z : ℝ) ^ 4 := by ring
        _ ≤ 2 * N * (N : ℝ) := by gcongr
        _ = _ := by ring

/-- Sieve the box by the supplied residue pairs. -/
theorem sifted_bound (hP : ∀ p ∈ P, Nat.Prime p) (hG : ∀ p ∈ P, G p ⊆ square p)
    (hZ : 1 ≤ Z) (hZN : Z ^ 4 ≤ N) {E : Finset (ℕ × ℕ)} (hE : E ⊆ square N)
    (hmiss : ∀ x ∈ E, ∀ p ∈ P, reduce p x ∉ G p) :
    (E.card : ℝ) * mass P Z (density G) ≤ 3 * (N : ℝ) ^ 2 := by
  let W := mass P Z (density G)
  have hW : 1 ≤ W := one_le_mass hZ
  have hsum (x) (hx : x ∈ E) : ∑ U ∈ supports P Z, test G U x = W := by
    apply sum_congr rfl
    intro U hU
    exact prod_congr rfl fun p hp ↦ by
      simp only [center, ite_eq_right (hmiss x hx p ((mem_supports.mp hU).1 hp)), sub_zero]
  apply le_of_mul_le_mul_right _ (show 0 < W by linarith)
  calc
    _ = ∑ _x ∈ E, W ^ 2 := by rw [sum_const, nsmul_eq_mul, sq, ← mul_assoc]
    _ = ∑ x ∈ E, (∑ U ∈ supports P Z, test G U x) ^ 2 :=
      sum_congr rfl fun x hx ↦ congrArg (· ^ 2) (hsum x hx).symm
    _ ≤ ∑ x ∈ square N, (∑ U ∈ supports P Z, test G U x) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hE fun _ _ _ ↦ sq_nonneg _
    _ ≤ (N : ℝ) ^ 2 * W + 2 * (N : ℝ) ^ 2 := second_moment hP hG hZN
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hW (sq_nonneg (N : ℝ))]

end TruthMines.Results.RuzsaTypical
