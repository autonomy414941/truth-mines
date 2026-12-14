import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A cubic and its rational splitting locus

The model in genus g uses the k-th power of X³ - 3X + 2, for
k = ⌊(2g+1)/3⌋. We choose one or both outer points of the
critical fibres to obtain the desired genus. In the odd-degree
case the denominator polynomial B also contributes to the twist.
-/

open Polynomial Finset
open scoped Classical

noncomputable section

namespace ThreeOrbits

def cubic : ℤ[X] := X^3 - 3*X + 2

def k (g : ℕ) := (2*g+1)/3

def ends (g : ℕ) : ℤ[X] := if g%3 = 1 then 2-X else 4-X^2

def curve (g : ℕ) : ℤ[X] := ends g * (cubic^k g + 1)

def S : ℤ[X] := 4*X^2*(X^2-9)^2

def B : ℤ[X] := X^2 + 3

def core (g : ℕ) : ℤ[X] := C 3 * (S^k g + (B^3)^k g)

def parameter (g : ℕ) : ℤ[X] := if g%3 = 2 then B * core g else core g

def order (g : ℕ) := if g%3 = 1 then 2*g+1 else 2*g

lemma k_pos {g : ℕ} (hg : 2 ≤ g) : 0 < k g := by unfold k; omega

lemma degree_ends (g : ℕ) : (ends g).natDegree = if g%3 = 1 then 1 else 2 := by
  unfold ends
  split <;> compute_degree!

lemma curve_degree {g : ℕ} (hg : 2 ≤ g) :
    (curve g).natDegree = if g%3 = 2 then 2*g+1 else 2*g+2 := by
  have hc : cubic.natDegree = 3 := by unfold cubic; compute_degree!
  have ha := degree_ends g
  have hb : (cubic^k g+1).natDegree = 3*k g := by
    rw [natDegree_add_one,natDegree_pow,hc,mul_comm]
  have hk := k_pos hg
  rw [curve,natDegree_mul (ne_zero_of_natDegree_gt (by split_ifs at ha <;> omega : 0 < (ends g).natDegree))
    (ne_zero_of_natDegree_gt (by omega : 0 < (cubic^k g+1).natDegree)),ha,hb]
  unfold k
  split_ifs <;> omega

lemma b_degree : B.natDegree = 2 := by unfold B; compute_degree!

lemma core_degree (g : ℕ) : (core g).natDegree = 6*k g := by
  have hs : S.natDegree = 6 := by unfold S; compute_degree!
  have ha : (S^k g).natDegree = 6*k g := by rw [natDegree_pow,hs,mul_comm]
  have hc : ((B^3)^k g).natDegree = 6*k g := by rw [natDegree_pow,natDegree_pow,b_degree]; omega
  rw [core,natDegree_C_mul (by decide : (3:ℤ) ≠ 0)]
  refine le_antisymm ((natDegree_add_le _ _).trans (by rw [ha,hc,max_self])) (le_natDegree_of_ne_zero ?_)
  rw [coeff_add,← ha,coeff_natDegree,ha,← hc,coeff_natDegree,leadingCoeff_pow,
    leadingCoeff_pow,leadingCoeff_pow]
  have h₁ : S.leadingCoeff = 4 := by
    rw [leadingCoeff,hs,S]; compute_degree!
  have h₂ : B.leadingCoeff = 1 := by
    rw [leadingCoeff,b_degree,B]; compute_degree!
  rw [h₁,h₂]
  positivity

lemma parameter_degree {g : ℕ} (hg : 2 ≤ g) : (parameter g).natDegree = 2*order g := by
  have hc := core_degree g
  have hk := k_pos hg
  rw [parameter,order]
  have h : (B * core g).natDegree = 2 + 6*k g := by
    rw [natDegree_mul (ne_zero_of_natDegree_gt (show 0 < B.natDegree from b_degree.symm ▸ by decide))
      (ne_zero_of_natDegree_gt (by omega : 0 < (core g).natDegree)),b_degree,hc]
  split
  · rw [h]; unfold k; split_ifs <;> omega
  rw [hc]; unfold k; split_ifs <;> omega

end ThreeOrbits
