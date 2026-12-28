module

public import TruthMines.Results.MetricVoting.Four.Statement
import TruthMines.Results.MetricVoting.SingletonWitness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Four candidates, necessity of the extremal-family inequality

We lift arbitrary nonnegative real weights on the five ballot types to a limit
of finite electorates. Each benchmark uses a singleton cut and the same profile.
-/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.Four

open SingletonWitness

theorem necessary {D : ℝ} (hd : Attainable D) : FamilyBound (max D 0) := by
  intro x y z u a b c hu hz hy hx ht hs ha hb hab hc hcu hac e₁ e₂ e₃
  have hry : 0 < 1 - x := by linarith
  have hpos : 0 < a + b := by
    have hpa : 0 < a := by
      by_contra! h
      nlinarith [sq_pos_of_pos hry, sq_nonneg y, sq_nonneg z, sq_nonneg u,
        mul_nonpos_of_nonneg_of_nonpos hry.le h]
    linarith
  have hq := freq_nonneg ha hb hab hcu hac
  have hw : ∀ i : C, 0 ≤ (![x,y,z,u] : C → ℝ) i := by
    intro i
    fin_cases i <;> norm_num <;> linarith
  have E : Equilateral C D := by
    intro V _ _ P hP
    obtain ⟨p,hp⟩ := hd V P hP
    exact ⟨p,fun d hr _ => hp d hr⟩
  obtain ⟨j,hj⟩ := family_test E orders orders_valid _ hw _ hq
  have hh := equal_columns (r := 1) (a := a) (b := b) (c := c) ht hry hs
    (by simpa using e₁) (by simpa using e₂) (by linarith) j
  simp only [one_mul,sub_self,ite_self,add_zero] at hh
  rw [evaluate,hh] at hj
  have he := nonpos_of_mul_nonpos_right hj hpos
  linear_combination he + (max D 0 - 1) * ht

end TruthMines.MetricVoting.Four
