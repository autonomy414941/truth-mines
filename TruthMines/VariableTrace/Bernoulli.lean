module

public import TruthMines.VariableTrace.Marginals

/-!
# The independent Bernoulli source of generalized trace reconstruction
-/

@[expose] public section

namespace TruthMines.VariableTrace

noncomputable section

open LargeAlphabetDeletion hiding prob channel
open RepeatChannel hiding rate
open Finset Real MultiTrace AverageTrace CircularTrace PopulationTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y W z : ℝ} {x y : Bits} {f g : Test}

/-- Only indices from 0 to n−1 are used at length n. -/
abbrev Parameters := ℕ → Set.Icc (0:ℝ) 1

def values (s : Parameters) (i : ℕ) := (s i).val

def tail (s : Parameters) : Parameters := fun i => s (i+1)

def density (s : Parameters) : Bits → ℝ
  | [] => 1
  | b::u => (if b = 1 then values s 0 else 1-values s 0) * density (tail s) u

lemma density_nonneg (s : Parameters) (x : Bits) : 0 ≤ density s x := by
  induction x generalizing s with
  | nil => simp [density]
  | cons b x ih =>
    rw [density]
    exact mul_nonneg (ite_nonneg (s 0).property.1 (sub_nonneg.mpr (s 0).property.2)) (ih _)

lemma density_sum (s : Parameters) (n : ℕ) : ∑ x ∈ words 2 n, density s x = 1 := by
  induction n generalizing s with
  | zero => simp [words,density]
  | succ n ih =>
    rw [words_sum,Fin.sum_univ_two]
    simp [density,← mul_sum,ih]

/-- Independently set bit i to one with probability s i. -/
def independent (n : ℕ) (s : Parameters) : Population n where
  mass x := if x.length = n then density s x else 0
  nonneg x := ite_nonneg (density_nonneg _ _) le_rfl
  support x h := ite_eq_right h
  normalized := by
    refine (sum_congr rfl ?_).trans (density_sum s n)
    intro x hx
    exact ite_eq_left ((mem_words x n).mp hx)

lemma density_digit (s : Parameters) (hi : i < n) :
    ∑ x ∈ words 2 n, density s x * digit x i = values s i := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    rw [words_sum,Fin.sum_univ_two]
    cases i with
    | zero => simp [digit,density,← mul_sum,density_sum]
    | succ i =>
      have hh := ih (tail s) (show i < n by omega)
      have hd (b : Sym) (x : Bits) : digit (b::x) (i+1) = digit x i := by simp [digit]
      simp only [hd,density,mul_assoc,← mul_sum,hh]
      simp [values,tail]
      ring

lemma independent_marginal (s : Parameters) (hi : i < n) :
    marginal (independent n s) i = values s i := by
  refine (sum_congr rfl ?_).trans (density_digit s hi)
  intro x hx
  simp only [independent,ite_eq_left ((mem_words _ _).mp hx)]

lemma independent_few (s : Parameters) (hs : (randomSites n (values s)).card ≤ k) :
    Few (independent n s) k := by
  refine le_trans (card_le_card ?_) hs
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  rw [independent_marginal s (mem_range.mp hi)] at h
  exact mem_filter.mpr ⟨hi,h⟩

end

end TruthMines.VariableTrace
