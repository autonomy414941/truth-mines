module

public import TruthMines.Results.VariableTrace.Statement
public import TruthMines.Results.VariableTrace.Marginals

/-!
# The independent Bernoulli source of generalized trace reconstruction
-/

@[expose] public section

namespace TruthMines.Results.VariableTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace PopulationTrace
open TruthMines.Core.InformationTheory.DeletionChannel.Words hiding channel
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y W z : ℝ} {x y : Bits} {f g : Test}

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

end TruthMines.Results.VariableTrace
