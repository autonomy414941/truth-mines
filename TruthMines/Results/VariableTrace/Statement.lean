module

public import TruthMines.Core.InformationTheory.DeletionChannel.Trace
public import TruthMines.Results.PopulationTrace.Statement

/-!
# Statements for generalized trace reconstruction with few nondeterministic coordinates

Declares `digit`, `marginal`, `randomSites`, `Few`, `error`, `Parameters`,
`values`, `tail`, `density`, `independent`, and the headline claim
`Claim.generalized_trace_reconstruction`.
-/

@[expose] public section

namespace TruthMines.Results.VariableTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real Filter PopulationTrace
open TruthMines.Core.InformationTheory.DeletionChannel.Words hiding channel
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped Classical

variable {n : ℕ}

def digit (x : Bits) (i : ℕ) : ℝ := if x[i]? = some 1 then 1 else 0

def marginal (P : Population n) (i : ℕ) := ∑ x ∈ words 2 n, P.mass x * digit x i

/-- Coordinates with neither outcome forced. Dependence is unrestricted. -/
def randomSites (n : ℕ) (s : ℕ → ℝ) :=
  (range n).filter fun i => 0 < s i ∧ s i < 1

def Few (P : Population n) (k : ℕ) := (randomSites n (marginal P)).card ≤ k

def error (n : ℕ) (s t : ℕ → ℝ) := ∑ i ∈ range n, |s i - t i|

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

/-- Uniform recovery when all but k source probabilities are zero or one, with no
information supplied about which sites they are. The same decoder also handles
arbitrary dependencies among the random coordinates. -/
def Claim.generalized_trace_reconstruction : Prop :=
  ∀ (p : Parameter),
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (m : ℕ) (D : List Bits → Population n),
        0 < m ∧ (m:ℝ) ≤ exp (420*((log n)^131 + (k:ℝ)^2*log n))/ε^2 ∧
        (∀ P : Population n, Few P k →
          prob (sample (channel p P) m) (fun u =>
            ε < tv P (D u) ∨ ε < error n (marginal P) (marginal (D u))) ≤ exp (-(n:ℝ))) ∧
        ∀ s : Parameters, (randomSites n (values s)).card ≤ k →
          prob (sample (channel p (independent n s)) m)
            (fun u => ε < error n (values s) (marginal (D u))) ≤ exp (-(n:ℝ))

end

end TruthMines.Results.VariableTrace
