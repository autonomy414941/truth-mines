module

public import TruthMines.DegreeTrace.HardPair
public import TruthMines.DegreeTrace.Scale

/-!
# A stretched-exponential lower bound for degree-sequence reconstruction

Gandikota, Grootveld and Yang (arXiv:2609.09397, Section 6) ask for
a nontrivial lower bound beyond the quadratic one for edge counts.

The hard graphs are disjoint unions of cliques. A trace reports only
the degree counts of the induced graph. The matching of power sums
eliminates every term of low total difference order in the expectation
of any bounded statistic of that entire vector. Binomial smoothing on
independent chunks of vertices controls the remaining terms.
-/

@[expose] public section

namespace TruthMines.DegreeTrace

noncomputable section

open LargeAlphabetDeletion hiding prob
open RepeatChannel hiding rate
open Finset Real MultiTrace AverageTrace
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

open Filter

/-- For every fixed deletion probability in (0,1), and every sufficiently
large number of vertices, a single pair of graphs with different degree
sequences forces error strictly above one third on one input for every
randomized estimator using at most exp(c (n / log⁵ n)^(1/9)) traces. -/
theorem degree_sequence_lower_bound (p : Parameter) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ G F : Graph n, target G ≠ target F ∧
      ∀ t : ℕ, (t:ℝ) ≤ exp (c * ((n:ℝ) / (log n)^5)^((9:ℝ)⁻¹)) →
        ∀ D : Estimator, 1/3 < risk p G t D ∨ 1/3 < risk p F t D := by
  have hd : 0 < divisor p := by linarith [divisor_large p]
  refine ⟨1/(24*divisor p),by positivity,?_⟩
  filter_upwards [scales p] with n hn
  obtain ⟨s,l,hs,hl,hlog,hb,hr⟩ := hn
  obtain ⟨G,F,hne,h⟩ := fixed_size p hs hl hlog hb
  exact ⟨G,F,hne,fun t ht => h t (ht.trans (exp_le_exp.mpr hr))⟩

end

end TruthMines.DegreeTrace
