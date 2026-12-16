import TruthMines.EulerianBound.Iteration
import Mathlib.Data.Nat.Log

/-!
# A superlinear saving for (pseudo-)Eulerian synchronization

With m = 1 + floor(log₂(n−2)) the reset threshold is at most
(n−2)(n−m) + 2^m − 1, hence at most n² − n log₂ n + O(n).
The result applies to every finite alphabet.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.EulerianBound

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Fintype α]
    {A : Automaton Q α}

/-- The convention on the logarithm at zero makes this one for n=2. -/
def cutoff (n : ℕ) := Nat.log 2 (n-2) + 1

/-- Uniform bound for positive real letter weights that give every
state the same incoming weight as outgoing weight. -/
theorem pseudo_eulerian_reset_bound {p : α → ℝ} (h : Balanced A p)
    (hs : A.IsSynchronizing) (hn : 2 ≤ Fintype.card Q) :
    let n := Fintype.card Q
    A.resetThreshold + 1 ≤ (n-2)*(n-cutoff n) + 2^cutoff n := by
  let n := Fintype.card Q
  have hm : 1 ≤ cutoff n ∧ cutoff n < n := by
    unfold cutoff
    have := Nat.log_le_self 2 (n-2)
    change 2 ≤ n at hn
    omega
  have hh := delay_bound h hs hn (L := n-cutoff n) (by omega) (by change n-cutoff n < n; omega)
  change A.resetThreshold + 1 ≤ (n-2)*(n-cutoff n) + 2^(n-(n-cutoff n)) at hh
  rwa [show n-(n-cutoff n) = cutoff n by omega] at hh

/-- Eulerian specialization. The indegree condition counts parallel
edges separately. Strong connectivity follows from balance and
synchronization and need not be assumed. -/
theorem eulerian_reset_bound
    (he : ∀ q : Q, ∑ a : α, #(A.preimage {q} [a]) = Fintype.card α)
    (hs : A.IsSynchronizing) (hn : 2 ≤ Fintype.card Q) :
    let n := Fintype.card Q
    A.resetThreshold + 1 ≤ (n-2)*(n-cutoff n) + 2^cutoff n := by
  apply pseudo_eulerian_reset_bound (p := fun _ => 1) _ hs hn
  refine ⟨fun _ => zero_lt_one,?_⟩
  intro q
  simpa only [one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.cast_sum] using
    (congrArg (Nat.cast : ℕ → ℝ) (he q))

end TruthMines.EulerianBound
