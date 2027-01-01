module

public import TruthMines.Results.SyncTrace.Statement
public import TruthMines.Results.SyncTrace.Block

/-!
# Random words of unbounded length with a common length law
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w : Bits} {j k l m n N r : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {σ τ : Sym}
variable {f g h : Test}

namespace BlockChannel

variable (D : BlockChannel)

lemma lengths (b : Sym) (k : ℕ) (F : ℕ → ℝ) :
    (D.law b k).E (fun w => F w.length) = F k := by
  rw [← (D.law b k).const (F k)]
  apply le_antisymm <;> apply Experiment.mono_mass <;>
    intro w hw <;> rw [D.support b k w hw]

lemma mean (b : Sym) (k : ℕ) : meanLength (D.law b k) = k := D.lengths b k Nat.cast

lemma ones_le (b : Sym) (k : ℕ) : countMean (D.law b k) 1 ≤ k :=
  (count_le _ _).trans_eq (D.mean b k)

lemma zero_count (b : Sym) : countMean (D.law b 0) 1 = 0 := by
  exact le_antisymm (by simpa using D.ones_le b 0) (count_nonneg _ _)

def tail (n : ℕ) := 1 - ∑ k ∈ range n, D.p k

lemma tail_nonneg (n : ℕ) : 0 ≤ D.tail n :=
  sub_nonneg.mpr ((D.total.summable.sum_le_tsum (range n) (fun k _ => D.nonneg k)).trans_eq
    D.total.tsum_eq)

/-- Replace lengths at least n by zero. -/
def cutoff (n : ℕ) : Experiment ℕ where
  E F := (∑ k ∈ range n, D.p k * F k) + D.tail n * F 0
  const c := by rw [← sum_mul,tail]; ring
  mono h := add_le_add (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (D.nonneg k))
    (mul_le_mul_of_nonneg_left (h _) (D.tail_nonneg n))
  add f g := by simp only [mul_add,sum_add_distrib]; ring
  mul c f := by
    simp_rw [mul_left_comm _ c]
    rw [← mul_sum,mul_add]
  finite := by
    refine ⟨insert 0 (range n),fun f g h => ?_⟩
    rw [h 0 (mem_insert_self _ _)]
    congr 1
    exact sum_congr rfl fun k hk => by rw [h k (mem_insert_of_mem hk)]

lemma cutoff_le (h : 0 < (D.cutoff n).mass k) : k ≤ n := by
  by_contra! hn
  have he (j : ℕ) (hj : j ≤ n) : k ≠ j := by omega
  unfold Experiment.mass at h
  simp only [cutoff] at h
  rw [ite_eq_right (he 0 (by omega)),sum_eq_zero (fun j hj => by
    rw [ite_eq_right (he j (mem_range.mp hj).le),mul_zero])] at h
  simp at h

def truncated (n : ℕ) : Emission := fun b => (D.cutoff n).bind (D.law b)

lemma truncated_le (h : 0 < (D.truncated n σ).mass w) : w.length ≤ n := by
  obtain ⟨k,hk,hw⟩ := from_bind h
  rw [D.support σ k w hw]
  exact D.cutoff_le hk

lemma truncated_length (b : Sym) (n : ℕ) (F : ℕ → ℝ) :
    (D.truncated n b).E (fun w => F w.length) = (D.cutoff n).E F := by
  simp only [truncated,Experiment.bind_eval,D.lengths]

end BlockChannel

end

end TruthMines.Results.SyncTrace
