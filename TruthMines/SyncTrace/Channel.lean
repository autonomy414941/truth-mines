module

public import TruthMines.SyncTrace.Block

/-!
# Random words of unbounded length with a common length law
-/

@[expose] public section

namespace TruthMines.SyncTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace
open scoped ComplexConjugate

variable {x y w : Bits} {j k l m n N r : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {σ τ : Sym}
variable {f g h : Test}

/-- Each input letter is replaced independently by a binary word. Its
length has distribution p for either input. Conditional on length k
the distribution of the whole word may depend on the input letter.
The output contains no markers delimiting words. -/
structure BlockChannel where
  p : ℕ → ℝ
  nonneg : ∀ k, 0 ≤ p k
  total : HasSum p 1
  law : Sym → ℕ → Experiment Bits
  support : ∀ b k w, 0 < (law b k).mass w → w.length = k

namespace BlockChannel

variable (D : BlockChannel)

def Light : Prop := ∃ c : ℝ, 0 < c ∧ Summable (fun k => D.p k * exp (c*k))

def ones (b : Sym) : ℝ := ∑' k, D.p k * countMean (D.law b k) 1

/-- Expected value of a bounded real test on one emission. -/
def emit (b : Sym) (f : Test) := ∑' k, D.p k * (D.law b k).E f

/-- Expected value on the concatenation of independent emissions. -/
def read : Bits → Test → ℝ
  | [], f => f []
  | b::x, f => D.emit b fun w => read x (fun y => f (w++y))

/-- Expected value on a list of independent traces of the same word. -/
def batch (x : Bits) : ℕ → (List Bits → ℝ) → ℝ
  | 0, F => F []
  | k+1, F => D.read x fun w => batch x k fun u => F (w::u)

def failure (x : Bits) (k : ℕ) (decode : List Bits → Bits) :=
  D.batch x k fun u => flag (decode u ≠ x)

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

end TruthMines.SyncTrace
