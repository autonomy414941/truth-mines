module

public import TruthMines.Results.LargeAlphabetDeletion.Statement
public import TruthMines.Core.InformationTheory.FiniteExperiment.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Statements for sharp large-alphabet synchronization loss for iid repeat channels

Uses the shared Core finite experiment and declares `input`, `info`, `rate`, `cap`, `thin`, `Durations`, `Family`,
`Runs`, `joinRun`, `runs`, `emit`, `medium`, `repeatCapacity`, `Copies`,
`Copies.Confusable`, `Copies.extra`, `Copies.draw`, `Copies.lengths`,
`Copies.capacity`, `Copies.poisson`, and the headline claims
`Claim.capacity_expansion` and `Claim.poisson_expansion`.
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real Filter Topology LargeAlphabetDeletion

variable {q n : ℕ} {d : ℝ} {β : Type}

def input (P : Law q n) : Experiment (Word q) :=
  finiteLaw (words q n) P.p P.nonneg P.total

/-- Expected log likelihood ratio between the channel and output marginal. -/
def info (W : Word q → Experiment β) (P : Law q n) : ℝ :=
  (input P).E fun x => (W x).E fun y =>
    log ((W x).mass y / ((input P).bind W).mass y)

/-- Per-letter supremum over input laws and finite observation resolutions. -/
def rate (V : ℕ → Word q → Experiment β) (n : ℕ) : ℝ :=
  sSup (Set.range fun t : ℕ × Law q n => info (V t.1) t.2 / n)

def cap (V : ℕ → Word q → Experiment β) : ℝ :=
  sInf (Set.range fun n : ℕ => rate V (n+1))

def thin (hd : 0 < d) (hd' : d < 1) (x : Word q) : Experiment (Word q) :=
  finiteLaw (traces q x.length) (channel d x) (fun y _ => channel_nonneg hd hd' x y)
    (channel_sum x)

abbrev Durations := ℕ → Experiment ℕ
abbrev Family := ℕ → Durations

abbrev Runs (q : ℕ) := List (Fin q × ℕ)

/-- Internal run lengths are stored less one. -/
def joinRun (a : Fin q) : Runs q → Runs q
  | [] => [(a,0)]
  | (b,k) :: w => if a = b then (a,k+1) :: w else (a,0) :: (b,k) :: w

def runs : Word q → Runs q
  | [] => []
  | a :: y => joinRun a (runs y)

/-- The output records each run label and its observed positive length. -/
def emit (R : Durations) : Runs q → Experiment (Runs q)
  | [] => .point []
  | (a,k) :: w => (R k).bind fun j =>
      (emit R w).bind fun z => .point ((a,j) :: z)

def medium (R : Durations) (hd : 0 < d) (hd' : d < 1) (x : Word q) :
    Experiment (Runs q) := (thin hd hd' x).bind fun y => emit R (runs y)

/-- Dobrushin's block information formula, in nats per input symbol. -/
def repeatCapacity (q : ℕ) (V : Family) (hd : 0 < d) (hd' : d < 1) : ℝ :=
  cap (fun m => medium (q := q) (V m) hd hd')

structure Copies where
  prob : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ prob j
  total : HasSum prob 1
  deletes : 0 < prob 0
  survives : prob 0 < 1

namespace Copies

variable (P : Copies)

/-- The positive support intersects its sumset. -/
def Confusable : Prop :=
  ∃ a b : ℕ, 0 < P.prob (a+1) ∧ 0 < P.prob (b+1) ∧ 0 < P.prob (a+b+2)

def extra (i : ℕ) := P.prob (i+1) / (1 - P.prob 0)

lemma extra_nn (i : ℕ) : 0 ≤ P.extra i :=
  div_nonneg (P.nonneg _) (sub_nonneg.mpr P.survives.le)

lemma remaining (m : ℕ) : ∑ i ∈ range m, P.extra i ≤ 1 := by
  have he := (P.total.summable.sum_le_tsum (range (m+1))
    (fun i _ => P.nonneg i)).trans P.total.tsum_eq.le
  rw [sum_range_succ'] at he
  unfold extra
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ (sub_pos.mpr P.survives), one_mul]
  linarith only [he]

/-- Draw of the excess above one, censored at m. -/
def draw (m : ℕ) : Experiment ℕ where
  E f := (∑ i ∈ range m, P.extra i * f i) + (1 - ∑ i ∈ range m, P.extra i)*f m
  const c := by rw [← sum_mul]; ring
  mono h := add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.extra_nn i))
    (mul_le_mul_of_nonneg_left (h m) (sub_nonneg.mpr (P.remaining m)))
  add f g := by simp only [mul_add,sum_add_distrib]; ring
  mul c f := by
    simp_rw [mul_left_comm _ c]
    rw [← mul_sum, mul_add]
  finite := by
    refine ⟨insert m (range m), fun f g h => ?_⟩
    rw [h m (mem_insert_self _ _)]
    congr 1
    exact sum_congr rfl fun i hi => by rw [h i (mem_insert_of_mem hi)]

/-- Total positive length of a run of k+1 survivors, reported at resolution m. -/
def lengths (m : ℕ) : Durations
  | 0 => (P.draw m).bind fun j => .point (j+1)
  | k+1 => (P.draw m).bind fun j => (lengths m k).bind fun l =>
      .point (min (j+1+l) (m+1))

/-- Supremum over finite observation resolutions inside each block. -/
def capacity (q : ℕ) : ℝ := repeatCapacity q P.lengths P.deletes P.survives

/-- Every input letter independently produces Poisson λ copies. -/
def poisson {s : ℝ} (hs : 0 < s) : Copies where
  prob k := exp (-s) * (s^k / k.factorial)
  nonneg _ := by positivity
  total := by
    have h := (NormedSpace.expSeries_div_hasSum_exp s).mul_left (exp (-s))
    rw [← Real.exp_eq_exp_ℝ, ← exp_add,neg_add_cancel,exp_zero] at h
    exact h
  deletes := by simp [exp_pos]
  survives := by simpa using hs

end Copies

/-- At fixed copy law the coefficient of log log q / q is universal. -/
def Claim.capacity_expansion : Prop :=
  ∀ (P : Copies), P.Confusable →
    Tendsto (fun q : ℕ => q * (benchmark q (P.prob 0) - P.capacity q) / log (log q))
      atTop (𝓝 ((1-P.prob 0)^2 / (-log (P.prob 0))))

/-- Specialization of `Claim.capacity_expansion` to Poisson repetition. -/
def Claim.poisson_expansion : Prop :=
  ∀ {s : ℝ} (hs : 0 < s),
    Tendsto (fun q : ℕ =>
        q * (benchmark q (exp (-s)) - (Copies.poisson hs).capacity q) / log (log q))
      atTop (𝓝 ((1-exp (-s))^2 / s))

end

end TruthMines.Results.RepeatChannel
