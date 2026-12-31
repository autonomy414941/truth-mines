module

public import TruthMines.Results.SyncTrace.Channel

/-!
# Accumulating the discarded mass over letters and traces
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

open Filter

variable {D : BlockChannel}

def Valid {α : Type} (F : α → ℝ) : Prop := ∀ u, F u ∈ Set.Icc (0:ℝ) 1

variable (D) {F : List Bits → ℝ}

lemma terms (hf : Valid f) (b : Sym) (k : ℕ) :
    D.p k * (D.law b k).E f ∈ Set.Icc 0 (D.p k) :=
  ⟨mul_nonneg (D.nonneg _) ((D.law b k).nonneg fun u => (hf u).1),
    mul_le_of_le_one_right (D.nonneg _) ((D.law b k).upper fun u => (hf u).2)⟩

lemma emit_sum (hf : Valid f) (b : Sym) :
    Summable (fun k => D.p k * (D.law b k).E f) :=
  Summable.of_nonneg_of_le (fun k => (D.terms hf b k).1)
    (fun k => (D.terms hf b k).2) D.total.summable

lemma emit_valid (hf : Valid f) (b : Sym) : D.emit b f ∈ Set.Icc (0:ℝ) 1 :=
  ⟨tsum_nonneg (fun k => (D.terms hf b k).1),
    ((D.emit_sum hf b).tsum_le_tsum (fun k => (D.terms hf b k).2)
      D.total.summable).trans_eq D.total.tsum_eq⟩

lemma read_valid (hf : Valid f) (x : Bits) : D.read x f ∈ Set.Icc (0:ℝ) 1 := by
  induction x generalizing f with
  | nil => exact hf []
  | cons b x ih =>
    rw [read]
    exact D.emit_valid (fun w => ih (f := fun y => f (w++y)) (fun y => hf (w++y))) b

lemma batch_valid (hF : Valid F) (x : Bits) (k : ℕ) : D.batch x k F ∈ Set.Icc (0:ℝ) 1 := by
  induction k generalizing F with
  | zero => exact hF []
  | succ k ih =>
    rw [batch]
    exact D.read_valid (fun w => ih (F := fun u => F (w::u)) (fun u => hF (w::u))) x

lemma emit_compare (hf : Valid f) (b : Sym) (n : ℕ) :
    D.emit b f ≤ (D.truncated n b).E f + D.tail n := by
  have hh := D.total.summable.sub (D.emit_sum hf b)
  have he := hh.sum_le_tsum (range n) (fun k _ => sub_nonneg.mpr (D.terms hf b k).2)
  simp only [sum_sub_distrib] at he
  rw [D.total.summable.tsum_sub (D.emit_sum hf b),D.total.tsum_eq] at he
  have hu := mul_nonneg (D.tail_nonneg n) ((D.law b 0).nonneg fun u => (hf u).1)
  simp only [truncated,Experiment.bind_eval,cutoff,emit,tail] at hu ⊢
  linarith

lemma read_compare (hf : Valid f) (x : Bits) (n : ℕ) :
    D.read x f ≤ (reads (D.truncated n) x).E f + x.length*D.tail n := by
  induction x generalizing f with
  | nil => simp [read,reads]
  | cons b x ih =>
    rw [read,reads_cons,List.length_cons,Nat.cast_succ]
    have hv : Valid (fun w => D.read x (fun y => f (w++y))) :=
      fun w => D.read_valid (fun y => hf (w++y)) x
    refine (D.emit_compare hv b n).trans ?_
    have he := (D.truncated n b).mono
      (f := fun w => D.read x (fun y => f (w++y)))
      (g := fun w => (reads (D.truncated n) x).E (fun y => f (w++y)) + x.length*D.tail n)
      (fun w => ih (f := fun y => f (w++y)) (fun y => hf (w++y)))
    rw [Experiment.add,Experiment.const] at he
    linarith

lemma batch_compare (hF : Valid F) (x : Bits) (k n : ℕ) :
    D.batch x k F ≤ (sample (reads (D.truncated n) x) k).E F + k*x.length*D.tail n := by
  induction k generalizing F with
  | zero => simp [batch]
  | succ k ih =>
    rw [batch,sample_succ,Nat.cast_succ]
    have hv : Valid (fun w => D.batch x k (fun u => F (w::u))) :=
      fun w => D.batch_valid (fun u => hF (w::u)) x k
    refine (D.read_compare hv x n).trans ?_
    have he := (reads (D.truncated n) x).mono
      (f := fun w => D.batch x k (fun u => F (w::u)))
      (g := fun w => (sample (reads (D.truncated n) x) k).E (fun u => F (w::u)) +
        k*x.length*D.tail n)
      (fun w => ih (F := fun u => F (w::u)) (fun u => hF (w::u)))
    rw [Experiment.add,Experiment.const] at he
    linarith

end BlockChannel

end

end TruthMines.Results.SyncTrace
