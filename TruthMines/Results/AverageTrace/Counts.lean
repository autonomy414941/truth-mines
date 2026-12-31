module

public import TruthMines.Results.AverageTrace.Concentration

/-!
# Concentration for survival counts and empirical means
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

variable {α : Type} (P : Experiment α) {f : α → ℝ} {a : ℝ} {n N : ℕ}

lemma mgf_sample (hf : bounded f) (n : ℕ) :
    mgf (sample P n) (total f) (n * P.E f) n := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    apply mgf_zero
    intro x hx
    have := sample_len hx
    simp at this
    simp [this,total]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ (P.E f)]
    have h := mgf_split (S := sample P (n+1)) (F := total f)
      (by intro H; simp [sample_succ,total]) (mgf_one P hf) ih
    rwa [Nat.add_comm 1] at h

lemma sample_tail (hf : bounded f) (ha : 0 ≤ a) (ha' : a ≤ 2) (n : ℕ) :
    prob (sample P n) (fun u => a*n ≤ |total f u - n * P.E f|) ≤
      2*exp (-(a^2)*n/8) := (mgf_sample P hf n).tail ha ha' le_rfl

def yes (b : Bool) : ℝ := if b then 1 else 0

lemma total_count (u : List Bool) : total yes u = u.count true := by
  induction u with
  | nil => simp [total]
  | cons b u ih =>
    unfold total at *
    cases b <;> simp [yes,show (u.map yes).sum = _ from ih,add_comm]

variable (p : Parameter)

lemma count_mgf (n : ℕ) :
    mgf (sample (toss p) n) (fun u => u.count true) (n * rate p) n := by
  have h := mgf_sample (toss p) (f := yes) (by intro b; cases b <;> simp [yes]) n
  have he : (toss p).E yes = rate p := by simp [coin_mean,yes]
  simpa only [he,funext total_count] using h

lemma count_tail (hn : n ≤ N) (ha : 0 ≤ a) (ha' : a ≤ 2) :
    prob (sample (toss p) n)
      (fun u => a*N ≤ |(u.count true:ℝ) - n*rate p|) ≤ 2*exp (-(a^2)*N/8) :=
  (count_mgf p n).tail ha ha' hn

lemma short_tail (x : Bits) {b : ℕ} (hb : (b:ℝ) ≤ rate p / 2 * x.length) :
    prob (trace p x) (fun y => y.length < b) ≤ exp (-(rate p / 2)^2*x.length/8) := by
  rw [trace,prob_push]
  refine (prob_mono ?_).trans ((count_mgf p x.length).neg.upper
    (a := rate p/2) (by linarith [rate_pos p]) (by linarith [rate_lt p]) le_rfl)
  intro u hu h
  rw [select_length (sample_len hu)] at h
  have : (u.count true:ℝ) < b := by exact_mod_cast h
  linarith

end

end TruthMines.Results.AverageTrace
