module

public import TruthMines.Results.RoundAverage.Inversion

/-!
# Input suffixes exposed by skipping retained symbols
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open TruthMines.Core.InformationTheory.UniformAverage (ind ind_nonneg ind_le_one)
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

open scoped Classical

def skip (p : Parameter) : ℕ → Bits → Experiment Bits
  | 0, x => .point x
  | _+1, [] => .point []
  | r+1, _::x => (toss p).bind fun b => if b then skip p r x else skip p (r+1) x
termination_by _ x => x.length

lemma skip_step (p : Parameter) (r : ℕ) (σ : Sym) (x : Bits) (f : Test) :
    (skip p (r+1) (σ::x)).E f = p.d*(skip p (r+1) x).E f + rate p*(skip p r x).E f := by
  rw [skip,Experiment.bind_eval,coin_mean]
  simp

lemma skip_read (p : Parameter) (r : ℕ) (x : Bits) (f : Test) :
    ((skip p r x).bind (trace p)).E f = (trace p x).E (fun y => f (y.drop r)) := by
  induction x generalizing r with
  | nil => cases r <;> simp [skip,trace_empty,Experiment.bind_eval]
  | cons a x ih =>
    cases r with
    | zero => simp [skip,Experiment.bind_eval]
    | succ r =>
      rw [Experiment.bind_eval,skip_step,trace_cons,← Experiment.bind_eval,
        ← Experiment.bind_eval,ih,ih]
      simp

lemma point_eq {α : Type} {a b : α} (hb : 0 < (Experiment.point a).mass b) : b = a := by
  by_contra hn
  simp [Experiment.mass,hn] at hb

lemma skip_length (h : 0 < (skip p r x).mass u) : u.length ≤ x.length := by
  induction x generalizing r with
  | nil => cases r <;> rw [skip] at h <;> rw [point_eq h]
  | cons a x ih =>
    cases r with
    | zero => rw [skip] at h; rw [point_eq h]
    | succ r =>
      rw [skip] at h
      obtain ⟨b,_,hb⟩ := from_bind h
      rw [List.length_cons]
      split at hb <;> exact (ih hb).trans (Nat.le_succ _)

lemma within.skip (h : within P n) (p : Parameter) (r : ℕ) :
    within (P.bind (RoundAverage.skip p r)) n := by
  intro u hu
  obtain ⟨x,hx,ht⟩ := from_bind hu
  exact (skip_length ht).trans (h _ hx)

lemma skip_safe (p : Parameter) (r : ℕ) {A : Bits → Prop}
    (h : ∀ i ≤ x.length, ¬ A (x.drop i ++ y)) :
    prob (skip p r (x ++ y)) A ≤ prob (trace p x) (fun u => u.length < r) := by
  induction x generalizing r with
  | nil =>
    cases r with
    | zero => simp [prob,skip,ind,show ¬ A y by simpa using h 0 (by simp)]
    | succ r =>
      have he : prob (trace p []) (fun u : Bits => u.length < r+1) = 1 := by
        simp [prob,trace_empty,ind]
      exact (prob_le _ _).trans_eq he.symm
  | cons a x ih =>
    have h₀ : ¬ A (a::(x++y)) := by simpa using h 0 (by simp)
    cases r with
    | zero => simp [prob,skip,ind,h₀]
    | succ r =>
      have hh (i : ℕ) (hi : i ≤ x.length) : ¬ A (x.drop i ++ y) := by
        simpa using h (i+1) (by simpa)
      rw [List.cons_append,prob,skip_step,prob,trace_cons]
      simp only [List.length_cons,Nat.succ_lt_succ_iff]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _ hh) p.pos.le)
        (mul_le_mul_of_nonneg_left (ih _ hh) (rate_pos p).le)

def visits (p : Parameter) (R : ℕ) (A : Bits → Prop) (x : Bits) :=
  ∑ r ∈ range (R+1), prob (skip p r x) A

lemma visits_step (p : Parameter) (R : ℕ) (A : Bits → Prop) (a : Sym) (x : Bits) :
    visits p (R+1) A (a::x) =
      ind (A (a::x)) + (visits p R A x - p.d*ind (A x)) +
        p.d*prob (skip p (R+1) x) A := by
  have he : ∑ r ∈ range (R+1), prob (skip p (r+1) x) A =
      visits p R A x + prob (skip p (R+1) x) A - ind (A x) := by
    have hh := sum_range_succ' (fun r => prob (skip p r x) A) (R+1)
    rw [sum_range_succ,show prob (skip p 0 x) A = ind (A x) by rw [prob,skip]; rfl] at hh
    exact eq_sub_of_add_eq hh.symm
  unfold visits at *
  rw [sum_range_succ']
  simp only [prob,skip_step,sum_add_distrib,← mul_sum] at *
  rw [he,skip,Experiment.point_eval]
  unfold rate
  ring

/-- Each starting position is reached with probability at least the retention
rate when summing over all relevant output skips. -/
lemma visits_cover (p : Parameter) (A : Bits → Prop) (hi : i ≤ R) (h : A (x.drop i)) :
    rate p ≤ visits p R A x := by
  induction i generalizing x R with
  | zero =>
    have he := single_le_sum (f := fun r => prob (skip p r x) A)
      (fun r _ => prob_ge _ _) (mem_range.mpr (by omega : 0 < R+1))
    simp only [List.drop_zero] at h
    rw [prob,skip,Experiment.point_eval,ind,ite_eq_left h] at he
    exact (rate_lt p).le.trans he
  | succ i ih =>
    cases R with
    | zero => omega
    | succ R =>
      cases x with
      | nil => exact ih (by omega) (by simpa using h)
      | cons a x =>
        rw [List.drop_succ_cons] at h
        have h₀ := ih (x := x) (R := R) (by omega) h
        have hb : ind (A x) ≤ visits p R A x := by
          have he := single_le_sum (f := fun r => prob (skip p r x) A)
            (fun r _ => prob_ge _ _) (mem_range.mpr (by omega : 0 < R+1))
          rw [prob,skip,Experiment.point_eval] at he
          exact he
        rw [visits_step]
        have he := mul_nonneg p.pos.le (prob_ge (skip p (R+1) x) A)
        by_cases hx : A x
        · rw [show ind (A x) = 1 by simp [ind,hx]] at hb ⊢
          unfold rate
          linarith [ind_nonneg (A (a::x))]
        rw [show ind (A x) = 0 by simp [ind,hx]]
        linarith [ind_nonneg (A (a::x))]

end

end TruthMines.Results.RoundAverage
