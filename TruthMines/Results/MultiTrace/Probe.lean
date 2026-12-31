module

public import TruthMines.Results.MultiTrace.Risk
public import TruthMines.Results.MultiTrace.Covers

/-!
# A full-support parser for the hidden alignment
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {q t n : ℕ}

def token (t : ℕ) := fair (Option (Mark t)) (by simp)

def unitCost (t : ℕ) := log (Fintype.card (Option (Mark t)))

lemma unitCost_nn (t : ℕ) : 0 ≤ unitCost t := log_nonneg (by simp)

lemma covers_token (a : Option (Mark t)) : Covers (token t) a (unitCost t) := by
  rw [Covers,token,fair_mass,unitCost,exp_neg,exp_log (by simp; positivity)]

/-- A stop token and one token per mask. Truncate at the remaining budget. -/
def propose (t : ℕ) : ℕ → Experiment (Frames t)
  | 0 => .point []
  | k+1 => (token t).bind fun
    | none => .point []
    | some a => push (propose t k) (List.cons a)

lemma covers_propose (a : Frames t) (ha : a.length ≤ n) :
    Covers (propose t n) a ((a.length + 1 : ℝ) * unitCost t) := by
  induction n generalizing a with
  | zero =>
    obtain rfl : a = [] := by simpa using ha
    apply (covers_point ([] : Frames t)).relax
    simpa using unitCost_nn t
  | succ k ih =>
    rw [propose]
    cases a with
    | nil =>
      apply Covers.relax (Covers.bind (covers_token none) (covers_point ([] : Frames t)))
      simp
    | cons c a =>
      have hh := Covers.map (List.cons c) (ih a (by simpa using ha))
      apply Covers.relax (Covers.bind (covers_token (some c)) hh)
      simp only [List.length_cons,Nat.cast_succ]
      exact le_of_eq (by ring)

def tryMask (y : Views t (Fin q)) (a : Frames t) : Step t q :=
  (shape a, after (widths a) y)

/-- Use the detected split with probability q/(q+1). -/
def probe (n : ℕ) (y : Views t (Fin q)) :=
  odds q (.point (detect y)) (push (propose t n) (tryMask y))

def price (t q m : ℕ) := log ((q:ℝ)+1) + ((m:ℝ)+1)*unitCost t

lemma price_nn (t q m : ℕ) : 0 ≤ price t q m :=
  add_nonneg (log_nonneg (by simp)) (mul_nonneg (by positivity) (unitCost_nn t))

def fee (u : Word q) (v : Views t (Fin q)) :=
  1/(q:ℝ) + price t q u.length * fault u (window u.length v)

lemma probe_correct (hq : 0 < q) (ht : 0 < t) (a b : Frames t) (hc : Cut a b)
    (ha : a.length ≤ n) (u z : Word q) (hu : u.length = a.length) :
    Covers (probe n (join (read a u) (read b z))) (shape a,read b z) (fee u (read b z)) := by
  classical
  rw [probe,fee,fault]
  split
  next h =>
    rw [detect_correct ht a b hc u z hu h,mul_zero,add_zero]
    simpa only [add_zero] using Covers.primary hq
      (push (propose t n) (tryMask (join (read a u) (read b z)))) (covers_point (shape a,read b z))
  rw [mul_one,price,hu]
  have he := Covers.map (tryMask (join (read a u) (read b z))) (covers_propose a ha)
  have heq : tryMask (join (read a u) (read b z)) a = (shape a,read b z) := by
    rw [tryMask,after_join (widths_eq a u hu)]
  rw [heq] at he
  exact (he.fallback q _).relax (le_add_of_nonneg_left (by positivity))

def parse : ℕ → Views t (Fin q) → Experiment (Skeleton t)
  | 0, _ => .point (shape [])
  | k+1, y => (probe (k+1) y).bind fun z => push (parse k z.2) (fuse z.1)

end

end TruthMines.Results.MultiTrace
