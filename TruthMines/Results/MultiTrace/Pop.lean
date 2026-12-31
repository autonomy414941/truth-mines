module

public import TruthMines.Results.MultiTrace.Candidates

/-!
# A code for the first mask from the possible initial columns
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {t n : ℕ}

open scoped Classical in
def choices (s : Skeleton t) := univ.filter (candidate s)

lemma mem_choices (s : Skeleton t) (a : Mark t) : a ∈ choices s ↔ candidate s a := by
  simp [choices]

/-- Guess a candidate uniformly and remove its slots. -/
def pop (s : Skeleton t) : Experiment (Mark t × Skeleton t) :=
  if h : 0 < (choices s).card then
    push (fair (choices s) (by simpa using h)) (fun a =>
      (a.val, after (widths [a.val]) '' s))
  else .point (blank t, s)

lemma log_card_le (n : ℕ) (hn : 0 < n) :
    log n ≤ log 2 * ((n:ℝ)-1) := by
  have he (m : ℕ) : (m:ℝ) + 1 ≤ 2^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.cast_succ,add_sub_cancel_right,mul_comm,← log_pow]
  exact log_le_log (by positivity) (he m)

lemma pop_bound (a : Mark t) (ha : a ≠ blank t) (w : Frames t) :
    Covers (pop (prepend (a,shape w))) (a,shape w)
      (log 2 * ((choices (prepend (a,shape w))).card - (1:ℝ))) := by
  have hc : a ∈ choices (prepend (a,shape w)) := (mem_choices _ _).mpr
    (by rw [← shape_cons]; exact candidate_first ha w)
  let s := prepend (a,shape w)
  have he : after (widths [a]) '' s = shape w :=
    congrArg Prod.snd (split_shape [a] w)
  have hp := card_pos.mpr ⟨a,hc⟩
  rw [pop,dite_eq_left hp]
  let r : choices s := ⟨a,hc⟩
  have hh := Covers.map (fun x : choices s => (x.val, after (widths [x.val]) '' s))
    (covers_fair (by simpa using hp) r)
  rw [show r.val = a from rfl,he] at hh
  apply hh.relax
  rw [Fintype.card_coe]
  exact log_card_le _ hp

lemma gap_choices (P : Experiment (Mark t)) (h : P.mass (blank t) = 0) (n : ℕ) :
    gap P n ≤ log 2 * ((shapes P (n+1)).E (fun s => (choices s).card) - 1) := by
  let Q := joint P (shapes P n)
  have hc (z : Mark t × Skeleton t) (hz : 0 < Q.mass z) :
      Covers (pop (prepend z)) z (log 2 * ((choices (prepend z)).card - (1:ℝ))) := by
    obtain ⟨a,s⟩ := z
    obtain ⟨ha,hs⟩ := from_joint hz
    obtain ⟨w,_,rfl⟩ := from_push hs
    exact pop_bound a (by rintro rfl; rw [h] at ha; exact ha.false) w
  rw [gap,← entropy_joint,entropy_formula (shapes_succ P n),shapes_succ,eval_push]
  apply sub_le_iff_le_add'.mpr
  apply (entropy_guess Q prepend pop (fun z hz => (hc z hz).pos)).trans
  apply add_le_add le_rfl
  have hu := Q.mono_mass fun z hz => (hc z hz).cost
  rw [Experiment.mul,Experiment.sub,Experiment.const] at hu
  exact hu

end

end TruthMines.Results.MultiTrace
