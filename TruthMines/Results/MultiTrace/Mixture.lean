module

public import TruthMines.Results.MultiTrace.Condition

/-!
# Conditioning on the number of active columns
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {α β : Type} {t : ℕ}

lemma bind_lower (P : Experiment α) (F : α → Experiment β) :
    P.E (fun a => entropy (F a)) ≤ entropy (P.bind F) := by
  rw [entropy,Experiment.bind_eval]
  exact P.mono_mass fun _ ha => cross_entropy (fun _ hb => bind_pos ha hb)

lemma bind_upper (P : Experiment α) (F : α → Experiment β) (Q : Experiment β)
    (c : ℝ) (h : ∀ a, 0 < P.mass a → ∀ b, 0 < (F a).mass b →
      Covers Q b (c + -log ((F a).mass b))) :
    entropy (P.bind F) ≤ c + P.E (fun a => entropy (F a)) := by
  have he (b : β) (hb : 0 < (P.bind F).mass b) : 0 < Q.mass b := by
    obtain ⟨a,ha,hh⟩ := from_bind hb
    exact (h a ha b hh).pos
  apply (cross_entropy he).trans
  rw [Experiment.bind_eval,← P.const c,← P.add]
  apply P.mono_mass
  intro a ha
  rw [entropy,← (F a).const c,← Experiment.add]
  exact (F a).mono_mass fun b hb => (h a ha b hb).cost

lemma live_le (w : Frames t) : live w ≤ w.length := by
  induction w with
  | nil => simp [live]
  | cons a w ih => rw [live,List.length_cons]; split <;> omega

namespace Parameter

variable (p : Parameter)

lemma active_sandwich (ht : 0 < t) (n : ℕ) :
    let H := ((Parameter.masks p) t n).E (fun w => entropy (shapes ((Parameter.active p) ht) (live w)))
    H ≤ entropy ((Parameter.skeleton p) t n) ∧ entropy ((Parameter.skeleton p) t n) ≤ log ((n:ℝ)+1) + H := by
  let F (w : Frames t) := shapes ((Parameter.active p) ht) (live w)
  have he : entropy ((Parameter.skeleton p) t n) = entropy (((Parameter.masks p) t n).bind F) :=
    entropy_formula ((Parameter.skeleton_mixture p) ht n)
  rw [he]
  refine ⟨bind_lower _ _,?_⟩
  let G (j : Fin (n+1)) := shapes ((Parameter.active p) ht) j.val
  let Q := fair (Fin (n+1)) (by simp)
  apply bind_upper _ _ (Q.bind G)
  intro w hw s hs
  have hl := (live_le w).trans (sample_len hw).le
  let j : Fin (n+1) := ⟨live w,by omega⟩
  have hc : Covers Q j (log ((n:ℝ)+1)) := by
    have hh := covers_fair (α := Fin (n+1)) (by simp) j
    simpa only [Q,Fintype.card_fin,Nat.cast_succ] using hh
  apply hc.bind
  change Covers (F w) s (-log ((F w).mass s))
  rw [Covers,neg_neg,exp_log hs]

end Parameter

end

end TruthMines.Results.MultiTrace
