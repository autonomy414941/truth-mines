module

public import TruthMines.DegreeTrace.Remainder

/-!
# From close one-trace expectations to a lower bound for randomized estimators
-/

@[expose] public section

namespace TruthMines.DegreeTrace

noncomputable section

open LargeAlphabetDeletion hiding prob
open RepeatChannel hiding rate
open Finset Real MultiTrace AverageTrace
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

/-- The gap is uniform over all bounded functions of the observed histogram. -/
def Close {α : Type} (P Q : Experiment α) (ε : ℝ) :=
  ∀ f, bounded f → |P.E f - Q.E f| ≤ ε

/-- An estimator can use arbitrary auxiliary randomization after observing all traces. -/
abbrev Estimator := List Counts → Experiment Counts

def risk (p : Parameter) (G : Graph n) (t : ℕ) (D : Estimator) :=
  (sample (observation p G) t).E fun u => prob (D u) (fun q => q ≠ target G)

lemma Close.samples {α : Type} {P Q : Experiment α} (h : Close P Q ε) (t : ℕ) :
    Close (sample P t) (sample Q t) (t*ε) := by
  induction t with
  | zero => intro f _; simp
  | succ t ih =>
    intro f hf
    rw [sample_succ,sample_succ,Nat.cast_succ,add_mul,one_mul]
    refine (abs_sub_le _ (P.E fun a => (sample Q t).E fun u => f (a::u)) _).trans
      (add_le_add ?_ ?_)
    · rw [← P.sub]
      exact abs_mean P fun a _ => ih _ (fun u => hf (a::u))
    apply h
    intro a
    exact abs_mean _ fun u _ => hf (a::u)

lemma risk_test (P : Experiment Counts) {u v : Counts} (hu : u ≠ v) :
    1 ≤ prob P (· ≠ u) + prob P (· ≠ v) := by
  rw [prob,prob,← P.add]
  apply P.lower
  intro a
  by_cases ha : a = u
  · simp [flag,ha,hu]
  simp [flag,ha]
  split <;> norm_num

lemma risk_lower {G F : Graph n} (hne : target G ≠ target F)
    (h : Close (observation p G) (observation p F) ε) (ht : t*ε < 1/3) (D : Estimator) :
    1/3 < risk p G t D ∨ 1/3 < risk p F t D := by
  let P := sample (observation p G) t
  let Q := sample (observation p F) t
  let fail (Y : Graph n) := fun u => prob (D u) (· ≠ target Y)
  have he : bounded (fail F) := by
    intro u
    unfold fail
    rw [abs_of_nonneg (prob_ge _ _)]
    exact prob_le _ _
  have hh : |P.E (fail F) - Q.E (fail F)| ≤ t*ε := h.samples t _ he
  have hu : 1 ≤ P.E (fail G) + P.E (fail F) := by
    rw [← P.add]
    exact P.lower fun u => risk_test (D u) hne
  change 1/3 < P.E (fail G) ∨ 1/3 < Q.E (fail F)
  by_contra! hbad
  linarith [(abs_le.mp hh).2]

lemma pad_pair (p : Parameter) (hx : x.sum ≤ n) (hy : x.sum = y.sum)
    (hne : (x.map contribution).sum ≠ (y.map contribution).sum)
    (hc : Close (law p x) (law p y) ε) :
    ∃ G F : Graph n, target G ≠ target F ∧ Close (observation p G) (observation p F) ε := by
  let b := n-x.sum
  have h₁ : (b::x).sum = n := by rw [List.sum_cons]; unfold b; omega
  have h₂ : (b::y).sum = n := by rw [List.sum_cons,← hy]; exact h₁
  obtain ⟨G,hG,eG⟩ := realize h₁ p
  obtain ⟨F,hF,eF⟩ := realize h₂ p
  refine ⟨G,F,?_,fun f hf => ?_⟩
  · simpa only [hG,hF,List.map_cons,List.sum_cons,ne_eq,add_right_inj] using hne
  rw [eG,eF,law_cons,law_cons,← Experiment.sub]
  exact abs_mean _ fun j _ => hc (translate j f) (translate_bounded hf j)

end

end TruthMines.DegreeTrace
