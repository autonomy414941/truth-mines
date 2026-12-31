module

public import TruthMines.Results.MultiTrace.Rows

/-!
# Block-information capacity and the alignment entropy rate
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {q t n : ℕ}

def random (hq : 0 < q) (n : ℕ) : Source q n where
  dist := sample (letter hq) n
  size _ h := sample_len h

def pureWord (hq : 0 < q) (n : ℕ) : Source q n where
  dist := .point (List.replicate n ⟨0,hq⟩)
  size x hx := by
    simp only [Experiment.mass, Experiment.point_eval] at hx
    split at hx
    next h => simp [h]
    exact False.elim (lt_irrefl _ hx)

namespace Parameter

variable (p : Parameter)

def loss (t : ℕ) := -(t:ℝ)*noise p.d - (Parameter.alignmentRate p) t

lemma alignment_le (t n : ℕ) : (Parameter.alignmentRate p) t ≤ entropy ((Parameter.skeleton p) t (n+1)) / ((n:ℝ)+1) := by
  apply csInf_le _ (Set.mem_range_self n)
  refine ⟨0, ?_⟩
  rintro _ ⟨m,rfl⟩
  exact div_nonneg (entropy_nn _) (by positivity)

lemma align_size (t n : ℕ) :
    entropy ((Parameter.skeleton p) t n) ≤ -(n:ℝ)*t*noise p.d := by
  apply (entropy_push _ _).trans
  rw [masks,sample_entropy,column_entropy]
  exact le_of_eq (by ring)

lemma output_eval (t : ℕ) (X : Source q n) (f : Views t (Fin q) → ℝ) :
    ((Parameter.output p) t X).E f =
      ((Parameter.masks p) t n).E (fun w => X.dist.E (fun x => f (read w x))) := by
  rw [switch,output,Experiment.bind_eval]
  apply econgr
  intro x hx
  rw [given,eval_push,X.size x hx]

lemma cap_block (hq : 0 < q) (t n : ℕ) : (Parameter.capacity p) q t ≤ (Parameter.block p) q t (n+1) := by
  apply csInf_le _ (Set.mem_range_self n)
  refine ⟨0,?_⟩
  rintro _ ⟨m,rfl⟩
  let X := pureWord hq (m+1)
  have he : (Parameter.information p) t X = 0 := by
    unfold information
    have hu : entropy ((Parameter.output p) t X) = entropy
        ((Parameter.given p) t (List.replicate (m+1) ⟨0,hq⟩)) := entropy_formula fun _ => rfl
    rw [hu]
    exact sub_self _
  change 0 ≤ (Parameter.block p) q t (m+1)
  unfold block
  by_cases h : BddAbove (Set.range fun Y : Source q (m+1) =>
      (Parameter.information p) t Y / (↑(m+1:ℕ):ℝ))
  · have hh := le_csSup h (Set.mem_range_self X)
    simpa [he] using hh
  rw [Real.sSup_of_not_bddAbove h]

end Parameter

end

end TruthMines.Results.MultiTrace
