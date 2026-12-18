module

public import TruthMines.MultiTrace.Rows

/-!
# Block-information capacity and the alignment entropy rate
-/

@[expose] public section

namespace TruthMines.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

variable {q t n : ℕ}

structure Source (q n : ℕ) where
  dist : Experiment (Word q)
  size : ∀ x, 0 < dist.mass x → x.length = n

def letter (hq : 0 < q) := fair (Fin q) (by simpa)

lemma letter_mass (hq : 0 < q) (a : Fin q) : (letter hq).mass a = (q:ℝ)⁻¹ := by
  simp [letter,fair_mass]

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

def output (t : ℕ) (X : Source q n) := X.dist.bind (p.given t)

def information (t : ℕ) (X : Source q n) :=
  entropy (p.output t X) - X.dist.E (fun x => entropy (p.given t x))

def block (q t n : ℕ) := sSup (Set.range fun X : Source q n => p.information t X / n)

/-- Capacity in nats per source symbol with t independent reads. -/
def capacity (q t : ℕ) := sInf (Set.range fun n : ℕ => p.block q t (n+1))

def skeleton (t n : ℕ) := push (p.masks t n) shape

def alignmentRate (t : ℕ) :=
  sInf (Set.range fun n : ℕ => entropy (p.skeleton t (n+1)) / ((n:ℝ)+1))

def loss (t : ℕ) := -(t:ℝ)*noise p.d - p.alignmentRate t

lemma alignment_le (t n : ℕ) : p.alignmentRate t ≤ entropy (p.skeleton t (n+1)) / ((n:ℝ)+1) := by
  apply csInf_le _ (Set.mem_range_self n)
  refine ⟨0, ?_⟩
  rintro _ ⟨m,rfl⟩
  exact div_nonneg (entropy_nn _) (by positivity)

lemma align_size (t n : ℕ) :
    entropy (p.skeleton t n) ≤ -(n:ℝ)*t*noise p.d := by
  apply (entropy_push _ _).trans
  rw [masks,sample_entropy,column_entropy]
  exact le_of_eq (by ring)

lemma output_eval (t : ℕ) (X : Source q n) (f : Views t (Fin q) → ℝ) :
    (p.output t X).E f =
      (p.masks t n).E (fun w => X.dist.E (fun x => f (read w x))) := by
  rw [switch,output,Experiment.bind_eval]
  apply econgr
  intro x hx
  rw [given,eval_push,X.size x hx]

lemma cap_block (hq : 0 < q) (t n : ℕ) : p.capacity q t ≤ p.block q t (n+1) := by
  apply csInf_le _ (Set.mem_range_self n)
  refine ⟨0,?_⟩
  rintro _ ⟨m,rfl⟩
  let X := pureWord hq (m+1)
  have he : p.information t X = 0 := by
    unfold information
    have hu : entropy (p.output t X) = entropy
        (p.given t (List.replicate (m+1) ⟨0,hq⟩)) := entropy_formula fun _ => rfl
    rw [hu]
    exact sub_self _
  change 0 ≤ p.block q t (m+1)
  unfold block
  by_cases h : BddAbove (Set.range fun Y : Source q (m+1) =>
      p.information t Y / (↑(m+1:ℕ):ℝ))
  · have hh := le_csSup h (Set.mem_range_self X)
    simpa [he] using hh
  rw [Real.sSup_of_not_bddAbove h]

end Parameter

end

end TruthMines.MultiTrace
