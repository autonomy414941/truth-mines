module

public import TruthMines.Results.MultiTrace.Colors

/-!
# Entropy of the reads with their alignment revealed
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {q t n : ℕ}

namespace Parameter

variable (p : Parameter)

def marked (t : ℕ) (X : Source q n) :=
  push (joint ((Parameter.masks p) t n) X.dist) (fun u => (shape u.1, read u.1 u.2))

lemma marked_eval (t : ℕ) (X : Source q n) (f : Skeleton t × Views t (Fin q) → ℝ) :
    ((Parameter.marked p) t X).E f =
      ((Parameter.masks p) t n).E (fun w => X.dist.E (fun x => f (shape w, read w x))) := rfl

lemma forget (t : ℕ) (X : Source q n) :
    entropy ((Parameter.output p) t X) = entropy (push ((Parameter.marked p) t X) Prod.snd) :=
  entropy_formula fun f => (Parameter.output_eval p) t X f

lemma marked_mass (hq : 0 < q) {w : Frames t} (hw : w.length = n)
    {x : Word q} (hx : x.length = n) :
    ((Parameter.marked p) t (random hq n)).mass (shape w, read w x) =
      ((Parameter.skeleton p) t n).mass (shape w) * ((q:ℝ)⁻¹)^live w := by
  classical
  rw [marked,mass_push,eval_joint,skeleton,mass_push,← emul_right]
  apply econgr
  intro v hv
  have he : v.length = n := sample_len hv
  by_cases h : shape w = shape v
  · rw [ite_eq_left h, one_mul]
    have hm := other_colors hq h (hx.trans hw.symm)
    rw [colors,mass_push,he] at hm
    rw [← hm]
    apply congrArg (random hq n).dist.E
    funext y
    by_cases hz : read w x = read v y <;> simp [h,hz]
  simp [h]

def reference (hq : 0 < q) (t n : ℕ) := (Parameter.marked p) t (random hq n)

lemma reference_pos (hq : 0 < q) (X : Source q n)
    (z : Skeleton t × Views t (Fin q)) (hz : 0 < ((Parameter.marked p) t X).mass z) :
    0 < ((Parameter.reference p) hq t n).mass z := by
  obtain ⟨⟨w,x⟩,h,rfl⟩ := from_push hz
  obtain ⟨hw,hx⟩ := from_joint h
  rw [reference,marked_mass p hq (sample_len hw) (X.size x hx)]
  exact mul_pos (push_pos hw shape) (by positivity)

/-- The expected log cost is independent of the source law. -/
lemma description (hq : 0 < q) (t : ℕ) (X : Source q n) :
    ((Parameter.marked p) t X).E (fun z => -log (((Parameter.reference p) hq t n).mass z)) =
      entropy ((Parameter.skeleton p) t n) + n * (1-p.d^t) * log q := by
  rw [marked_eval,← expected_live p,← emul_right,entropy,skeleton,eval_push,
    ← Experiment.add]
  apply econgr
  intro w hw
  rw [← X.dist.const (-log _ + _ * _)]
  apply econgr
  intro x hx
  have hh : 0 < (push ((Parameter.masks p) t n) shape).mass (shape w) := push_pos hw _
  rw [reference,(Parameter.marked_mass p) hq (sample_len hw) (X.size x hx),
    skeleton,log_mul hh.ne' (by positivity),log_pow,log_inv]
  ring

lemma reference_entropy (hq : 0 < q) (t n : ℕ) :
    entropy ((Parameter.reference p) hq t n) =
      entropy ((Parameter.skeleton p) t n) + n * (1-p.d^t) * log q :=
  (Parameter.description p) hq t (random hq n)

end Parameter

end

end TruthMines.Results.MultiTrace
