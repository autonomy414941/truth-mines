module

public import TruthMines.Results.MultiTrace.Colors

/-!
# Entropy of the reads with their alignment revealed
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

variable {q t n : ℕ}

namespace Parameter

variable (p : Parameter)

def marked (t : ℕ) (X : Source q n) :=
  push (joint (p.masks t n) X.dist) (fun u => (shape u.1, read u.1 u.2))

lemma marked_eval (t : ℕ) (X : Source q n) (f : Skeleton t × Views t (Fin q) → ℝ) :
    (p.marked t X).E f =
      (p.masks t n).E (fun w => X.dist.E (fun x => f (shape w, read w x))) := rfl

lemma forget (t : ℕ) (X : Source q n) :
    entropy (p.output t X) = entropy (push (p.marked t X) Prod.snd) :=
  entropy_formula fun f => p.output_eval t X f

lemma marked_mass (hq : 0 < q) {w : Frames t} (hw : w.length = n)
    {x : Word q} (hx : x.length = n) :
    (p.marked t (random hq n)).mass (shape w, read w x) =
      (p.skeleton t n).mass (shape w) * ((q:ℝ)⁻¹)^live w := by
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

def reference (hq : 0 < q) (t n : ℕ) := p.marked t (random hq n)

lemma reference_pos (hq : 0 < q) (X : Source q n)
    (z : Skeleton t × Views t (Fin q)) (hz : 0 < (p.marked t X).mass z) :
    0 < (p.reference hq t n).mass z := by
  obtain ⟨⟨w,x⟩,h,rfl⟩ := from_push hz
  obtain ⟨hw,hx⟩ := from_joint h
  rw [reference,marked_mass p hq (sample_len hw) (X.size x hx)]
  exact mul_pos (push_pos hw shape) (by positivity)

/-- The expected log cost is independent of the source law. -/
lemma description (hq : 0 < q) (t : ℕ) (X : Source q n) :
    (p.marked t X).E (fun z => -log ((p.reference hq t n).mass z)) =
      entropy (p.skeleton t n) + n * (1-p.d^t) * log q := by
  rw [marked_eval,← expected_live p,← emul_right,entropy,skeleton,eval_push,
    ← Experiment.add]
  apply econgr
  intro w hw
  rw [← X.dist.const (-log _ + _ * _)]
  apply econgr
  intro x hx
  have hh : 0 < (push (p.masks t n) shape).mass (shape w) := push_pos hw _
  rw [reference,p.marked_mass hq (sample_len hw) (X.size x hx),
    skeleton,log_mul hh.ne' (by positivity),log_pow,log_inv]
  ring

lemma reference_entropy (hq : 0 < q) (t n : ℕ) :
    entropy (p.reference hq t n) =
      entropy (p.skeleton t n) + n * (1-p.d^t) * log q :=
  p.description hq t (random hq n)

end Parameter

end

end TruthMines.Results.MultiTrace
