module

public import TruthMines.Results.MultiTrace.Concat

/-!
# The one-step uncertainty of a sequence of masks
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {α β : Type} {t n : ℕ}

def prepend (z : Mark t × Skeleton t) := fuse (shape [z.1]) z.2

lemma shape_cons (a : Mark t) (w : Frames t) :
    shape (a::w) = prepend (a,shape w) := shape_append [a] w

lemma shape_blank (w : Frames t) : shape (blank t :: w) = shape w := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    cases x with
    | nil => simp at hx
    | cons b x => exact ⟨x,by simpa using hx,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨0::x,by simp [hx],rfl⟩

/-- Two sets of readers with no one in common. -/
def apart (a b : Mark t) : Prop := ∀ i, a i = true → b i = false

lemma apart_symm {a b : Mark t} (h : apart a b) : apart b a := by
  intro i hi
  exact Bool.eq_false_iff.mpr (fun e => by simp [h i e] at hi)

lemma apart_ne {a b : Mark t} (h : apart a b) (ha : a ≠ blank t) : a ≠ b := by
  rintro rfl
  apply ha
  funext i
  exact Bool.eq_false_iff.mpr (fun e => by simp [h i e] at e)

lemma shape_swap {a b : Mark t} (h : apart a b) (w : Frames t) :
    shape (a::b::w) = shape (b::a::w) := by
  have he {c d : Mark t} (hc : apart c d) : shape (c::d::w) ⊆ shape (d::c::w) := by
    rintro _ ⟨x,hx,rfl⟩
    match x with
    | [] => simp at hx
    | [_] => simp at hx
    | u::v::x =>
      refine ⟨v::u::x,hx,?_⟩
      funext i
      cases hi : c i
      · simp [read,put,front,hi]
      simp [read,put,front,hi,hc i hi]
  exact Set.Subset.antisymm (he h) (he (apart_symm h))

def shapes (P : Experiment (Mark t)) (n : ℕ) := push (sample P n) shape

lemma shapes_succ (P : Experiment (Mark t)) (n : ℕ) (f : Skeleton t → ℝ) :
    (shapes P (n+1)).E f = (push (joint P (shapes P n)) prepend).E f := by
  simp only [shapes,eval_push,sample_succ,eval_joint,shape_cons]

lemma shapes_nil (P : Experiment (Mark t)) : entropy (shapes P 0) = 0 := by
  simp [entropy,shapes,Experiment.mass,eval_push]

/-- The extra cost of revealing the first mask, given the combined shape.
The first mask then determines how to cut the shape. -/
def gap (P : Experiment (Mark t)) (n : ℕ) :=
  entropy P + entropy (shapes P n) - entropy (shapes P (n+1))

def surprise (P : Experiment α) (f : α → β) (a : α) :=
  log ((push P f).mass (f a)) - log (P.mass a)

lemma surprise_nonneg {P : Experiment α} {x : α} (h : 0 < P.mass x) (f : α → β) :
    0 ≤ surprise P f x := by
  rw [surprise,sub_nonneg]
  apply log_le_log h
  have he : Covers P x (-log (P.mass x)) := by rw [Covers,neg_neg,exp_log h]
  have hu := he.map f
  rwa [Covers,neg_neg,exp_log h] at hu

lemma gap_formula (P : Experiment (Mark t)) (n : ℕ) :
    gap P n = (joint P (shapes P n)).E (surprise (joint P (shapes P n)) prepend) := by
  rw [gap,← entropy_joint,entropy_formula (shapes_succ P n)]
  unfold surprise entropy
  rw [eval_push,Experiment.sub,eneg,eneg]
  ring

end

end TruthMines.Results.MultiTrace
