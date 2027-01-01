module

public import TruthMines.Results.MultiTrace.Colors

/-!
# Concatenating and cutting alignments
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {α β : Type} {q t n : ℕ}

def fuse (S T : Skeleton t) : Skeleton t :=
  {y | ∃ u ∈ S, ∃ v ∈ T, join u v = y}

lemma shape_append (w v : Frames t) : shape (w++v) = fuse (shape w) (shape v) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [List.length_append] at hx
    have hu : (x.take w.length).length = w.length := by simp [hx]
    refine ⟨_,⟨x.take w.length,hu,rfl⟩,_,⟨x.drop w.length,by simp [hx],rfl⟩,?_⟩
    rw [← read_join _ _ _ _ hu.symm,List.take_append_drop]
  rintro ⟨_,⟨x,hx,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨x++z,by simp [hx,hz],read_join _ _ _ _ hx.symm⟩

lemma shape_nonempty (w : Frames t) : (shape w).Nonempty :=
  ⟨_,List.replicate w.length 0, by simp,rfl⟩

lemma read_lengths (w : Frames t) (x : List α) (z : List β)
    (h : x.length = z.length) (i : Fin t) :
    (read w x i).length = (read w z i).length := by
  induction w generalizing x z with
  | nil => rfl
  | cons a w ih =>
    cases x <;> cases z <;> try simp_all only [List.length_nil,List.length_cons,
      Nat.succ_ne_zero,Nat.zero_ne_add_one]
    · rfl
    rename_i b x c z
    cases ha : a i <;> simp [read,put,front,ha,ih x z (by simpa using h)]

def widths (w : Frames t) (i : Fin t) := (read w (List.replicate w.length 0) i).length

lemma widths_eq (w : Frames t) (x : List α) (h : x.length = w.length) (i : Fin t) :
    widths w i = (read w x i).length :=
  read_lengths _ _ _ (by simp [h]) i

lemma widths_le (w : Frames t) (i : Fin t) : widths w i ≤ w.length := by
  simpa only [widths,List.length_replicate] using read_length w (List.replicate w.length 0) i

def after (l : Fin t → ℕ) (y : Views t α) : Views t α := fun i => (y i).drop (l i)
def before (l : Fin t → ℕ) (y : Views t α) : Views t α := fun i => (y i).take (l i)

lemma after_join {u v : Views t α} {l : Fin t → ℕ} (h : ∀ i, l i = (u i).length) :
    after l (join u v) = v := by
  funext i
  simp [after,join,h]

lemma before_join {u v : Views t α} {l : Fin t → ℕ} (h : ∀ i, l i = (u i).length) :
    before l (join u v) = u := by
  funext i
  simp [before,join,h]

end

end TruthMines.Results.MultiTrace
