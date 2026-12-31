module

public import TruthMines.Results.MultiTrace.Fuse

/-!
# Splitting just after the first column seen by every reader
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {α : Type} {q t n : ℕ}

def full (t : ℕ) : Mark t := fun _ => true

/-- A final segment need not end in a common column. -/
def Cut (a b : Frames t) : Prop :=
  (full t ∉ a ∧ b = []) ∨ (∃ l, full t ∉ l ∧ a = l ++ [full t])

def span : Frames t → ℕ
  | [] => 0
  | a::w => if a = full t then 1 else span w + 1

lemma cut_exists (w : Frames t) :
    ∃ a b, w = a ++ b ∧ Cut a b ∧ a.length = span w := by
  induction w with
  | nil => exact ⟨[],[],rfl,.inl ⟨by simp,rfl⟩,rfl⟩
  | cons c w ih =>
    by_cases h : c = full t
    · subst c
      exact ⟨[full t],w,rfl,.inr ⟨[],by simp,rfl⟩,by simp [span]⟩
    obtain ⟨a,b,he,hc,hl⟩ := ih
    refine ⟨c::a,b,by rw [he,List.cons_append],?_,by rw [List.length_cons,hl,span,ite_eq_right h]⟩
    rcases hc with ⟨ha,rfl⟩|⟨l,hn,rfl⟩
    · exact .inl ⟨by simp [ha,Ne.symm h],rfl⟩
    exact .inr ⟨c::l,by simp [hn,Ne.symm h],rfl⟩

lemma read_mem {w : Frames t} {x : List α} {i : Fin t} {c : α} (h : c ∈ read w x i) :
    c ∈ x := by
  induction w generalizing x with
  | nil => simp [read] at h
  | cons a w ih =>
    cases x with
    | nil => simp [read] at h
    | cons b x =>
      cases ha : a i <;> simp [read,put,front,ha] at h
      · exact List.mem_cons_of_mem _ (ih h)
      exact List.mem_cons.mpr (h.imp_right ih)

lemma shared {w : Frames t} {x : List α} (hx : x.Nodup) {c : α}
    (ht : 0 < t) (h : ∀ i, c ∈ read w x i) : full t ∈ w := by
  induction w generalizing x with
  | nil => simpa [read] using h ⟨0,ht⟩
  | cons a w ih =>
    cases x with
    | nil => simpa [read] using h ⟨0,ht⟩
    | cons b x =>
      obtain ⟨hb,hx⟩ := List.nodup_cons.mp hx
      by_cases he : c = b
      · subst c
        have ha : a = full t := by
          funext i
          have hu := h i
          cases hi : a i
          · simp [read,put,front,hi] at hu
            exact (hb (read_mem hu)).elim
          rfl
        simp [ha]
      apply List.mem_cons_of_mem
      apply ih hx
      intro i
      have hu := h i
      cases hi : a i <;> simpa [read,put,front,hi,he] using hu

lemma at_full (l : Frames t) (x : List α) (h : l.length = x.length)
    (c : α) (i : Fin t) :
    read (l++[full t]) (x++[c]) i = read l x i ++ [c] := by
  rw [read_join _ _ _ _ h]
  rfl

end

end TruthMines.Results.MultiTrace
