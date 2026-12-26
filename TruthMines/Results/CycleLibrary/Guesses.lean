module

public import TruthMines.Results.CycleLibrary.Hidden

/-!
# Unknown keys and repeated attempts on one line
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {c c' : Book} {s : Trials} {a r : Pt} {j d u : Hue} {k w : Keys} {g : Bool}
  {S : Set ℕ}

def Had (s : Trials) (r : Pt) := ∃ j d k, ((r,j),d,k) ∈ s
def Agrees (s : Trials) (k w : Keys) := ∀ a, Had s a → w a = k a
def Denied (s : Trials) (k : Keys) (a : Pt) :=
  Had s a → ∃ j d b, ((a,j),d,b) ∈ s ∧ b ≠ k a

def Blank (s : Trials) (k : Keys) := ∀ a, Denied s k a

def add (s : Trials) (r : Pt) (j d : Hue) (g : Bool) : Trials :=
  insert ((r,j),d,g) s

theorem agrees (s : Trials) (k : Keys) : Agrees s k k := fun _ _ => rfl

theorem Had.add (h : Had s a) (r : Pt) (j d : Hue) (g : Bool) :
    Had (CycleLibrary.add s r j d g) a := by
  obtain ⟨i,e,t,ht⟩ := h
  exact ⟨i,e,t,.inr ht⟩

theorem Agrees.earlier (h : Agrees (add s r j d g) k w) : Agrees s k w :=
  fun a ha => h a (ha.add ..)

theorem Denied.elsewhere (h : Denied s k a) (ne : a ≠ r) (e : w a = k a) :
    Denied (add s r j d g) w a := by
  rintro ⟨i,f,t,ht⟩
  have he : ((a,i),f,t) ∈ s := by simpa [add,ne] using ht
  obtain ⟨i',f',t',hm,hn⟩ := h ⟨_,_,_,he⟩
  exact ⟨_,_,_,.inr hm,by rwa [e]⟩

theorem wrong (h : Denied s k r) (j d : Hue) (g : Bool) :
    ∃ k' : Keys, (∀ a, a ≠ r → k' a = k a) ∧ Denied (add s r j d g) k' r ∧
      ∀ w, Agrees (add s r j d g) k' w → Agrees s k w ∧
        ∀ x c S, answer S ⟨x,w⟩ c s r j d g = (false,∅) := by
  by_cases hr : Had s r
  · obtain ⟨j',d',v,hv,ne⟩ := h hr
    refine ⟨k,fun _ _ => rfl,fun _ => ⟨_,_,_,.inr hv,ne⟩,fun w hw => ⟨hw.earlier,?_⟩⟩
    intro x c S
    apply ite_eq_right
    rintro ⟨_,_,e,ha⟩
    exact ne (((ha _ _ _ hv).2.trans e).trans (hw.earlier _ hr))
  · let k' := update k r (!g)
    have hne : g ≠ k' r := by simp [k']
    refine ⟨k',fun _ ne => update_of_ne ne _ _,fun _ => ⟨j,d,g,.inl rfl,hne⟩,
      fun w hw => ⟨?_,?_⟩⟩
    · intro a ha
      have ne : a ≠ r := by rintro rfl; contradiction
      exact (hw.earlier _ ha).trans (update_of_ne ne _ _)
    · intro x c S
      apply ite_eq_right
      rintro ⟨_,_,e,_⟩
      exact hne (e.trans (hw r ⟨j,d,g,.inl rfl⟩))

def Color (S : Set ℕ) (c : Book) (a : Pt) (u : Hue) :=
  ∀ c' : Book, c ⊆ c' → Coherent S c' → ∀ j, Reserved c' (copy a j) → (tag c' a j).color = u

theorem Color.more (h : Color S c a u) (hs : c ⊆ c') : Color S c' a u :=
  fun _ e => h _ (Set.Subset.trans hs e)

theorem tag_mem (h : Reserved c (copy a j)) : (copy a j,tag c a j) ∈ c := by
  rw [tag,dite_eq_left h]; exact h.choose_spec

theorem color_of {t : Tag} (h : (copy a j,t) ∈ c) (S : Set ℕ) : Color S c a t.color :=
  fun _ h' he _ hv => congrArg Tag.color (he.same _ _ _ _ _ (tag_mem hv) (h' h))

theorem Coherent.sub (h : Coherent S c') (hs : c ⊆ c') : Coherent S c :=
  ⟨fun _ _ e => h.good _ _ (hs e),fun _ _ _ _ e f => h.near _ _ _ _ (hs e) (hs f),
    fun _ _ _ _ _ e f => h.same _ _ _ _ _ (hs e) (hs f)⟩

end TruthMines.Results.CycleLibrary
