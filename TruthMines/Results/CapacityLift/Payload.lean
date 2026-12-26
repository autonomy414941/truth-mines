module

public import TruthMines.Results.CapacityLift.Packing

/-! The component codes are sent independently on full blocks. On an
unfinished block we use part of a fixed codeword. -/

@[expose] public noncomputable section

open scoped Classical
open Finset SimpleGraph
namespace TruthMines.Results.CapacityLift

variable {A J V : Type} [Fintype J] {d : ℕ} [NeZero d] {G : SimpleGraph V}
    {label : V → A} {U : A → Type} [∀ a, Nonempty (U a)]

abbrev Payload (U : A → Type) (d : ℕ) (s : J → A) :=
  ∀ a, Fin (count s a / d) → U a

abbrev Message (U : A → Type) (d : ℕ) (J : Type) [Fintype J] :=
  Σ s : J → A, Payload U d s

def source {s : J → A} (x : Payload U d s) (a : A) (n : ℕ) : U a :=
  if h : n < count s a / d then x a ⟨n,h⟩ else Classical.choice inferInstance

def encode (C : ∀ a, U a → Fin d → V) (x : Message U d J) (i : J) : V :=
  C (x.1 i) (source x.2 (x.1 i) (atLabel x.1 i / d)) (step d x.1 i)

variable {C : ∀ a, U a → Fin d → V}

theorem pattern_encode (hc : ∀ a u k, label (C a u k) = a) (x : Message U d J) :
    label ∘ encode C x = x.1 :=
  funext fun _ => hc _ _ _

theorem block_edge (code : ∀ a, IsCode G (C a)) {s : J → A}
    (x y : Payload U d s) (a : A) (r : Fin (count s a / d)) (ne : x a r ≠ y a r) :
    ∃ i, (s i, atLabel s i / d) = (a,r.val) ∧
      G.Adj (encode C ⟨s,x⟩ i) (encode C ⟨s,y⟩ i) := by
  obtain ⟨k,e⟩ := code a _ _ ne
  obtain ⟨i,hi,hn,hk⟩ := location s a r k
  refine ⟨i,Prod.ext hi hn,?_⟩
  subst a
  simp only [encode, hn, hk, source, dite_eq_left r.isLt]
  exact e

theorem encode_code (sep : Separates G label) (hc : ∀ a u k, label (C a u k) = a)
    (code : ∀ a, IsCode G (C a)) :
    IsCode G (encode (J := J) C) := by
  rintro ⟨s,x⟩ ⟨t,y⟩ ne
  by_cases eq : s = t
  · subst t
    obtain ⟨a,ha⟩ := Function.ne_iff.mp
      (show x ≠ y from fun e => ne (by rw [e]))
    obtain ⟨r,hr⟩ := Function.ne_iff.mp ha
    obtain ⟨i,_,e⟩ := block_edge code x y a r hr
    exact ⟨i,e⟩
  obtain ⟨i,h⟩ := Function.ne_iff.mp eq
  exact ⟨i,sep _ _ (by simpa only [encode,hc] using h)⟩

theorem encode_local (hc : ∀ a u k, label (C a u k) = a)
    (code : ∀ a, IsCode G (C a)) :
    Local G label (encode (J := J) C) (pack A J d) := by
  rintro ⟨s,x⟩ ⟨t,y⟩ hp i ne
  rw [pattern_encode hc,pattern_encode hc] at hp
  change s = t at hp
  subst t
  rw [pattern_encode hc]
  have h : source x (s i) (atLabel s i / d) ≠ source y (s i) (atLabel s i / d) := by
    intro e
    exact ne (congrArg (fun u => C (s i) u (step d s i)) e)
  unfold source at h
  split at h
  · rename_i hlt
    obtain ⟨j,hj,e⟩ := block_edge code x y _ ⟨_,hlt⟩ h
    exact ⟨j,hj.symm,e⟩
  · exact (h rfl).elim

end TruthMines.Results.CapacityLift
