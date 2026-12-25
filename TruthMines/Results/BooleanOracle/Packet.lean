-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Restriction

/-!
# Recording a branch of the switching argument

The current term is recognizable in the compressed restriction. Each position
of the message records the number of newly fixed variables in this term, an
index within the term and the value taken by the branch. The compressed
restriction itself stores the satisfying values.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Switch

open Finset
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] {w : ℕ} {f : Cube A → Bool}

abbrev Token (w : ℕ) := Fin (w+1) × Fin (w+1) × Bool
abbrev Tape (w : ℕ) := ℕ → Token w
def blank (w : ℕ) : Tape w := fun _ ↦ (0,0,false)

namespace Terms
variable (D : Terms w f) {u : Cube A}

open Classical in
def selected (σ : Partial A) : Cube A :=
  if h : ∃ v, D.First σ v then h.choose else fun _ ↦ false

lemma selected_eq {σ : Partial A} (h : D.First σ u) : D.selected σ = u := by
  have he : ∃ v, D.First σ v := ⟨u,h⟩
  rw [selected, dite_eq_left he]
  exact D.same_first he.choose_spec h

section Message
omit [Fintype A]

def label (u : Cube A) (a : A) : Fin (w+1) :=
  if h : a ∈ D.set u then
    ⟨((D.set u).equivFin ⟨a,h⟩).val, by
      have hh := ((D.set u).equivFin ⟨a,h⟩).isLt
      have hh' := D.size u
      omega⟩
  else 0

lemma label_inj {a b : A} (ha : a ∈ D.set u) (hb : b ∈ D.set u)
    (he : D.label u a = D.label u b) : a = b := by
  simp only [label, dite_eq_left ha, dite_eq_left hb, Fin.mk.injEq] at he
  exact congrArg Subtype.val ((D.set u).equivFin.injective (Fin.ext he))

def mark (u : Cube A) (z : Tape w) (a : A) (b : Bool) : Prop :=
  a ∈ D.set u ∧ ∃ j : Fin (z 0).1.val, (z j.val).2 = (D.label u a,b)

open Classical in
def positions (u : Cube A) (z : Tape w) : Finset A :=
  (D.set u).filter fun a ↦ ∃ b, D.mark u z a b

open Classical in
def branch (u : Cube A) (z : Tape w) : Cube A :=
  fun a ↦ decide (D.mark u z a true)

lemma message {s : Finset A} (hm : 0 < s.card) (hs : s ⊆ D.set u)
    (x : Cube A) (t : Tape w) :
    ∃ z : Tape w, D.positions u z = s ∧
      (∀ a ∈ s, D.branch u z a = x a) ∧ ∀ j, z (s.card+j) = t j := by
  classical
  let e := s.equivFin.symm
  have hl := (card_le_card hs).trans (D.size u)
  let z : Tape w := fun j ↦ if hj : j < s.card then
    (⟨s.card, by omega⟩, D.label u (e ⟨j,hj⟩).val, x (e ⟨j,hj⟩).val)
    else t (j-s.card)
  have hz : (z 0).1.val = s.card := by simp [z,hm]
  have hd (a : A) (b : Bool) : D.mark u z a b ↔ a ∈ s ∧ x a = b := by
    constructor
    · rintro ⟨ha,j,hj⟩
      have hh : j.val < s.card := hz ▸ j.isLt
      simp only [z, dite_eq_left hh, Prod.mk.injEq] at hj
      have he := D.label_inj (hs (e ⟨j.val,hh⟩).property) ha hj.1
      exact ⟨he ▸ (e ⟨j.val,hh⟩).property, he ▸ hj.2⟩
    · rintro ⟨ha,rfl⟩
      let j := e.symm ⟨a,ha⟩
      refine ⟨hs ha, ⟨j.val, by rw [hz]; exact j.isLt⟩, ?_⟩
      have he : (e j).val = a := by simp [j]
      simp only [z, dite_eq_left j.isLt, he]
  refine ⟨z,?_,?_,?_⟩
  · ext a
    simp only [positions, mem_filter, hd]
    constructor
    · rintro ⟨_,b,ha,_⟩; exact ha
    · exact fun ha ↦ ⟨hs ha,x a,ha,rfl⟩
  · intro a ha
    simp [branch, hd, ha]
  · intro j
    simp [z]

lemma blank_positions (u : Cube A) : D.positions u (blank w) = ∅ := by
  classical
  ext a
  simp [positions, mark, blank]

end Message

def recover : ℕ → Partial A → Tape w → Partial A
  | 0, σ, _ => σ
  | n+1, σ, z =>
    let u := D.selected σ
    let s := D.positions u z
    if s = ∅ then σ else
      erase (recover n (patch σ s (D.branch u z)) (fun j ↦ z (s.card+j))) s

lemma recover_blank (n : ℕ) (σ : Partial A) : D.recover n σ (blank w) = σ := by
  cases n <;> simp [recover, blank_positions]

end Terms
end
end TruthMines.Results.BooleanOracle.Switch
