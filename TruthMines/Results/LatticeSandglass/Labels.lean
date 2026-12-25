module

public import TruthMines.Results.LatticeSandglass.Relation

/-!
# Active labels on both sides of a concept

A private object in the extent restricts the whole intent
to at most three labels. Dually for a private attribute.
Outside those two cases, a concept is determined by the
position-color types appearing in its extent.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.LatticeSandglass

open Finset Concept
open scoped Classical

variable {n : ℕ}

def low (c : Model n) : Finset (Pos n) :=
  univ.filter (fun j ↦ ∃ l, Sum.inr (j,l) ∈ c.extent)

def high (c : Model n) : Finset (Word n) :=
  univ.filter (fun i ↦ ∃ k, Sum.inr (i,k) ∈ c.intent)

def slots (c : Model n) := (low c).image Prod.fst

theorem mem_low {c : Model n} {j : Pos n} :
    j ∈ low c ↔ ∃ l, Sum.inr (j,l) ∈ c.extent := by simp [low]

theorem mem_high {c : Model n} {i : Word n} :
    i ∈ high c ↔ ∃ k, Sum.inr (i,k) ∈ c.intent := by simp [high]

def upperCode (i : Word n) (s : Set Color) : Model n :=
  ofAttributes (incidence n) ((fun k ↦ Sum.inr (i,k)) '' s)

def lowerCode (j : Pos n) (s : Set Color) : Model n :=
  ofObjects (incidence n) ((fun l ↦ Sum.inr (j,l)) '' s)

theorem upper_repr {i : Word n} {c : Model n} (hi : Sum.inl i ∈ c.extent) :
    upperCode i {k | Sum.inr (i,k) ∈ c.intent} = c := by
  have he : (fun k ↦ Sum.inr (i,k)) '' {k | Sum.inr (i,k) ∈ c.intent} = c.intent := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨k,hk,rfl⟩
      exact hk
    intro y hy
    have hh := rel_extent_intent hi hy
    rcases y with j|⟨i',k⟩
    · exact False.elim hh
    have he : i = i' := hh
    subst i'
    exact ⟨k,hy,rfl⟩
  rw [upperCode,he,ofAttributes_intent]

theorem lower_repr {j : Pos n} {c : Model n} (hj : Sum.inl j ∈ c.intent) :
    lowerCode j {l | Sum.inr (j,l) ∈ c.extent} = c := by
  have he : (fun l ↦ Sum.inr (j,l)) '' {l | Sum.inr (j,l) ∈ c.extent} = c.extent := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨l,hl,rfl⟩
      exact hl
    intro x hx
    have hh := rel_extent_intent hx hj
    rcases x with i|⟨j',l⟩
    · exact False.elim hh
    have he : j' = j := hh
    subst j'
    exact ⟨l,hx,rfl⟩
  rw [lowerCode,he,ofObjects_extent]

def middleCode (s : Set (Fin n × Color)) : Model n :=
  ofObjects (incidence n) {x | ∃ (j : Pos n) (l : Color),
    x = Sum.inr (j,l) ∧ (j.1,l) ∈ s}

theorem middle_repr {c : Model n}
    (hi : ∀ i, Sum.inl i ∉ c.extent) (hj : ∀ j, Sum.inl j ∉ c.intent) :
    ∃ s, middleCode s = c := by
  let s : Set (Fin n × Color) := {u | ∃ j : Pos n, j.1 = u.1 ∧ Sum.inr (j,u.2) ∈ c.extent}
  refine ⟨s,?_⟩
  have he : {x | ∃ (j : Pos n) (l : Color), x = Sum.inr (j,l) ∧ (j.1,l) ∈ s} = c.extent := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨j,l,rfl,j',he,hx⟩
      rw [← c.lowerPolar_intent]
      intro y hy
      rcases y with v|⟨i,k⟩
      · exact False.elim (hj v hy)
      have hh := rel_extent_intent hx hy
      change j'.1 = j.1 at he
      simp only [incidence,color,he] at hh ⊢
      exact hh
    intro x hx
    rcases x with i|⟨j,l⟩
    · exact False.elim (hi i hx)
    exact ⟨j,l,rfl,j,rfl,hx⟩
  rw [middleCode,he,ofObjects_extent]


end TruthMines.Results.LatticeSandglass
