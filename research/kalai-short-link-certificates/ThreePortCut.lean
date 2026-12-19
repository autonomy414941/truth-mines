import Mathlib

open Finset

namespace KalaiThreePortCut

variable {V : Type*} [DecidableEq V]

def hasPair (F : Finset V) (a b : V) : Bool :=
  decide (a ∈ F ∧ b ∈ F)

def fourClosed (A B C D : Finset V) : Prop :=
  ∀ a b : V, a ≠ b →
    (hasPair A a b ^^ hasPair B a b ^^ hasPair C a b ^^ hasPair D a b) = false

/-- The fourth triangle of the untwisted apex fan is its opposite triangle. -/
theorem untwisted_face (x : Fin 5 → V) (hx : Function.Injective x)
    (F : Finset V) (hF : F.card = 3)
    (hc : fourClosed {x 0,x 2,x 3} {x 0,x 2,x 4} {x 0,x 3,x 4} F) :
    F = {x 2,x 3,x 4} := by
  have neq (i j : Fin 5) (h : i ≠ j) : x i ≠ x j := fun ht => h (hx ht)
  have h₁ := hc (x 2) (x 3) (neq 2 3 (by decide))
  have h₂ := hc (x 2) (x 4) (neq 2 4 (by decide))
  simp [hasPair, hx.eq_iff] at h₁ h₂
  have hs : ({x 2,x 3,x 4} : Finset V) ⊆ F := by
    simpa [Finset.insert_subset_iff] using And.intro h₁.1 (And.intro h₁.2 h₂.2)
  have hcard : ({x 2,x 3,x 4} : Finset V).card = 3 := by
    simp [hx.eq_iff]
  exact (Finset.eq_of_subset_of_card_le hs (by omega)).symm

/-- A mixed apex fan cannot be closed by just one triangle. -/
theorem twisted_no_face (x : Fin 5 → V) (hx : Function.Injective x)
    (F : Finset V) (hF : F.card = 3) :
    ¬ fourClosed {x 0,x 2,x 3} {x 0,x 2,x 4} {x 1,x 3,x 4} F := by
  intro hc
  have neq (i j : Fin 5) (h : i ≠ j) : x i ≠ x j := fun ht => h (hx ht)
  have h₁ := hc (x 2) (x 3) (neq 2 3 (by decide))
  have h₂ := hc (x 0) (x 3) (neq 0 3 (by decide))
  have h₃ := hc (x 1) (x 3) (neq 1 3 (by decide))
  simp [hasPair, hx.eq_iff] at h₁ h₂ h₃
  have hs : ({x 0,x 1,x 2,x 3} : Finset V) ⊆ F := by
    simpa [Finset.insert_subset_iff] using And.intro h₂.1 (And.intro h₃.1 h₁)
  have hcard : ({x 0,x 1,x 2,x 3} : Finset V).card = 4 := by
    simp [hx.eq_iff]
  have h := Finset.card_le_card hs
  omega

#print axioms untwisted_face
#print axioms twisted_no_face
end KalaiThreePortCut
