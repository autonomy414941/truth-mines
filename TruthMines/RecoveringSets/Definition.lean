module

public import TruthMines.RecoveringSets.Outputs

/-!
# Recovering sets on the Boolean lattice

We keep the four-distinct-member quantifier in both parts of
Bidkhori and Huang's Definition 2.2. The condition on pairs
sharing a member only gives cancellation when a fourth member
is available.
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringSets

open Finset Real
open scoped Classical
open TruthMines.Sandglass
open TruthMines.Sandglass.Antithetic

variable {Ω Γ I : Type}

def Separates (f : Ω × Ω → Γ) : Prop :=
  ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    f (a,b) ≠ f (c,d) ∧ f (a,b) ≠ f (a,c)

def Recovering (C : Finset (Finset I)) : Prop :=
  Separates (unions (Subtype.val : ↥C → Finset I)) ∧
  Separates (meets (Subtype.val : ↥C → Finset I))

variable [Fintype Ω] {f : Ω × Ω → Γ}

private theorem shared (h : Separates f) (hn : 4 ≤ Fintype.card Ω)
    {a b c : Ω} (hab : a ≠ b) (hac : a ≠ c) (he : f (a,b) = f (a,c)) : b = c := by
  by_contra hbc
  have hc : ({a,b,c} : Finset Ω).card < (univ : Finset Ω).card := by
    rw [card_univ]
    simp [hab,hac,hbc]
    omega
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card hc
  simp at hd
  exact (h a b c d hab hac (Ne.symm hd.1) hbc (Ne.symm hd.2.1) (Ne.symm hd.2.2)).2 he

theorem Separates.unique (h : Separates f) (hn : 4 ≤ Fintype.card Ω)
    (hs : ∀ a b, f (a,b) = f (b,a)) : UniquePairs f := by
  intro a b c d hab hcd he
  by_cases hac : a = c
  · subst c
    exact Or.inl ⟨rfl,shared h hn hab hcd he⟩
  by_cases had : a = d
  · subst d
    exact Or.inr ⟨rfl,shared h hn hab hcd.symm (he.trans (hs c a))⟩
  by_cases hbc : b = c
  · subst c
    exact Or.inr ⟨shared h hn hab.symm hcd ((hs b a).trans he),rfl⟩
  by_cases hbd : b = d
  · subst d
    exact Or.inl ⟨shared h hn hab.symm hcd.symm ((hs b a).trans (he.trans (hs c b))),rfl⟩
  exact False.elim ((h a b c d hab hac had hbc hbd hcd).1 he)


end TruthMines.RecoveringSets
