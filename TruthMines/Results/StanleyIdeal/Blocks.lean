module

public import TruthMines.Results.StanleyIdeal.Expansion

/-!
# One copy of the original face poset in a principal filter

Choose a label at every vertex, then include all copies except the
chosen ones. Above this set the full-block map is an order isomorphism
with the original Boolean lattice.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open Finset

open Core.Combinatorics

variable {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
  {K : Set (Finset V)} {a : V → U} {s t : Finset V} {x : Finset (V × U)}

def liftSet (a : V → U) (s : Finset V) : Finset (V × U) :=
  univ.filter fun z => z.2 ≠ a z.1 ∨ z.1 ∈ s

def cut (a : V → U) := liftSet a ∅

@[simp] theorem mem_lift {v : V} {b : U} :
    (v, b) ∈ liftSet a s ↔ b ≠ a v ∨ v ∈ s := by simp [liftSet]

@[simp] theorem mem_cut {v : V} {b : U} :
    (v, b) ∈ cut a ↔ b ≠ a v := by simp [cut]

@[simp] theorem full_lift (a : V → U) (s : Finset V) :
    full Prod.fst (liftSet a s) = s := by
  ext v
  rw [mem_full]
  constructor
  · intro h
    simpa using h (v, a v) rfl
  intro hv
  rintro ⟨j, b⟩ rfl
  exact mem_lift.mpr (.inr hv)

theorem cut_subset (a : V → U) (s : Finset V) : cut a ⊆ liftSet a s := by
  rintro ⟨v, b⟩ h
  exact mem_lift.mpr (.inl (mem_cut.mp h))

theorem lift_subset : liftSet a s ⊆ liftSet a t ↔ s ⊆ t := by
  constructor
  · intro h v hv
    have := h (show (v, a v) ∈ liftSet a s from mem_lift.mpr (.inr hv))
    simpa using this
  rintro h ⟨v, b⟩ hb
  exact mem_lift.mpr ((mem_lift.mp hb).imp_right (@h v))

theorem lift_full (h : cut a ⊆ x) : liftSet a (full Prod.fst x) = x := by
  ext ⟨v, b⟩
  rw [mem_lift, mem_full]
  constructor
  · exact fun he => he.elim (fun hn => h (mem_cut.mpr hn)) (fun hx => hx _ rfl)
  intro hx
  by_cases hb : b = a v
  · right
    rintro ⟨j, c⟩ rfl
    by_cases he : c = b
    · rwa [he]
    exact h (mem_cut.mpr (fun he' => he (he'.trans hb.symm)))
  exact .inl hb

theorem card_lift (a : V → U) (s : Finset V) :
    (liftSet a s).card = Fintype.card (V × U) - Fintype.card V + s.card := by
  have he : (liftSet a s)ᶜ = sᶜ.image (fun i => (i, a i)) := by
    ext ⟨v,b⟩
    simp [eq_comm, and_comm]
  have hc := congrArg Finset.card he
  rw [card_compl, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_compl] at hc
  have hv := Fintype.card_le_of_injective (fun i => (i, a i)) (fun _ _ h => (Prod.mk.inj h).1)
  have := card_le_univ (liftSet a s)
  have := card_le_univ s
  omega

end TruthMines.Results.StanleyIdeal
