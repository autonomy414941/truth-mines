module

public import TruthMines.Results.RecoveringLower.Columns
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Finset.Powerset

/-!
# Paired prefixes, balanced tails and the forbidden patterns
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringLower

open Finset Real
open scoped Classical BigOperators

variable {k t : ℕ}

def pop (b : Bool) (x : Bits t) := (univ.filter (fun i ↦ x i = b)).card
def dist (x y : Bits t) := (univ.filter (fun i ↦ x i ≠ y i)).card

def Balanced (x : Word k t) : Prop := ∀ b, (pop b x.2 : ℝ) = t / 2

def pool (k t : ℕ) := (univ : Finset (Word k t)).filter Balanced

private def vector (s : Finset (Fin t)) : Bits t := fun i ↦ decide (i ∈ s)

private theorem vector_support (s : Finset (Fin t)) :
    univ.filter (fun i ↦ vector s i = true) = s := by ext; simp [vector]

private theorem vector_inj : Function.Injective (@vector t) := by
  intro s u h
  rw [← vector_support s,h,vector_support]

theorem pool_lower (k s : ℕ) :
    2^(k+2*s) ≤ (2*s+1)*(pool k (2*s)).card := by
  let L := (univ : Finset (Fin (2*s))).powersetCard s
  have hs : ((univ : Finset (Bits k)) ×ˢ (L.image vector)) ⊆ pool k (2*s) := by
    rintro ⟨x,y⟩ h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_product.mp h).2
    have hc : u.card = s := (mem_powersetCard.mp hu).2
    have ht : pop true (vector u) = s := by rw [pop,vector_support,hc]
    have hf : pop false (vector u) = s := by
      have hh := card_filter_add_card_filter_not (s := univ) (fun i ↦ vector u i = true)
      simp only [vector_support,hc,card_univ,Fintype.card_fin,Bool.not_eq_true] at hh
      unfold pop
      omega
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro b
    cases b <;> simp only [ht,hf] <;> push_cast <;> ring
  have hc := card_le_card hs
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    card_image_of_injective _ vector_inj] at hc
  simp only [L,card_powersetCard,card_univ,Fintype.card_fin] at hc
  apply le_trans _ (Nat.mul_le_mul_left _ hc)
  rw [pow_add,pow_mul,show (2:ℕ)^2 = 4 by decide,mul_left_comm (2*s+1)]
  exact Nat.mul_le_mul_left _ (Nat.four_pow_le_two_mul_add_one_mul_centralBinom s)

def cutoff (t : ℕ) : ℝ := 2829/10000*t

/-- Prefix repetitions within a small distance are removed first. -/
def close (a : Fin 2 → Word k t) : Prop :=
  (a 0).1 = (a 1).1 ∧ (dist (a 0).2 (a 1).2 : ℝ) ≤ cutoff t

/-- The polarities true and false test the union and the complement of
the intersection respectively. -/
def same (b x y u v : Bool) : Prop :=
  (x = b ∨ y = b) ↔ (u = b ∨ v = b)

def triple (b : Bool) (a : Fin 3 → Word k t) : Prop :=
  (a 1).1 = (a 2).1 ∧ Balanced (a 0) ∧
  cutoff t ≤ (dist (a 1).2 (a 2).2 : ℝ) ∧
  ∀ i, (a 0).2 i = b ∨ (a 1).2 i = (a 2).2 i

def quad (b : Bool) (a : Fin 4 → Word k t) : Prop :=
  (∀ i c, same c ((a 0).1 i) ((a 1).1 i) ((a 2).1 i) ((a 3).1 i)) ∧
  (∀ j, same b ((a 0).2 j) ((a 1).2 j) ((a 2).2 j) ((a 3).2 j)) ∧
  ∀ h, Balanced (a h)

def forbidden (k t : ℕ) : Finset (Finset (Word k t)) :=
  edges close ∪ edges (triple true) ∪ edges (triple false) ∪
    edges (quad true) ∪ edges (quad false)

theorem forbidden_nonempty {e : Finset (Word k t)} (he : e ∈ forbidden k t) :
    e.Nonempty := by
  simp only [forbidden,mem_union] at he
  rcases he with (((he|he)|he)|he)|he <;> exact edges_nonempty (by decide) he

end TruthMines.RecoveringLower
