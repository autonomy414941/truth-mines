module

public import TruthMines.EvenSums.Rate
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Separating subsets by their symbol histograms
-/

@[expose] public section

noncomputable section

namespace TruthMines.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

abbrev Column (q n : ℕ) := Fin n → Fin q

variable {A : Type} {q n s a b : ℕ}

/-- A test records the multiplicity of each letter among the h selected
items. Require distinct vectors of histograms for distinct h-subsets. -/
def Separates (h : ℕ) (f : A → Column q n) : Prop :=
  ∀ S T : Finset A, S.card = h → T.card = h →
    (∀ i c, ∑ x ∈ S, (if f x i = c then 1 else 0 : ℕ) =
      ∑ x ∈ T, (if f x i = c then 1 else 0 : ℕ)) → S = T

def expand (f : A → Column q n) : A → Word (n*q) :=
  fun x k ↦ decide (f x (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2)

theorem expand_entry (f : A → Column q n) (x : A) (i : Fin n) (c : Fin q) :
    (expand f x (finProdFinEquiv (i,c))).toNat = if f x i = c then 1 else 0 := by
  simp [expand,Bool.toNat]

theorem total_entry (f : A → Column q n) (u : Tuple s A) (i : Fin n) (c : Fin q) :
    total (expand f) u (finProdFinEquiv (i,c)) = ∑ j, if f (u j) i = c then 1 else 0 := by
  simp only [total,expand_entry]

theorem blocks {f : A → Column q (a+b)} (hc : Separates (2*s) f) :
    Blocks s (expand (fun x i ↦ f x (Fin.castAdd b i)))
      (expand (fun x i ↦ f x (Fin.natAdd a i))) := by
  intro u v hu hv h1 h2
  have he : univ.image u = univ.image v := by
    refine hc _ _ (by rw [card_image_of_injective _ hu,card_univ,card_slots])
      (by rw [card_image_of_injective _ hv,card_univ,card_slots]) ?_
    intro i c
    rw [sum_image hu.injOn,sum_image hv.injOn]
    cases i using Fin.addCases with
    | left j => simpa only [total_entry] using congrFun h1 (finProdFinEquiv (j,c))
    | right j => simpa only [total_entry] using congrFun h2 (finProdFinEquiv (j,c))
  simpa only [coe_image,coe_univ,Set.image_univ] using congrArg (fun t : Finset A ↦ (t : Set A)) he

def tally (w : Fin s → Fin q) (c : Fin q) : ℕ := ∑ j, if w j = c then 1 else 0

def half (v : Tuple s (Fin q)) (d : Bool) : Fin s → Fin q := fun j ↦ v (d,j)

def balanced (v : Tuple s (Fin q)) := tally (half v true) = tally (half v false)

theorem match_iff (f : A → Column q n) (u : Tuple s A) :
    Match (expand f) u ↔ ∀ i, balanced (fun j ↦ f (u j) i) := by
  constructor
  · intro h i
    funext c
    simpa only [row,expand_entry,tally,half] using! h (finProdFinEquiv (i,c))
  · intro h k
    obtain ⟨⟨i,c⟩,rfl⟩ := finProdFinEquiv.surjective k
    simpa only [row,expand_entry,tally,half] using! congrFun (h i) c

theorem tally_sum (w : Fin s → Fin q) : ∑ c, tally w c = s := by
  unfold tally
  rw [sum_comm]
  simp

end TruthMines.Composition
