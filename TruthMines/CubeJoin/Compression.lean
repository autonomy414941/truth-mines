module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Lattice.Nat

/-!
# Unlabeled sample compression and joins with a full cube

Definitions 5 and 8 of Pálvölgyi and Tardos, arXiv:1811.12471. Binary
functions are represented by their sets of positive sites.
-/

@[expose] public section

namespace TruthMines.CubeJoin

open Finset

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- At every sample domain S the encoder sees just S and the observed
positives. The decoder sees only the retained subset of S. It can output
any binary function and must agree throughout S. -/
def Compressible (F : Finset (Finset X)) (n : ℕ) : Prop :=
  ∃ (encode : Finset X → Finset X → Finset X) (decode : Finset X → Finset X),
    ∀ (S : Finset X), ∀ f ∈ F,
      let t := encode S (S ∩ f)
      t ⊆ S ∧ t.card ≤ n ∧ S ∩ decode t = S ∩ f

/-- Least possible worst-case number of retained sites, without labels
or auxiliary information. -/
noncomputable def ucs (F : Finset (Finset X)) : ℕ :=
  sInf {n | Compressible F n}

theorem Compressible.ucs_le {F : Finset (Finset X)} {n : ℕ} (h : Compressible F n) :
    ucs F ≤ n := Nat.sInf_le h

variable [Fintype X]

theorem compressible_ucs (F : Finset (Finset X)) : Compressible F (ucs F) := by
  apply Nat.sInf_mem (s := {n | Compressible F n})
  refine ⟨Fintype.card X, (fun _ P => P), id, fun S f _ => ?_⟩
  exact ⟨inter_subset_left, card_le_univ _, by simp⟩

/-- The counting lower bound of Kuzmin and Warmuth. Every trace on a
shattered set needs a separate message drawn from that set. -/
theorem vcDim_le_ucs (F : Finset (Finset X)) : F.vcDim ≤ ucs F := by
  obtain ⟨encode, decode, h⟩ := compressible_ucs F
  apply Finset.sup_le
  intro S hs
  by_contra! hlt
  have cov : S.powerset ⊆ (S.powerset.erase S).image (fun t => S ∩ decode t) := by
    intro P hp
    obtain ⟨f, hf, he⟩ := (mem_shatterer.1 hs) (mem_powerset.1 hp)
    obtain ⟨ht, hn, hd⟩ := h S f hf
    have ne : encode S (S ∩ f) ≠ S := fun eq => (hn.trans_lt hlt).ne (congrArg card eq)
    exact mem_image.2 ⟨_, mem_erase.2 ⟨ne, mem_powerset.2 ht⟩, hd.trans he⟩
  exact ((card_erase_lt_of_mem (mem_powerset.2 (Subset.refl S))).not_ge
    ((card_le_card cov).trans card_image_le))

variable [Fintype Y]

/-- Disjoint join with all binary functions on Y. Only the left
restriction of a row is constrained. -/
def cubeJoin (F : Finset (Finset X)) (Y : Type*) [Fintype Y] [DecidableEq Y] :
    Finset (Finset (X ⊕ Y)) :=
  univ.filter (fun f => f.toLeft ∈ F)

@[simp] theorem mem_cubeJoin {F : Finset (Finset X)} {f : Finset (X ⊕ Y)} :
    f ∈ cubeJoin F Y ↔ f.toLeft ∈ F := by simp [cubeJoin]

omit [Fintype X] [Fintype Y] in
theorem split_trace (S f : Finset (X ⊕ Y)) :
    S ∩ f = (S.toLeft ∩ f.toLeft).disjSum (S.toRight ∩ f.toRight) := by
  ext x
  cases x <;> simp

theorem shatters_cubeJoin {F : Finset (Finset X)} {S : Finset (X ⊕ Y)} :
    (cubeJoin F Y).Shatters S ↔ F.Shatters S.toLeft := by
  constructor
  · intro hs P hp
    obtain ⟨f, hf, he⟩ := hs (disjSum_subset.2 ⟨hp, empty_subset _⟩)
    rw [split_trace, disjSum_inj] at he
    exact ⟨_, mem_cubeJoin.1 hf, he.1⟩
  · intro hs P hp
    obtain ⟨f, hf, he⟩ := hs (toLeft_subset_toLeft hp)
    refine ⟨f.disjSum P.toRight, by simpa, ?_⟩
    rw [split_trace, toLeft_disjSum, toRight_disjSum, he,
      inter_eq_right.2 (toRight_subset_toRight hp), toLeft_disjSum_toRight]

/-- Joining a nonempty class with a full cube adds the cube dimension. -/
theorem vcDim_cubeJoin {F : Finset (Finset X)} (hF : F.Nonempty) (Y : Type*)
    [Fintype Y] [DecidableEq Y] :
    (cubeJoin F Y).vcDim = F.vcDim + Fintype.card Y := by
  apply le_antisymm
  · apply Finset.sup_le
    intro S hs
    rw [← card_toLeft_add_card_toRight]
    exact Nat.add_le_add (shatters_cubeJoin.1 (mem_shatterer.1 hs)).card_le_vcDim
      (card_le_univ _)
  · have h : F.shatterer.Nonempty := ⟨∅, mem_shatterer.2 (shatters_empty.2 hF)⟩
    obtain ⟨S, hs, hS⟩ := F.shatterer.exists_mem_eq_sup h card
    have sh : (cubeJoin F Y).Shatters (S.disjSum univ) := by
      rw [shatters_cubeJoin, toLeft_disjSum]
      exact mem_shatterer.1 hs
    simpa only [vcDim, hS, card_disjSum, card_univ] using sh.card_le_vcDim

end TruthMines.CubeJoin
