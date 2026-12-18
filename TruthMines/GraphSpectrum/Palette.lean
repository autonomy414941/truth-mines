module

public import TruthMines.GraphSpectrum.Extension
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Finite palettes

A `b`-fold colouring assigns at least `b` colours to each vertex, with
disjoint choices at every distinguishable pair. We will use the
infimum of palette size divided by multiplicity as our finite point.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.GraphSpectrum

structure Palette (G : Graph) where
  I : Type
  S : Finset I
  b : ℕ
  pos : 0 < b
  p : G.V → Finset I
  sub : ∀ x, p x ⊆ S
  many : ∀ x, b ≤ #(p x)
  sep : ∀ ⦃x y⦄, G.D.Adj x y → Disjoint (p x) (p y)

variable {G H : Graph}

def Palette.cost (P : Palette G) : ℝ := P.S.card / (P.b : ℝ)

def costs (G : Graph) : Set ℝ := Set.range (@Palette.cost G)

def frac (G : Graph) : ℝ := sInf (costs G)

def trivialPalette (G : Graph) [Fintype G.V] : Palette G where
  I := G.V
  S := univ
  b := 1
  pos := Nat.zero_lt_one
  p x := {x}
  sub _ := subset_univ _
  many _ := by simp
  sep := fun _ _ h => disjoint_singleton.mpr h.ne

theorem costs_nonempty (g : G.Small) : (costs G).Nonempty := by
  have : Finite G.V := g
  let : Fintype G.V := Fintype.ofFinite G.V
  exact ⟨_, trivialPalette G, rfl⟩

theorem costs_nonneg (G : Graph) : ∀ z ∈ costs G, 0 ≤ z := by
  rintro _ ⟨P, rfl⟩
  unfold Palette.cost
  positivity

theorem frac_nonneg (g : G.Small) : 0 ≤ frac G :=
  le_csInf (costs_nonempty g) (costs_nonneg G)

theorem Palette.bound (P : Palette G) : frac G ≤ P.cost :=
  csInf_le ⟨0, fun x hx => costs_nonneg G x hx⟩ ⟨P, rfl⟩

theorem le_frac {z : ℝ} (g : G.Small) (h : ∀ P : Palette G, z ≤ P.cost) :
    z ≤ frac G := by
  apply le_csInf (costs_nonempty g)
  rintro _ ⟨P, rfl⟩
  exact h P

theorem frac_mono (h : H.Small) (f : G.Maps H) : frac G ≤ frac H := by
  obtain ⟨f, hf⟩ := f
  apply le_frac h
  intro P
  let Q : Palette G := ⟨P.I, P.S, P.b, P.pos, P.p ∘ f,
    fun x => P.sub (f x), fun x => P.many (f x), fun _ _ e => P.sep (hf e)⟩
  exact Q.bound

theorem frac_empty (g : G.Small) [IsEmpty G.V] : frac G = 0 := by
  let : Fintype G.V := Fintype.ofIsEmpty
  exact le_antisymm (by simpa [Palette.cost, trivialPalette] using
    (trivialPalette G).bound) (frac_nonneg g)

theorem frac_clique (n : ℕ) : frac (.clique n) = n := by
  apply le_antisymm
  · let : Fintype (Graph.clique n).V := inferInstanceAs (Fintype (Fin n))
    have cn : Fintype.card (Graph.clique n).V = n := Fintype.card_fin n
    simpa [Palette.cost, trivialPalette, cn] using (trivialPalette (.clique n)).bound
  · apply le_frac (Graph.small_clique n)
    intro P
    have d : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint P.p :=
      fun _ _ _ _ h => P.sep h
    have sub : (univ : Finset (Fin n)).biUnion P.p ⊆ P.S :=
      biUnion_subset.mpr fun x _ => P.sub x
    have h : n * P.b ≤ #P.S := calc
      n * P.b = ∑ _ : Fin n, P.b := by simp
      _ ≤ ∑ x : Fin n, #(P.p x) := sum_le_sum fun x _ => P.many x
      _ = #((univ : Finset (Fin n)).biUnion P.p) := (card_biUnion d).symm
      _ ≤ #P.S := card_le_card sub
    apply (le_div_iff₀ (Nat.cast_pos.mpr P.pos)).mpr
    exact_mod_cast h

end TruthMines.GraphSpectrum
