module

public import TruthMines.Core.Combinatorics.GraphSpectrum.Palette
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp

/-!
# The finite fractional clique cover is spectral

For the reverse product inequality take unions along the rows of an
arbitrary palette on the OR product and use a row of minimum size.
-/

@[expose] public noncomputable section

open Finset Function
open scoped Classical

namespace TruthMines.Core.Combinatorics.GraphSpectrum

variable {G H : Graph}

namespace Palette

def join (P : Palette G) (Q : Palette H) : Palette (G.join H) where
  I := (P.I × ℕ) ⊕ (Q.I × ℕ)
  S := (P.S ×ˢ range Q.b).disjSum (Q.S ×ˢ range P.b)
  b := P.b * Q.b
  pos := Nat.mul_pos P.pos Q.pos
  p := Sum.elim (fun x => (P.p x ×ˢ range Q.b).map Embedding.inl)
    (fun y => (Q.p y ×ˢ range P.b).map Embedding.inr)
  sub := by
    rintro (x|y) _ h
    · obtain ⟨z, hz, rfl⟩ := mem_map.mp h
      exact inl_mem_disjSum.mpr (product_subset_product_left (P.sub x) hz)
    · obtain ⟨z, hz, rfl⟩ := mem_map.mp h
      exact inr_mem_disjSum.mpr (product_subset_product_left (Q.sub y) hz)
  many := by
    rintro (x|y)
    · simpa using Nat.mul_le_mul_right Q.b (P.many x)
    · simpa [Nat.mul_comm] using Nat.mul_le_mul_right P.b (Q.many y)
  sep := by
    rintro (_|_) (_|_) h
    · exact (disjoint_map _).mpr (disjoint_product.mpr (.inl (P.sep h)))
    · exact disjoint_map_inl_map_inr _ _
    · exact (disjoint_map_inl_map_inr _ _).symm
    · exact (disjoint_map _).mpr (disjoint_product.mpr (.inl (Q.sep h)))

theorem join_cost (P : Palette G) (Q : Palette H) : (P.join Q).cost = P.cost + Q.cost := by
  have hp : (P.b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.pos.ne'
  have hq : (Q.b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Q.pos.ne'
  simp only [cost, join, card_disjSum, card_product, card_range, Nat.cast_add, Nat.cast_mul]
  field_simp

def prod (P : Palette G) (Q : Palette H) : Palette (G.prod H) where
  I := P.I × Q.I
  S := P.S ×ˢ Q.S
  b := P.b * Q.b
  pos := Nat.mul_pos P.pos Q.pos
  p x := P.p x.1 ×ˢ Q.p x.2
  sub x := product_subset_product (P.sub x.1) (Q.sub x.2)
  many x := (Nat.mul_le_mul (P.many x.1) (Q.many x.2)).trans_eq (card_product _ _).symm
  sep := fun _ _ h => disjoint_product.mpr (Or.imp (fun e => P.sep e) (fun e => Q.sep e) h)

theorem prod_cost (P : Palette G) (Q : Palette H) : (P.prod Q).cost = P.cost * Q.cost := by
  simp only [cost, prod, card_product, Nat.cast_mul, div_mul_div_comm]

theorem add_bound (P : Palette (G.join H)) : frac G + frac H ≤ P.cost := by
  let L := P.S.filter (fun i => ∃ x : G.V, i ∈ P.p (.inl x))
  let R := P.S.filter (fun i => ∃ y : H.V, i ∈ P.p (.inr y))
  have hl (x : G.V) : P.p (.inl x) ⊆ L :=
    fun i hi => mem_filter.mpr ⟨P.sub _ hi, x, hi⟩
  have hr (y : H.V) : P.p (.inr y) ⊆ R :=
    fun i hi => mem_filter.mpr ⟨P.sub _ hi, y, hi⟩
  have d : Disjoint L R := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x, hx⟩ := (mem_filter.mp hi).2
    obtain ⟨y, hy⟩ := (mem_filter.mp hj).2
    exact disjoint_left.mp (P.sep (x := .inl x) (y := .inr y) trivial) hx hy
  let A : Palette G := ⟨P.I, L, P.b, P.pos, fun x => P.p (.inl x), hl, fun _ => P.many _,
    fun x y h => P.sep (x := .inl x) (y := .inl y) h⟩
  let B : Palette H := ⟨P.I, R, P.b, P.pos, fun y => P.p (.inr y), hr, fun _ => P.many _,
    fun x y h => P.sep (x := .inr x) (y := .inr y) h⟩
  apply (add_le_add A.bound B.bound).trans
  change (#L : ℝ) / P.b + (#R : ℝ) / P.b ≤ (#P.S : ℝ) / P.b
  rw [← add_div, ← Nat.cast_add, ← card_union_of_disjoint d]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr <| card_le_card <| union_subset (filter_subset _ _) (filter_subset _ _))
    (Nat.cast_nonneg _)

theorem mul_bound (g : G.Small) (h : H.Small) (P : Palette (G.prod H)) :
    frac G * frac H ≤ P.cost := by
  rcases isEmpty_or_nonempty G.V with eg | ng
  · rw [frac_empty g, zero_mul]
    exact costs_nonneg _ _ ⟨P, rfl⟩
  rcases isEmpty_or_nonempty H.V with eh | nh
  · rw [frac_empty h, mul_zero]
    exact costs_nonneg _ _ ⟨P, rfl⟩
  obtain ⟨y⟩ := nh
  have : Finite G.V := g
  let : Fintype G.V := Fintype.ofFinite G.V
  let s (x : G.V) := P.S.filter fun i => ∃ z : H.V, i ∈ P.p (x,z)
  have incl (x : G.V) (z : H.V) : P.p (x,z) ⊆ s x :=
    fun _ hi => mem_filter.mpr ⟨P.sub _ hi, z, hi⟩
  obtain ⟨a, _, ha⟩ := exists_min_image univ (fun x => #(s x)) univ_nonempty
  have apos : 0 < #(s a) := P.pos.trans_le ((P.many (a,y)).trans (card_le_card (incl a y)))
  have d {x x' : G.V} (e : G.D.Adj x x') : Disjoint (s x) (s x') := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨z, hz⟩ := (mem_filter.mp hi).2
    obtain ⟨w, hw⟩ := (mem_filter.mp hj).2
    exact disjoint_left.mp (P.sep (x := (x,z)) (y := (x',w)) (.inl e)) hz hw
  let A : Palette G := ⟨P.I, P.S, #(s a), apos, s, fun _ => filter_subset _ _,
    fun x => ha x (mem_univ _), fun _ _ e => d e⟩
  let B : Palette H := ⟨P.I, s a, P.b, P.pos, fun z => P.p (a,z), incl a, fun z => P.many _,
    fun z w e => P.sep (x := (a,z)) (y := (a,w)) (.inr e)⟩
  apply (mul_le_mul A.bound B.bound (frac_nonneg h) (costs_nonneg _ _ ⟨A, rfl⟩)).trans_eq
  exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr apos.ne')

end Palette

theorem finite_spectral : Spectral Graph.Small frac where
  nonneg := frac_nonneg
  norm := frac_clique
  mono _ h := frac_mono h
  add := by
    intro G H g h
    apply le_antisymm
    · apply le_inf_add (costs_nonempty g) (costs_nonempty h)
      rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩
      exact (P.join Q).bound.trans_eq (P.join_cost Q)
    · exact le_frac (g.join h) Palette.add_bound
  mul := by
    intro G H g h
    apply le_antisymm
    · apply le_inf_mul (costs_nonempty g) (costs_nonempty h) (costs_nonneg G) (costs_nonneg H)
      rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩
      exact (P.prod Q).bound.trans_eq (P.prod_cost Q)
    · exact le_frac (g.prod h) (Palette.mul_bound g h)

end TruthMines.Core.Combinatorics.GraphSpectrum
