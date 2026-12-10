import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Coloring Reductions for Small-Order Planar Unit-Distance Graphs

This module defines planar unit-distance embeddings over commutative rings (specializing to
`ℝ × ℝ`), rational fractional colorings, and `(7 : 2)`-colorings (2-fold 7-colorings), matching the
standard Hadwiger–Nelson fractional chromatic number benchmark specifications. It also establishes:

- `fractionalColoring_of_hasSevenTwoColoring`: every `(7 : 2)`-coloring induces a rational
  `FractionalColoring` of exact total weight `7 / 2`.
- `hasSevenTwoColoring_of_card_le_three`: base `(7 : 2)`-colorability for graphs on at most three
  vertices.
- `hasSevenTwoColoring_of_degree_le_two`: deleting a vertex of degree at most two preserves
  `(7 : 2)`-colorability upon extension back to the full graph.
- `not_three_regular_bounds_of_odd`: parity exclusion of 3-regular graphs on an odd number of
  vertices via the handshaking lemma.
- `exists_max_degree_star_equiv`: relabeling any nonempty finite simple graph onto `Fin n` so that
  vertex `0` achieves the maximum degree `d` and its neighborhood is `{1, ..., d}`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarUnitDistanceFractionalBound

open Finset

/-- Squared Euclidean distance between two points in `K × K`. -/
def sqDist {K : Type*} [CommRing K] (p q : K × K) : K :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- An injective unit-distance placement of a simple graph `G` in `K × K` (edges map to unit
distance; non-edges are unconstrained, so every subgraph of a unit-distance graph is covered). -/
def IsUnitDistanceEmbedding {V K : Type*} [CommRing K]
    (G : SimpleGraph V) (pts : V → K × K) : Prop :=
  Function.Injective pts ∧ ∀ ⦃u v : V⦄, G.Adj u v → sqDist (pts u) (pts v) = 1

/-- An induced injective unit-distance placement of `G` in `K × K`. -/
def IsInducedUnitDistanceEmbedding {V K : Type*} [CommRing K]
    (G : SimpleGraph V) (pts : V → K × K) : Prop :=
  Function.Injective pts ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ sqDist (pts u) (pts v) = 1)

theorem IsInducedUnitDistanceEmbedding.toUnitDistanceEmbedding {V K : Type*} [CommRing K]
    {G : SimpleGraph V} {pts : V → K × K} (h : IsInducedUnitDistanceEmbedding G pts) :
    IsUnitDistanceEmbedding G pts :=
  ⟨h.1, fun {_ _} hadj => (h.2 (G.ne_of_adj hadj)).mp hadj⟩

/-- `I` is an independent set of `G`. -/
def IsIndepSet {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ ⦃u : V⦄, u ∈ I → ∀ ⦃v : V⦄, v ∈ I → ¬ G.Adj u v

/-- A rational fractional coloring of `G` assigning nonnegative rational weights to independent
sets so that every vertex receives total weight at least `1`. -/
structure FractionalColoring {V : Type*} [DecidableEq V] (G : SimpleGraph V) where
  numSets : ℕ
  sets : Fin numSets → Finset V
  weight : Fin numSets → ℚ
  nonneg : ∀ i, 0 ≤ weight i
  indep : ∀ i, IsIndepSet G (sets i)
  covers : ∀ v : V, 1 ≤ ∑ i : Fin numSets, if v ∈ sets i then weight i else 0

/-- Total rational weight of a `FractionalColoring`. -/
def FractionalColoring.totalWeight {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (fc : FractionalColoring G) : ℚ :=
  ∑ i : Fin fc.numSets, fc.weight i

/-- A proper `(7 : 2)`-coloring (2-fold 7-coloring) of `G`, assigning each vertex a 2-element
subset of `Fin 7` such that adjacent vertices receive disjoint color pairs. -/
def HasSevenTwoColoring {V : Type*} (G : SimpleGraph V) (col : V → Finset (Fin 7)) : Prop :=
  (∀ v : V, (col v).card = 2) ∧ (∀ ⦃u v : V⦄, G.Adj u v → Disjoint (col u) (col v))

/-- Every proper `(7 : 2)`-coloring of `G` yields a rational `FractionalColoring G` of exact
total weight `7 / 2`. -/
def fractionalColoringOfSevenTwo {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (col : V → Finset (Fin 7)) (hcol : HasSevenTwoColoring G col) :
    FractionalColoring G where
  numSets := 7
  sets c := Finset.univ.filter fun v : V => c ∈ col v
  weight _ := (1 : ℚ) / 2
  nonneg _ := by norm_num
  indep c u hu v hv hadj := by
    rw [Finset.mem_filter] at hu hv
    exact Finset.disjoint_left.mp (hcol.2 hadj) hu.2 hv.2
  covers v := by
    have hsum :
        (∑ c : Fin 7, if v ∈ Finset.univ.filter (fun w : V => c ∈ col w) then (1 : ℚ) / 2 else 0) =
        ∑ c ∈ col v, ((1 : ℚ) / 2) := by
      rw [← Finset.sum_filter]
      congr 1
      ext c
      simp
    rw [hsum, Finset.sum_const, hcol.1 v]
    norm_num

theorem fractionalColoringOfSevenTwo_totalWeight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (col : V → Finset (Fin 7)) (hcol : HasSevenTwoColoring G col) :
    (fractionalColoringOfSevenTwo col hcol).totalWeight = 7 / 2 := by
  unfold FractionalColoring.totalWeight fractionalColoringOfSevenTwo
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

theorem exists_fractionalColoring_seven_halves_of_hasSevenTwoColoring
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (col : V → Finset (Fin 7)) (hcol : HasSevenTwoColoring G col) :
    ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 :=
  ⟨fractionalColoringOfSevenTwo col hcol, fractionalColoringOfSevenTwo_totalWeight col hcol⟩
/-! ## Isomorphism transport, small-order base case, degree-two reduction, and star relabeling -/

theorem HasSevenTwoColoring.comap_equiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : V ≃ W) (hadj : ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (e u) (e v))
    {col : W → Finset (Fin 7)} (hcol : HasSevenTwoColoring H col) :
    HasSevenTwoColoring G (fun v => col (e v)) :=
  ⟨fun v => hcol.1 (e v), fun {_ _} h => hcol.2 (hadj h)⟩

theorem IsUnitDistanceEmbedding.comap_equiv {V W K : Type*} [CommRing K]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : W ≃ V)
    (hadj : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (e u) (e v))
    {pts : V → K × K} (hUDG : IsUnitDistanceEmbedding G pts) :
    IsUnitDistanceEmbedding H (fun w => pts (e w)) :=
  ⟨hUDG.1.comp e.injective, fun {_ _} h => hUDG.2 (hadj h)⟩

/-- Every simple graph on at most 3 vertices admits a proper `(7 : 2)`-coloring using disjoint
color pairs `{2i, 2i + 1} ⊆ Fin 7`. -/
theorem hasSevenTwoColoring_of_card_le_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 3) :
    ∃ col : V → Finset (Fin 7), HasSevenTwoColoring G col := by
  let e := Fintype.equivFin V
  refine ⟨fun v =>
    have hv : (e v).val < 3 := lt_of_lt_of_le (e v).isLt hcard
    {⟨2 * (e v).val, by omega⟩, ⟨2 * (e v).val + 1, by omega⟩}, ?_, ?_⟩
  · intro v
    have hv : (e v).val < 3 := lt_of_lt_of_le (e v).isLt hcard
    rw [Finset.card_pair]
    intro hEq
    have hval := congrArg Fin.val hEq
    dsimp at hval
    omega
  · intro u v hadj
    have hne : (e u).val ≠ (e v).val := by
      intro hval
      exact G.ne_of_adj hadj (e.injective (Fin.ext hval))
    rw [Finset.disjoint_left]
    intro c hcu hcv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcu hcv
    rcases hcu with rfl | rfl <;> rcases hcv with hEq | hEq
    · have hval := congrArg Fin.val hEq; dsimp at hval; omega
    · have hval := congrArg Fin.val hEq; dsimp at hval; omega
    · have hval := congrArg Fin.val hEq; dsimp at hval; omega
    · have hval := congrArg Fin.val hEq; dsimp at hval; omega

/-- Deleting a vertex `v₀` of degree at most `2` allows lifting any `(7 : 2)`-coloring of the
induced subgraph on `{v | v ≠ v₀}` back to `G`, because at most `4` of the `7` colors appear on
neighbors of `v₀`, leaving at least `3 ≥ 2` available colors. -/
theorem hasSevenTwoColoring_of_degree_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (hdeg : G.degree v₀ ≤ 2)
    {col' : {v : V // v ≠ v₀} → Finset (Fin 7)}
    (hcol' : HasSevenTwoColoring (G.induce {v : V | v ≠ v₀}) col') :
    ∃ col : V → Finset (Fin 7), HasSevenTwoColoring G col := by
  let N₀ : Finset {v : V // v ≠ v₀} := Finset.univ.filter fun w => G.Adj v₀ w.val
  have hN₀_card : N₀.card ≤ 2 := by
    have hsub : N₀.image Subtype.val ⊆ G.neighborFinset v₀ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.mp hw).2
    have hcard_img : (N₀.image Subtype.val).card = N₀.card :=
      Finset.card_image_of_injective N₀ Subtype.val_injective
    calc N₀.card = (N₀.image Subtype.val).card := hcard_img.symm
      _ ≤ (G.neighborFinset v₀).card := Finset.card_le_card hsub
      _ = G.degree v₀ := rfl
      _ ≤ 2 := hdeg
  let used : Finset (Fin 7) := N₀.biUnion col'
  have hused_card : used.card ≤ 4 := by
    calc used.card ≤ ∑ w ∈ N₀, (col' w).card := Finset.card_biUnion_le
      _ = ∑ _w ∈ N₀, 2 := Finset.sum_congr rfl fun w _ => hcol'.1 w
      _ = N₀.card * 2 := by simp [Finset.sum_const]
      _ ≤ 4 := by omega
  have havail_card : 2 ≤ (Finset.univ \ used).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.exists_subset_card_eq havail_card with ⟨S, hS_sub, hS_card⟩
  refine ⟨fun v => if h : v = v₀ then S else col' ⟨v, h⟩, ?_, ?_⟩
  · intro v
    by_cases hv : v = v₀
    · simp [hv, hS_card]
    · simp [hv, hcol'.1 ⟨v, hv⟩]
  · intro u v hadj
    have hne : u ≠ v := G.ne_of_adj hadj
    by_cases hu : u = v₀
    · subst hu
      have hv : v ≠ u := hne.symm
      simp only [dite_true, dite_false, hv]
      rw [Finset.disjoint_left]
      intro c hcS hcv
      have hc_not_used : c ∉ used := (Finset.mem_sdiff.mp (hS_sub hcS)).2
      apply hc_not_used
      refine Finset.mem_biUnion.mpr ⟨⟨v, hv⟩, ?_, hcv⟩
      simp [N₀, hadj]
    · by_cases hv : v = v₀
      · subst hv
        simp only [dite_true, dite_false, hu]
        rw [Finset.disjoint_right]
        intro c hcS hcu
        have hc_not_used : c ∉ used := (Finset.mem_sdiff.mp (hS_sub hcS)).2
        apply hc_not_used
        refine Finset.mem_biUnion.mpr ⟨⟨u, hu⟩, ?_, hcu⟩
        simp [N₀, hadj.symm]
      · simp only [hu, hv, dite_false]
        exact hcol'.2 hadj

/-- Handshaking parity exclusion: no finite simple graph on an odd number of vertices can satisfy
`3 ≤ deg(v) ≤ 3` for all vertices `v`. -/
theorem not_three_regular_bounds_of_odd {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hodd : Fintype.card V % 2 = 1)
    (hlo : ∀ v : V, 3 ≤ G.degree v) (hhi : ∀ v : V, G.degree v ≤ 3) : False := by
  have hreg : ∀ v : V, G.degree v = 3 := fun v => le_antisymm (hhi v) (hlo v)
  have hsum : ∑ v : V, G.degree v = Fintype.card V * 3 := by
    calc ∑ v : V, G.degree v = ∑ _v : V, 3 := Finset.sum_congr rfl fun v _ => hreg v
      _ = Fintype.card V * 3 := by simp [Finset.sum_const, Finset.card_univ]
  have hhand := G.sum_degrees_eq_twice_card_edges
  omega

/-- Every finite simple graph on `n + 1` vertices can be relabeled onto `Fin (n + 1)` via an
equivalence `e : Fin (n + 1) ≃ V` so that vertex `0` achieves maximum degree `d` and its neighbors
are `{1, ..., d}`. -/
theorem exists_max_degree_star_equiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hcard : Fintype.card V = n + 1) :
    ∃ (e : Fin (n + 1) ≃ V) (d : ℕ),
      d ≤ n ∧
      (∀ i : Fin (n + 1), G.degree (e i) ≤ d) ∧
      G.degree (e 0) = d ∧
      (∀ i : Fin (n + 1), i ≠ 0 → (G.Adj (e 0) (e i) ↔ i.val ≤ d)) := by
  have hne : (Finset.univ : Finset V).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, hcard]; omega
  rcases Finset.exists_max_image Finset.univ (fun v => G.degree v) hne with ⟨v₀, _, hv₀_max⟩
  let d := G.degree v₀
  let S : Finset V := G.neighborFinset v₀
  let T : Finset V := (Finset.univ.erase v₀) \ S
  have hv₀_not_S : v₀ ∉ S := by simp [S]
  have hS_sub : S ⊆ Finset.univ.erase v₀ := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun hEq => hv₀_not_S (hEq ▸ hx), Finset.mem_univ x⟩
  have hS_card : S.card = d := rfl
  have herase_card : (Finset.univ.erase v₀).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hcard]; omega
  have hd_le : d ≤ n := by
    calc d = S.card := rfl
      _ ≤ (Finset.univ.erase v₀).card := Finset.card_le_card hS_sub
      _ = n := herase_card
  have hT_card : T.card = n - d := by
    dsimp [T]
    rw [Finset.card_sdiff_of_subset hS_sub, herase_card, hS_card]
  let eS : Fin d ≃ S := (Finset.equivFinOfCardEq hS_card).symm
  let eT : Fin (n - d) ≃ T := (Finset.equivFinOfCardEq hT_card).symm
  let f : Fin (n + 1) → V := fun i =>
    if h0 : i.val = 0 then v₀
    else if hd : i.val ≤ d then (eS ⟨i.val - 1, by omega⟩).val
    else (eT ⟨i.val - 1 - d, by omega⟩).val
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    split_ifs at hij with hi0 hj0 hid hjd hj0_2 hjd_2
    · exact Fin.ext (by omega)
    · exfalso
      have hmem := (eS ⟨j.val - 1, by omega⟩).property
      exact hv₀_not_S (hij ▸ hmem)
    · exfalso
      have hmem := (eT ⟨j.val - 1 - d, by omega⟩).property
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).1 hij.symm
    · exfalso
      have hmem := (eS ⟨i.val - 1, by omega⟩).property
      exact hv₀_not_S (hij.symm ▸ hmem)
    · have hEq := eS.injective (Subtype.ext hij)
      have hval := congrArg Fin.val hEq; dsimp at hval
      exact Fin.ext (by omega)
    · exfalso
      have hmemS := (eS ⟨i.val - 1, by omega⟩).property
      have hmemT := (eT ⟨j.val - 1 - d, by omega⟩).property
      exact (Finset.mem_sdiff.mp hmemT).2 (hij ▸ hmemS)
    · exfalso
      have hmem := (eT ⟨i.val - 1 - d, by omega⟩).property
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).1 hij
    · exfalso
      have hmemT := (eT ⟨i.val - 1 - d, by omega⟩).property
      have hmemS := (eS ⟨j.val - 1, by omega⟩).property
      exact (Finset.mem_sdiff.mp hmemT).2 (hij.symm ▸ hmemS)
    · have hEq := eT.injective (Subtype.ext hij)
      have hval := congrArg Fin.val hEq; dsimp at hval
      exact Fin.ext (by omega)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcard]⟩
  let e : Fin (n + 1) ≃ V := Equiv.ofBijective f hf_bij
  have he0 : e 0 = v₀ := by
    change f 0 = v₀
    simp [f]
  refine ⟨e, d, hd_le, ?_, ?_, ?_⟩
  · intro i; exact hv₀_max (e i) (Finset.mem_univ _)
  · rw [he0]
  · intro i hi0
    have hival : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
    rw [he0]
    by_cases hid : i.val ≤ d
    · have hei : e i = (eS ⟨i.val - 1, by omega⟩).val := by
        change f i = _
        dsimp [f]
        simp only [hival, hid, ↓reduceDIte]
      rw [hei]
      have hmem := (eS ⟨i.val - 1, by omega⟩).property
      rw [SimpleGraph.mem_neighborFinset] at hmem
      exact ⟨fun _ => hid, fun _ => hmem⟩
    · have hei : e i = (eT ⟨i.val - 1 - d, by omega⟩).val := by
        change f i = _
        dsimp [f]
        simp only [hival, hid, ↓reduceDIte]
      rw [hei]
      have hmem := (eT ⟨i.val - 1 - d, by omega⟩).property
      have hnotS := (Finset.mem_sdiff.mp hmem).2
      rw [SimpleGraph.mem_neighborFinset] at hnotS
      exact ⟨fun hadj => False.elim (hnotS hadj), fun hle => False.elim (hid hle)⟩

end TruthMines.PlanarUnitDistanceFractionalBound
