import TruthMines.Core.BipartiteListColoring
import TruthMines.VizingEdgeCriticalGraphs.VizingAdjacencyLemma
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discharging Bounds and Sharp Machine-Checked Obstructions for Vizing's Edge-Critical Conjectures

Building on `VizingAdjacencyLemma.lean` and König's bipartite edge-coloring theorem
(`TruthMines.Core.BipartiteListColoring`), this module establishes both positive discharging bounds
and exact machine-checked obstructions governing **Vizing's Average Degree Conjecture (1968)**
(`2 |E(G)| ≥ (Δ - 1) |V(G)| + 3`) and **Vizing's Independence Number Conjecture (1965)**
(`2 α(G) ≤ |V(G)|`):

* **Woodall's Rational Quadratic VAL Average-Degree Bound (`val_average_degree_lower_bound`,
  `edgeCritical_average_degree_lower_bound`)**:
  Every finite simple graph `G` satisfying Vizing's Adjacency Lemma at maximum degree `Δ ≥ 2`
  (in particular, every edge-`Δ`-critical simple graph) satisfies
  `(∑ v, G.degree v : ℚ) ≥ q * |V|` for every rational `q` bounded by
  `min_{2 ≤ d ≤ Δ} d (Δ + d - 1) / (2 d - 1)` (dominating Sanders–Zhao's `(Δ + √(2 Δ - 1)) / 2`
  bound without square roots).
* **Exact Sharp Fixed-`Δ` VAL Independence-Ratio Bound (`indep_ratio_lt_of_satisfiesVAL_internal_edge`,
  `edgeCritical_indep_ratio_lt`)**:
  Via König's bipartite edge-coloring theorem, every independent set `I` in an edge-`Δ`-critical
  simple graph has at least one edge inside its complement `V \ I`. Combining this internal edge
  with our VAL harmonic-degree double sum `∑_{x ∈ I_{<Δ}} d(x)/(d(x) - 1) ≤ |V \ I|` proves the
  strict fixed-`Δ` threshold `(|I| : ℚ) < ρ(Δ) · |V|` where
  `ρ(Δ) = max_{2 ≤ d < Δ} (2 d Δ + d - d^2 - Δ) / (3 d Δ + d - d^2 - Δ) < 2 / 3`
  (yielding `13 |I| < 7 |V|` for `Δ = 3`, `9 |I| < 5 |V|` for `Δ = 4`, Woodall's `5 |I| < 3 |V|`
  from VAL alone for all `3 ≤ Δ ≤ 12`, and `3 |I| < 2 |V|` for all `Δ ≥ 3`).
* **Woodall's `2(Δ + 2)/3` VAL Obstruction Family (`woodallBarrierGraph`,
  `woodallBarrierGraph_satisfiesVAL`, `woodallBarrierGraph_violates_vizing_average_degree`)**:
  Explicit infinite family of finite simple graphs of maximum degree `Δ ≥ 4` and arbitrarily large
  order `3 m (Δ - 1)` satisfying Vizing's Adjacency Lemma on every edge with exact average degree
  `2 (Δ + 2) / 3`, strictly violating Vizing's Average Degree Conjecture `(Δ - 1) |V| + 3` for
  every `Δ ≥ 7`.
* **Sharp Non-Bipartite `ρ(Δ)` VAL Obstruction Family (`valIndepBarrierGraph`,
  `valIndepBarrierGraph_satisfiesVAL`, `exists_satisfiesVAL_triangle_indep_ratio_gt`)**:
  Explicit infinite family of finite simple graphs containing `Δ` disjoint triangles inside `V \ I`
  (hence non-bipartite with `e(G[V \ I]) ≥ 3`) that satisfy Vizing's Adjacency Lemma on every edge
  and achieve independence ratio arbitrarily close to `(2 d Δ + d - d^2 - Δ) / (3 d Δ + d - d^2 - Δ)`
  for every `3 ≤ Δ` and `2 ≤ d < Δ`. Consequently, Vizing's Adjacency Lemma plus non-bipartiteness
  cannot prove Vizing's `1 / 2` conjecture for any `Δ ≥ 3`, and cannot even prove Woodall's `3 / 5`
  bound for any `Δ ≥ 13` (`79 / 131 > 3 / 5` at `Δ = 13, d = 4`).
-/

set_option autoImplicit false

namespace TruthMines.VizingEdgeCriticalGraphs

open Finset SimpleGraph
open TruthMines.Core.BipartiteListColoring

private lemma ite_true_eq {P : Prop} [Decidable P] {α : Type*} (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs; rfl

section SatisfiesVAL

/-- Local structural predicate capturing the conclusion of Vizing's Adjacency Lemma at maximum
degree `Δ` on a finite simple graph without isolated vertices. -/
structure SatisfiesVAL {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) : Prop where
  no_isolated : ∀ u : V, 1 ≤ G.degree u
  degree_le : ∀ u : V, G.degree u ≤ Δ
  val_bound : ∀ ⦃x y : V⦄, G.Adj x y →
    Δ + 1 - G.degree y ≤
      (((G.neighborFinset x).erase y).filter (fun z => G.degree z = Δ)).card

theorem IsEdgeCritical.satisfiesVAL {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hcrit : IsEdgeCritical G Δ) :
    SatisfiesVAL G Δ where
  no_isolated := hcrit.no_isolated
  degree_le := hcrit.degree_le
  val_bound := fun _ _ hxy => vizing_adjacency_lemma hcrit hxy

theorem SatisfiesVAL.degree_add_degree_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hval : SatisfiesVAL G Δ)
    {x y : V} (hxy : G.Adj x y) :
    Δ + 2 ≤ G.degree x + G.degree y := by
  have hvb := hval.val_bound hxy
  have hle : (((G.neighborFinset x).erase y).filter (fun z => G.degree z = Δ)).card ≤
      ((G.neighborFinset x).erase y).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy),
    card_neighborFinset_eq_degree] at hle
  have hy : G.degree y ≤ Δ := hval.degree_le y
  have hx : 1 ≤ G.degree x := hval.no_isolated x
  omega

theorem SatisfiesVAL.two_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hval : SatisfiesVAL G Δ) (x : V) :
    2 ≤ G.degree x := by
  have hpos : 0 < (G.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree]
    exact hval.no_isolated x
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  have hsum := hval.degree_add_degree_ge ((G.mem_neighborFinset x y).mp hy)
  have hle : G.degree y ≤ Δ := hval.degree_le y
  omega

end SatisfiesVAL

section AverageDegreeDischarging

/-- Neighbors of `y` in `G` whose degree is strictly less than `q`. -/
private def lowDegreeNeighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℚ) (y : V) : Finset V :=
  (G.neighborFinset y).filter (fun w => (G.degree w : ℚ) < q)

/-- Charge sent from a high-degree vertex `y` (`q < deg y`) equally to each low-degree neighbor `x`
(`deg x < q`). -/
private def valChargeTransfer {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℚ) (y x : V) : ℚ :=
  if G.Adj y x ∧ q < (G.degree y : ℚ) ∧ (G.degree x : ℚ) < q then
    ((G.degree y : ℚ) - q) / ((lowDegreeNeighbors G q y).card : ℚ)
  else
    0

private lemma valChargeTransfer_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℚ) (y x : V) :
    0 ≤ valChargeTransfer G q y x := by
  unfold valChargeTransfer
  split_ifs with h
  · exact div_nonneg (by linarith [h.2.1]) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Pure-rational polynomial lower bound at a low-degree vertex `x` (`2 ≤ d < q`, `d < Δ`) with
minimum neighbor degree `yMin` (`Δ + 2 ≤ d + yMin`, `yMin ≤ Δ`). -/
private lemma low_vertex_discharging_algebra {Δ d yMin : ℕ} {q : ℚ}
    (hdTwo : 2 ≤ d) (hdLtQ : (d : ℚ) < q) (hSum : Δ + 2 ≤ d + yMin) (hyLe : yMin ≤ Δ)
    (hQd : ((2 * d - 1 : ℕ) : ℚ) * q ≤ ((d * (Δ + d - 1) : ℕ) : ℚ))
    (hQtwo : 3 * q ≤ 2 * ((Δ : ℚ) + 1)) :
    q ≤ (d : ℚ) +
      ((Δ + 1 - yMin : ℕ) : ℚ) * (((Δ : ℚ) - q) / ((d : ℚ) - 1)) +
      ((d + yMin - Δ - 1 : ℕ) : ℚ) *
        (if (yMin : ℚ) ≤ q then 0
         else min (((Δ : ℚ) - q) / ((d : ℚ) - 1))
                  (((yMin : ℚ) - q) / ((yMin : ℚ) + (d : ℚ) - (Δ : ℚ) - 1))) := by
  have hdPos : (0 : ℚ) < (d : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hdTwo
    linarith
  have hd_cast : ((2 * d - 1 : ℕ) : ℚ) = 2 * (d : ℚ) - 1 := by
    have : 1 ≤ 2 * d := by omega
    rw [Nat.cast_sub this]
    push_cast
    ring
  have hprod_cast : ((d * (Δ + d - 1) : ℕ) : ℚ) = (d : ℚ) * ((Δ : ℚ) + (d : ℚ) - 1) := by
    have : 1 ≤ Δ + d := by omega
    rw [Nat.cast_mul, Nat.cast_sub this]
    push_cast
    ring
  rw [hd_cast, hprod_cast] at hQd
  have hnDelta_cast : ((Δ + 1 - yMin : ℕ) : ℚ) = (Δ : ℚ) + 1 - (yMin : ℚ) := by
    have : yMin ≤ Δ + 1 := by omega
    rw [Nat.cast_sub this]
    push_cast
    ring
  have hnRest_cast : ((d + yMin - Δ - 1 : ℕ) : ℚ) = (d : ℚ) + (yMin : ℚ) - (Δ : ℚ) - 1 := by
    have hge : Δ + 1 ≤ d + yMin := by omega
    have heq : d + yMin - Δ - 1 = d + yMin - (Δ + 1) := by omega
    rw [heq, Nat.cast_sub hge]
    push_cast
    ring
  rw [hnDelta_cast, hnRest_cast]
  have hy_le_Q : (yMin : ℚ) ≤ (Δ : ℚ) := by exact_mod_cast hyLe
  have hsum_Q : (Δ : ℚ) + 2 ≤ (d : ℚ) + (yMin : ℚ) := by exact_mod_cast hSum
  split_ifs with hyq
  · rw [mul_zero, add_zero, ← sub_nonneg]
    have hmul : 0 ≤ (((d : ℚ) + ((Δ : ℚ) + 1 - (yMin : ℚ)) * (((Δ : ℚ) - q) / ((d : ℚ) - 1)) - q) *
        ((d : ℚ) - 1)) := by
      have hdiv : ((Δ : ℚ) + 1 - (yMin : ℚ)) * (((Δ : ℚ) - q) / ((d : ℚ) - 1)) * ((d : ℚ) - 1) =
          ((Δ : ℚ) + 1 - (yMin : ℚ)) * ((Δ : ℚ) - q) := by
        field_simp [ne_of_gt hdPos]
      have hexp : (((d : ℚ) + ((Δ : ℚ) + 1 - (yMin : ℚ)) * (((Δ : ℚ) - q) / ((d : ℚ) - 1)) - q) *
          ((d : ℚ) - 1)) =
          ((d : ℚ) - q) * ((d : ℚ) - 1) + ((Δ : ℚ) + 1 - (yMin : ℚ)) * ((Δ : ℚ) - q) := by
        linarith [hdiv]
      rw [hexp]
      set u : ℚ := q - (yMin : ℚ)
      set v : ℚ := q - (d : ℚ)
      set w : ℚ := (d : ℚ) + (yMin : ℚ) - (Δ : ℚ) - 2
      set z : ℚ := 2 * ((Δ : ℚ) + 1) - 3 * q
      have hu : 0 ≤ u := by linarith
      have hv : 0 ≤ v := by linarith
      have hw : 0 ≤ w := by linarith
      have hz : 0 ≤ z := by linarith
      have hid : ((d : ℚ) - q) * ((d : ℚ) - 1) + ((Δ : ℚ) + 1 - (yMin : ℚ)) * ((Δ : ℚ) - q) =
          2 * u ^ 2 + u * v + 3 * u * w + 3 * u * z + u + v * z + w ^ 2 + 2 * w * z + w +
            z ^ 2 + z := by
        dsimp only [u, v, w, z]
        ring
      rw [hid]
      positivity
    exact nonneg_of_mul_nonneg_left hmul hdPos
  · push Not at hyq
    have hden_pos : (0 : ℚ) < (yMin : ℚ) + (d : ℚ) - (Δ : ℚ) - 1 := by linarith
    by_cases hbranch :
        (((Δ : ℚ) - q) / ((d : ℚ) - 1)) ≤
          (((yMin : ℚ) - q) / ((yMin : ℚ) + (d : ℚ) - (Δ : ℚ) - 1))
    · rw [min_eq_left hbranch]
      have hcomb : (d : ℚ) + ((Δ : ℚ) + 1 - (yMin : ℚ)) * (((Δ : ℚ) - q) / ((d : ℚ) - 1)) +
          ((d : ℚ) + (yMin : ℚ) - (Δ : ℚ) - 1) * (((Δ : ℚ) - q) / ((d : ℚ) - 1)) =
          (d : ℚ) + (d : ℚ) * (((Δ : ℚ) - q) / ((d : ℚ) - 1)) := by
        ring
      rw [hcomb, ← sub_nonneg]
      have hmul :
          0 ≤ ((d : ℚ) + (d : ℚ) * (((Δ : ℚ) - q) / ((d : ℚ) - 1)) - q) * ((d : ℚ) - 1) := by
        have hdiv : (d : ℚ) * (((Δ : ℚ) - q) / ((d : ℚ) - 1)) * ((d : ℚ) - 1) =
            (d : ℚ) * ((Δ : ℚ) - q) := by
          field_simp [ne_of_gt hdPos]
        nlinarith [hdiv, hQd]
      exact nonneg_of_mul_nonneg_left hmul hdPos
    · push Not at hbranch
      rw [min_eq_right (le_of_lt hbranch)]
      have hcancel : ((d : ℚ) + (yMin : ℚ) - (Δ : ℚ) - 1) *
          (((yMin : ℚ) - q) / ((yMin : ℚ) + (d : ℚ) - (Δ : ℚ) - 1)) = (yMin : ℚ) - q := by
        have hne : (yMin : ℚ) + (d : ℚ) - (Δ : ℚ) - 1 ≠ 0 := ne_of_gt hden_pos
        field_simp [hne]
        ring
      rw [hcancel, ← sub_nonneg]
      have hcross : ((yMin : ℚ) - q) * ((d : ℚ) - 1) <
          ((Δ : ℚ) - q) * ((yMin : ℚ) + (d : ℚ) - (Δ : ℚ) - 1) := by
        have hm := mul_lt_mul_of_pos_right hbranch (mul_pos hdPos hden_pos)
        have hL : (((yMin : ℚ) - q) / ((yMin : ℚ) + (d : ℚ) - (Δ : ℚ) - 1)) *
            (((d : ℚ) - 1) * ((yMin : ℚ) + (d : ℚ) - (Δ : ℚ) - 1)) =
            ((yMin : ℚ) - q) * ((d : ℚ) - 1) := by
          field_simp [ne_of_gt hden_pos]
        have hR : (((Δ : ℚ) - q) / ((d : ℚ) - 1)) *
            (((d : ℚ) - 1) * ((yMin : ℚ) + (d : ℚ) - (Δ : ℚ) - 1)) =
            ((Δ : ℚ) - q) * ((yMin : ℚ) + (d : ℚ) - (Δ : ℚ) - 1) := by
          field_simp [ne_of_gt hdPos]
        linarith
      have hsl : 0 ≤ (d : ℚ) + q - (Δ : ℚ) - 1 := by
        have hdiff_fr : ((Δ : ℚ) - q) * ((yMin : ℚ) + (d : ℚ) - (Δ : ℚ) - 1) -
            ((yMin : ℚ) - q) * ((d : ℚ) - 1) =
            ((Δ : ℚ) - (yMin : ℚ)) * ((d : ℚ) + q - (Δ : ℚ) - 1) := by
          ring
        by_contra hneg
        push Not at hneg
        nlinarith [hcross, hdiff_fr, hy_le_Q]
      have hmul : 0 ≤ (((d : ℚ) + ((Δ : ℚ) + 1 - (yMin : ℚ)) * (((Δ : ℚ) - q) / ((d : ℚ) - 1)) +
          ((yMin : ℚ) - q) - q) * ((d : ℚ) - 1)) := by
        have hdiv : ((Δ : ℚ) + 1 - (yMin : ℚ)) * (((Δ : ℚ) - q) / ((d : ℚ) - 1)) * ((d : ℚ) - 1) =
            ((Δ : ℚ) + 1 - (yMin : ℚ)) * ((Δ : ℚ) - q) := by
          field_simp [ne_of_gt hdPos]
        have hexp : (((d : ℚ) + ((Δ : ℚ) + 1 - (yMin : ℚ)) * (((Δ : ℚ) - q) / ((d : ℚ) - 1)) +
            ((yMin : ℚ) - q) - q) * ((d : ℚ) - 1)) =
            ((d : ℚ) - q + (yMin : ℚ) - q) * ((d : ℚ) - 1) +
              ((Δ : ℚ) + 1 - (yMin : ℚ)) * ((Δ : ℚ) - q) := by
          linarith [hdiv]
        rw [hexp]
        set t : ℚ := (d : ℚ) + q - (Δ : ℚ) - 1
        set v : ℚ := q - (d : ℚ)
        set z : ℚ := 2 * ((Δ : ℚ) + 1) - 3 * q
        have hv : 0 ≤ v := by linarith
        have hz : 0 ≤ z := by linarith
        by_cases ht1 : 1 ≤ t
        · have hid1 : ((d : ℚ) - q + (yMin : ℚ) - q) * ((d : ℚ) - 1) +
              ((Δ : ℚ) + 1 - (yMin : ℚ)) * ((Δ : ℚ) - q) =
              ((yMin : ℚ) - q) * t + (t - 1) * t + (2 * t - 1) * z + v * z + z ^ 2 := by
            dsimp only [t, v, z]; ring
          rw [hid1]
          have h1 : 0 ≤ ((yMin : ℚ) - q) * t := mul_nonneg (by linarith) hsl
          have h2 : 0 ≤ (t - 1) * t := mul_nonneg (by linarith) hsl
          have h3 : 0 ≤ (2 * t - 1) * z := mul_nonneg (by linarith) hz
          have h4 : 0 ≤ v * z := mul_nonneg hv hz
          have h5 : 0 ≤ z ^ 2 := sq_nonneg z
          linarith
        · have hid2 : ((d : ℚ) - q + (yMin : ℚ) - q) * ((d : ℚ) - 1) +
              ((Δ : ℚ) + 1 - (yMin : ℚ)) * ((Δ : ℚ) - q) =
              ((yMin : ℚ) - ((Δ : ℚ) + 2 - (d : ℚ))) * t + ((d : ℚ) - 1) * z := by
            dsimp only [t, z]; ring
          rw [hid2]
          have h1 : 0 ≤ ((yMin : ℚ) - ((Δ : ℚ) + 2 - (d : ℚ))) * t :=
            mul_nonneg (by linarith) hsl
          have h2 : 0 ≤ ((d : ℚ) - 1) * z := mul_nonneg (le_of_lt hdPos) hz
          linarith
      exact nonneg_of_mul_nonneg_left hmul hdPos

/-- **Woodall's Rational Quadratic VAL Discharging Lower Bound**:
In any finite simple graph `G` satisfying Vizing's Adjacency Lemma at maximum degree `Δ ≥ 2`, if
`q : ℚ` satisfies `(2 d - 1) q ≤ d (Δ + d - 1)` for every integer `2 ≤ d ≤ Δ`, then
`q * |V| ≤ ∑ v, G.degree v`. -/
theorem val_average_degree_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ) (hval : SatisfiesVAL G Δ)
    {q : ℚ}
    (hq : ∀ d : ℕ, 2 ≤ d → d ≤ Δ → ((2 * d - 1 : ℕ) : ℚ) * q ≤ ((d * (Δ + d - 1) : ℕ) : ℚ)) :
    q * (Fintype.card V : ℚ) ≤ ∑ v : V, (G.degree v : ℚ) := by
  have hq_le_Delta : q ≤ (Δ : ℚ) := by
    have hAtMax := hq Δ hΔ le_rfl
    have hcLeft : ((2 * Δ - 1 : ℕ) : ℚ) = 2 * (Δ : ℚ) - 1 := by
      have : 1 ≤ 2 * Δ := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have hcRight : ((Δ * (Δ + Δ - 1) : ℕ) : ℚ) = (Δ : ℚ) * (2 * (Δ : ℚ) - 1) := by
      have : 1 ≤ Δ + Δ := by omega
      rw [Nat.cast_mul, Nat.cast_sub this]; push_cast; ring
    rw [hcLeft, hcRight] at hAtMax
    have hpos : (0 : ℚ) < 2 * (Δ : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (Δ : ℚ) := by exact_mod_cast hΔ
      linarith
    nlinarith
  have hq_two : 3 * q ≤ 2 * ((Δ : ℚ) + 1) := by
    have hAtTwo := hq 2 le_rfl hΔ
    have hcLeft : ((2 * 2 - 1 : ℕ) : ℚ) = 3 := by norm_num
    have hcRight : ((2 * (Δ + 2 - 1) : ℕ) : ℚ) = 2 * ((Δ : ℚ) + 1) := by
      have : Δ + 2 - 1 = Δ + 1 := by omega
      rw [this]; push_cast; ring
    rw [hcLeft, hcRight] at hAtTwo
    linarith
  let finalCharge : V → ℚ := fun x =>
    (G.degree x : ℚ) + (∑ y : V, valChargeTransfer G q y x) -
      (∑ w : V, valChargeTransfer G q x w)
  have hconserv : ∑ x : V, finalCharge x = ∑ x : V, (G.degree x : ℚ) := by
    dsimp only [finalCharge]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hswap : ∑ x : V, ∑ y : V, valChargeTransfer G q y x =
        ∑ x : V, ∑ w : V, valChargeTransfer G q x w :=
      Finset.sum_comm
    linarith
  have hpoint : ∀ x : V, q ≤ finalCharge x := by
    intro x
    dsimp only [finalCharge]
    by_cases hdeg_lt : (G.degree x : ℚ) < q
    · have hout_zero : ∑ w : V, valChargeTransfer G q x w = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        unfold valChargeTransfer
        split_ifs with h
        · linarith [h.2.1]
        · rfl
      rw [hout_zero, sub_zero]
      set d := G.degree x
      have hdTwo : 2 ≤ d := hval.two_le_degree x
      have hd_lt_Delta : d < Δ := by
        have : (d : ℚ) < (Δ : ℚ) := lt_of_lt_of_le hdeg_lt hq_le_Delta
        exact_mod_cast this
      have hnb_nonempty : (G.neighborFinset x).Nonempty := by
        rw [← Finset.card_pos, card_neighborFinset_eq_degree]
        omega
      obtain ⟨yMin, hyMin_mem, hyMin_le⟩ :=
        Finset.exists_min_image (G.neighborFinset x) (fun z => G.degree z) hnb_nonempty
      have hxyMin : G.Adj x yMin := (G.mem_neighborFinset x yMin).mp hyMin_mem
      have hSumMin : Δ + 2 ≤ d + G.degree yMin := hval.degree_add_degree_ge hxyMin
      have hyMin_le_Delta : G.degree yMin ≤ Δ := hval.degree_le yMin
      have htransfer_ge : ∀ y ∈ G.neighborFinset x, q < (G.degree y : ℚ) →
          (((G.degree y : ℚ) - q) / ((G.degree y : ℚ) + (d : ℚ) - (Δ : ℚ) - 1)) ≤
            valChargeTransfer G q y x := by
        intro y hy hqy
        have hyx : G.Adj y x := ((G.mem_neighborFinset x y).mp hy).symm
        have hx_low : x ∈ lowDegreeNeighbors G q y :=
          Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y x).mpr hyx, hdeg_lt⟩
        have hlow_pos : 1 ≤ (lowDegreeNeighbors G q y).card :=
          Finset.card_pos.mpr ⟨x, hx_low⟩
        let maxNb := ((G.neighborFinset y).erase x).filter (fun z => G.degree z = Δ)
        have hval_yx : Δ + 1 - d ≤ maxNb.card := hval.val_bound hyx
        have hdisj : Disjoint (lowDegreeNeighbors G q y) maxNb := by
          rw [Finset.disjoint_left]
          intro w hw_low hw_max
          have hw_lt : (G.degree w : ℚ) < q := (Finset.mem_filter.mp hw_low).2
          have hw_eq : G.degree w = Δ := (Finset.mem_filter.mp hw_max).2
          have : (Δ : ℚ) < q := by simpa [hw_eq] using hw_lt
          linarith
        have hunion_sub : lowDegreeNeighbors G q y ∪ maxNb ⊆ G.neighborFinset y :=
          Finset.union_subset (Finset.filter_subset _ _)
            (le_trans (Finset.filter_subset _ _) (Finset.erase_subset _ _))
        have hcard_sum : (lowDegreeNeighbors G q y).card + maxNb.card ≤ G.degree y := by
          rw [← Finset.card_union_of_disjoint hdisj, ← card_neighborFinset_eq_degree]
          exact Finset.card_le_card hunion_sub
        have hlow_ub : (lowDegreeNeighbors G q y).card ≤ G.degree y + d - Δ - 1 := by omega
        have hlow_pos_Q : (0 : ℚ) < ((lowDegreeNeighbors G q y).card : ℚ) := by
          exact_mod_cast hlow_pos
        have hub_Q : ((lowDegreeNeighbors G q y).card : ℚ) ≤
            (G.degree y : ℚ) + (d : ℚ) - (Δ : ℚ) - 1 := by
          have hge : Δ + 1 ≤ G.degree y + d := by omega
          have heq : G.degree y + d - Δ - 1 = G.degree y + d - (Δ + 1) := by omega
          have hle_Q :
              ((lowDegreeNeighbors G q y).card : ℚ) ≤ ((G.degree y + d - Δ - 1 : ℕ) : ℚ) := by
            exact_mod_cast hlow_ub
          rw [heq, Nat.cast_sub hge] at hle_Q
          push_cast at hle_Q
          linarith
        unfold valChargeTransfer
        have hcond : G.Adj y x ∧ q < (G.degree y : ℚ) ∧ (G.degree x : ℚ) < q :=
          ⟨hyx, hqy, hdeg_lt⟩
        rw [ite_true_eq hcond]
        exact div_le_div_of_nonneg_left (by linarith) hlow_pos_Q hub_Q
      have hmax_count : Δ + 1 - G.degree yMin ≤
          ((G.neighborFinset x).filter (fun z => G.degree z = Δ)).card := by
        by_cases hyMax : G.degree yMin = Δ
        · rw [hyMax]
          have hsub : G.neighborFinset x ⊆
              (G.neighborFinset x).filter (fun z => G.degree z = Δ) := by
            intro z hz
            have hge := hyMin_le z hz
            have hle := hval.degree_le z
            exact Finset.mem_filter.mpr ⟨hz, by omega⟩
          have hle := Finset.card_le_card hsub
          rw [card_neighborFinset_eq_degree] at hle
          omega
        · have hvb := hval.val_bound hxyMin
          have hsub : ((G.neighborFinset x).erase yMin).filter (fun z => G.degree z = Δ) ⊆
              (G.neighborFinset x).filter (fun z => G.degree z = Δ) :=
            Finset.filter_subset_filter _ (Finset.erase_subset _ _)
          exact le_trans hvb (Finset.card_le_card hsub)
      obtain ⟨A, hA_sub, hA_card⟩ :=
        Finset.exists_subset_card_eq hmax_count
      have hA_nb : A ⊆ G.neighborFinset x :=
        le_trans hA_sub (Finset.filter_subset _ _)
      let B := (G.neighborFinset x) \ A
      have hB_card : B.card = d + G.degree yMin - Δ - 1 := by
        have hsc := Finset.card_sdiff_of_subset hA_nb
        rw [card_neighborFinset_eq_degree, hA_card] at hsc
        change B.card = G.degree x - (Δ + 1 - G.degree yMin) at hsc
        omega
      have hsum_ge_nb : ∑ y ∈ G.neighborFinset x, valChargeTransfer G q y x ≤
          ∑ y : V, valChargeTransfer G q y x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun y _ _ => valChargeTransfer_nonneg G q y x)
      have hsplit_AB : ∑ y ∈ G.neighborFinset x, valChargeTransfer G q y x =
          (∑ y ∈ A, valChargeTransfer G q y x) + (∑ y ∈ B, valChargeTransfer G q y x) := by
        have hu : B ∪ A = G.neighborFinset x := Finset.sdiff_union_of_subset hA_nb
        rw [← hu, Finset.sum_union Finset.sdiff_disjoint, add_comm]
      have hsum_A : ((Δ + 1 - G.degree yMin : ℕ) : ℚ) * (((Δ : ℚ) - q) / ((d : ℚ) - 1)) ≤
          ∑ y ∈ A, valChargeTransfer G q y x := by
        rw [← hA_card, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun y hyA => ?_
        have hy_deg : G.degree y = Δ := (Finset.mem_filter.mp (hA_sub hyA)).2
        have hq_lt_y : q < (G.degree y : ℚ) := by
          rw [hy_deg]
          by_contra hge_q
          push Not at hge_q
          have hq_eq : q = (Δ : ℚ) := le_antisymm hq_le_Delta hge_q
          have hQd := hq d hdTwo (le_of_lt hd_lt_Delta)
          have hcLeft : ((2 * d - 1 : ℕ) : ℚ) = 2 * (d : ℚ) - 1 := by
            have : 1 ≤ 2 * d := by omega
            rw [Nat.cast_sub this]; push_cast; ring
          have hcRight : ((d * (Δ + d - 1) : ℕ) : ℚ) = (d : ℚ) * ((Δ : ℚ) + (d : ℚ) - 1) := by
            have : 1 ≤ Δ + d := by omega
            rw [Nat.cast_mul, Nat.cast_sub this]; push_cast; ring
          rw [hcLeft, hcRight, hq_eq] at hQd
          have hd_lt_Q : (d : ℚ) < (Δ : ℚ) := by exact_mod_cast hd_lt_Delta
          have hdTwo_Q : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hdTwo
          nlinarith
        have htr := htransfer_ge y (hA_nb hyA) hq_lt_y
        rw [hy_deg] at htr
        have hden_eq : (Δ : ℚ) + (d : ℚ) - (Δ : ℚ) - 1 = (d : ℚ) - 1 := by ring
        rwa [hden_eq] at htr
      let bFloor : ℚ :=
        if (G.degree yMin : ℚ) ≤ q then 0
        else min (((Δ : ℚ) - q) / ((d : ℚ) - 1))
                 (((G.degree yMin : ℚ) - q) / ((G.degree yMin : ℚ) + (d : ℚ) - (Δ : ℚ) - 1))
      have hsum_B : ((d + G.degree yMin - Δ - 1 : ℕ) : ℚ) * bFloor ≤
          ∑ y ∈ B, valChargeTransfer G q y x := by
        rw [← hB_card, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun y hyB => ?_
        dsimp only [bFloor]
        split_ifs with hyMin_q
        · exact valChargeTransfer_nonneg G q y x
        · push Not at hyMin_q
          have hy_nb : y ∈ G.neighborFinset x := (Finset.mem_sdiff.mp hyB).1
          have hyMin_le_y : G.degree yMin ≤ G.degree y := hyMin_le y hy_nb
          have hy_le_Delta : G.degree y ≤ Δ := hval.degree_le y
          have hyMin_le_y_Q : (G.degree yMin : ℚ) ≤ (G.degree y : ℚ) := by
            exact_mod_cast hyMin_le_y
          have hy_le_Delta_Q : (G.degree y : ℚ) ≤ (Δ : ℚ) := by
            exact_mod_cast hy_le_Delta
          have hqy : q < (G.degree y : ℚ) := lt_of_lt_of_le hyMin_q hyMin_le_y_Q
          have htr := htransfer_ge y hy_nb hqy
          refine le_trans ?_ htr
          have hdPos : (0 : ℚ) < (d : ℚ) - 1 := by
            have : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hdTwo
            linarith
          have hsum_Q : (Δ : ℚ) + 2 ≤ (d : ℚ) + (G.degree yMin : ℚ) := by
            exact_mod_cast hSumMin
          have hdenMin_pos : (0 : ℚ) < (G.degree yMin : ℚ) + (d : ℚ) - (Δ : ℚ) - 1 := by linarith
          have hdenY_pos : (0 : ℚ) < (G.degree y : ℚ) + (d : ℚ) - (Δ : ℚ) - 1 := by linarith
          by_cases hsign : 0 ≤ (d : ℚ) + q - (Δ : ℚ) - 1
          · refine le_trans (min_le_right _ _) ?_
            rw [div_le_div_iff₀ hdenMin_pos hdenY_pos]
            have hdiff : ((G.degree y : ℚ) - q) * ((G.degree yMin : ℚ) + (d : ℚ) - (Δ : ℚ) - 1) -
                ((G.degree yMin : ℚ) - q) * ((G.degree y : ℚ) + (d : ℚ) - (Δ : ℚ) - 1) =
                ((G.degree y : ℚ) - (G.degree yMin : ℚ)) * ((d : ℚ) + q - (Δ : ℚ) - 1) := by
              ring
            nlinarith
          · push Not at hsign
            refine le_trans (min_le_left _ _) ?_
            rw [div_le_div_iff₀ hdPos hdenY_pos]
            have hdiff : ((G.degree y : ℚ) - q) * ((d : ℚ) - 1) -
                ((Δ : ℚ) - q) * ((G.degree y : ℚ) + (d : ℚ) - (Δ : ℚ) - 1) =
                ((Δ : ℚ) - (G.degree y : ℚ)) * ((Δ : ℚ) + 1 - (d : ℚ) - q) := by
              ring
            nlinarith
      have halg := low_vertex_discharging_algebra hdTwo hdeg_lt hSumMin hyMin_le_Delta
        (hq d hdTwo (le_of_lt hd_lt_Delta)) hq_two
      linarith [hsum_ge_nb, hsplit_AB, hsum_A, hsum_B, halg]
    · push Not at hdeg_lt
      have hin_nonneg : 0 ≤ ∑ y : V, valChargeTransfer G q y x :=
        Finset.sum_nonneg fun y _ => valChargeTransfer_nonneg G q y x
      have hout_le : ∑ w : V, valChargeTransfer G q x w ≤ (G.degree x : ℚ) - q := by
        by_cases hgt : q < (G.degree x : ℚ)
        · by_cases hlow_empty : (lowDegreeNeighbors G q x).card = 0
          · have hzero : ∑ w : V, valChargeTransfer G q x w = 0 := by
              refine Finset.sum_eq_zero fun w _ => ?_
              unfold valChargeTransfer
              split_ifs with h
              · have hw_mem : w ∈ lowDegreeNeighbors G q x :=
                  Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x w).mpr h.1, h.2.2⟩
                have := Finset.card_pos.mpr ⟨w, hw_mem⟩
                omega
              · rfl
            linarith
          · have hsum_low : ∑ w : V, valChargeTransfer G q x w =
                ∑ w ∈ lowDegreeNeighbors G q x,
                  (((G.degree x : ℚ) - q) / ((lowDegreeNeighbors G q x).card : ℚ)) := by
              rw [← Finset.sum_subset (Finset.subset_univ (lowDegreeNeighbors G q x))]
              · refine Finset.sum_congr rfl fun w hw => ?_
                rcases Finset.mem_filter.mp hw with ⟨hxw, hwq⟩
                unfold valChargeTransfer
                have hcond : G.Adj x w ∧ q < (G.degree x : ℚ) ∧ (G.degree w : ℚ) < q :=
                  ⟨(G.mem_neighborFinset x w).mp hxw, hgt, hwq⟩
                exact ite_true_eq hcond _ _
              · intro w _ hwnot
                unfold valChargeTransfer
                split_ifs with h
                · exact False.elim (hwnot (Finset.mem_filter.mpr
                    ⟨(G.mem_neighborFinset x w).mpr h.1, h.2.2⟩))
                · rfl
            rw [hsum_low, Finset.sum_const, nsmul_eq_mul]
            have hne : ((lowDegreeNeighbors G q x).card : ℚ) ≠ 0 := by
              exact_mod_cast hlow_empty
            rw [mul_div_cancel₀ _ hne]
        · have hzero : ∑ w : V, valChargeTransfer G q x w = 0 := by
            refine Finset.sum_eq_zero fun w _ => ?_
            unfold valChargeTransfer
            split_ifs with h
            · exact False.elim (hgt h.2.1)
            · rfl
          linarith
      linarith
  calc q * (Fintype.card V : ℚ)
      = ∑ _x : V, q := by simp [mul_comm]
    _ ≤ ∑ x : V, finalCharge x := Finset.sum_le_sum fun x _ => hpoint x
    _ = ∑ x : V, (G.degree x : ℚ) := hconserv

/-- **Woodall's Rational Quadratic VAL Average-Degree Bound for Edge-`Δ`-Critical Graphs**:
every edge-`Δ`-critical simple graph `G` (`Δ ≥ 2`) satisfies `q * |V| ≤ ∑ v, G.degree v` for every
`q : ℚ` bounded by `min_{2 ≤ d ≤ Δ} d (Δ + d - 1) / (2 d - 1)`. -/
theorem edgeCritical_average_degree_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hcrit : IsEdgeCritical G Δ)
    {q : ℚ}
    (hq : ∀ d : ℕ, 2 ≤ d → d ≤ Δ → ((2 * d - 1 : ℕ) : ℚ) * q ≤ ((d * (Δ + d - 1) : ℕ) : ℚ)) :
    q * (Fintype.card V : ℚ) ≤ ∑ v : V, (G.degree v : ℚ) := by
  obtain ⟨u, hu⟩ := hcrit.exists_max_degree
  have hΔ : 2 ≤ Δ := by
    have := hcrit.two_le_degree u
    omega
  exact val_average_degree_lower_bound G hΔ hcrit.satisfiesVAL hq

/-- Every edge-`3`-critical simple graph has average degree at least `8 / 3`
(`8 |V| ≤ 3 ∑ v, deg v`). -/
theorem edgeCritical_deg_three_average_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcrit : IsEdgeCritical G 3) :
    8 * Fintype.card V ≤ 3 * ∑ v : V, G.degree v := by
  have hq := edgeCritical_average_degree_lower_bound hcrit (q := (8 : ℚ) / 3) (by
    intro d hdTwo hdThree
    have : d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl <;> norm_num)
  have hmul : (8 : ℚ) * (Fintype.card V : ℚ) ≤ 3 * (∑ v : V, (G.degree v : ℚ)) := by linarith
  exact_mod_cast hmul

/-- Every edge-`4`-critical simple graph has average degree at least `10 / 3`
(`10 |V| ≤ 3 ∑ v, deg v`). -/
theorem edgeCritical_deg_four_average_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcrit : IsEdgeCritical G 4) :
    10 * Fintype.card V ≤ 3 * ∑ v : V, G.degree v := by
  have hq := edgeCritical_average_degree_lower_bound hcrit (q := (10 : ℚ) / 3) (by
    intro d hdTwo hdFour
    have : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num)
  have hmul : (10 : ℚ) * (Fintype.card V : ℚ) ≤ 3 * (∑ v : V, (G.degree v : ℚ)) := by linarith
  exact_mod_cast hmul

end AverageDegreeDischarging

section SharpIndependenceThreshold

/-- `I` is an independent vertex subset in `G`. -/
def IsIndepFinset {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ I → v ∈ I → ¬ G.Adj u v

/-- By König's bipartite edge-coloring theorem (`TruthMines.Core.BipartiteListColoring`), any finite
simple graph whose vertex set partitions into two independent sets `I` and `V \ I` with maximum
degree at most `Δ` (`Δ ≥ 1`) is `Δ`-edge-colorable. -/
theorem bipartite_isEdgeColorable_of_indep_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 0 < Δ)
    (hdeg : ∀ u : V, G.degree u ≤ Δ) {I : Finset V}
    (hI : IsIndepFinset G I) (hY : IsIndepFinset G (Finset.univ \ I)) :
    IsEdgeColorable G Δ := by
  classical
  let Y : Finset V := Finset.univ \ I
  have hedge_split : ∀ e : G.edgeFinset,
      (∃ a : I, (a : V) ∈ (e : Sym2 V)) ∧ (∃ b : Y, (b : V) ∈ (e : Sym2 V)) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
      by_cases hu : u ∈ I
      · have hv_not : v ∉ I := fun hv => hI hu hv huv
        have hvY : v ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not⟩
        exact ⟨⟨⟨u, hu⟩, Sym2.mem_mk_left u v⟩, ⟨⟨v, hvY⟩, Sym2.mem_mk_right u v⟩⟩
      · have huY : u ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
        have hvI : v ∈ I := by
          by_contra hv_not
          have hvY : v ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not⟩
          exact hY huY hvY huv
        exact ⟨⟨⟨v, hvI⟩, Sym2.mem_mk_right u v⟩, ⟨⟨u, huY⟩, Sym2.mem_mk_left u v⟩⟩
  let src : G.edgeFinset → I := fun e => Classical.choose (hedge_split e).1
  let dst : G.edgeFinset → Y := fun e => Classical.choose (hedge_split e).2
  have hsrc_mem : ∀ e : G.edgeFinset, ((src e : I) : V) ∈ (e : Sym2 V) :=
    fun e => Classical.choose_spec (hedge_split e).1
  have hdst_mem : ∀ e : G.edgeFinset, ((dst e : Y) : V) ∈ (e : Sym2 V) :=
    fun e => Classical.choose_spec (hedge_split e).2
  have hedge_eq : ∀ e : G.edgeFinset, (e : Sym2 V) = s((src e : V), (dst e : V)) := by
    intro e
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp (hsrc_mem e)
    have hne_sd : ((src e : I) : V) ≠ ((dst e : Y) : V) := by
      intro hsame
      have hmemY : ((src e : I) : V) ∈ Y := hsame ▸ (dst e).2
      exact (Finset.mem_sdiff.mp hmemY).2 (src e).2
    have hdst_in : ((dst e : Y) : V) ∈ (s((src e : V), w) : Sym2 V) := hw ▸ hdst_mem e
    rcases Sym2.mem_iff.mp hdst_in with hLeft | hRight
    · exact False.elim (hne_sd hLeft.symm)
    · rw [hw, hRight]
  have hdegL : ∀ a : I, (Finset.univ.filter (fun e : G.edgeFinset => src e = a)).card ≤ Δ := by
    intro a
    have hinj : Set.InjOn (fun e : G.edgeFinset => ((dst e : Y) : V))
        (Finset.univ.filter (fun e : G.edgeFinset => src e = a)) := by
      intro eLeft heL eRight heR hdst_eq
      have hsrcL : src eLeft = a := (Finset.mem_filter.mp heL).2
      have hsrcR : src eRight = a := (Finset.mem_filter.mp heR).2
      apply Subtype.ext
      dsimp only at hdst_eq
      rw [hedge_eq eLeft, hedge_eq eRight, hsrcL, hsrcR, hdst_eq]
    have himg_sub : (Finset.univ.filter (fun e : G.edgeFinset => src e = a)).image
        (fun e : G.edgeFinset => ((dst e : Y) : V)) ⊆ G.neighborFinset (a : V) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨e, heF, rfl⟩
      have hsa : src e = a := (Finset.mem_filter.mp heF).2
      have hmem_edge : s((a : V), ((dst e : Y) : V)) ∈ G.edgeSet := by
        rw [← hsa, ← hedge_eq e]
        exact mem_edgeFinset.mp e.2
      exact (G.mem_neighborFinset (a : V) _).mpr (G.mem_edgeSet.mp hmem_edge)
    calc (Finset.univ.filter (fun e : G.edgeFinset => src e = a)).card
        = ((Finset.univ.filter (fun e : G.edgeFinset => src e = a)).image
            (fun e : G.edgeFinset => ((dst e : Y) : V))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (G.neighborFinset (a : V)).card := Finset.card_le_card himg_sub
      _ = G.degree (a : V) := by rw [card_neighborFinset_eq_degree]
      _ ≤ Δ := hdeg (a : V)
  have hdegR : ∀ b : Y, (Finset.univ.filter (fun e : G.edgeFinset => dst e = b)).card ≤ Δ := by
    intro b
    have hinj : Set.InjOn (fun e : G.edgeFinset => ((src e : I) : V))
        (Finset.univ.filter (fun e : G.edgeFinset => dst e = b)) := by
      intro eLeft heL eRight heR hsrc_eq
      have hdstL : dst eLeft = b := (Finset.mem_filter.mp heL).2
      have hdstR : dst eRight = b := (Finset.mem_filter.mp heR).2
      apply Subtype.ext
      dsimp only at hsrc_eq
      rw [hedge_eq eLeft, hedge_eq eRight, hdstL, hdstR, hsrc_eq]
    have himg_sub : (Finset.univ.filter (fun e : G.edgeFinset => dst e = b)).image
        (fun e : G.edgeFinset => ((src e : I) : V)) ⊆ G.neighborFinset (b : V) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨e, heF, rfl⟩
      have hdb : dst e = b := (Finset.mem_filter.mp heF).2
      have hmem_edge : s(((src e : I) : V), (b : V)) ∈ G.edgeSet := by
        rw [← hdb, ← hedge_eq e]
        exact mem_edgeFinset.mp e.2
      exact (G.mem_neighborFinset (b : V) _).mpr (G.mem_edgeSet.mp hmem_edge).symm
    calc (Finset.univ.filter (fun e : G.edgeFinset => dst e = b)).card
        = ((Finset.univ.filter (fun e : G.edgeFinset => dst e = b)).image
            (fun e : G.edgeFinset => ((src e : I) : V))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (G.neighborFinset (b : V)).card := Finset.card_le_card himg_sub
      _ = G.degree (b : V) := by rw [card_neighborFinset_eq_degree]
      _ ≤ Δ := hdeg (b : V)
  obtain ⟨rank, hrank⟩ := konig_bipartite_edge_coloring src dst Δ hdegL hdegR
  rw [isEdgeColorable_iff_edgeSetColoring G hΔ]
  let toFinsetEdge : G.edgeSet → G.edgeFinset := fun e => ⟨e.1, mem_edgeFinset.mpr e.2⟩
  refine ⟨fun e => rank (toFinsetEdge e), ?_⟩
  rintro eLeft eRight hne ⟨u, huL, huR⟩
  have hneF : toFinsetEdge eLeft ≠ toFinsetEdge eRight := by
    intro heq
    apply hne
    exact Subtype.ext (congrArg (fun x : G.edgeFinset => (x : Sym2 V)) heq)
  by_cases huI : u ∈ I
  · have hsrcL : src (toFinsetEdge eLeft) = ⟨u, huI⟩ := by
      have hu_in : u ∈ (s((src (toFinsetEdge eLeft) : V), (dst (toFinsetEdge eLeft) : V)) : Sym2 V) :=
        hedge_eq (toFinsetEdge eLeft) ▸ huL
      rcases Sym2.mem_iff.mp hu_in with hLeft | hRight
      · exact Subtype.ext hLeft.symm
      · exfalso
        have : u ∈ Y := hRight ▸ (dst (toFinsetEdge eLeft)).2
        exact (Finset.mem_sdiff.mp this).2 huI
    have hsrcR : src (toFinsetEdge eRight) = ⟨u, huI⟩ := by
      have hu_in : u ∈ (s((src (toFinsetEdge eRight) : V), (dst (toFinsetEdge eRight) : V)) : Sym2 V) :=
        hedge_eq (toFinsetEdge eRight) ▸ huR
      rcases Sym2.mem_iff.mp hu_in with hLeft | hRight
      · exact Subtype.ext hLeft.symm
      · exfalso
        have : u ∈ Y := hRight ▸ (dst (toFinsetEdge eRight)).2
        exact (Finset.mem_sdiff.mp this).2 huI
    exact (hrank hneF).1 (hsrcL.trans hsrcR.symm)
  · have huY : u ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huI⟩
    have hdstL : dst (toFinsetEdge eLeft) = ⟨u, huY⟩ := by
      have hu_in : u ∈ (s((src (toFinsetEdge eLeft) : V), (dst (toFinsetEdge eLeft) : V)) : Sym2 V) :=
        hedge_eq (toFinsetEdge eLeft) ▸ huL
      rcases Sym2.mem_iff.mp hu_in with hLeft | hRight
      · exfalso
        exact huI (hLeft ▸ (src (toFinsetEdge eLeft)).2)
      · exact Subtype.ext hRight.symm
    have hdstR : dst (toFinsetEdge eRight) = ⟨u, huY⟩ := by
      have hu_in : u ∈ (s((src (toFinsetEdge eRight) : V), (dst (toFinsetEdge eRight) : V)) : Sym2 V) :=
        hedge_eq (toFinsetEdge eRight) ▸ huR
      rcases Sym2.mem_iff.mp hu_in with hLeft | hRight
      · exfalso
        exact huI (hLeft ▸ (src (toFinsetEdge eRight)).2)
      · exact Subtype.ext hRight.symm
    exact (hrank hneF).2 (hdstL.trans hdstR.symm)

/-- In any edge-`Δ`-critical simple graph `G`, the complement `V \ I` of any independent set `I`
contains at least one internal edge. -/
theorem edgeCritical_exists_adj_in_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hcrit : IsEdgeCritical G Δ)
    {I : Finset V} (hI : IsIndepFinset G I) :
    ∃ yLeft ∈ Finset.univ \ I, ∃ yRight ∈ Finset.univ \ I, G.Adj yLeft yRight := by
  obtain ⟨u, hu⟩ := hcrit.exists_max_degree
  have hΔ : 0 < Δ := by
    have := hcrit.no_isolated u
    omega
  by_contra hnone
  push Not at hnone
  have hY : IsIndepFinset G (Finset.univ \ I) := fun a b ha hb => hnone a ha b hb
  exact hcrit.not_colorable (bipartite_isEdgeColorable_of_indep_compl G hΔ hcrit.degree_le hI hY)

/-- **VAL Harmonic-Degree Inequality on Independent Sets**:
In any simple graph `G` satisfying `SatisfiesVAL G Δ` (`2 ≤ Δ`) and any independent set `I`,
`∑_{x ∈ I, deg x < Δ} deg(x) / (deg(x) - 1) ≤ |V \ I|`. -/
theorem val_harmonic_indep_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hval : SatisfiesVAL G Δ)
    {I : Finset V} (hI : IsIndepFinset G I) :
    ∑ x ∈ I.filter (fun u => G.degree u < Δ),
      ((G.degree x : ℚ) / ((G.degree x : ℚ) - 1)) ≤ ((Finset.univ \ I).card : ℚ) := by
  set Ilt := I.filter (fun u => G.degree u < Δ)
  set Y := Finset.univ \ I
  have hnb_in_Y : ∀ x ∈ Ilt, G.neighborFinset x ⊆ Y := by
    intro x hx y hy
    have hxI : x ∈ I := (Finset.mem_filter.mp hx).1
    have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyI => hI hxI hyI hxy⟩
  have hdouble :
      ∑ x ∈ Ilt, ((G.degree x : ℚ) / ((G.degree x : ℚ) - 1)) =
        ∑ y ∈ Y, ∑ x ∈ Ilt.filter (fun u => G.Adj y u), (1 / ((G.degree x : ℚ) - 1)) := by
    calc ∑ x ∈ Ilt, ((G.degree x : ℚ) / ((G.degree x : ℚ) - 1))
        = ∑ x ∈ Ilt, ∑ _y ∈ G.neighborFinset x, (1 / ((G.degree x : ℚ) - 1)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one_div]
      _ = ∑ x ∈ Ilt, ∑ y ∈ Y, (if G.Adj y x then (1 / ((G.degree x : ℚ) - 1)) else 0) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext y
          simp only [Finset.mem_filter, G.mem_neighborFinset]
          exact ⟨fun hxy => ⟨hnb_in_Y x hx ((G.mem_neighborFinset x y).mpr hxy), hxy.symm⟩,
            fun h => h.2.symm⟩
      _ = ∑ y ∈ Y, ∑ x ∈ Ilt, (if G.Adj y x then (1 / ((G.degree x : ℚ) - 1)) else 0) :=
          Finset.sum_comm
      _ = ∑ y ∈ Y, ∑ x ∈ Ilt.filter (fun u => G.Adj y u), (1 / ((G.degree x : ℚ) - 1)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter]
  rw [hdouble]
  calc ∑ y ∈ Y, ∑ x ∈ Ilt.filter (fun u => G.Adj y u), (1 / ((G.degree x : ℚ) - 1))
      ≤ ∑ _y ∈ Y, (1 : ℚ) := by
        refine Finset.sum_le_sum fun y _ => ?_
        set Ny := Ilt.filter (fun u => G.Adj y u)
        by_cases hNy : Ny.Nonempty
        · obtain ⟨xMin, hxMin_mem, hxMin_le⟩ :=
            Finset.exists_min_image Ny (fun u => G.degree u) hNy
          have hyxMin : G.Adj y xMin := (Finset.mem_filter.mp hxMin_mem).2
          let maxNb := ((G.neighborFinset y).erase xMin).filter (fun z => G.degree z = Δ)
          have hvb : Δ + 1 - G.degree xMin ≤ maxNb.card := hval.val_bound hyxMin
          have hdisj : Disjoint Ny maxNb := by
            rw [Finset.disjoint_left]
            intro u huNy huMax
            have hlt : G.degree u < Δ := (Finset.mem_filter.mp (Finset.mem_filter.mp huNy).1).2
            have heq : G.degree u = Δ := (Finset.mem_filter.mp huMax).2
            omega
          have hunion : Ny ∪ maxNb ⊆ G.neighborFinset y := by
            refine Finset.union_subset ?_
              (le_trans (Finset.filter_subset _ _) (Finset.erase_subset _ _))
            intro u huNy
            exact (G.mem_neighborFinset y u).mpr (Finset.mem_filter.mp huNy).2
          have hcard_sum : Ny.card + maxNb.card ≤ G.degree y := by
            rw [← Finset.card_union_of_disjoint hdisj, ← card_neighborFinset_eq_degree]
            exact Finset.card_le_card hunion
          have hy_le_Delta : G.degree y ≤ Δ := hval.degree_le y
          have hNy_ub : Ny.card ≤ G.degree xMin - 1 := by omega
          have hxMin_two : 2 ≤ G.degree xMin := hval.two_le_degree xMin
          have hdMin_pos : (0 : ℚ) < (G.degree xMin : ℚ) - 1 := by
            have : (2 : ℚ) ≤ (G.degree xMin : ℚ) := by exact_mod_cast hxMin_two
            linarith
          calc ∑ x ∈ Ny, (1 / ((G.degree x : ℚ) - 1))
              ≤ ∑ _x ∈ Ny, (1 / ((G.degree xMin : ℚ) - 1)) := by
                refine Finset.sum_le_sum fun x hxNy => ?_
                have hle_deg : (G.degree xMin : ℚ) ≤ (G.degree x : ℚ) := by
                  exact_mod_cast hxMin_le x hxNy
                exact one_div_le_one_div_of_le hdMin_pos (by linarith)
            _ = (Ny.card : ℚ) / ((G.degree xMin : ℚ) - 1) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
            _ ≤ 1 := by
                rw [div_le_one hdMin_pos]
                have hcast : ((G.degree xMin - 1 : ℕ) : ℚ) = (G.degree xMin : ℚ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ G.degree xMin)]; push_cast; rfl
                rw [← hcast]
                exact_mod_cast hNy_ub
        · rw [Finset.not_nonempty_iff_eq_empty.mp hNy, Finset.sum_empty]
          norm_num
    _ = ((Finset.univ \ I).card : ℚ) := by simp [Y]

/-- Cross-edge vs. internal-edge degree sum inequality: if `I` is independent and `V \ I` contains
at least one internal edge, then `(∑ x ∈ I, G.degree x) + 2 ≤ Δ * |V \ I|`. -/
theorem indep_degree_sum_add_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ u : V, G.degree u ≤ Δ)
    {I : Finset V} (hI : IsIndepFinset G I)
    (hint : ∃ yLeft ∈ Finset.univ \ I, ∃ yRight ∈ Finset.univ \ I, G.Adj yLeft yRight) :
    (∑ x ∈ I, G.degree x) + 2 ≤ Δ * (Finset.univ \ I).card := by
  set Y := Finset.univ \ I
  obtain ⟨yL, hyL, yR, hyR, hyLR⟩ := hint
  have hyne : yL ≠ yR := hyLR.ne
  have hcross_eq : ∑ x ∈ I, G.degree x = ∑ y ∈ Y, ((G.neighborFinset y).filter (· ∈ I)).card := by
    calc ∑ x ∈ I, G.degree x
        = ∑ x ∈ I, ∑ y ∈ Y, (if G.Adj x y then 1 else 0) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
            ← card_neighborFinset_eq_degree]
          congr 1
          ext y
          simp only [Finset.mem_filter, G.mem_neighborFinset]
          exact ⟨fun hxy => ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyI => hI hx hyI hxy⟩, hxy⟩,
            fun h => h.2⟩
      _ = ∑ y ∈ Y, ∑ x ∈ I, (if G.Adj x y then 1 else 0) := Finset.sum_comm
      _ = ∑ y ∈ Y, ((G.neighborFinset y).filter (· ∈ I)).card := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          ext x
          simp only [Finset.mem_filter, G.mem_neighborFinset]
          exact ⟨fun ⟨hxI, hxy⟩ => ⟨hxy.symm, hxI⟩, fun ⟨hyx, hxI⟩ => ⟨hxI, hyx.symm⟩⟩
  have hpoint_Y : ∀ y ∈ Y,
      ((G.neighborFinset y).filter (· ∈ I)).card +
        (if y = yL ∨ y = yR then 1 else 0) ≤ Δ := by
    intro y _
    split_ifs with hhit
    · rcases hhit with rfl | rfl
      · have hnot : yR ∉ (G.neighborFinset y).filter (· ∈ I) := fun h =>
          (Finset.mem_sdiff.mp hyR).2 (Finset.mem_filter.mp h).2
        have hsub : insert yR ((G.neighborFinset y).filter (· ∈ I)) ⊆ G.neighborFinset y :=
          Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset y yR).mpr hyLR, Finset.filter_subset _ _⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot, card_neighborFinset_eq_degree] at hle
        exact le_trans hle (hdeg y)
      · have hnot : yL ∉ (G.neighborFinset y).filter (· ∈ I) := fun h =>
          (Finset.mem_sdiff.mp hyL).2 (Finset.mem_filter.mp h).2
        have hsub : insert yL ((G.neighborFinset y).filter (· ∈ I)) ⊆ G.neighborFinset y :=
          Finset.insert_subset_iff.mpr
            ⟨(G.mem_neighborFinset y yL).mpr hyLR.symm, Finset.filter_subset _ _⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot, card_neighborFinset_eq_degree] at hle
        exact le_trans hle (hdeg y)
    · rw [add_zero]
      calc ((G.neighborFinset y).filter (· ∈ I)).card
          ≤ (G.neighborFinset y).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = G.degree y := by rw [card_neighborFinset_eq_degree]
        _ ≤ Δ := hdeg y
  have htwo_sum : 2 ≤ ∑ y ∈ Y, (if y = yL ∨ y = yR then 1 else 0) := by
    have hpair_sub : ({yL, yR} : Finset V) ⊆ Y := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hyL
      · rw [Finset.mem_singleton.mp hz']; exact hyR
    calc 2 = ∑ y ∈ ({yL, yR} : Finset V), (if y = yL ∨ y = yR then 1 else 0) := by
          rw [Finset.sum_pair hyne]
          simp
      _ ≤ ∑ y ∈ Y, (if y = yL ∨ y = yR then 1 else 0) :=
          Finset.sum_le_sum_of_subset hpair_sub
  have hsum_all := Finset.sum_le_sum hpoint_Y
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum_all
  omega

/-- **Exact Fixed-`Δ` VAL Independence-Ratio Upper Bound**:
In any simple graph `G` satisfying `SatisfiesVAL G Δ` (`3 ≤ Δ`) and any independent set `I` whose
complement `V \ I` contains at least one internal edge, if `α ≥ 0` bounds
`(d - 1) (Δ - d) / (d Δ)` for all `2 ≤ d < Δ`, then `(2 + α) |I| < (1 + α) |V|`. -/
theorem indep_ratio_lt_of_satisfiesVAL_internal_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hval : SatisfiesVAL G Δ)
    {I : Finset V} (hI : IsIndepFinset G I)
    (hint : ∃ yLeft ∈ Finset.univ \ I, ∃ yRight ∈ Finset.univ \ I, G.Adj yLeft yRight)
    {α : ℚ} (hα_nonneg : 0 ≤ α)
    (hα : ∀ d : ℕ, 2 ≤ d → d < Δ → (((d - 1) * (Δ - d) : ℕ) : ℚ) ≤ α * ((d * Δ : ℕ) : ℚ)) :
    ((2 : ℚ) + α) * (I.card : ℚ) < ((1 : ℚ) + α) * (Fintype.card V : ℚ) := by
  set Y := Finset.univ \ I
  set Ilt := I.filter (fun u => G.degree u < Δ)
  set Imax := I \ Ilt
  have hI_split : Ilt.card + Imax.card = I.card := by
    have hsc := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun u => G.degree u < Δ) I)
    change Imax.card + Ilt.card = I.card at hsc
    omega
  have hV_split : Y.card + I.card = Fintype.card V := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simpa [Y] using this
  have hdeg_sum_eq : ∑ x ∈ I, G.degree x = (∑ x ∈ Ilt, G.degree x) + Δ * Imax.card := by
    have hu : Imax ∪ Ilt = I := Finset.sdiff_union_of_subset (Finset.filter_subset _ I)
    rw [← hu, Finset.sum_union Finset.sdiff_disjoint, add_comm]
    congr 1
    calc ∑ x ∈ Imax, G.degree x = ∑ _x ∈ Imax, Δ := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxI : x ∈ I := (Finset.mem_sdiff.mp hx).1
          have hnot_lt : ¬ G.degree x < Δ := fun hlt =>
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxI, hlt⟩)
          have hle := hval.degree_le x
          omega
      _ = Δ * Imax.card := by simp [Nat.mul_comm]
  have hcross : (∑ x ∈ Ilt, (G.degree x : ℚ)) + (Δ : ℚ) * (Imax.card : ℚ) + 2 ≤
      (Δ : ℚ) * (Y.card : ℚ) := by
    have hnat := indep_degree_sum_add_two_le G hval.degree_le hI hint
    rw [hdeg_sum_eq] at hnat
    exact_mod_cast hnat
  have hharm := val_harmonic_indep_sum_le G hval hI
  -- Pointwise: for every `x ∈ Ilt`, `(Δ - deg x : ℚ) ≤ α * Δ * (deg x / (deg x - 1))`.
  have hlt_weighted :
      ∑ x ∈ Ilt, ((Δ : ℚ) - (G.degree x : ℚ)) ≤
        α * (Δ : ℚ) * (∑ x ∈ Ilt, ((G.degree x : ℚ) / ((G.degree x : ℚ) - 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    set d := G.degree x
    have hdTwo : 2 ≤ d := hval.two_le_degree x
    have hdLt : d < Δ := (Finset.mem_filter.mp hx).2
    have hαd := hα d hdTwo hdLt
    have hcL : (((d - 1) * (Δ - d) : ℕ) : ℚ) = ((d : ℚ) - 1) * ((Δ : ℚ) - (d : ℚ)) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (le_of_lt hdLt)]
      push_cast; rfl
    have hcR : ((d * Δ : ℕ) : ℚ) = (d : ℚ) * (Δ : ℚ) := by push_cast; rfl
    rw [hcL, hcR] at hαd
    have hd1_pos : (0 : ℚ) < (d : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hdTwo
      linarith
    have hdiv : α * (Δ : ℚ) * ((d : ℚ) / ((d : ℚ) - 1)) * ((d : ℚ) - 1) =
        α * ((d : ℚ) * (Δ : ℚ)) := by
      field_simp [ne_of_gt hd1_pos]
    have hmul_le : ((Δ : ℚ) - (d : ℚ)) * ((d : ℚ) - 1) ≤
        (α * (Δ : ℚ) * ((d : ℚ) / ((d : ℚ) - 1))) * ((d : ℚ) - 1) := by
      linarith
    exact le_of_mul_le_mul_right hmul_le hd1_pos
  have hlt_sum_expand : ∑ x ∈ Ilt, ((Δ : ℚ) - (G.degree x : ℚ)) =
      (Δ : ℚ) * (Ilt.card : ℚ) - ∑ x ∈ Ilt, (G.degree x : ℚ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hDelta_pos : (0 : ℚ) < (Δ : ℚ) := by
    have : (3 : ℚ) ≤ (Δ : ℚ) := by exact_mod_cast hΔ
    linarith
  have hαDelta_nonneg : 0 ≤ α * (Δ : ℚ) := mul_nonneg hα_nonneg (le_of_lt hDelta_pos)
  have hharm_scaled : α * (Δ : ℚ) * (∑ x ∈ Ilt, ((G.degree x : ℚ) / ((G.degree x : ℚ) - 1))) ≤
      α * (Δ : ℚ) * (Y.card : ℚ) :=
    mul_le_mul_of_nonneg_left hharm hαDelta_nonneg
  have hI_card_Q : (I.card : ℚ) = (Ilt.card : ℚ) + (Imax.card : ℚ) := by
    exact_mod_cast hI_split.symm
  have hV_card_Q : (Fintype.card V : ℚ) = (Y.card : ℚ) + (I.card : ℚ) := by
    exact_mod_cast hV_split.symm
  -- Combine `hcross` and `hlt_weighted` + `hharm_scaled`:
  -- `Δ * (Ilt + Imax) + 2 ≤ (1 + α) * Δ * Y`, hence `I + 2/Δ ≤ (1 + α) * Y`, i.e. `I < (1 + α) * Y`.
  have hDelta_I_lt : (Δ : ℚ) * (I.card : ℚ) < ((1 : ℚ) + α) * ((Δ : ℚ) * (Y.card : ℚ)) := by
    nlinarith [hcross, hlt_weighted, hlt_sum_expand, hharm_scaled, hI_card_Q]
  have hI_lt_Y : (I.card : ℚ) < ((1 : ℚ) + α) * (Y.card : ℚ) := by
    have hmul : (I.card : ℚ) * (Δ : ℚ) < (((1 : ℚ) + α) * (Y.card : ℚ)) * (Δ : ℚ) := by
      linarith
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hDelta_pos)
  nlinarith [hI_lt_Y, hV_card_Q, hα_nonneg]

/-- **Sharp Fixed-`Δ` Independence-Ratio Bound for Edge-`Δ`-Critical Simple Graphs**:
In every edge-`Δ`-critical simple graph `G` (`3 ≤ Δ`) and every independent set `I`,
`(2 + α) |I| < (1 + α) |V|` for `α = max_{2 ≤ d < Δ} (d - 1)(Δ - d) / (d Δ)`. -/
theorem edgeCritical_indep_ratio_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hcrit : IsEdgeCritical G Δ)
    {I : Finset V} (hI : IsIndepFinset G I)
    {α : ℚ} (hα_nonneg : 0 ≤ α)
    (hα : ∀ d : ℕ, 2 ≤ d → d < Δ → (((d - 1) * (Δ - d) : ℕ) : ℚ) ≤ α * ((d * Δ : ℕ) : ℚ)) :
    ((2 : ℚ) + α) * (I.card : ℚ) < ((1 : ℚ) + α) * (Fintype.card V : ℚ) :=
  indep_ratio_lt_of_satisfiesVAL_internal_edge G hΔ hcrit.satisfiesVAL hI
    (edgeCritical_exists_adj_in_compl hcrit hI) hα_nonneg hα

/-- **Brinkmann–Choudum–Grünewald–Steffen Bound (2000)**: every independent set `I` in an
edge-`Δ`-critical simple graph (`3 ≤ Δ`) satisfies `3 |I| < 2 |V|`. -/
theorem edgeCritical_three_mul_indep_lt_two_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hcrit : IsEdgeCritical G Δ)
    {I : Finset V} (hI : IsIndepFinset G I) :
    3 * I.card < 2 * Fintype.card V := by
  have hlt := edgeCritical_indep_ratio_lt hΔ hcrit hI (α := 1) (by norm_num) (by
    intro d hdTwo hdLt
    rw [one_mul]
    have hnat : (d - 1) * (Δ - d) ≤ d * Δ := by
      have : (d - 1) * (Δ - d) ≤ d * (Δ - d) := Nat.mul_le_mul_right _ (by omega)
      exact le_trans this (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast hnat)
  have hQ : (3 : ℚ) * (I.card : ℚ) < 2 * (Fintype.card V : ℚ) := by linarith
  exact_mod_cast hQ

/-- For `Δ = 3`, every independent set `I` in an edge-`3`-critical simple graph satisfies
`13 |I| < 7 |V|`. -/
theorem edgeCritical_deg_three_indep_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcrit : IsEdgeCritical G 3)
    {I : Finset V} (hI : IsIndepFinset G I) :
    13 * I.card < 7 * Fintype.card V := by
  have hlt := edgeCritical_indep_ratio_lt le_rfl hcrit hI (α := (1 : ℚ) / 6) (by norm_num) (by
    intro d hdTwo hdLt
    have : d = 2 := by omega
    subst this; norm_num)
  have hQ : (13 : ℚ) * (I.card : ℚ) < 7 * (Fintype.card V : ℚ) := by linarith
  exact_mod_cast hQ

/-- For `Δ = 4`, every independent set `I` in an edge-`4`-critical simple graph satisfies
`9 |I| < 5 |V|`. -/
theorem edgeCritical_deg_four_indep_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcrit : IsEdgeCritical G 4)
    {I : Finset V} (hI : IsIndepFinset G I) :
    9 * I.card < 5 * Fintype.card V := by
  have hlt := edgeCritical_indep_ratio_lt (by omega) hcrit hI (α := (1 : ℚ) / 4) (by norm_num) (by
    intro d hdTwo hdLt
    have : d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl <;> norm_num)
  have hQ : (9 : ℚ) * (I.card : ℚ) < 5 * (Fintype.card V : ℚ) := by linarith
  exact_mod_cast hQ

/-- For all `3 ≤ Δ ≤ 12`, Vizing's Adjacency Lemma alone implies Woodall's `5 |I| < 3 |V|`
(`α(G) / |V(G)| < 3 / 5`) bound! -/
theorem edgeCritical_le_twelve_five_mul_indep_lt_three_mul_card
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ_lo : 3 ≤ Δ) (hΔ_hi : Δ ≤ 12)
    (hcrit : IsEdgeCritical G Δ) {I : Finset V} (hI : IsIndepFinset G I) :
    5 * I.card < 3 * Fintype.card V := by
  have hlt := edgeCritical_indep_ratio_lt hΔ_lo hcrit hI (α := (1 : ℚ) / 2) (by norm_num) (by
    intro d hdTwo hdLt
    -- `2 * (d - 1) * (Δ - d) ≤ d * Δ` for all `2 ≤ d < Δ ≤ 12` because `(d - 3) * (d - 4) ≥ 0` on integers!
    have hnat : 2 * ((d - 1) * (Δ - d)) ≤ d * Δ := by
      have hd_cases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by
        omega
      rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hQ : (2 : ℚ) * (((d - 1) * (Δ - d) : ℕ) : ℚ) ≤ ((d * Δ : ℕ) : ℚ) := by
      exact_mod_cast hnat
    linarith)
  have hQ : (5 : ℚ) * (I.card : ℚ) < 3 * (Fintype.card V : ℚ) := by linarith
  exact_mod_cast hQ

end SharpIndependenceThreshold

section WoodallAverageDegreeObstruction

/-- Cyclic successor on `Fin n` (`n ≥ 2`), with no fixed points (`cyclicNext i ≠ i`). -/
private def cyclicNext {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

private lemma cyclicNext_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    cyclicNext hn i ≠ i := by
  unfold cyclicNext
  split_ifs with h <;> intro heq
  · have := congrArg Fin.val heq; dsimp at this; omega
  · have := congrArg Fin.val heq; dsimp at this; omega

/-- Cyclic predecessor on `Fin n` (`n ≥ 2`), inverse to `cyclicNext`. -/
private def cyclicPrev {n : ℕ} (hn : 2 ≤ n) (j : Fin n) : Fin n :=
  if h : 0 < j.val then ⟨j.val - 1, by omega⟩ else ⟨n - 1, by omega⟩

private lemma cyclicPrev_ne_self {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    cyclicPrev hn j ≠ j := by
  unfold cyclicPrev
  split_ifs with h <;> intro heq
  · have := congrArg Fin.val heq; dsimp at this; omega
  · have := congrArg Fin.val heq; dsimp at this; omega

private lemma cyclicNext_eq_iff {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    cyclicNext hn i = j ↔ i = cyclicPrev hn j := by
  unfold cyclicNext cyclicPrev
  split_ifs with h1 h2 h2 <;> constructor <;> intro heq <;> apply Fin.ext
  · have := congrArg Fin.val heq; dsimp at this ⊢; omega
  · have := congrArg Fin.val heq; dsimp at this ⊢; omega
  · have := congrArg Fin.val heq; dsimp at this; omega
  · have := congrArg Fin.val heq; dsimp at this; omega
  · have := congrArg Fin.val heq; dsimp at this; omega
  · have := congrArg Fin.val heq; dsimp at this; omega
  · have := congrArg Fin.val heq; dsimp at this ⊢; omega
  · have := congrArg Fin.val heq; dsimp at this ⊢; omega

/-- Vertex type of Woodall's `2 (Δ + 2) / 3` VAL barrier graph: `m (Δ - 1)` left vertices of degree
`4` and `2 m (Δ - 1)` right vertices of degree `Δ`, totaling `3 m (Δ - 1)` vertices. -/
abbrev WoodallBarrierVert (Δ m : ℕ) : Type :=
  (Fin m × Fin (Δ - 1)) ⊕ (Fin m × Bool × Fin (Δ - 1))

/-- **Woodall's `2 (Δ + 2) / 3` VAL Barrier Graph** (`4 ≤ Δ`):
Each left vertex `(s, i)` is adjacent to the four right vertices `(s, b, i)` and
`(s, b, cyclicNext i)` (`b ∈ {false, true}`), while each right layer `{s} × {b} × Fin (Δ - 1)` forms
a clique `K_{Δ - 1}` (`deg = 2 + (Δ - 2) = Δ`). -/
private lemma woodall_two_le {Δ : ℕ} (hΔ : 4 ≤ Δ) : 2 ≤ Δ - 1 := by omega

def woodallBarrierGraph (Δ m : ℕ) (hΔ : 4 ≤ Δ) :
    SimpleGraph (WoodallBarrierVert Δ m) where
  Adj u v :=
    let hn := woodall_two_le hΔ
    match u, v with
    | Sum.inl (s₁, i), Sum.inr (s₂, _, j) =>
        s₁ = s₂ ∧ (j = i ∨ j = cyclicNext hn i)
    | Sum.inr (s₂, _, j), Sum.inl (s₁, i) =>
        s₁ = s₂ ∧ (j = i ∨ j = cyclicNext hn i)
    | Sum.inr (s₁, b₁, j₁), Sum.inr (s₂, b₂, j₂) =>
        s₁ = s₂ ∧ b₁ = b₂ ∧ j₁ ≠ j₂
    | Sum.inl _, Sum.inl _ => False
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl _ => exact h
    | inr _ => exact h.2.2 rfl⟩

instance instDecidableRelWoodallBarrierAdj (Δ m : ℕ) (hΔ : 4 ≤ Δ) :
    DecidableRel (woodallBarrierGraph Δ m hΔ).Adj := by
  intro u v
  cases u <;> cases v <;> dsimp [woodallBarrierGraph] <;> infer_instance

lemma woodallBarrierGraph_degree_inl {Δ m : ℕ} (hΔ : 4 ≤ Δ) (p : Fin m × Fin (Δ - 1)) :
    (woodallBarrierGraph Δ m hΔ).degree (Sum.inl p) = 4 := by
  rcases p with ⟨s, i⟩
  let hn := woodall_two_le hΔ
  have hnext : cyclicNext hn i ≠ i := cyclicNext_ne_self hn i
  rw [← card_neighborFinset_eq_degree]
  have heq : (woodallBarrierGraph Δ m hΔ).neighborFinset (Sum.inl (s, i)) =
      {Sum.inr (s, false, i), Sum.inr (s, false, cyclicNext hn i),
       Sum.inr (s, true, i), Sum.inr (s, true, cyclicNext hn i)} := by
    ext v
    rw [(woodallBarrierGraph Δ m hΔ).mem_neighborFinset]
    cases v with
    | inl q => simp [woodallBarrierGraph]
    | inr q =>
      rcases q with ⟨s₂, b, j⟩
      cases b <;>
        (simp only [woodallBarrierGraph, Finset.mem_insert, Finset.mem_singleton,
          Sum.inr.injEq, Prod.mk.injEq]; tauto)
  rw [heq]
  have h1 : Sum.inr (s, false, i) ∉
      ({Sum.inr (s, false, cyclicNext hn i), Sum.inr (s, true, i),
        Sum.inr (s, true, cyclicNext hn i)} : Finset (WoodallBarrierVert Δ m)) := by
    simp [hnext.symm]
  have h2 : Sum.inr (s, false, cyclicNext hn i) ∉
      ({Sum.inr (s, true, i), Sum.inr (s, true, cyclicNext hn i)} :
        Finset (WoodallBarrierVert Δ m)) := by
    simp
  have h3 : Sum.inr (s, true, i) ∉
      ({Sum.inr (s, true, cyclicNext hn i)} : Finset (WoodallBarrierVert Δ m)) := by
    simp [hnext.symm]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

lemma woodallBarrierGraph_degree_inr {Δ m : ℕ} (hΔ : 4 ≤ Δ)
    (q : Fin m × Bool × Fin (Δ - 1)) :
    (woodallBarrierGraph Δ m hΔ).degree (Sum.inr q) = Δ := by
  rcases q with ⟨s, b, j⟩
  let hn := woodall_two_le hΔ
  have hprev : cyclicPrev hn j ≠ j := cyclicPrev_ne_self hn j
  rw [← card_neighborFinset_eq_degree]
  let leftNb : Finset (WoodallBarrierVert Δ m) :=
    {Sum.inl (s, j), Sum.inl (s, cyclicPrev hn j)}
  let rightNb : Finset (WoodallBarrierVert Δ m) :=
    (Finset.univ.erase j).image (fun j' : Fin (Δ - 1) => Sum.inr (s, b, j'))
  have heq : (woodallBarrierGraph Δ m hΔ).neighborFinset (Sum.inr (s, b, j)) =
      leftNb ∪ rightNb := by
    ext v
    rw [(woodallBarrierGraph Δ m hΔ).mem_neighborFinset, Finset.mem_union]
    cases v with
    | inl p =>
      rcases p with ⟨s₁, i⟩
      have hnotR : (Sum.inl (s₁, i) : WoodallBarrierVert Δ m) ∉ rightNb := by
        simp [rightNb]
      simp only [hnotR, or_false, leftNb, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, Prod.mk.injEq, woodallBarrierGraph]
      have hiff : (j = i ∨ j = cyclicNext hn i) ↔ (i = j ∨ i = cyclicPrev hn j) := by
        rw [eq_comm (a := j) (b := i), eq_comm (a := j), cyclicNext_eq_iff hn i j]
      rw [hiff]
      tauto
    | inr p =>
      rcases p with ⟨s₂, b₂, j₂⟩
      have hnotL : (Sum.inr (s₂, b₂, j₂) : WoodallBarrierVert Δ m) ∉ leftNb := by
        simp [leftNb]
      simp only [hnotL, false_or, rightNb, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true, Sum.inr.injEq, Prod.mk.injEq, woodallBarrierGraph]
      constructor
      · rintro ⟨rfl, rfl, hjne⟩
        exact ⟨j₂, hjne.symm, rfl, rfl, rfl⟩
      · rintro ⟨j', hjne, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, hjne.symm⟩
  have hdisj : Disjoint leftNb rightNb := by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    rcases Finset.mem_image.mp hvR with ⟨j', _, hEq⟩
    rw [← hEq] at hvL
    simp [leftNb] at hvL
  have hcardL : leftNb.card = 2 := by
    dsimp [leftNb]
    rw [Finset.card_pair]
    intro h
    exact hprev (Prod.mk.inj (Sum.inl.inj h)).2.symm
  have hcardR : rightNb.card = Δ - 2 := by
    dsimp [rightNb]
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  rw [heq, Finset.card_union_of_disjoint hdisj, hcardL, hcardR]
  omega

/-- **Woodall's Barrier Graph Satisfies Vizing's Adjacency Lemma**: for every `4 ≤ Δ` and `m : ℕ`,
`woodallBarrierGraph Δ m hΔ` satisfies `SatisfiesVAL` at maximum degree `Δ`. -/
theorem woodallBarrierGraph_satisfiesVAL (Δ m : ℕ) (hΔ : 4 ≤ Δ) :
    SatisfiesVAL (woodallBarrierGraph Δ m hΔ) Δ where
  no_isolated := fun u => by
    cases u with
    | inl p => rw [woodallBarrierGraph_degree_inl]; omega
    | inr q => rw [woodallBarrierGraph_degree_inr]; omega
  degree_le := fun u => by
    cases u with
    | inl p => rw [woodallBarrierGraph_degree_inl]; omega
    | inr q => rw [woodallBarrierGraph_degree_inr]
  val_bound := fun x y hxy => by
    set G := woodallBarrierGraph Δ m hΔ
    cases x with
    | inl p =>
      cases y with
      | inl q => exact False.elim hxy
      | inr q =>
        -- `x ∈ L` (`deg = 4`, all `4` neighbors in `R` have degree `Δ`), `y ∈ R` (`deg = Δ`):
        -- RHS `= Δ + 1 - Δ = 1`, LHS `= 3 ≥ 1`.
        have hy_deg : G.degree (Sum.inr q) = Δ := woodallBarrierGraph_degree_inr hΔ q
        have hall_max : ((G.neighborFinset (Sum.inl p)).erase (Sum.inr q)).filter
            (fun z => G.degree z = Δ) = (G.neighborFinset (Sum.inl p)).erase (Sum.inr q) := by
          rw [Finset.filter_eq_self]
          intro z hz
          have hadj : G.Adj (Sum.inl p) z :=
            (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hz)
          cases z with
          | inl r => exact False.elim hadj
          | inr r => exact woodallBarrierGraph_degree_inr hΔ r
        rw [hy_deg, hall_max,
          Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hxy),
          card_neighborFinset_eq_degree, woodallBarrierGraph_degree_inl]
        omega
    | inr q =>
      rcases q with ⟨s, b, j⟩
      let rightNb : Finset (WoodallBarrierVert Δ m) :=
        (Finset.univ.erase j).image (fun j' : Fin (Δ - 1) => Sum.inr (s, b, j'))
      have hcardR : rightNb.card = Δ - 2 := by
        dsimp [rightNb]
        rw [Finset.card_image_of_injective _
            (fun u v h => (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2),
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        omega
      have hR_sub_max : rightNb ⊆
          (G.neighborFinset (Sum.inr (s, b, j))).filter (fun z => G.degree z = Δ) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨j', hj', rfl⟩
        have hjne : j' ≠ j := (Finset.mem_erase.mp hj').1
        refine Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_,
          woodallBarrierGraph_degree_inr hΔ (s, b, j')⟩
        exact ⟨rfl, rfl, hjne.symm⟩
      cases y with
      | inl p =>
        -- `x ∈ R`, `y ∈ L` (`deg y = 4`): RHS `= Δ + 1 - 4 = Δ - 3`, while `rightNb` (`Δ - 2`
        -- vertices, none equal to `Sum.inl p`) lies in the erased max-degree neighbor finset!
        have hy_deg : G.degree (Sum.inl p) = 4 := woodallBarrierGraph_degree_inl hΔ p
        have hsub : rightNb ⊆
            ((G.neighborFinset (Sum.inr (s, b, j))).erase (Sum.inl p)).filter
              (fun z => G.degree z = Δ) := by
          intro z hz
          have hmem := hR_sub_max hz
          rcases Finset.mem_image.mp hz with ⟨j', _, rfl⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨by simp, (Finset.mem_filter.mp hmem).1⟩,
              (Finset.mem_filter.mp hmem).2⟩
        have hle := Finset.card_le_card hsub
        change Δ + 1 - G.degree (Sum.inl p) ≤
          (((G.neighborFinset (Sum.inr (s, b, j))).erase (Sum.inl p)).filter
            (fun z => G.degree z = Δ)).card
        rw [hy_deg]
        rw [hcardR] at hle
        omega
      | inr q₂ =>
        -- `x ∈ R`, `y ∈ R` (`deg y = Δ`): RHS `= 1`, while `rightNb.erase y` has size `≥ Δ - 3 ≥ 1`!
        have hy_deg : G.degree (Sum.inr q₂) = Δ := woodallBarrierGraph_degree_inr hΔ q₂
        have hsub : rightNb.erase (Sum.inr q₂) ⊆
            ((G.neighborFinset (Sum.inr (s, b, j))).erase (Sum.inr q₂)).filter
              (fun z => G.degree z = Δ) := by
          intro z hz
          rcases Finset.mem_erase.mp hz with ⟨hne, hzR⟩
          have hmem := hR_sub_max hzR
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩,
              (Finset.mem_filter.mp hmem).2⟩
        have hle := Finset.card_le_card hsub
        have herase_ge : rightNb.card - 1 ≤ (rightNb.erase (Sum.inr q₂)).card :=
          Finset.pred_card_le_card_erase
        change Δ + 1 - G.degree (Sum.inr q₂) ≤
          (((G.neighborFinset (Sum.inr (s, b, j))).erase (Sum.inr q₂)).filter
            (fun z => G.degree z = Δ)).card
        rw [hcardR] at herase_ge
        rw [hy_deg]
        have : 1 ≤ Δ - 2 - 1 := by omega
        omega

theorem woodallBarrierGraph_card (Δ m : ℕ) :
    Fintype.card (WoodallBarrierVert Δ m) = 3 * m * (Δ - 1) := by
  simp only [WoodallBarrierVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring

theorem woodallBarrierGraph_sum_degree (Δ m : ℕ) (hΔ : 4 ≤ Δ) :
    ∑ v : WoodallBarrierVert Δ m, (woodallBarrierGraph Δ m hΔ).degree v =
      2 * (Δ + 2) * m * (Δ - 1) := by
  rw [Fintype.sum_sum_type]
  simp_rw [woodallBarrierGraph_degree_inl, woodallBarrierGraph_degree_inr]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, smul_eq_mul]
  ring

/-- **Machine-Checked Woodall VAL Obstruction to Vizing's Average Degree Conjecture**:
For every maximum degree `Δ ≥ 7` and every scale `m ≥ 1`, `woodallBarrierGraph Δ m` has maximum
degree `Δ`, order `3 m (Δ - 1)`, satisfies Vizing's Adjacency Lemma on every edge, attains exact
average degree `2 (Δ + 2) / 3`, and **strictly violates** Vizing's Average Degree Conjecture
`∑ v, deg v ≥ (Δ - 1) |V| + 3` (`2 |E| < (Δ - 1) |V| + 3`). -/
theorem woodallBarrierGraph_violates_vizing_average_degree
    {Δ m : ℕ} (hΔ : 7 ≤ Δ) (hm : 1 ≤ m) :
    let hΔFour : 4 ≤ Δ := by omega
    1 ≤ Fintype.card (WoodallBarrierVert Δ m) ∧
      SatisfiesVAL (woodallBarrierGraph Δ m hΔFour) Δ ∧
      3 * (∑ v : WoodallBarrierVert Δ m, (woodallBarrierGraph Δ m hΔFour).degree v) =
        2 * (Δ + 2) * Fintype.card (WoodallBarrierVert Δ m) ∧
      (∑ v : WoodallBarrierVert Δ m, (woodallBarrierGraph Δ m hΔFour).degree v) <
        (Δ - 1) * Fintype.card (WoodallBarrierVert Δ m) + 3 := by
  have hΔFour : 4 ≤ Δ := by omega
  refine ⟨by
      rw [woodallBarrierGraph_card]
      have hpos : 1 ≤ m * (Δ - 1) := Nat.mul_pos hm (by omega)
      calc 1 ≤ 3 * (m * (Δ - 1)) := by omega
        _ = 3 * m * (Δ - 1) := by ring,
    woodallBarrierGraph_satisfiesVAL Δ m hΔFour, ?_, ?_⟩
  · rw [woodallBarrierGraph_sum_degree Δ m hΔFour, woodallBarrierGraph_card Δ m]
    ring
  · rw [woodallBarrierGraph_sum_degree Δ m hΔFour, woodallBarrierGraph_card Δ m]
    -- Compare `2 * (Δ + 2) * m * (Δ - 1)` vs `(Δ - 1) * (3 * m * (Δ - 1)) + 3`:
    -- At `Δ ≥ 7`, `3 * (Δ - 1) ≥ 18` and `2 * (Δ + 2) ≤ 3 * (Δ - 1)` (`2Δ + 4 ≤ 3Δ - 3 ↔ 7 ≤ Δ`)!
    have hcoeff : 2 * (Δ + 2) ≤ 3 * (Δ - 1) := by omega
    have hprod : 2 * (Δ + 2) * m * (Δ - 1) ≤ (Δ - 1) * (3 * m * (Δ - 1)) := by
      calc 2 * (Δ + 2) * m * (Δ - 1)
          = (2 * (Δ + 2)) * (m * (Δ - 1)) := by ring
        _ ≤ (3 * (Δ - 1)) * (m * (Δ - 1)) := Nat.mul_le_mul_right _ hcoeff
        _ = (Δ - 1) * (3 * m * (Δ - 1)) := by ring
    omega

end WoodallAverageDegreeObstruction

section SharpIndependenceVALObstruction

/-- Vertex set of the non-bipartite `ρ(Δ)` VAL obstruction family (`3 ≤ Δ`, `2 ≤ d < Δ`):
left summand `I = I_low ⊕ I_high ⊕ I_tri` (independent set) and right summand `Y = Y_norm ⊕ Y_tri`
(containing `Δ` disjoint triangles inside `Y_tri`). -/
abbrev ValIndepLeft (Δ d m : ℕ) : Type :=
  (Fin m × Fin (d - 1) × Fin Δ) ⊕
    ((Fin m × Fin d × Fin (Δ - d + 1)) ⊕ (Fin 3 × Fin (Δ - 2)))

instance instDecidableEqValIndepLeft (Δ d m : ℕ) : DecidableEq (ValIndepLeft Δ d m) := by
  unfold ValIndepLeft; infer_instance

abbrev ValIndepRight (Δ d m : ℕ) : Type :=
  (Fin m × Fin d × Fin Δ) ⊕ (Fin 3 × Fin Δ)

instance instDecidableEqValIndepRight (Δ d m : ℕ) : DecidableEq (ValIndepRight Δ d m) := by
  unfold ValIndepRight; infer_instance

abbrev ValIndepBarrierVert (Δ d m : ℕ) : Type :=
  ValIndepLeft Δ d m ⊕ ValIndepRight Δ d m

instance instDecidableEqValIndepBarrierVert (Δ d m : ℕ) :
    DecidableEq (ValIndepBarrierVert Δ d m) := by
  unfold ValIndepBarrierVert; exact instDecidableEqSum

private def valIndepCrossAdj {Δ d m : ℕ}
    (u : ValIndepLeft Δ d m) (v : ValIndepRight Δ d m) : Prop :=
  match u, v with
  | Sum.inl (s₁, _, c₁), Sum.inl (s₂, _, c₂) => s₁ = s₂ ∧ c₁ = c₂
  | Sum.inr (Sum.inl (s₁, b₁, _)), Sum.inl (s₂, b₂, _) => s₁ = s₂ ∧ b₁ = b₂
  | Sum.inr (Sum.inr (t₁, _)), Sum.inr (t₂, _) => t₁ = t₂
  | _, _ => False

instance instDecidableValIndepCrossAdj (Δ d m : ℕ) (u : ValIndepLeft Δ d m)
    (v : ValIndepRight Δ d m) : Decidable (valIndepCrossAdj u v) := by
  cases u with
  | inl _ => cases v <;> dsimp [valIndepCrossAdj] <;> infer_instance
  | inr u' =>
    cases u' <;> cases v <;> dsimp [valIndepCrossAdj] <;> infer_instance

/-- **Sharp Non-Bipartite `ρ(Δ)` VAL Obstruction Graph**:
`I = Sum.inl '' univ` is independent (`deg = d` on `I_low`, `deg = Δ` on `I_high` and `I_tri`),
while `Y = Sum.inr '' univ` has `deg = Δ` everywhere and contains `Δ` disjoint triangles on
`Y_tri`. -/
def valIndepBarrierGraph (Δ d m : ℕ) : SimpleGraph (ValIndepBarrierVert Δ d m) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inr v => valIndepCrossAdj u v
    | Sum.inr v, Sum.inl u => valIndepCrossAdj u v
    | Sum.inr (Sum.inr (t₁, c₁)), Sum.inr (Sum.inr (t₂, c₂)) => t₁ ≠ t₂ ∧ c₁ = c₂
    | _, _ => False
  symm := ⟨fun x y h => by
    cases x with
    | inl u =>
      cases y with
      | inl _ => exact h
      | inr v => exact h
    | inr v =>
      cases y with
      | inl u => exact h
      | inr w =>
        cases v <;> cases w
        · exact h
        · exact h
        · exact h
        · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl _ => exact h
    | inr v =>
      cases v with
      | inl _ => exact h
      | inr _ => exact h.1 rfl⟩

instance instDecidableRelValIndepBarrierAdj (Δ d m : ℕ) :
    DecidableRel (valIndepBarrierGraph Δ d m).Adj := by
  intro x y
  cases x with
  | inl u =>
    cases y with
    | inl _ => exact isFalse id
    | inr v => dsimp [valIndepBarrierGraph]; infer_instance
  | inr v =>
    cases y with
    | inl u => dsimp [valIndepBarrierGraph]; infer_instance
    | inr w =>
      cases v <;> cases w <;> dsimp [valIndepBarrierGraph] <;> infer_instance

/-- The distinguished independent set `I = Sum.inl '' univ` of `valIndepBarrierGraph`. -/
def valIndepBarrierSet (Δ d m : ℕ) : Finset (ValIndepBarrierVert Δ d m) :=
  Finset.univ.image Sum.inl

lemma valIndepBarrierSet_isIndep (Δ d m : ℕ) :
    IsIndepFinset (valIndepBarrierGraph Δ d m) (valIndepBarrierSet Δ d m) := by
  intro x y hx hy
  rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
  simp [valIndepBarrierGraph]

/-- `V \ valIndepBarrierSet` contains an explicit triangle `K_3` (hence `valIndepBarrierGraph` is
non-bipartite and has internal edges in `V \ I`). -/
theorem valIndepBarrierGraph_has_triangle_in_compl {Δ d m : ℕ} (hΔ : 3 ≤ Δ) :
    let cZero : Fin Δ := ⟨0, by omega⟩
    let vA : ValIndepBarrierVert Δ d m := Sum.inr (Sum.inr (⟨0, by decide⟩, cZero))
    let vB : ValIndepBarrierVert Δ d m := Sum.inr (Sum.inr (⟨1, by decide⟩, cZero))
    let vC : ValIndepBarrierVert Δ d m := Sum.inr (Sum.inr (⟨2, by decide⟩, cZero))
    vA ∈ Finset.univ \ valIndepBarrierSet Δ d m ∧
      vB ∈ Finset.univ \ valIndepBarrierSet Δ d m ∧
      vC ∈ Finset.univ \ valIndepBarrierSet Δ d m ∧
      (valIndepBarrierGraph Δ d m).Adj vA vB ∧
      (valIndepBarrierGraph Δ d m).Adj vB vC ∧
      (valIndepBarrierGraph Δ d m).Adj vA vC := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [valIndepBarrierSet]
  · simp [valIndepBarrierSet]
  · simp [valIndepBarrierSet]
  · simp [valIndepBarrierGraph]
  · simp [valIndepBarrierGraph]
  · simp [valIndepBarrierGraph]

lemma valIndepBarrierGraph_degree_low {Δ d m : ℕ}
    (p : Fin m × Fin (d - 1) × Fin Δ) :
    (valIndepBarrierGraph Δ d m).degree (Sum.inl (Sum.inl p)) = d := by
  rcases p with ⟨s, a, c⟩
  rw [← card_neighborFinset_eq_degree]
  have heq : (valIndepBarrierGraph Δ d m).neighborFinset (Sum.inl (Sum.inl (s, a, c))) =
      Finset.univ.image (fun b : Fin d => (Sum.inr (Sum.inl (s, b, c)) : ValIndepBarrierVert Δ d m)) := by
    ext v
    rw [(valIndepBarrierGraph Δ d m).mem_neighborFinset, Finset.mem_image]
    cases v with
    | inl _ => simp [valIndepBarrierGraph]
    | inr w =>
      cases w with
      | inl q =>
        rcases q with ⟨s₂, b, c₂⟩
        simp only [valIndepBarrierGraph, valIndepCrossAdj, Finset.mem_univ, true_and,
          Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
        exact ⟨fun ⟨hs, hc⟩ => ⟨b, hs, rfl, hc⟩, fun ⟨_, hs, _, hc⟩ => ⟨hs, hc⟩⟩
      | inr _ => simp [valIndepBarrierGraph, valIndepCrossAdj]
  rw [heq, Finset.card_image_of_injective _
    (fun x y h => (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2).1),
    Finset.card_univ, Fintype.card_fin]

lemma valIndepBarrierGraph_degree_high_norm {Δ d m : ℕ}
    (p : Fin m × Fin d × Fin (Δ - d + 1)) :
    (valIndepBarrierGraph Δ d m).degree (Sum.inl (Sum.inr (Sum.inl p))) = Δ := by
  rcases p with ⟨s, b, r⟩
  rw [← card_neighborFinset_eq_degree]
  have heq : (valIndepBarrierGraph Δ d m).neighborFinset
      (Sum.inl (Sum.inr (Sum.inl (s, b, r)))) =
      Finset.univ.image
        (fun c : Fin Δ => (Sum.inr (Sum.inl (s, b, c)) : ValIndepBarrierVert Δ d m)) := by
    ext v
    rw [(valIndepBarrierGraph Δ d m).mem_neighborFinset, Finset.mem_image]
    cases v with
    | inl _ => simp [valIndepBarrierGraph]
    | inr w =>
      cases w with
      | inl q =>
        rcases q with ⟨s₂, b₂, c⟩
        simp only [valIndepBarrierGraph, valIndepCrossAdj, Finset.mem_univ, true_and,
          Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
        exact ⟨fun ⟨hs, hb⟩ => ⟨c, hs, hb, rfl⟩, fun ⟨_, hs, hb, _⟩ => ⟨hs, hb⟩⟩
      | inr _ => simp [valIndepBarrierGraph, valIndepCrossAdj]
  rw [heq, Finset.card_image_of_injective _
    (fun x y h => (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2).2),
    Finset.card_univ, Fintype.card_fin]

lemma valIndepBarrierGraph_degree_high_tri {Δ d m : ℕ}
    (p : Fin 3 × Fin (Δ - 2)) :
    (valIndepBarrierGraph Δ d m).degree (Sum.inl (Sum.inr (Sum.inr p))) = Δ := by
  rcases p with ⟨t, r⟩
  rw [← card_neighborFinset_eq_degree]
  have heq : (valIndepBarrierGraph Δ d m).neighborFinset
      (Sum.inl (Sum.inr (Sum.inr (t, r)))) =
      Finset.univ.image
        (fun c : Fin Δ => (Sum.inr (Sum.inr (t, c)) : ValIndepBarrierVert Δ d m)) := by
    ext v
    rw [(valIndepBarrierGraph Δ d m).mem_neighborFinset, Finset.mem_image]
    cases v with
    | inl _ => simp [valIndepBarrierGraph]
    | inr w =>
      cases w with
      | inl _ => simp [valIndepBarrierGraph, valIndepCrossAdj]
      | inr q =>
        rcases q with ⟨t₂, c⟩
        simp only [valIndepBarrierGraph, valIndepCrossAdj, Finset.mem_univ, true_and,
          Sum.inr.injEq, Prod.mk.injEq]
        exact ⟨fun ht => ⟨c, ht, rfl⟩, fun ⟨_, ht, _⟩ => ht⟩
  rw [heq, Finset.card_image_of_injective _
    (fun x y h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2),
    Finset.card_univ, Fintype.card_fin]

lemma valIndepBarrierGraph_degree_Y_norm {Δ d m : ℕ} (hdTwo : 2 ≤ d) (hdLt : d < Δ)
    (q : Fin m × Fin d × Fin Δ) :
    (valIndepBarrierGraph Δ d m).degree (Sum.inr (Sum.inl q)) = Δ := by
  rcases q with ⟨s, b, c⟩
  rw [← card_neighborFinset_eq_degree]
  let lowNb : Finset (ValIndepBarrierVert Δ d m) :=
    Finset.univ.image (fun a : Fin (d - 1) => Sum.inl (Sum.inl (s, a, c)))
  let highNb : Finset (ValIndepBarrierVert Δ d m) :=
    Finset.univ.image (fun r : Fin (Δ - d + 1) => Sum.inl (Sum.inr (Sum.inl (s, b, r))))
  have heq : (valIndepBarrierGraph Δ d m).neighborFinset (Sum.inr (Sum.inl (s, b, c))) =
      lowNb ∪ highNb := by
    ext v
    rw [(valIndepBarrierGraph Δ d m).mem_neighborFinset, Finset.mem_union]
    cases v with
    | inr w =>
      cases w <;> simp [valIndepBarrierGraph, lowNb, highNb]
    | inl u =>
      cases u with
      | inl p =>
        rcases p with ⟨s₁, a, c₁⟩
        have hnotH : (Sum.inl (Sum.inl (s₁, a, c₁)) : ValIndepBarrierVert Δ d m) ∉ highNb := by
          simp [highNb]
        simp only [hnotH, or_false, lowNb, Finset.mem_image, Finset.mem_univ, true_and,
          Sum.inl.injEq, Prod.mk.injEq, valIndepBarrierGraph, valIndepCrossAdj]
        exact ⟨fun ⟨hs, hc⟩ => ⟨a, hs.symm, rfl, hc.symm⟩, fun ⟨_, hs, _, hc⟩ => ⟨hs.symm, hc.symm⟩⟩
      | inr u' =>
        cases u' with
        | inl p =>
          rcases p with ⟨s₁, b₁, r⟩
          have hnotL :
              (Sum.inl (Sum.inr (Sum.inl (s₁, b₁, r))) : ValIndepBarrierVert Δ d m) ∉ lowNb := by
            simp [lowNb]
          simp only [hnotL, false_or, highNb, Finset.mem_image, Finset.mem_univ, true_and,
            Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, valIndepBarrierGraph, valIndepCrossAdj]
          exact ⟨fun ⟨hs, hb⟩ => ⟨r, hs.symm, hb.symm, rfl⟩,
            fun ⟨_, hs, hb, _⟩ => ⟨hs.symm, hb.symm⟩⟩
        | inr _ => simp [valIndepBarrierGraph, valIndepCrossAdj, lowNb, highNb]
  have hdisj : Disjoint lowNb highNb := by
    rw [Finset.disjoint_left]
    intro v hvL hvH
    rcases Finset.mem_image.mp hvL with ⟨a, _, hEq⟩
    rw [← hEq] at hvH
    simp [highNb] at hvH
  have hcL : lowNb.card = d - 1 := by
    dsimp [lowNb]
    rw [Finset.card_image_of_injective _
      (fun x y h => (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))).2).1),
      Finset.card_univ, Fintype.card_fin]
  have hcH : highNb.card = Δ - d + 1 := by
    dsimp [highNb]
    rw [Finset.card_image_of_injective _
      (fun x y h =>
        (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)))).2).2),
      Finset.card_univ, Fintype.card_fin]
  rw [heq, Finset.card_union_of_disjoint hdisj, hcL, hcH]
  omega

lemma valIndepBarrierGraph_degree_Y_tri {Δ d m : ℕ} (hΔ : 3 ≤ Δ)
    (q : Fin 3 × Fin Δ) :
    (valIndepBarrierGraph Δ d m).degree (Sum.inr (Sum.inr q)) = Δ := by
  rcases q with ⟨t, c⟩
  rw [← card_neighborFinset_eq_degree]
  let leftNb : Finset (ValIndepBarrierVert Δ d m) :=
    Finset.univ.image (fun r : Fin (Δ - 2) => Sum.inl (Sum.inr (Sum.inr (t, r))))
  let triNb : Finset (ValIndepBarrierVert Δ d m) :=
    (Finset.univ.erase t).image (fun t' : Fin 3 => Sum.inr (Sum.inr (t', c)))
  have heq : (valIndepBarrierGraph Δ d m).neighborFinset (Sum.inr (Sum.inr (t, c))) =
      leftNb ∪ triNb := by
    ext v
    rw [(valIndepBarrierGraph Δ d m).mem_neighborFinset, Finset.mem_union]
    cases v with
    | inl u =>
      have hnotT : (Sum.inl u : ValIndepBarrierVert Δ d m) ∉ triNb := by simp [triNb]
      simp only [hnotT, or_false]
      cases u with
      | inl _ => simp [valIndepBarrierGraph, valIndepCrossAdj, leftNb]
      | inr u' =>
        cases u' with
        | inl _ => simp [valIndepBarrierGraph, valIndepCrossAdj, leftNb]
        | inr p =>
          rcases p with ⟨t₁, r⟩
          simp only [leftNb, Finset.mem_image, Finset.mem_univ, true_and, Sum.inl.injEq,
            Sum.inr.injEq, Prod.mk.injEq, valIndepBarrierGraph, valIndepCrossAdj]
          exact ⟨fun ht => ⟨r, ht.symm, rfl⟩, fun ⟨_, ht, _⟩ => ht.symm⟩
    | inr w =>
      have hnotL : (Sum.inr w : ValIndepBarrierVert Δ d m) ∉ leftNb := by simp [leftNb]
      simp only [hnotL, false_or]
      cases w with
      | inl _ => simp [valIndepBarrierGraph, triNb]
      | inr p =>
        rcases p with ⟨t₂, c₂⟩
        simp only [triNb, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
          Sum.inr.injEq, Prod.mk.injEq, valIndepBarrierGraph]
        exact ⟨fun ⟨ht, hc⟩ => ⟨t₂, ht.symm, rfl, hc⟩,
          fun ⟨_, ht, rfl, hc⟩ => ⟨ht.symm, hc⟩⟩
  have hdisj : Disjoint leftNb triNb := by
    rw [Finset.disjoint_left]
    intro v hvL hvT
    rcases Finset.mem_image.mp hvL with ⟨r, _, hEq⟩
    rw [← hEq] at hvT
    simp [triNb] at hvT
  have hcL : leftNb.card = Δ - 2 := by
    dsimp [leftNb]
    rw [Finset.card_image_of_injective _
      (fun x y h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h)))).2),
      Finset.card_univ, Fintype.card_fin]
  have hcT : triNb.card = 2 := by
    dsimp [triNb]
    rw [Finset.card_image_of_injective _
      (fun x y h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1),
      Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
  rw [heq, Finset.card_union_of_disjoint hdisj, hcL, hcT]
  omega

/-- **Every Graph in the Non-Bipartite `ρ(Δ)` Obstruction Family Satisfies Vizing's Adjacency
Lemma** (`3 ≤ Δ`, `2 ≤ d < Δ`). -/
theorem valIndepBarrierGraph_satisfiesVAL (Δ d m : ℕ) (hΔ : 3 ≤ Δ) (hdTwo : 2 ≤ d) (hdLt : d < Δ) :
    SatisfiesVAL (valIndepBarrierGraph Δ d m) Δ where
  no_isolated := fun x => by
    cases x with
    | inl u =>
      cases u with
      | inl p => rw [valIndepBarrierGraph_degree_low]; omega
      | inr u' =>
        cases u' with
        | inl p => rw [valIndepBarrierGraph_degree_high_norm]; omega
        | inr p => rw [valIndepBarrierGraph_degree_high_tri]; omega
    | inr v =>
      cases v with
      | inl q => rw [valIndepBarrierGraph_degree_Y_norm hdTwo hdLt]; omega
      | inr q => rw [valIndepBarrierGraph_degree_Y_tri hΔ]; omega
  degree_le := fun x => by
    cases x with
    | inl u =>
      cases u with
      | inl p => rw [valIndepBarrierGraph_degree_low]; omega
      | inr u' =>
        cases u' with
        | inl p => rw [valIndepBarrierGraph_degree_high_norm]
        | inr p => rw [valIndepBarrierGraph_degree_high_tri]
    | inr v =>
      cases v with
      | inl q => rw [valIndepBarrierGraph_degree_Y_norm hdTwo hdLt]
      | inr q => rw [valIndepBarrierGraph_degree_Y_tri hΔ]
  val_bound := fun x y hxy => by
    let G := valIndepBarrierGraph Δ d m
    have hdeg_right : ∀ w : ValIndepRight Δ d m, G.degree (Sum.inr w) = Δ := fun w => by
      cases w with
      | inl q => exact valIndepBarrierGraph_degree_Y_norm hdTwo hdLt q
      | inr q => exact valIndepBarrierGraph_degree_Y_tri hΔ q
    cases x with
    | inl u =>
      -- Every neighbor of `Sum.inl u` is of the form `Sum.inr w` (degree `Δ`)!
      cases y with
      | inl _ => exact False.elim hxy
      | inr v =>
        have hy_deg : G.degree (Sum.inr v) = Δ := hdeg_right v
        have hall_max : ((G.neighborFinset (Sum.inl u)).erase (Sum.inr v)).filter
            (fun z => G.degree z = Δ) = (G.neighborFinset (Sum.inl u)).erase (Sum.inr v) := by
          rw [Finset.filter_eq_self]
          intro z hz
          have hadj : G.Adj (Sum.inl u) z :=
            (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hz)
          cases z with
          | inl _ => exact False.elim hadj
          | inr w => exact hdeg_right w
        have hx_two : 2 ≤ G.degree (Sum.inl u) := by
          cases u with
          | inl p => rw [valIndepBarrierGraph_degree_low]; omega
          | inr u' =>
            cases u' with
            | inl p => rw [valIndepBarrierGraph_degree_high_norm]; omega
            | inr p => rw [valIndepBarrierGraph_degree_high_tri]; omega
        rw [hy_deg, hall_max,
          Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hxy),
          card_neighborFinset_eq_degree]
        omega
    | inr v =>
      cases v with
      | inl q =>
        -- `x = Sum.inr (Sum.inl (s, b, c))` has `Δ - d + 1` degree-`Δ` neighbors in `I_high_norm`!
        rcases q with ⟨s, b, c⟩
        let highNb : Finset (ValIndepBarrierVert Δ d m) :=
          Finset.univ.image (fun r : Fin (Δ - d + 1) => Sum.inl (Sum.inr (Sum.inl (s, b, r))))
        have hcH : highNb.card = Δ - d + 1 := by
          dsimp [highNb]
          rw [Finset.card_image_of_injective _
            (fun r₁ r₂ h =>
              (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)))).2).2),
            Finset.card_univ, Fintype.card_fin]
        have hH_sub : highNb ⊆
            (G.neighborFinset (Sum.inr (Sum.inl (s, b, c)))).filter (fun z => G.degree z = Δ) := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩
          refine Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ⟨rfl, rfl⟩,
            valIndepBarrierGraph_degree_high_norm (s, b, r)⟩
        cases y with
        | inr w =>
          cases w <;> exact False.elim hxy
        | inl u =>
          cases u with
          | inl p =>
            -- `y ∈ I_low` (`deg y = d`): `y ∉ highNb`, so `highNb` (`Δ - d + 1` vertices) embeds!
            have hy_deg : G.degree (Sum.inl (Sum.inl p)) = d := valIndepBarrierGraph_degree_low p
            have hsub : highNb ⊆
                ((G.neighborFinset (Sum.inr (Sum.inl (s, b, c)))).erase
                  (Sum.inl (Sum.inl p))).filter (fun z => G.degree z = Δ) := by
              intro z hz
              have hm := hH_sub hz
              rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨by simp, (Finset.mem_filter.mp hm).1⟩,
                  (Finset.mem_filter.mp hm).2⟩
            have hle := Finset.card_le_card hsub
            change Δ + 1 - G.degree (Sum.inl (Sum.inl p)) ≤
              (((G.neighborFinset (Sum.inr (Sum.inl (s, b, c)))).erase
                (Sum.inl (Sum.inl p))).filter (fun z => G.degree z = Δ)).card
            rw [hy_deg]
            rw [hcH] at hle
            omega
          | inr u' =>
            cases u' with
            | inr _ => exact False.elim hxy
            | inl p =>
              -- `y ∈ I_high_norm` (`deg y = Δ`): RHS `= 1`, while `highNb.erase y` has size `≥ Δ - d ≥ 1`!
              have hy_deg : G.degree (Sum.inl (Sum.inr (Sum.inl p))) = Δ :=
                valIndepBarrierGraph_degree_high_norm p
              have hsub : highNb.erase (Sum.inl (Sum.inr (Sum.inl p))) ⊆
                  ((G.neighborFinset (Sum.inr (Sum.inl (s, b, c)))).erase
                    (Sum.inl (Sum.inr (Sum.inl p)))).filter (fun z => G.degree z = Δ) := by
                intro z hz
                rcases Finset.mem_erase.mp hz with ⟨hne, hzH⟩
                have hm := hH_sub hzH
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hm).1⟩,
                    (Finset.mem_filter.mp hm).2⟩
              have hle := Finset.card_le_card hsub
              have her := Finset.pred_card_le_card_erase (s := highNb)
                (a := Sum.inl (Sum.inr (Sum.inl p)))
              change Δ + 1 - G.degree (Sum.inl (Sum.inr (Sum.inl p))) ≤
                (((G.neighborFinset (Sum.inr (Sum.inl (s, b, c)))).erase
                  (Sum.inl (Sum.inr (Sum.inl p)))).filter (fun z => G.degree z = Δ)).card
              rw [hcH] at her
              rw [hy_deg]
              have : 1 ≤ Δ - d + 1 - 1 := by omega
              omega
      | inr q =>
        -- `x = Sum.inr (Sum.inr q)` (`deg x = Δ`): ALL `Δ` neighbors of `x` (both in `I_high_tri`
        -- and in `Y_tri`) have degree `Δ`, and `y` also has degree `Δ`!
        have hall_max : ((G.neighborFinset (Sum.inr (Sum.inr q))).erase y).filter
            (fun z => G.degree z = Δ) = (G.neighborFinset (Sum.inr (Sum.inr q))).erase y := by
          rw [Finset.filter_eq_self]
          intro z hz
          have hadj : G.Adj (Sum.inr (Sum.inr q)) z :=
            (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hz)
          cases z with
          | inl u =>
            cases u with
            | inl _ => exact False.elim hadj
            | inr u' =>
              cases u' with
              | inl _ => exact False.elim hadj
              | inr p => exact valIndepBarrierGraph_degree_high_tri p
          | inr w => exact hdeg_right w
        have hy_deg : G.degree y = Δ := by
          cases y with
          | inl u =>
            cases u with
            | inl _ => exact False.elim hxy
            | inr u' =>
              cases u' with
              | inl _ => exact False.elim hxy
              | inr p => exact valIndepBarrierGraph_degree_high_tri p
          | inr w => exact hdeg_right w
        rw [hy_deg, hall_max,
          Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hxy),
          card_neighborFinset_eq_degree, valIndepBarrierGraph_degree_Y_tri hΔ]
        omega

lemma valIndepBarrierSet_card {Δ d m : ℕ} (hΔ : 3 ≤ Δ) (hdTwo : 2 ≤ d) (hdLt : d < Δ) :
    (valIndepBarrierSet Δ d m).card =
      m * (2 * d * Δ + d - d * d - Δ) + 3 * (Δ - 2) := by
  have _ := hΔ
  unfold valIndepBarrierSet
  rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
  simp only [ValIndepLeft, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 : 1 ≤ d := by omega
  have h2 : d ≤ Δ := le_of_lt hdLt
  have h3 : d * d ≤ 2 * d * Δ + d := by nlinarith
  have h4 : Δ ≤ 2 * d * Δ + d - d * d := by
    have : d * d + Δ ≤ 2 * d * Δ + d := by nlinarith
    omega
  zify [h1, h2, h3, h4]
  ring

lemma valIndepBarrierVert_card {Δ d m : ℕ} (hΔ : 3 ≤ Δ) (hdTwo : 2 ≤ d) (hdLt : d < Δ) :
    Fintype.card (ValIndepBarrierVert Δ d m) =
      m * (3 * d * Δ + d - d * d - Δ) + 6 * (Δ - 1) := by
  have hL : Fintype.card (ValIndepLeft Δ d m) =
      m * (2 * d * Δ + d - d * d - Δ) + 3 * (Δ - 2) := by
    have hc := valIndepBarrierSet_card (m := m) hΔ hdTwo hdLt
    unfold valIndepBarrierSet at hc
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ] at hc
    exact hc
  have hR : Fintype.card (ValIndepRight Δ d m) = m * (d * Δ) + 3 * Δ := by
    simp only [ValIndepRight, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [show Fintype.card (ValIndepBarrierVert Δ d m) =
    Fintype.card (ValIndepLeft Δ d m) + Fintype.card (ValIndepRight Δ d m) from Fintype.card_sum]
  rw [hL, hR]
  have h1 : 2 ≤ Δ := by omega
  have h2 : 1 ≤ Δ := by omega
  have h3 : d * d ≤ 2 * d * Δ + d := by nlinarith
  have h4 : Δ ≤ 2 * d * Δ + d - d * d := by
    have : d * d + Δ ≤ 2 * d * Δ + d := by nlinarith
    omega
  have h5 : d * d ≤ 3 * d * Δ + d := by nlinarith
  have h6 : Δ ≤ 3 * d * Δ + d - d * d := by
    have : d * d + Δ ≤ 3 * d * Δ + d := by nlinarith
    omega
  zify [h1, h2, h3, h4, h5, h6]
  ring

/-- **Sharpness of `ρ(Δ)` Over Non-Bipartite VAL-Compliant Graphs**:
For every `3 ≤ Δ`, every `2 ≤ d < Δ`, and every `ε > 0`, there exists `m ≥ 1` such that
`valIndepBarrierGraph Δ d m` (which satisfies `SatisfiesVAL · Δ` and contains `Δ` disjoint
triangles inside `V \ I`) satisfies
`(2 d Δ + d - d^2 - Δ) / (3 d Δ + d - d^2 - Δ) - ε < |I| / |V|`. -/
theorem exists_satisfiesVAL_triangle_indep_ratio_gt
    {Δ d : ℕ} (hΔ : 3 ≤ Δ) (hdTwo : 2 ≤ d) (hdLt : d < Δ) {ε : ℚ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧
      SatisfiesVAL (valIndepBarrierGraph Δ d m) Δ ∧
      IsIndepFinset (valIndepBarrierGraph Δ d m) (valIndepBarrierSet Δ d m) ∧
      (∃ yA ∈ Finset.univ \ valIndepBarrierSet Δ d m,
        ∃ yB ∈ Finset.univ \ valIndepBarrierSet Δ d m,
        ∃ yC ∈ Finset.univ \ valIndepBarrierSet Δ d m,
          (valIndepBarrierGraph Δ d m).Adj yA yB ∧
          (valIndepBarrierGraph Δ d m).Adj yB yC ∧
          (valIndepBarrierGraph Δ d m).Adj yA yC) ∧
      (((2 * d * Δ + d - d * d - Δ : ℕ) : ℚ) / ((3 * d * Δ + d - d * d - Δ : ℕ) : ℚ)) - ε <
        ((valIndepBarrierSet Δ d m).card : ℚ) /
          (Fintype.card (ValIndepBarrierVert Δ d m) : ℚ) := by
  let P : ℕ := 2 * d * Δ + d - d * d - Δ
  let Q : ℕ := 3 * d * Δ + d - d * d - Δ
  let A : ℕ := 3 * (Δ - 2)
  let B : ℕ := 6 * (Δ - 1)
  have hQ_pos : 0 < Q := by
    have : d * d + Δ < 3 * d * Δ + d := by nlinarith
    dsimp [Q]; omega
  have hQ_pos_rat : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ_pos
  -- Choose `m ≥ 1` with `(P * B : ℚ) / (Q : ℚ) < ε * (m * Q : ℚ)`.
  let target : ℚ := ((P * B : ℕ) : ℚ) / (ε * ((Q * Q : ℕ) : ℚ))
  let m : ℕ := target.num.natAbs + 1
  have hmOne : 1 ≤ m := by dsimp [m]; omega
  have hm_gt : target < (m : ℚ) := by
    let kNat : ℕ := target.num.natAbs
    have hden_pos_t : (0 : ℚ) < (target.den : ℚ) := by exact_mod_cast target.den_pos
    have hden1 : (1 : ℚ) ≤ (target.den : ℚ) := by exact_mod_cast target.den_pos
    have hnum_z : target.num ≤ (kNat : ℤ) := Int.le_natAbs
    have hnum_le : (target.num : ℚ) ≤ ((kNat : ℤ) : ℚ) := (Int.cast_le (R := ℚ)).mpr hnum_z
    have hk_cast : ((kNat : ℤ) : ℚ) = (kNat : ℚ) := Int.cast_natCast kNat
    rw [hk_cast] at hnum_le
    have hnn : (0 : ℚ) ≤ (kNat : ℚ) := Nat.cast_nonneg kNat
    have hdiv_le : target ≤ (kNat : ℚ) := by
      calc target = (target.num : ℚ) / (target.den : ℚ) := (Rat.num_div_den target).symm
        _ ≤ (kNat : ℚ) := (div_le_iff₀ hden_pos_t).mpr (by nlinarith)
    have hlt_succ : (kNat : ℚ) < (m : ℚ) := by
      change (kNat : ℚ) < ((kNat + 1 : ℕ) : ℚ)
      push_cast; linarith
    exact lt_of_le_of_lt hdiv_le hlt_succ
  refine ⟨m, hmOne, valIndepBarrierGraph_satisfiesVAL Δ d m hΔ hdTwo hdLt,
    valIndepBarrierSet_isIndep Δ d m, ?_, ?_⟩
  · have htri := valIndepBarrierGraph_has_triangle_in_compl (d := d) (m := m) hΔ
    dsimp only at htri
    rcases htri with ⟨hA, hB, hC, hAB, hBC, hAC⟩
    exact ⟨_, hA, _, hB, _, hC, hAB, hBC, hAC⟩
  · rw [valIndepBarrierSet_card hΔ hdTwo hdLt, valIndepBarrierVert_card hΔ hdTwo hdLt]
    change ((P : ℚ) / (Q : ℚ)) - ε <
      (((m * P + A : ℕ) : ℚ) / ((m * Q + B : ℕ) : ℚ))
    have hden_pos : (0 : ℚ) < ((m * Q + B : ℕ) : ℚ) := by
      have : 0 < m * Q + B := by nlinarith
      exact_mod_cast this
    have hQQ_pos : (0 : ℚ) < ε * ((Q * Q : ℕ) : ℚ) := by
      have : (0 : ℚ) < ((Q * Q : ℕ) : ℚ) := by push_cast; positivity
      positivity
    have hPB_lt : ((P * B : ℕ) : ℚ) < (m : ℚ) * (ε * ((Q * Q : ℕ) : ℚ)) :=
      (div_lt_iff₀ hQQ_pos).mp hm_gt
    push_cast at hPB_lt hden_pos ⊢
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hQ_pos_rat]
    have hcross : (P : ℚ) * ((m : ℚ) * (Q : ℚ) + (B : ℚ)) <
        (((m : ℚ) * (P : ℚ) + (A : ℚ)) + ε * ((m : ℚ) * (Q : ℚ) + (B : ℚ))) * (Q : ℚ) := by
      have hAQ_nonneg : (0 : ℚ) ≤ (A : ℚ) * (Q : ℚ) := by positivity
      have hεBQ_nonneg : (0 : ℚ) ≤ ε * (B : ℚ) * (Q : ℚ) := by positivity
      nlinarith
    have hrhs_eq : (((m : ℚ) * (P : ℚ) + (A : ℚ)) + ε * ((m : ℚ) * (Q : ℚ) + (B : ℚ))) * (Q : ℚ) =
        ((((m : ℚ) * (P : ℚ) + (A : ℚ)) / ((m : ℚ) * (Q : ℚ) + (B : ℚ)) + ε) * (Q : ℚ)) *
          ((m : ℚ) * (Q : ℚ) + (B : ℚ)) := by
      field_simp [ne_of_gt hden_pos]
    rw [hrhs_eq] at hcross
    have hcomm : (P : ℚ) * ((m : ℚ) * (Q : ℚ) + (B : ℚ)) <
        ((((m : ℚ) * (P : ℚ) + (A : ℚ)) / ((m : ℚ) * (Q : ℚ) + (B : ℚ)) + ε) * (Q : ℚ)) *
          ((m : ℚ) * (Q : ℚ) + (B : ℚ)) := hcross
    exact lt_of_mul_lt_mul_right hcomm (le_of_lt hden_pos)

/-- **Concrete VAL Obstruction to Vizing's `1 / 2` Independence Conjecture for All `Δ ≥ 3`**:
for every `Δ ≥ 3`, there exists a finite simple graph `G` satisfying `SatisfiesVAL G Δ` and an
independent set `I` whose complement contains a triangle such that `2 |I| > |V|`. -/
theorem exists_satisfiesVAL_triangle_violating_vizing_indep {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ (m : ℕ),
      SatisfiesVAL (valIndepBarrierGraph Δ 2 m) Δ ∧
      IsIndepFinset (valIndepBarrierGraph Δ 2 m) (valIndepBarrierSet Δ 2 m) ∧
      Fintype.card (ValIndepBarrierVert Δ 2 m) < 2 * (valIndepBarrierSet Δ 2 m).card := by
  -- At `d = 2`, `(2 d Δ + d - d^2 - Δ) / (3 d Δ + d - d^2 - Δ) = (3 Δ - 2) / (5 Δ - 2) ≥ 7 / 13 > 1 / 2`!
  have hdLt : 2 < Δ := by omega
  have hgap : (0 : ℚ) <
      (((2 * 2 * Δ + 2 - 2 * 2 - Δ : ℕ) : ℚ) / ((3 * 2 * Δ + 2 - 2 * 2 - Δ : ℕ) : ℚ)) -
        (1 : ℚ) / 2 := by
    have hnum : 2 * 2 * Δ + 2 - 2 * 2 - Δ = 3 * Δ - 2 := by omega
    have hden : 3 * 2 * Δ + 2 - 2 * 2 - Δ = 5 * Δ - 2 := by omega
    rw [hnum, hden, Nat.cast_sub (by omega : 2 ≤ 3 * Δ), Nat.cast_sub (by omega : 2 ≤ 5 * Δ)]
    push_cast
    have hΔQ : (3 : ℚ) ≤ (Δ : ℚ) := by exact_mod_cast hΔ
    have hden_pos : (0 : ℚ) < 5 * (Δ : ℚ) - 2 := by linarith
    rw [sub_pos, div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hden_pos]
    linarith
  obtain ⟨m, _, hval, hind, _, hgt⟩ :=
    exists_satisfiesVAL_triangle_indep_ratio_gt hΔ le_rfl hdLt hgap
  refine ⟨m, hval, hind, ?_⟩
  rw [sub_sub_cancel] at hgt
  have hV_pos : (0 : ℚ) < (Fintype.card (ValIndepBarrierVert Δ 2 m) : ℚ) := by
    rw [valIndepBarrierVert_card hΔ le_rfl hdLt]
    have : 0 < m * (3 * 2 * Δ + 2 - 2 * 2 - Δ) + 6 * (Δ - 1) := by omega
    exact_mod_cast this
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hV_pos] at hgt
  have hQ : (Fintype.card (ValIndepBarrierVert Δ 2 m) : ℚ) <
      2 * ((valIndepBarrierSet Δ 2 m).card : ℚ) := by linarith
  exact_mod_cast hQ

/-- **Concrete VAL Obstruction to Woodall's `3 / 5` Bound for All `Δ ≥ 13`**:
at `d = 4` and every `Δ ≥ 13`, there exists a finite simple graph `G` satisfying `SatisfiesVAL G Δ`
and an independent set `I` whose complement contains a triangle such that `5 |I| > 3 |V|`
(`|I| / |V| > 3 / 5`, sharp against `edgeCritical_le_twelve_five_mul_indep_lt_three_mul_card`!). -/
theorem exists_satisfiesVAL_triangle_exceeding_three_fifths {Δ : ℕ} (hΔ : 13 ≤ Δ) :
    ∃ (m : ℕ),
      SatisfiesVAL (valIndepBarrierGraph Δ 4 m) Δ ∧
      IsIndepFinset (valIndepBarrierGraph Δ 4 m) (valIndepBarrierSet Δ 4 m) ∧
      3 * Fintype.card (ValIndepBarrierVert Δ 4 m) < 5 * (valIndepBarrierSet Δ 4 m).card := by
  -- At `d = 4`, `(8 Δ - 12 - Δ) / (12 Δ - 12 - Δ) = (7 Δ - 12) / (11 Δ - 12)`:
  -- `5 (7 Δ - 12) - 3 (11 Δ - 12) = 2 Δ - 24 ≥ 2 > 0` for all `Δ ≥ 13`!
  have hΔThree : 3 ≤ Δ := by omega
  have hdTwo : 2 ≤ 4 := by omega
  have hdLt : 4 < Δ := by omega
  have hgap : (0 : ℚ) <
      (((2 * 4 * Δ + 4 - 4 * 4 - Δ : ℕ) : ℚ) / ((3 * 4 * Δ + 4 - 4 * 4 - Δ : ℕ) : ℚ)) -
        (3 : ℚ) / 5 := by
    have hnum : 2 * 4 * Δ + 4 - 4 * 4 - Δ = 7 * Δ - 12 := by omega
    have hden : 3 * 4 * Δ + 4 - 4 * 4 - Δ = 11 * Δ - 12 := by omega
    rw [hnum, hden, Nat.cast_sub (by omega : 12 ≤ 7 * Δ), Nat.cast_sub (by omega : 12 ≤ 11 * Δ)]
    push_cast
    have hΔQ : (13 : ℚ) ≤ (Δ : ℚ) := by exact_mod_cast hΔ
    have hden_pos : (0 : ℚ) < 11 * (Δ : ℚ) - 12 := by linarith
    rw [sub_pos, div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 5) hden_pos]
    linarith
  obtain ⟨m, _, hval, hind, _, hgt⟩ :=
    exists_satisfiesVAL_triangle_indep_ratio_gt hΔThree hdTwo hdLt hgap
  refine ⟨m, hval, hind, ?_⟩
  rw [sub_sub_cancel] at hgt
  have hV_pos : (0 : ℚ) < (Fintype.card (ValIndepBarrierVert Δ 4 m) : ℚ) := by
    rw [valIndepBarrierVert_card hΔThree hdTwo hdLt]
    have : 0 < m * (3 * 4 * Δ + 4 - 4 * 4 - Δ) + 6 * (Δ - 1) := by omega
    exact_mod_cast this
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 5) hV_pos] at hgt
  have hQ : 3 * (Fintype.card (ValIndepBarrierVert Δ 4 m) : ℚ) <
      5 * ((valIndepBarrierSet Δ 4 m).card : ℚ) := by linarith
  exact_mod_cast hQ

end SharpIndependenceVALObstruction

end TruthMines.VizingEdgeCriticalGraphs
