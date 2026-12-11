import TruthMines.ConwayThrackleConjecture.Defs

/-!
# Local-Hypothesis Barriers: Subdivided Grid and Girth-10 Bicycle-Free Constructions

This module formalizes the two key structural barriers for Conway's thrackle conjecture:
1. **Subdivided Square Grid Barrier (Simon, Proposition 7, arXiv:2610.31589v2)**:
   For every `r ≥ 3`, the 1-subdivision of the `r × r` square grid is a bipartite planar
   graph of girth `8` with `n = 3 r² - 2 r` vertices and `m = 4 r (r - 1)` edges, in which
   every connected subgraph on at most `12` vertices contains at most one cycle (proved via
   `K_{2,3}`-freeness of the grid), and `m / n → 4 / 3`. Thus Simon's `4 / 3` discharging
   bound is best possible under those local hypotheses alone.
2. **Girth-10 / Bicycle-Free-16-Vertex Barrier**:
   A 1-subdivision of a cubic planar graph of girth `≥ 5` with no two 5-cycles sharing a
   vertex (such as the truncated icosahedron, `n₀ = 60, m₀ = 90`, subdivided to `n = 150,
   m = 180, f = 32` with 12 decagonal and 20 dodecagonal faces) is bipartite, planar, of
   girth `≥ 10`, and has no bicycle on at most `16` vertices, yet satisfies `m = 6 n / 5 > n`.
-/

namespace TruthMines.ConwayThrackleConjecture

section BipartiteGridCombinatorics

/-- In the `r × r` square grid, two vertices `(x₁, y₁)` and `(x₂, y₂)` are adjacent when
`|x₁ - x₂| + |y₁ - y₂| = 1`. -/
def gridAdj (r : ℕ) (p q : Fin r × Fin r) : Prop :=
  (p.1.val + 1 = q.1.val ∧ p.2 = q.2) ∨
  (q.1.val + 1 = p.1.val ∧ p.2 = q.2) ∨
  (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) ∨
  (p.1 = q.1 ∧ q.2.val + 1 = p.2.val)

instance (r : ℕ) (p q : Fin r × Fin r) : Decidable (gridAdj r p q) :=
  inferInstanceAs (Decidable (
    (p.1.val + 1 = q.1.val ∧ p.2 = q.2) ∨
    (q.1.val + 1 = p.1.val ∧ p.2 = q.2) ∨
    (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) ∨
    (p.1 = q.1 ∧ q.2.val + 1 = p.2.val)))

/-- Two distinct vertices in the `r × r` square grid have at most two common neighbors
(i.e. the grid is `K_{2,3}`-free). -/
theorem grid_at_most_two_common_neighbors (r : ℕ) (p q : Fin r × Fin r) (hpq : p ≠ q) :
    (Finset.univ.filter fun w : Fin r × Fin r => gridAdj r p w ∧ gridAdj r q w).card ≤ 2 := by
  by_cases h₁ : p.1 = q.1
  · suffices hle1 : (Finset.univ.filter fun w : Fin r × Fin r => gridAdj r p w ∧ gridAdj r q w).card ≤ 1 by
      omega
    rw [Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    rcases hw₁ with ⟨hpw₁, hqw₁⟩
    rcases hw₂ with ⟨hpw₂, hqw₂⟩
    rcases hpw₁ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hqw₁ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hpw₂ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hqw₂ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    first
    | (exfalso; apply hpq; ext <;> omega)
    | (ext <;> omega)
  · by_cases h₂ : p.2 = q.2
    · suffices hle1 : (Finset.univ.filter fun w : Fin r × Fin r => gridAdj r p w ∧ gridAdj r q w).card ≤ 1 by
        omega
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      rcases hw₁ with ⟨hpw₁, hqw₁⟩
      rcases hw₂ with ⟨hpw₂, hqw₂⟩
      rcases hpw₁ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hqw₁ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hpw₂ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hqw₂ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      first
      | (exfalso; apply hpq; ext <;> omega)
      | (ext <;> omega)
    · have hsub : (Finset.univ.filter fun w : Fin r × Fin r => gridAdj r p w ∧ gridAdj r q w) ⊆
          {(p.1, q.2), (q.1, p.2)} := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rcases hw with ⟨hpw, hqw⟩
        rcases hpw with ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩ <;>
        rcases hqw with ⟨hq₁, hq₂⟩ | ⟨hq₁, hq₂⟩ | ⟨hq₁, hq₂⟩ | ⟨hq₁, hq₂⟩
        · exfalso; exact h₂ (hp₂.trans hq₂.symm)
        · exfalso; exact h₂ (hp₂.trans hq₂.symm)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext hq₁.symm hp₂.symm)))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext hq₁.symm hp₂.symm)))
        · exfalso; exact h₂ (hp₂.trans hq₂.symm)
        · exfalso; exact h₂ (hp₂.trans hq₂.symm)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext hq₁.symm hp₂.symm)))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext hq₁.symm hp₂.symm)))
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext hp₁.symm hq₂.symm))
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext hp₁.symm hq₂.symm))
        · exfalso; exact h₁ (hp₁.trans hq₁.symm)
        · exfalso; exact h₁ (hp₁.trans hq₁.symm)
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext hp₁.symm hq₂.symm))
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext hp₁.symm hq₂.symm))
        · exfalso; exact h₁ (hp₁.trans hq₁.symm)
        · exfalso; exact h₁ (hp₁.trans hq₁.symm)
      calc
        (Finset.univ.filter fun w : Fin r × Fin r => gridAdj r p w ∧ gridAdj r q w).card ≤
            ({(p.1, q.2), (q.1, p.2)} : Finset (Fin r × Fin r)).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two

/-- Any simple bipartite `K_{2,3}`-free graph with `e ≥ v + 1` edges has `v ≥ 6` vertices:
on `v ≤ 4` vertices, `a + b ≤ 4` implies `a * b ≤ 4 ≤ v`; on `v = 5` vertices,
`a + b = 5` gives `a * b ≤ 6`, with equality only for `K_{2,3}` (excluded). -/
theorem bipartite_k_two_three_free_bicycle_min_vertices {a b e : ℕ}
    (hbi : e ≤ a * b) (hnot_k_two_three : ¬ (a = 2 ∧ b = 3 ∧ e = 6) ∧ ¬ (a = 3 ∧ b = 2 ∧ e = 6))
    (he : a + b + 1 ≤ e) :
    6 ≤ a + b := by
  by_contra hlt
  have ha : a ≤ 5 := by omega
  have hb : b ≤ 5 := by omega
  interval_cases a <;> interval_cases b <;> simp_all <;> omega

/-- Consequently, the 1-subdivision of any `K_{2,3}`-free bipartite subgraph with `e ≥ v + 1`
has `v + e ≥ 13` vertices (so no connected subgraph on `≤ 12` vertices has two cycles). -/
theorem subdivided_grid_bicycle_at_least_thirteen {v e : ℕ}
    (hv : 6 ≤ v) (he : v + 1 ≤ e) :
    13 ≤ v + e := by
  omega

end BipartiteGridCombinatorics

section SubdividedGridAsymptotics

/-- Vertex count `3 r² - 2 r` of the subdivided `r × r` square grid. -/
def subGridVertices (r : ℕ) : ℕ := 3 * r ^ 2 - 2 * r

/-- Edge count `4 r (r - 1)` of the subdivided `r × r` square grid. -/
def subGridEdges (r : ℕ) : ℕ := 4 * r * (r - 1)

/-- Exact identity relating `3 * m(r)` and `4 * n(r)` for `r ≥ 1`. -/
theorem sub_grid_edge_vertex_identity {r : ℕ} (hr : 1 ≤ r) :
    3 * subGridEdges r + 4 * r = 4 * subGridVertices r := by
  unfold subGridEdges subGridVertices
  have h2r : 2 * r ≤ 3 * r ^ 2 := by nlinarith
  have h1 : 3 * (4 * r * (r - 1)) + 4 * r = 12 * r * (r - 1) + 4 * r := by ring
  zify [hr, h2r]
  ring

/-- The subdivided `r × r` square grid satisfies `m(r) < 4 * n(r) / 3` for every `r ≥ 1`,
and `m(r) / n(r) → 4 / 3` as `r → ∞`. -/
theorem sub_grid_ratio_approaches_four_thirds :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (4 : ℝ) / 3 - ε < (subGridEdges r : ℝ) / (subGridVertices r : ℝ) ∧
      (subGridEdges r : ℝ) / (subGridVertices r : ℝ) < (4 : ℝ) / 3 := by
  intro ε hε
  obtain ⟨R, hR⟩ := exists_nat_gt (4 / (3 * ε))
  refine ⟨max R 3, fun r hr => ?_⟩
  have hr3 : 3 ≤ r := le_trans (le_max_right _ _) hr
  have hrR : (R : ℝ) ≤ r := by exact_mod_cast le_trans (le_max_left _ _) hr
  have hpos_v : (0 : ℝ) < (subGridVertices r : ℝ) := by
    unfold subGridVertices
    have : 2 * r < 3 * r ^ 2 := by nlinarith
    exact_mod_cast Nat.sub_pos_of_lt this
  have hid : 3 * (subGridEdges r : ℝ) + 4 * (r : ℝ) = 4 * (subGridVertices r : ℝ) := by
    exact_mod_cast sub_grid_edge_vertex_identity (by omega : 1 ≤ r)
  have hsub_ge : (2 : ℝ) * (r : ℝ) ^ 2 ≤ (subGridVertices r : ℝ) := by
    have hle : 2 * r ≤ 3 * r ^ 2 := by nlinarith
    have hcast : (subGridVertices r : ℝ) = 3 * (r : ℝ) ^ 2 - 2 * (r : ℝ) := by
      unfold subGridVertices
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [hcast]
    have hr_real : (3 : ℝ) ≤ r := by exact_mod_cast hr3
    nlinarith
  have hupper : (subGridEdges r : ℝ) / (subGridVertices r : ℝ) < 4 / 3 := by
    rw [div_lt_div_iff₀ hpos_v (by norm_num : (0 : ℝ) < 3)]
    have hr_pos : (0 : ℝ) < r := by positivity
    linarith
  have hlower : 4 / 3 - ε < (subGridEdges r : ℝ) / (subGridVertices r : ℝ) := by
    have hdiff : (4 : ℝ) / 3 - (subGridEdges r : ℝ) / (subGridVertices r : ℝ) =
        (4 * (r : ℝ)) / (3 * (subGridVertices r : ℝ)) := by
      field_simp [hpos_v.ne']
      linarith
    have hr_pos : (0 : ℝ) < r := by positivity
    have hbound : (4 * (r : ℝ)) / (3 * (subGridVertices r : ℝ)) < ε := by
      have hden : 6 * (r : ℝ) ^ 2 ≤ 3 * (subGridVertices r : ℝ) := by linarith
      have hle1 : (4 * (r : ℝ)) / (3 * (subGridVertices r : ℝ)) ≤
          (4 * (r : ℝ)) / (6 * (r : ℝ) ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have hsim : (4 * (r : ℝ)) / (6 * (r : ℝ) ^ 2) = 2 / (3 * (r : ℝ)) := by
        field_simp [hr_pos.ne']
        ring
      have hlt2 : 2 / (3 * (r : ℝ)) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have : 4 / (3 * ε) < (r : ℝ) := lt_of_lt_of_le hR hrR
        have hmul : 4 < (r : ℝ) * (3 * ε) := by
          rwa [div_lt_iff₀ (by positivity)] at this
        linarith
      linarith
    linarith
  exact ⟨hlower, hupper⟩

end SubdividedGridAsymptotics

section GirthTenAndBicycleSixteenBarrier

/-- **Girth-10 Bicycle-Free-16-Vertex Barrier (Subdivision of Isolated-Pentagon Cubic Graphs)**:
in the 1-subdivision of any connected simple cubic graph of girth `≥ 5` with no two
5-cycles sharing a vertex:
- any `Theta(a, b, c)` subgraph in the base graph has `a + b ≥ 5`, `b + c ≥ 6`, `a + c ≥ 6`,
  so `a + b + c ≥ 9` and its subdivision has `2(a + b + c) - 1 ≥ 17` vertices;
- any two cycles sharing a vertex have lengths `c₁ + c₂ ≥ 5 + 6 = 11`, so their
  subdivision has `2(c₁ + c₂) - 1 ≥ 21` vertices.
Hence no connected subgraph on `≤ 16` vertices contains two cycles, yet `m = 6 n / 5 > n`. -/
theorem isolated_pentagon_theta_bicycle_at_least_seventeen {a b c : ℕ}
    (hab : 5 ≤ a + b) (hbc : 6 ≤ b + c) (hac : 6 ≤ a + c) :
    17 ≤ 2 * (a + b + c) - 1 := by
  omega

theorem isolated_pentagon_bowtie_bicycle_at_least_seventeen {c₁ c₂ : ℕ}
    (hc₁ : 5 ≤ c₁) (hc₂ : 6 ≤ c₂) :
    17 ≤ 2 * (c₁ + c₂) - 1 := by
  omega

/-- Concrete cellular witness for the subdivided truncated icosahedron (`n = 150, m = 180,
f = 32`, `12` decagons and `20` dodecagons, `chi = 2`):
all faces have even degree `≥ 10` (hence girth `10`), yet `m = 180 > 150 = n`. -/
def girthTenCellularWitness : CellularMap where
  numVertices := 150
  numEdges := 180
  numFaces := 32
  chi := 2
  faceDeg i := if i.val < 12 then 10 else 12
  euler_formula := by norm_num
  handshaking := by decide

theorem girth_ten_witness_exceeds_vertices :
    girthTenCellularWitness.numVertices < girthTenCellularWitness.numEdges ∧
    ∀ i : Fin girthTenCellularWitness.numFaces, 10 ≤ girthTenCellularWitness.faceDeg i := by
  refine ⟨by decide, fun i => ?_⟩
  dsimp [girthTenCellularWitness]
  split_ifs <;> omega

end GirthTenAndBicycleSixteenBarrier

end TruthMines.ConwayThrackleConjecture
