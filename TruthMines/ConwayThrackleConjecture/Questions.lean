import TruthMines.Frontier
import TruthMines.ConwayThrackleConjecture.StraightLineThrackle
import TruthMines.ConwayThrackleConjecture.DischargingAndUpperBounds
import TruthMines.ConwayThrackleConjecture.CairoAndGridBarriers

/-!
# Frontier Registrations for Conway's Thrackle Conjecture

Registers the settled straight-line thrackle theorem (`m ≤ n`), four-cycle impossibility,
Simon's `⌊4(n - 1)/3⌋` discharging bound, and the local-hypothesis barriers (subdivided
square grid `4/3` sharpness and girth-10 bicycle-free-16-vertex witness) alongside the open
Conway thrackle conjecture (`m ≤ n` for all topological thrackles).
-/

set_option autoImplicit false

namespace TruthMines.ConwayThrackleConjecture

open SimpleGraph

/-- **Straight-Line Thrackle Conjecture (Hopf–Pannwitz / Perles)**:
every finite straight-line thrackle drawing in `ℝ × ℝ` satisfies `|E(G)| ≤ |V(G)|` and
contains no `4`-cycle. -/
@[open_question, search_keys "Conway's thrackle conjecture" "straight-line thrackle"
  "Hopf-Pannwitz" "Perles" "four-cycle"]
def StraightLineThrackleEdgeBound : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (pos : V → ℝ × ℝ),
    IsStraightLineThrackle G pos → G.edgeFinset.card ≤ Fintype.card V ∧ ¬ HasFourCycle G) ∧
  (∀ pos : Fin 4 → ℝ × ℝ, ¬ IsStraightLineThrackle cycleFourGraph pos)

theorem straightLineThrackleEdgeBound_proved : StraightLineThrackleEdgeBound :=
  ⟨fun _ _ _ G _ pos h =>
      ⟨straight_line_thrackle_edge_bound G pos h, straight_line_thrackle_no_four_cycle G pos h⟩,
   not_straight_line_thrackle_cycle_four⟩

/-- **Simon's `⌊4(n - 1)/3⌋` Discharging Upper Bound (`arXiv:2610.31589v2`)**:
under the local thrackle embedding and discharging hypotheses (even face degrees `≥ 6`,
vertex-disjoint hexagons, no hexagon–octagon adjacency, and at most `6` hexagonal edges
opposite any decagon), `3 m ≤ 4 (n - χ)` and `m ≤ (4 (n - 1)) / 3` for `χ ≥ 1`, with leaf
restoration and disconnected component aggregation. -/
@[open_question, search_keys "Conway's thrackle conjecture" "arXiv:2610.31589"
  "4(n-1)/3" "discharging" "Cairns-Nikolayevsky"]
def SimonFourThirdsDischargingBound : Prop :=
  (∀ (M : CellularMap), ThrackleDischargingHypotheses M → 1 ≤ M.chi →
    (M.numEdges : ℤ) ≤ 4 * ((M.numVertices : ℤ) - 1) / 3) ∧
  (∀ (covered : Fin 10 → Bool),
    (∀ i : Fin 10, ¬ (covered i = true ∧ covered (i + 1) = true ∧ covered (i + 2) = true)) →
    (Finset.univ.filter fun i : Fin 10 => covered i = true).card ≤ 6) ∧
  (∀ {n m h e : ℕ}, 4 ≤ h → h ≤ n → m = e + (n - h) → 3 * e ≤ 4 * (h - 1) →
    3 * m ≤ 4 * (n - 1))

theorem simonFourThirdsDischargingBound_proved : SimonFourThirdsDischargingBound :=
  ⟨fun M H hchi => simon_discharging_chi_ge_one M H hchi,
   decagon_at_most_six_covered,
   fun hh hle hm hcore => simon_leaf_restoration hh hle hm hcore⟩

/-- **Local-Hypothesis Barriers for `4/3` and Girth-10 Bicycle-Free-16 Graphs**:
1. The subdivided `r × r` square grid (`r ≥ 3`) has `K_{2,3}`-free grid base, forcing any
   bipartite bicycle to have `≥ 13` subdivision vertices, while `m(r) / n(r) → 4 / 3`.
2. Any cubic planar graph of girth `≥ 5` with isolated pentagons (witnessed by the
   subdivided truncated icosahedron `n = 150, m = 180, f = 32`, `χ = 2`, all faces `≥ 10`)
   has no bicycle on `≤ 16` vertices yet satisfies `m = 180 > 150 = n`. -/
@[open_question, search_keys "Conway's thrackle conjecture" "arXiv:2610.31589"
  "Cairo tiling" "girth 10" "bicycle barrier"]
def ThrackleLocalHypothesisBarriers : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    (4 : ℝ) / 3 - ε < (subGridEdges r : ℝ) / (subGridVertices r : ℝ) ∧
    (subGridEdges r : ℝ) / (subGridVertices r : ℝ) < (4 : ℝ) / 3) ∧
  (∀ {a b c : ℕ}, 5 ≤ a + b → 6 ≤ b + c → 6 ≤ a + c → 17 ≤ 2 * (a + b + c) - 1) ∧
  (girthTenCellularWitness.numVertices < girthTenCellularWitness.numEdges ∧
    ∀ i : Fin girthTenCellularWitness.numFaces, 10 ≤ girthTenCellularWitness.faceDeg i)

theorem thrackleLocalHypothesisBarriers_proved : ThrackleLocalHypothesisBarriers :=
  ⟨sub_grid_ratio_approaches_four_thirds,
   isolated_pentagon_theta_bicycle_at_least_seventeen,
   girth_ten_witness_exceeds_vertices⟩

/-- **Conway's Thrackle Conjecture (Open)**:
every finite simple graph admitting a topological thrackle drawing in `ℝ × ℝ` has at most
as many edges as vertices (`|E(G)| ≤ |V(G)|`). -/
@[open_question, search_keys "Conway's thrackle conjecture" "thrackle" "m <= n"
  "conway-thrackle-edge-constant"]
def ConwayThrackleConjectureOpen : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsThrackleable G → G.edgeFinset.card ≤ Fintype.card V

#frontier

end TruthMines.ConwayThrackleConjecture
