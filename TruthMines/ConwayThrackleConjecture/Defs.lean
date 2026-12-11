import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Order.Real
import Mathlib.Tactic

/-!
# Foundations for Conway's Thrackle Conjecture

This module defines:
1. Planar orientation predicates (`orient`), proper segment crossings (`SegProperlyCrosses`),
   and straight-line thrackle drawings (`IsStraightLineThrackle`) in `ℝ × ℝ`.
2. Topological thrackle drawings (`TopologicalThrackle`, `IsThrackleable`) using continuous
   Jordan arcs on `[0, 1]` meeting pairwise at exactly one point (shared endpoint or proper
   interior crossing).
3. Graph-theoretic cycle and cellular-embedding structures (`HasFourCycle`, `CellularMap`,
   `ThrackleDischargingHypotheses`) used in discharging upper bounds and barrier constructions.
-/

namespace TruthMines.ConwayThrackleConjecture

open SimpleGraph

section PlanarGeometry

/-- Twice the signed area of the triangle `(p, q, r)` in `ℝ × ℝ`. -/
def orient (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

lemma orient_swap_right (p q r : ℝ × ℝ) : orient p r q = -orient p q r := by
  simp only [orient]
  ring

lemma orient_swap_left (p q r : ℝ × ℝ) : orient q p r = -orient p q r := by
  simp only [orient]
  ring

lemma orient_cyclic (p q r : ℝ × ℝ) : orient q r p = orient p q r := by
  simp only [orient]
  ring

lemma orient_plucker (a b c d : ℝ × ℝ) :
    orient a b c - orient a b d + orient a c d - orient b c d = 0 := by
  simp only [orient]
  ring

/-- Two closed segments `[a, b]` and `[c, d]` with distinct endpoints properly cross in their
interiors when `c, d` lie on strictly opposite sides of line `ab` and `a, b` lie on strictly
opposite sides of line `cd`. -/
def SegProperlyCrosses (a b c d : ℝ × ℝ) : Prop :=
  orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0

/-- Two rays from `u` toward `p` and `q` coincide (collinear in the same direction). -/
def SameRayFrom (u p q : ℝ × ℝ) : Prop :=
  orient u p q = 0 ∧ 0 < (p.1 - u.1) * (q.1 - u.1) + (p.2 - u.2) * (q.2 - u.2)

/-- A straight-line thrackle drawing of a finite simple graph `G` in `ℝ × ℝ`. -/
structure IsStraightLineThrackle {V : Type*} (G : SimpleGraph V) (pos : V → ℝ × ℝ) : Prop where
  pos_inj : Function.Injective pos
  disjoint_edges_cross :
    ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      SegProperlyCrosses (pos a) (pos b) (pos c) (pos d)
  incident_edges_not_same_ray :
    ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w → v ≠ w →
      ¬ SameRayFrom (pos u) (pos v) (pos w)

end PlanarGeometry

section TopologicalThrackles

/-- Linear interpolation along `[0, 1]` between two points in `ℝ × ℝ`. -/
def segPoint (p q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)

/-- A topological thrackle drawing of a finite simple graph `G` in `ℝ × ℝ`:
vertices map injectively to points, edges map to injective continuous curves on `[0, 1]`
connecting their endpoints without passing through other vertices, and any two distinct
edges share exactly one point (either a common endpoint or a unique interior crossing). -/
structure TopologicalThrackle {V : Type*} (G : SimpleGraph V) where
  pos : V → ℝ × ℝ
  pos_inj : Function.Injective pos
  arc : Sym2 V → ℝ → ℝ × ℝ
  arc_continuous : ∀ e ∈ G.edgeSet, ContinuousOn (arc e) (Set.Icc 0 1)
  arc_inj : ∀ e ∈ G.edgeSet, Set.InjOn (arc e) (Set.Icc 0 1)
  arc_endpoints : ∀ ⦃u v : V⦄, G.Adj u v →
    (arc s(u, v) 0 = pos u ∧ arc s(u, v) 1 = pos v) ∨
    (arc s(u, v) 0 = pos v ∧ arc s(u, v) 1 = pos u)
  arc_avoids_other_vertices : ∀ ⦃u v w : V⦄, G.Adj u v → w ≠ u → w ≠ v →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, arc s(u, v) t ≠ pos w
  adjacent_edges_meet_once : ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w → v ≠ w →
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      arc s(u, v) s = arc s(u, w) t → arc s(u, v) s = pos u
  disjoint_edges_meet_once : ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d →
    a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ∃! p : ℝ × ℝ,
      (∃ s ∈ Set.Ioo (0 : ℝ) 1, arc s(a, b) s = p) ∧
      (∃ t ∈ Set.Ioo (0 : ℝ) 1, arc s(c, d) t = p)

/-- A finite simple graph `G` is thrackleable if it admits a topological thrackle drawing. -/
def IsThrackleable {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (TopologicalThrackle G)

end TopologicalThrackles

section GraphProperties

/-- `G` contains a cycle of length four. -/
def HasFourCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V,
    a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧ a ≠ c ∧ b ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

/-- A cellular map with `n` vertices, `m` edges, `f` faces, Euler characteristic `chi`,
and face degrees `faceDeg`. -/
structure CellularMap where
  numVertices : ℕ
  numEdges : ℕ
  numFaces : ℕ
  chi : ℤ
  faceDeg : Fin numFaces → ℕ
  euler_formula : (numVertices : ℤ) - (numEdges : ℤ) + (numFaces : ℤ) = chi
  handshaking : (∑ i : Fin numFaces, faceDeg i) = 2 * numEdges

/-- Local discharging hypotheses extracted from thrackle embeddings (Simon, arXiv:2610.31589v2):
every face has degree at least 6, hexagonal faces (`faceDeg = 6`) receive no charge from
each other or from octagons (`faceDeg = 8`), and each decagon (`faceDeg = 10`) donates
across at most 6 edges to hexagonal neighbors. -/
structure ThrackleDischargingHypotheses (M : CellularMap) where
  hexCount : Fin M.numFaces → ℕ
  face_deg_even : ∀ i : Fin M.numFaces, Even (M.faceDeg i)
  face_deg_ge_six : ∀ i : Fin M.numFaces, 6 ≤ M.faceDeg i
  hex_receives_all : ∀ i : Fin M.numFaces, M.faceDeg i = 6 → hexCount i = 0
  oct_no_hex_neighbor : ∀ i : Fin M.numFaces, M.faceDeg i = 8 → hexCount i = 0
  dec_at_most_six_hex : ∀ i : Fin M.numFaces, M.faceDeg i = 10 → hexCount i ≤ 6
  general_bounded_by_deg : ∀ i : Fin M.numFaces, hexCount i ≤ M.faceDeg i
  charge_conservation :
    (∑ i : Fin M.numFaces, (if M.faceDeg i = 6 then 6 else 0)) ≤
      ∑ i : Fin M.numFaces, hexCount i

end GraphProperties

end TruthMines.ConwayThrackleConjecture
