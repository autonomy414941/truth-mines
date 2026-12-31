module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The finite hypercube graph and edge density

Vertices are Boolean coordinate assignments. Two vertices are adjacent exactly
when one coordinate flip relates them. The graph and finite edge count are the
existing native SimpleGraph model used by the hypercube Turán bounds.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Combinatorics.Hypercube

/-- Vertices of the `n`-dimensional hypercube `Qₙ`. -/
abbrev QVert (n : ℕ) := Fin n → Bool

/-- Flip coordinate `i` of hypercube vertex `v`. -/
def flipCoord {n : ℕ} (v : QVert n) (i : Fin n) : QVert n :=
  Function.update v i (!v i)

/-- The `n`-dimensional hypercube graph `Qₙ` on `Fin n → Bool`. -/
def hypercubeGraph (n : ℕ) : SimpleGraph (QVert n) where
  Adj u v := ∃ i : Fin n, v = flipCoord u i
  symm := ⟨fun u v ⟨i, h⟩ => ⟨i, by
    rw [h]
    ext j
    by_cases hj : j = i
    · subst hj; simp [flipCoord]
    · simp [flipCoord, hj]⟩⟩
  loopless := ⟨fun u ⟨i, h⟩ => by
    have h1 := congrFun h i
    simp [flipCoord] at h1⟩

instance hypercubeGraph_decidableRel (n : ℕ) : DecidableRel (hypercubeGraph n).Adj := by
  intro u v
  unfold hypercubeGraph
  dsimp only
  infer_instance

/-- Number of edges of a finite graph `G` on `Qₙ`. -/
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.card

/-- Edge density `|E(G)| / (n · 2^{n-1})` of a subgraph `G ≤ Qₙ`. -/
noncomputable def edgeDensity {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] : ℝ :=
  (edgeCount G : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (n - 1))

end TruthMines.Core.Combinatorics.Hypercube
