module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Core Definitions for Hypercube `Qₙ`, `C₆`-Free Subgraphs, and Edge Density

Pure definitions for the `n`-dimensional hypercube `hypercubeGraph n` on `QVert n := Fin n → Bool`,
`C₆`-free subgraphs `IsC6Free`, and edge counts / densities `edgeCount` / `edgeDensity`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HypercubeC6Turan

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

/-- A graph `G` on `Qₙ` contains a 6-cycle `C₆`. -/
def HasC6 {n : ℕ} (G : SimpleGraph (QVert n)) : Prop :=
  ∃ f : Fin 6 ↪ QVert n, ∀ k : Fin 6, G.Adj (f k) (f (k + 1))

/-- A subgraph `G ≤ Qₙ` is `C₆`-free. -/
def IsC6Free {n : ℕ} (G : SimpleGraph (QVert n)) : Prop :=
  G ≤ hypercubeGraph n ∧ ¬ HasC6 G

/-- Number of edges of a finite graph `G` on `Qₙ`. -/
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.card

/-- Edge density `|E(G)| / (n · 2^{n-1})` of a subgraph `G ≤ Qₙ`. -/
noncomputable def edgeDensity {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] : ℝ :=
  (edgeCount G : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (n - 1))

end TruthMines.Results.HypercubeC6Turan
