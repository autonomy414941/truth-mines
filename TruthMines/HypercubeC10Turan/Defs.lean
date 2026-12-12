import TruthMines.HypercubeC6Turan.Defs

/-!
# Hypercube `C₁₀`-Free Subgraphs and Subcube Pullbacks

Reuses `QVert`, `flipCoord`, `hypercubeGraph`, `HasC6`, `IsC6Free`, `edgeCount`, `edgeDensity`, and
`OrientedSubcube` from `TruthMines.HypercubeC6Turan.Defs`, and defines:
* `pullback_le_hypercube`: oriented subcube pullback preserves `G ≤ hypercubeGraph n`.
* `HasC10` and `IsC10Free`: `10`-cycle containment and `C₁₀`-free subgraphs `G ≤ Qₙ`, together
  with pullback preservation `pullback_isC10Free`.
-/

set_option autoImplicit false

namespace TruthMines.HypercubeC10Turan

open TruthMines.HypercubeC6Turan

/-- Pulling back a subgraph `G ≤ Qₙ` along an oriented `k`-subcube yields a subgraph of `Qₖ`. -/
theorem pullback_le_hypercube {k n : ℕ} (E : OrientedSubcube k n)
    {G : SimpleGraph (QVert n)} (hG : G ≤ hypercubeGraph n) :
    E.pullback G ≤ hypercubeGraph k := by
  intro x y hxy
  have hadj : (hypercubeGraph n).Adj (E.vertex x) (E.vertex y) := hG hxy
  rcases hadj with ⟨j, hj⟩
  by_cases hmem : ∃ i : Fin k, E.dirs i = j
  · rcases hmem with ⟨i, rfl⟩
    refine ⟨i, E.vertex_injective ?_⟩
    rw [E.vertex_flip, hj]
  · exfalso
    push Not at hmem
    have h1 := congrFun hj j
    rw [E.vertex_other y hmem, flipCoord_apply_self, E.vertex_other x hmem] at h1
    cases hb : E.base j <;> simp [hb] at h1

/-- A graph `G` on `Qₙ` contains a 10-cycle `C₁₀`. -/
def HasC10 {n : ℕ} (G : SimpleGraph (QVert n)) : Prop :=
  ∃ f : Fin 10 ↪ QVert n, ∀ k : Fin 10, G.Adj (f k) (f (k + 1))

/-- A subgraph `G ≤ Qₙ` is `C₁₀`-free. -/
def IsC10Free {n : ℕ} (G : SimpleGraph (QVert n)) : Prop :=
  G ≤ hypercubeGraph n ∧ ¬ HasC10 G

/-- Pulling back a `C₁₀`-free subgraph `G ≤ Qₙ` along an oriented `k`-subcube yields a `C₁₀`-free
subgraph of `Qₖ`. -/
theorem pullback_isC10Free {k n : ℕ} (E : OrientedSubcube k n)
    {G : SimpleGraph (QVert n)} (hG : IsC10Free G) :
    IsC10Free (E.pullback G) := by
  refine ⟨pullback_le_hypercube E hG.1, ?_⟩
  rintro ⟨f, hf⟩
  apply hG.2
  refine ⟨⟨fun r => E.vertex (f r), fun a b hab => f.injective (E.vertex_injective hab)⟩, ?_⟩
  intro r
  exact hf r

end TruthMines.HypercubeC10Turan
