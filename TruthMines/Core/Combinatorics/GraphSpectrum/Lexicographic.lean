module

public import TruthMines.Core.Combinatorics.GraphSpectrum.Basic

/-!
# Lexicographic product of distinguishability graphs

The lexicographic product has the outer graph on the first coordinates and the inner
graph on equal first coordinates. In particular, this is not the OR product.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.Combinatorics.GraphSpectrum

/-- The lexicographic product, in the distinguishability convention. -/
def lex (G H : Graph) : Graph where
  V := G.V × H.V
  D := {
    Adj := fun x y => G.D.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.D.Adj x.2 y.2)
    symm := ⟨fun _ _ h => h.imp SimpleGraph.Adj.symm (fun p => ⟨p.1.symm, p.2.symm⟩)⟩
    loopless := ⟨by
      rintro x (h|⟨_,h⟩)
      · exact h.ne rfl
      · exact h.ne rfl⟩ }

theorem small_lex {G H : Graph} (g : G.Small) (h : H.Small) : (lex G H).Small :=
  g.prod h

end TruthMines.Core.Combinatorics.GraphSpectrum
