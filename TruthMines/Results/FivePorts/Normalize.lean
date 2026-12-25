module

public import TruthMines.Results.FivePorts.Tournament
meta import TruthMines.Results.FivePorts.Diagram

/-!
# Reduction to one labeling

Each pair has a preserving order. The degree bound says no vertex
points to three others, so all ten arcs are needed, two per vertex.
Check the twenty-four cyclic labelings with the first vertex fixed.
-/

public section

namespace TruthMines.Results.FivePorts

set_option maxHeartbeats 6000000 in
theorem normalize {r : Rule} (B : Bounded r) (R : Resistant r) :
    ∃ e : Name ≃ Name, circle r (e 0) (e 1) (e 2) (e 3) (e 4) := by
  by_contra h
  have H (e : Name ≃ Name) : ¬circle r (e 0) (e 1) (e 2) (e 3) (e 4) :=
    fun z => h ⟨e,z⟩
  check_diagram r B [
    R.meet [] [0] [1] [] (by decide),
    R.meet [] [0] [2] [] (by decide),
    R.meet [] [0] [3] [] (by decide),
    R.meet [] [0] [4] [] (by decide),
    R.meet [] [1] [2] [] (by decide),
    R.meet [] [1] [3] [] (by decide),
    R.meet [] [1] [4] [] (by decide),
    R.meet [] [2] [3] [] (by decide),
    R.meet [] [2] [4] [] (by decide),
    R.meet [] [3] [4] [] (by decide),
    R.degree B 0 1 2 3 (by decide) (by unfold repeat4; decide),
    R.degree B 0 1 2 4 (by decide) (by unfold repeat4; decide),
    R.degree B 0 1 3 4 (by decide) (by unfold repeat4; decide),
    R.degree B 0 2 3 4 (by decide) (by unfold repeat4; decide),
    R.degree B 1 0 2 3 (by decide) (by unfold repeat4; decide),
    R.degree B 1 0 2 4 (by decide) (by unfold repeat4; decide),
    R.degree B 1 0 3 4 (by decide) (by unfold repeat4; decide),
    R.degree B 1 2 3 4 (by decide) (by unfold repeat4; decide),
    R.degree B 2 0 1 3 (by decide) (by unfold repeat4; decide),
    R.degree B 2 0 1 4 (by decide) (by unfold repeat4; decide),
    R.degree B 2 0 3 4 (by decide) (by unfold repeat4; decide),
    R.degree B 2 1 3 4 (by decide) (by unfold repeat4; decide),
    R.degree B 3 0 1 2 (by decide) (by unfold repeat4; decide),
    R.degree B 3 0 1 4 (by decide) (by unfold repeat4; decide),
    R.degree B 3 0 2 4 (by decide) (by unfold repeat4; decide),
    R.degree B 3 1 2 4 (by decide) (by unfold repeat4; decide),
    R.degree B 4 0 1 2 (by decide) (by unfold repeat4; decide),
    R.degree B 4 0 1 3 (by decide) (by unfold repeat4; decide),
    R.degree B 4 0 2 3 (by decide) (by unfold repeat4; decide),
    R.degree B 4 1 2 3 (by decide) (by unfold repeat4; decide),
    H (Equiv.refl _),
    H ((Equiv.swap 3 4)),
    H ((Equiv.swap 2 3)),
    H (((Equiv.swap 2 3).trans (Equiv.swap 2 4))),
    H (((Equiv.swap 2 4).trans (Equiv.swap 3 2))),
    H ((Equiv.swap 2 4)),
    H ((Equiv.swap 1 2)),
    H (((Equiv.swap 1 2).trans (Equiv.swap 3 4))),
    H (((Equiv.swap 1 2).trans (Equiv.swap 1 3))),
    H ((((Equiv.swap 1 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 1 4))),
    H ((((Equiv.swap 1 2).trans (Equiv.swap 1 4)).trans (Equiv.swap 3 1))),
    H (((Equiv.swap 1 2).trans (Equiv.swap 1 4))),
    H (((Equiv.swap 1 3).trans (Equiv.swap 2 1))),
    H ((((Equiv.swap 1 3).trans (Equiv.swap 2 1)).trans (Equiv.swap 2 4))),
    H ((Equiv.swap 1 3)),
    H (((Equiv.swap 1 3).trans (Equiv.swap 1 4))),
    H (((Equiv.swap 1 3).trans (Equiv.swap 2 4))),
    H ((((Equiv.swap 1 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 1 2))),
    H ((((Equiv.swap 1 4).trans (Equiv.swap 2 1)).trans (Equiv.swap 3 2))),
    H (((Equiv.swap 1 4).trans (Equiv.swap 2 1))),
    H (((Equiv.swap 1 4).trans (Equiv.swap 3 1))),
    H ((Equiv.swap 1 4)),
    H ((((Equiv.swap 1 4).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 1))),
    H (((Equiv.swap 1 4).trans (Equiv.swap 2 3)))]

end TruthMines.Results.FivePorts
