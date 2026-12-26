module

public import TruthMines.Results.FivePorts.Single

/-!
# Naming the regular tournament
-/

@[expose] public noncomputable section

namespace TruthMines.Results.FivePorts

open scoped Classical
open Finset Function

def edge (r : Rule) (x y : Name) : Prop :=
  r [y,x] = y ∧ r [x,y] = y

def circle (r : Rule) (a b c d e : Name) : Prop :=
  edge r a b ∧ edge r b c ∧ edge r c d ∧ edge r d e ∧ edge r e a ∧
  edge r a c ∧ edge r b d ∧ edge r c e ∧ edge r d a ∧ edge r e b

/-- After a suitable relabeling, each vertex points to the next two. -/
def Regular (r : Rule) := circle r 0 1 2 3 4

theorem Regular.of_circle {r s : Rule} (e : Name ≃ Name)
    (link : ∀ i j, e (s [i,j]) = r [e i,e j])
    (h : circle r (e 0) (e 1) (e 2) (e 3) (e 4)) : Regular s := by
  have g : ∀ i j, edge r (e i) (e j) → edge s i j :=
    fun i j he => ⟨e.injective ((link _ _).trans he.1),e.injective ((link _ _).trans he.2)⟩
  rcases h with ⟨ab,bc,cd,de,ea,ac,bd,ce,da,eb⟩
  exact ⟨g _ _ ab,g _ _ bc,g _ _ cd,g _ _ de,g _ _ ea,
    g _ _ ac,g _ _ bd,g _ _ ce,g _ _ da,g _ _ eb⟩

end TruthMines.Results.FivePorts
