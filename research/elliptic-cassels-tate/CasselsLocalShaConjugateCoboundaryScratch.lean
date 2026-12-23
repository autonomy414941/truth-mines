import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Abel

set_option autoImplicit false
noncomputable section

namespace CasselsLocalShaConjugateCoboundaryScratch

variable {G H E F : Type} [Group G] [Group H] [AddCommGroup E] [AddCommGroup F]

/-- Comparing conjugate embeddings changes a local coboundary
primitive by the value of the global point cocycle at the
conjugating automorphism. The sign is the one for a(g)=gP-P. -/
theorem conjugate_coboundary_primitive
    (α : G →* AddMonoid.End E) (β : H →* AddMonoid.End F)
    (e : E →+ F) (r s : H → G) (t : G)
    (hConj : ∀ g, r g * t = t * s g)
    (hEquiv : ∀ g p, e (α (r g) p) = β g (e p))
    (a : G → E) (ha : ∀ g h, a (g*h) = a g + α g (a h))
    (P : F) (hP : ∀ g, e (a (r g)) = β g P - P) (g : H) :
    e (α t (a (s g))) = β g (P + e (a t)) - (P + e (a t)) := by
  have h := (ha t (s g)).symm.trans ((congrArg a (hConj g).symm).trans (ha (r g) t))
  have hf := congrArg e h
  simp only [map_add,hEquiv,hP] at hf
  rw [map_add]
  calc
    _ = (e (a t) + e (α t (a (s g)))) - e (a t) := by abel
    _ = _ := by rw [hf]; abel

#print axioms conjugate_coboundary_primitive

end CasselsLocalShaConjugateCoboundaryScratch
