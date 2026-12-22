import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

open Rep

set_option autoImplicit false
noncomputable section

namespace CasselsInnerActionH2Scratch

variable {G : Type} [Group G] (A : Rep ℤ G)
variable (c : G → G → A) (x : G)

/-- Explicit bar homotopy for simultaneously conjugating the Galois
argument and acting on the coefficient. -/
def innerBarPrimitive (s : G) : A :=
  c x (x⁻¹*s*x) - c s x

include A in
theorem innerBarPrimitive_defect
    (hc : ∀ s t u : G, A.ρ s (c t u) - c (s*t) u + c s (t*u) - c s t = 0)
    (s t : G) :
    A.ρ x (c (x⁻¹*s*x) (x⁻¹*t*x)) - c s t =
      A.ρ s (innerBarPrimitive A c x t) - innerBarPrimitive A c x (s*t) +
        innerBarPrimitive A c x s := by
  have hs : x * (x⁻¹*s*x) = s*x := by group
  have ht : x * (x⁻¹*t*x) = t*x := by group
  have hst : (x⁻¹*s*x)*(x⁻¹*t*x) = x⁻¹*(s*t)*x := by group
  let D (a b d : G) : A := A.ρ a (c b d) - c (a*b) d + c a (b*d) - c a b
  have h : A.ρ x (c (x⁻¹*s*x) (x⁻¹*t*x)) - c s t =
      D x (x⁻¹*s*x) (x⁻¹*t*x) - D s x (x⁻¹*t*x) + D s t x +
        (A.ρ s (innerBarPrimitive A c x t) - innerBarPrimitive A c x (s*t) +
          innerBarPrimitive A c x s) := by
    simp only [D,innerBarPrimitive,map_sub,hs,ht,hst]
    abel
  simpa only [D,hc,zero_sub,neg_zero,zero_add] using h

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem innerBarPrimitive_locallyConstant
    (hc : IsLocallyConstant (fun p : G × G => c p.1 p.2)) :
    IsLocallyConstant (innerBarPrimitive A c x) :=
  (hc.comp_continuous (continuous_const.prodMk
    ((continuous_const.mul continuous_id).mul continuous_const))).sub
      (hc.comp_continuous (continuous_id.prodMk continuous_const))

#print axioms innerBarPrimitive_defect
#print axioms innerBarPrimitive_locallyConstant

end CasselsInnerActionH2Scratch
