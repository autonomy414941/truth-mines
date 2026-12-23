/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Group

/-!
# Topological split kernel coordinates for parabolic unipotent radicals

Part of the all-rank adelic cuspidal Whittaker reconstruction.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {G B : Type*} [Group G] [Group B]
variable (π : G →* B) (s : B →* G) (hs : Function.RightInverse s π)

include hs in
theorem splitKernel_mem (g : G) : g*(s (π g))⁻¹ ∈ π.ker := by
  change π (g*(s (π g))⁻¹) = 1
  rw [map_mul,map_inv,hs,mul_inv_cancel]

/-- Ordered product coordinates attached to a genuine split group map. -/
def splitKernelEquiv : (π.ker × B) ≃ G where
  toFun x := x.1.val*s x.2
  invFun g := (⟨g*(s (π g))⁻¹,splitKernel_mem π s hs g⟩,π g)
  left_inv := by
    rintro ⟨a,b⟩
    have h : π (a.val*s b) = b := by
      rw [map_mul,MonoidHom.mem_ker.mp a.property,hs,one_mul]
    apply Prod.ext
    · apply Subtype.ext
      change (a.val*s b)*(s (π (a.val*s b)))⁻¹ = a.val
      rw [h,mul_inv_cancel_right]
    · exact h
  right_inv g := by
    change (g*(s (π g))⁻¹)*s (π g) = g
    rw [inv_mul_cancel_right]

/-- Conjugation by the splitting action on the exact kernel. -/
def splitKernelTwist (b : B) (a : π.ker) : π.ker :=
  ⟨s b * a.val * (s b)⁻¹, by
    change π (s b * a.val * (s b)⁻¹) = 1
    simp only [map_mul,map_inv,MonoidHom.mem_ker.mp a.property,mul_one,mul_inv_cancel]⟩

theorem splitKernelEquiv_mul (a : π.ker) (b : B) (a₀ : π.ker) (b₀ : B) :
    splitKernelEquiv π s hs (a,b) * splitKernelEquiv π s hs (a₀,b₀) =
      splitKernelEquiv π s hs (a*splitKernelTwist π s b a₀,b*b₀) := by
  change (a.val*s b)*(a₀.val*s b₀) = (a.val*(s b*a₀.val*(s b)⁻¹))*s (b*b₀)
  rw [map_mul]
  group

variable [TopologicalSpace G] [TopologicalSpace B] [IsTopologicalGroup G]

/-- Unlike a bare semidirect group equivalence, these are the genuine
product homeomorphism coordinates used by the Haar integral. -/
def splitKernelHomeomorph (hπ : Continuous π) (hc : Continuous s) :
    (π.ker × B) ≃ₜ G where
  toEquiv := splitKernelEquiv π s hs
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_fst).mul (hc.comp continuous_snd)
  continuous_invFun := by
    have ha : Continuous (fun g : G =>
        (⟨g*(s (π g))⁻¹,splitKernel_mem π s hs g⟩ : π.ker)) :=
      (continuous_id.mul (hc.comp hπ).inv).subtype_mk _
    exact ha.prodMk hπ


end TruthMines.Core.NumberTheory.Automorphic.Global
