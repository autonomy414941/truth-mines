/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries
public import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Compactness.Compact

/-!
# The native finite-place spherical double-coset support

The cosets xK in a double coset are taken in the actual finite-place matrix
group modulo the standard integral subgroup. No transversal or coset
finiteness is stipulated.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The actual cosets xK in a double coset, using the quotient by right multiplication. -/
def sphericalCosetSupport (v : Arith.FinPlace K) (a : FinitePlaceGL n v) :
    Set (FinitePlaceGL n v ⧸ finitePlaceIntegralSubgroup n v) :=
  QuotientGroup.mk '' DoubleCoset.doubleCoset a
    (finitePlaceIntegralSubgroup n v : Set (FinitePlaceGL n v))
    (finitePlaceIntegralSubgroup n v : Set (FinitePlaceGL n v))

/-- The standard congruence subgroup is compact and open, so the above
double coset is a finite set of classes under right multiplication by K. -/
theorem sphericalCosetSupport_finite (v : Arith.FinPlace K) (a : FinitePlaceGL n v) :
    (sphericalCosetSupport v a).Finite := by
  let H := finitePlaceIntegralSubgroup n v
  let proj : FinitePlaceGL n v → FinitePlaceGL n v ⧸ H := QuotientGroup.mk
  let F : H → FinitePlaceGL n v ⧸ H := fun k => proj (k.val*a)
  have hS : sphericalCosetSupport v a = Set.range F := by
    ext c
    constructor
    · rintro ⟨g,hg,rfl⟩
      obtain ⟨x,hx,y,hy,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
      refine ⟨⟨x,hx⟩,?_⟩
      change QuotientGroup.mk (s := H) (x*a) = QuotientGroup.mk (x*a*y)
      rw [QuotientGroup.eq]
      simpa [mul_assoc] using hy
    · rintro ⟨x,rfl⟩
      exact ⟨x.val*a, DoubleCoset.mem_doubleCoset.mpr
        ⟨x.val,x.property,1,H.one_mem,by group⟩,rfl⟩
  rw [hS]
  let : CompactSpace H :=
    isCompact_iff_compactSpace.mp (finitePlaceIntegralSubgroup_isCompact n v)
  let : DiscreteTopology (FinitePlaceGL n v ⧸ H) :=
    QuotientGroup.discreteTopology (finitePlaceIntegralSubgroup_isOpen n v)
  have hc : Continuous F := QuotientGroup.continuous_mk.comp
    (continuous_subtype_val.mul continuous_const)
  exact (isCompact_range hc).finite_of_discrete

/-- The diagonal minuscule element with a uniformizer at precisely the
indices in `I`. It uses the fixed uniformizer of the existing place type. -/
def minusculeDiagonal (v : Arith.FinPlace K) (I : Finset (Fin n)) : FinitePlaceGL n v :=
  (diagonalInBorel (fun i => if i ∈ I then v.uniformizer else 1)).val

/-- The spherical double-coset operator evaluated at `g`, with the standard
integer subgroup of volume one. The representatives are chosen only from
the actual finite quotient, not supplied as mathematical hypotheses. -/
def sphericalDoubleCosetValue (v : Arith.FinPlace K) (a : FinitePlaceGL n v)
    (α : Fin n → ℂˣ) (f : UnramifiedSphericalSpace v α) (g : FinitePlaceGL n v) : ℂ :=
  ∑ c ∈ (sphericalCosetSupport_finite v a).toFinset, f.valueAt v α (g * Quotient.out c)

end

end TruthMines.Core.NumberTheory.Automorphic
