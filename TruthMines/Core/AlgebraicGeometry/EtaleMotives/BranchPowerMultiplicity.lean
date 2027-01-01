/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicBranchOrder

/-! # Weights of complementary powers on a thickened branch
Over the actual local branch ring the image of a power in the quotient by
a higher regular power is the quotient by the complementary power. Thus
its length is the *other* exponent times the order of the parameter. -/

@[expose] public noncomputable section
open Module LinearMap
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex
universe u
variable {A : Type u} [CommRing A] (t : A) (p q : ℕ)
local notation "I" => (Ideal.span {t^(p+q)} : Ideal A)
local notation "B" => (A ⧸ I)

/-- This uses multiplication in the quotient, with the A-module structure inherited
from its actual quotient map. It also covers either exponent being zero. -/
def thickenedPowerEquiv (ht : t ∈ nonZeroDivisors A) :
    (scalarOp (t^p) (ModuleCat.of A B)).range ≃ₗ[A] (A ⧸ Ideal.span {t^q}) := by
  let f := (scalarOp (t^p) (ModuleCat.of A B)).comp ((Algebra.linearMap A B))
  have hker : f.ker = Ideal.span {t^q} := by
    ext z
    change Ideal.Quotient.mk I (t^p) * Ideal.Quotient.mk I z = 0 ↔ z ∈ Ideal.span {t^q}
    rw [←map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,(mul_cancel_left_mem_nonZeroDivisors ((nonZeroDivisors A).pow_mem ht p)).mp
        (by simpa [pow_add,mul_assoc] using hy)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y,by rw [pow_add,mul_assoc]⟩
  have hr : f.range = (scalarOp (t^p) (ModuleCat.of A B)).range :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr Ideal.Quotient.mk_surjective)
  exact ((LinearEquiv.ofEq _ _ hr).symm.trans f.quotKerEquivRange.symm).trans
    (Submodule.quotEquivOfEq _ _ hker)

/-- The multiplicity in the actual thickening. The formula measures length
over the local ring, not residue-field vector-space dimension. -/
theorem thickenedPower_length (ht : t ∈ nonZeroDivisors A) :
    length A (scalarOp (t^p) (ModuleCat.of A B)).range = q • Ring.ord A t := by
  rw [(thickenedPowerEquiv t p q ht).length_eq]
  exact Ring.ord_pow ht q

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex
