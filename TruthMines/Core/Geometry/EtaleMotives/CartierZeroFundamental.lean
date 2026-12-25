/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.CartierAssociatedCycle
public import TruthMines.Core.Geometry.EtaleMotives.ComponentFunctionOrder
public import TruthMines.Core.Geometry.EtaleMotives.PrincipalZeroMultiplicity

/-! # The fundamental cycle of an effective Cartier divisor
For a closed subscheme locally cut out by a nonzero regular equation,
its actual scheme-theoretic fundamental cycle, extended along the closed
immersion, is the Weil cycle of the associated Cartier divisor.
No regularity, normality, or reducedness of the divisor is required.
See Stacks Project, Divisors 31.13 and Chow Homology 42.24. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Module Order
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {X : Scheme.{u}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]

theorem isNoetherian_closedSubscheme (I : X.IdealSheafData) : AlgebraicGeometry.IsNoetherian I.subscheme := by
  let := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι }

/-- The actual multiplicity cycle of a closed subscheme in its ambient scheme. -/
def closedSubschemeCycle (I : X.IdealSheafData) : AlgebraicCycle X ℤ := by
  letI := isNoetherian_closedSubscheme I
  exact cycleExtend (X := I.subscheme) (Y := X) ⟨I.subschemeι,I.subschemeι.isClosedEmbedding.injective⟩
    (fundamentalCycle I.subscheme)

theorem closedSubschemeCycle_local_eq (I : X.IdealSheafData) (x : X) (U : X.affineOpens)
    (hu : x ∈ U.val) (a : Γ(X,U.val)) (h : I.ideal U = Ideal.span {a}) :
    closedSubschemeCycle I x = ((length (X.presheaf.stalk x)
      (X.presheaf.stalk x ⧸ Ideal.span {X.presheaf.germ U x hu a})).toNat : ℤ) := by
  classical
  let := isNoetherian_closedSubscheme I
  by_cases hr : x ∈ Set.range I.subschemeι
  · obtain ⟨z,rfl⟩ := hr
    have he : closedSubschemeCycle I (I.subschemeι z) = fundamentalCycle I.subscheme z :=
      cycleExtend_apply_image (X := I.subscheme) (Y := X)
        ⟨I.subschemeι,I.subschemeι.isClosedEmbedding.injective⟩ (fundamentalCycle I.subscheme) z
    rw [he,fundamentalCycle_length,
      closed_stalk_length I.subschemeι z U U.prop hu,Scheme.IdealSheafData.ker_subschemeι,h,
      Ideal.map_span,Set.image_singleton]
  · have hv : x ∉ I.support := fun h ↦ hr (I.range_subschemeι.ge h)
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hu,h,X.zeroLocus_span,X.zeroLocus_singleton] at hv
    have ha : IsUnit (X.presheaf.germ U x hu a) := (X.mem_basicOpen a x hu).mp (not_not.mp hv)
    rw [length_quotient_unit_zero _ ha]
    exact cycleExtend_apply_outside (X := I.subscheme) (Y := X)
      ⟨I.subschemeι,I.subschemeι.isClosedEmbedding.injective⟩ (fundamentalCycle I.subscheme) hr

/-- The effective Cartier cycle of local equations is the pushforward of
the actual, possibly nonreduced zero scheme's fundamental cycle. -/
theorem effectiveCartier_fundamentalCycle (I : X.IdealSheafData) (D : cartierDivisors X)
    (h : ∀ x : X, ∃ (U : X.affineOpens) (hu : x ∈ U.val) (a : Γ(X,U.val)) (q : X.functionFieldˣ),
      I.ideal U = Ideal.span {a} ∧
      algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hu a) = q.val ∧
      D.val x = principalCartierGerm X x q) :
    cartierWeilCycle X D = closedSubschemeCycle I := by
  ext x
  obtain ⟨U,hu,a,q,hI,hq,hD⟩ := h x
  rw [closedSubschemeCycle_local_eq I x U hu a hI]
  change (cartierGermOrder X x (D.val x)).toAdd = _
  rw [hD,cartierGermOrder_principal,← hq]
  have hne : X.presheaf.germ U x hu a ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hq
    exact q.ne_zero hq.symm
  by_cases hx : coheight x = 1
  · exact ord_of_local_equation hx hne
  · rw [X.ord_eq_zero_of_coheight_neq_one hx]
    suffices hz : (length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ Ideal.span {X.presheaf.germ U x hu a})).toNat = 0 by simp [hz]
    by_contra hn
    have hc := principal_finite_multiplicity_dimension hne hn
    rw [ringKrullDim_stalk_eq_coheight] at hc
    exact hx (by exact_mod_cast hc)

end TruthMines.Core.Geometry.EtaleMotives
