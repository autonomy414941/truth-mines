/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.SectionIntersectionSupport

/-! # Commutativity of proper intersections of two Cartier sections
Two effective Cartier divisors meeting properly on a variety define the same
algebraic cycle in either order, before passing to rational equivalence.
The individual zero schemes need not be reduced or Cohen–Macaulay. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order Module
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] [IsIntegral X] {M N : X.Modules}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem successiveSectionIntersection_at_codimension_two (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N)
    (s : Γ(M,⊤)) (hs : s ≠ 0) (t : Γ(N,⊤)) (hp : sectionMeetsProperly hM s t)
    (x : X) (hx : coheight x = 2) (e : RationalFrame M) (f : RationalFrame N) (he : x ∈ e.U) (hf : x ∈ f.U) :
    successiveSectionIntersection hM hN s t hp x =
      localEquationIndex (sectionLocalEquation t f hf) (modEqn (sectionLocalEquation s e he)) := by
  let := noetherian_of_immersion (sectionZeroImmersion hM s)
  by_cases hi : x ∈ Set.range (sectionZeroImmersion hM s)
  · obtain ⟨z,rfl⟩ := hi
    exact successiveSectionIntersection_local hM hN s t hp z (sectionZeroScheme_coheight_one hM s hs z hx) e f he hf
  · have hzero : successiveSectionIntersection hM hN s t hp x = 0 := by
      apply cycleExtend_apply_outside (X := sectionZeroScheme hM s) (Y := X)
      exact hi
    rw [hzero]
    let a := sectionLocalEquation s e he
    have hu := sectionLocalEquation_unit_of_outside hM s hi e he
    haveI : Subsingleton (modEqn a) := Ideal.Quotient.subsingleton_iff.mpr
      (Ideal.span_singleton_eq_top.mpr hu)
    simp [localEquationIndex]

/-- Proper intersection of the two zero divisors of nonzero sections is
symmetric already on integral cycles. Both sections are on actual invertible
sheaves; properness is checked on the genuine components of the zero schemes. -/
theorem successiveSectionIntersection_comm {K : Type u} [Field K] (v : X ⟶ Spec (.of K))
    [LocallyOfFiniteType v] (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N)
    (s : Γ(M,⊤)) (t : Γ(N,⊤)) (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : sectionMeetsProperly hM s t) (hts : sectionMeetsProperly hN t s) :
    successiveSectionIntersection hM hN s t hst = successiveSectionIntersection hN hM t s hts := by
  ext x
  by_cases hx : coheight x = 2
  · let e := pointFrame hM x
    let f := pointFrame hN x
    have he := mem_pointFrame hM x
    have hf := mem_pointFrame hN x
    rw [successiveSectionIntersection_at_codimension_two hM hN s hs t hst x hx e f he hf,
      successiveSectionIntersection_at_codimension_two hN hM t ht s hts x hx f e hf he]
    exact iteratedEquationIndex_swap (sectionLocalEquation_nonzero hM s hs e he)
      (sectionLocalEquation_nonzero hN t ht f hf)
  · have h₁ := not_ne_iff.mp (fun h ↦ hx (successiveSectionIntersection_codimension v hM hN s hs t hst h))
    have h₂ := not_ne_iff.mp (fun h ↦ hx (successiveSectionIntersection_codimension v hN hM t ht s hts h))
    exact h₁.trans h₂.symm

end TruthMines.Core.Geometry.EtaleMotives
