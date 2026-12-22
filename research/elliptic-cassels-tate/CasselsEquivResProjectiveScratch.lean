import CasselsNativeInjectiveRestrictionScratch

open CategoryTheory Rep

set_option autoImplicit false
noncomputable section

namespace CasselsEquivResProjectiveScratch

variable {k H G : Type} [CommRing k] [Group H] [Group G]

/-- Restricting a representation along a genuine group isomorphism is
an equivalence, hence preserves projective representations. -/
theorem resEquiv_isEquivalence (e : H ≃* G) :
    (resFunctor (k := k) e.toMonoidHom).IsEquivalence where
  full := full_res _ e.surjective
  essSurj := Functor.essSurj_of_surj <| by
    intro A
    refine ⟨res e.symm.toMonoidHom A,?_⟩
    change Rep.of ((A.ρ.comp e.symm.toMonoidHom).comp e.toMonoidHom) = Rep.of A.ρ
    apply congrArg (fun r : Representation k H A => Rep.of r)
    ext h x
    change A.ρ (e.symm (e h)) x = A.ρ h x
    rw [e.symm_apply_apply]

/-- Subgroup restriction after relabeling the subgroup by an isomorphism
preserves projective resolutions (needed for the actual local Galois group). -/
theorem resSubgroupEquiv_preservesProjective (S : Subgroup G) (e : H ≃* S) :
    (resFunctor (k := k) (S.subtype.comp e.toMonoidHom)).PreservesProjectiveObjects := by
  letI := resEquiv_isEquivalence (k := k) e
  change ((resFunctor (k := k) S.subtype) ⋙ (resFunctor (k := k) e.toMonoidHom)).PreservesProjectiveObjects
  infer_instance

#print axioms resSubgroupEquiv_preservesProjective

end CasselsEquivResProjectiveScratch
