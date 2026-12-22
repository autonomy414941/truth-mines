import CasselsRelativeH2FieldTransportScratch
import CasselsBrauerBocksteinScratch

set_option autoImplicit false
noncomputable section

namespace CasselsRelativeH2BaseEquivScratch

open CategoryTheory Rep groupCohomology
open CasselsRelativeLocalCharacterScratch CasselsBrauerBocksteinScratch
open CasselsRationalCircleTorsionScratch

variable {K L K' L' : Type} [Field K] [Field K'] [Field L] [Field L']
variable [Algebra K L] [Algebra K' L']

variable (α : K ≃+* K') (β : L ≃+* L')
  (h : ∀ k, β (algebraMap K L k) = algebraMap K' L' (α k))

private def transportAut (s : Gal(L/K)) : Gal(L'/K') :=
  AlgEquiv.ofRingEquiv (f := (β.symm.trans s.toRingEquiv).trans β) (by
    intro y
    obtain ⟨x,rfl⟩ := α.surjective y
    change β (s (β.symm (algebraMap K' L' (α x)))) = _
    rw [← h,β.symm_apply_apply,s.commutes,h])

private theorem transportAut_apply (s : Gal(L/K)) (x : L') :
    transportAut α β h s x = β (s (β.symm x)) := rfl

include h in
private theorem compatibility_symm (x : K') :
    β.symm (algebraMap K' L' x) = algebraMap K L (α.symm x) := by
  apply β.injective
  rw [β.apply_symm_apply,h,α.apply_symm_apply]

/-- Actual Galois groups are naturally identified by the two field
isomorphisms when the square of scalar inclusions commutes. -/
def relativeAutEquiv : Gal(L/K) ≃* Gal(L'/K') where
  toFun := transportAut α β h
  invFun := transportAut α.symm β.symm (compatibility_symm α β h)
  left_inv := fun s => AlgEquiv.ext fun x => by
    simp only [transportAut_apply,RingEquiv.symm_symm,RingEquiv.symm_apply_apply]
  right_inv := fun s => AlgEquiv.ext fun x => by
    simp only [transportAut_apply,RingEquiv.symm_symm,RingEquiv.apply_symm_apply]
  map_mul' := fun s t => AlgEquiv.ext fun x => by
    simp only [transportAut_apply,AlgEquiv.mul_apply,RingEquiv.symm_apply_apply]

theorem relativeAutEquiv_commutes (s : Gal(L/K)) (x : L) :
    relativeAutEquiv α β h s (β x) = β (s x) := by
  change β (s (β.symm (β x))) = _
  rw [β.symm_apply_apply]

private abbrev unitEquiv (β : L ≃+* L') : Additive Lˣ ≃ₗ[ℤ] Additive L'ˣ :=
  (Units.mapEquiv β.toMulEquiv).toAdditive.toIntLinearEquiv

private theorem coeff_equivariant (s : Gal(L/K)) :
    (unitEquiv β).toLinearMap ∘ₗ (Rep.ofAlgebraAutOnUnits K L).ρ s =
      (Rep.ofAlgebraAutOnUnits K' L').ρ (relativeAutEquiv α β h s) ∘ₗ (unitEquiv β).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  apply Units.ext
  change β (s x.toMul.val) = relativeAutEquiv α β h s (β x.toMul.val)
  exact (relativeAutEquiv_commutes α β h s x.toMul.val).symm

/-- Native cohomology transport also changing the base field. This
allows the same completion and actual subfield of an algebraic closure
to be interchanged, as well as the real/complex archimedean charts. -/
def relativeH2BaseEquiv : relativeH2 K L ≅ relativeH2 K' L' :=
  groupCohomology.mapIso (relativeAutEquiv α β h) (unitEquiv β)
    (coeff_equivariant α β h) 2

/-- The isomorphism transports genuine cyclic classes and changes
the coefficient by the actual field-unit homomorphism. -/
theorem relativeH2BaseEquiv_on_character
    (χ : Gal(L/K) →* Multiplicative rationalModIntegers)
    (x : Additive Lˣ) (hx : ∀ s, (Rep.ofAlgebraAutOnUnits K L).ρ s x = x) :
    ∃ hy : ∀ t, (Rep.ofAlgebraAutOnUnits K' L').ρ t (unitEquiv β x) = unitEquiv β x,
      (relativeH2BaseEquiv α β h).hom (characterBrauer Gal(L/K)
        (Rep.ofAlgebraAutOnUnits K L) x hx χ).toAdd =
      (characterBrauer Gal(L'/K') (Rep.ofAlgebraAutOnUnits K' L') (unitEquiv β x) hy
        (χ.comp (relativeAutEquiv α β h).symm.toMonoidHom)).toAdd := by
  let E := relativeAutEquiv α β h
  let f := E.symm.toMonoidHom
  let U := Rep.ofAlgebraAutOnUnits K L
  let V := Rep.ofAlgebraAutOnUnits K' L'
  let φ : Rep.res f U ⟶ V :=
    Rep.ofHom ⟨(unitEquiv β).toLinearMap,fun t => by
      have ht := coeff_equivariant α β h (E.symm t)
      change (unitEquiv β).toLinearMap ∘ₗ U.ρ (E.symm t) =
        V.ρ (E (E.symm t)) ∘ₗ (unitEquiv β).toLinearMap at ht
      rw [E.apply_symm_apply] at ht
      exact ht⟩
  have hy (t : Gal(L'/K')) : V.ρ t (φ.hom x) = φ.hom x := by
    have hz := hom_comm_apply φ t x
    change φ.hom (U.ρ (f t) x) = _ at hz
    rw [hx] at hz
    exact hz.symm
  refine ⟨hy,?_⟩
  exact characterBrauer_restrict _ f φ χ x hx hy

#print axioms relativeAutEquiv_commutes
#print axioms relativeH2BaseEquiv_on_character

end CasselsRelativeH2BaseEquivScratch
