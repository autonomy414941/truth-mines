import CasselsUnramifiedPrereq
import CasselsH2FiniteFixedUnitsScratch
import Mathlib.FieldTheory.Galois.Infinite

open CategoryTheory Rep TopRep groupCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open FiniteCochainScratch CasselsNativeResidualScratch CasselsFiniteNativeGlueScratch
open CasselsH2NativeInflationKernelScratch CasselsH2FiniteFixedUnitsScratch
open IntermediateField AlgEquiv
open scoped Topology

set_option autoImplicit false
noncomputable section

namespace CasselsAbsoluteFiniteTwoCocyclesScratch

attribute [local instance] CasselsH2FiniteFieldTowersScratch.finiteUnitAction

variable {B : Type} [Field B] [CharZero B]

abbrev GA (B : Type) [Field B] := Gal(AlgebraicClosure B/B)

abbrev closedOfOpen (N : OpenNormalSubgroup (GA B)) : ClosedSubgroup (GA B) :=
  ⟨N.toSubgroup,N.toOpenSubgroup.isClosed⟩

/-- The actual finite normal fixed field of an open normal subgroup. -/
def finiteStageOfOpen (N : OpenNormalSubgroup (GA B)) :
    FiniteGaloisIntermediateField B (AlgebraicClosure B) := by
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let F := IntermediateField.fixedField N.toSubgroup
  have hep : F.fixingSubgroup = N.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField (closedOfOpen N)
  have hF := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois F).1 (by
    rw [hep]
    exact ⟨N.toOpenSubgroup.isOpen',N.isNormal'⟩)
  exact { toIntermediateField := F, finiteDimensional := hF.1, isGalois := hF.2 }

theorem finiteStageOfOpen_eq_fixed (N : OpenNormalSubgroup (GA B)) :
    (finiteStageOfOpen N).toIntermediateField = IntermediateField.fixedField N.toSubgroup := rfl

abbrev finiteStageQuotientEquiv (N : OpenNormalSubgroup (GA B)) :
    GA B ⧸ N.toSubgroup ≃* Gal(finiteStageOfOpen N/B) := by
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let : (closedOfOpen N).Normal := N.isNormal'
  exact InfiniteGalois.normalAutEquivQuotient (closedOfOpen N)

theorem quotient_equiv_is_restriction (N : OpenNormalSubgroup (GA B)) (s : GA B) :
    finiteStageQuotientEquiv N (QuotientGroup.mk' N.toSubgroup s) =
      AlgEquiv.restrictNormalHom (finiteStageOfOpen N).toIntermediateField s := by
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let : (closedOfOpen N).Normal := N.isNormal'
  exact InfiniteGalois.normalAutEquivQuotient_apply (closedOfOpen N) s

abbrev finiteStageUnitIncl (E : FiniteGaloisIntermediateField B (AlgebraicClosure B)) :
    Additive Eˣ →ₗ[ℤ] Additive (AlgebraicClosure B)ˣ :=
  (Units.map E.toIntermediateField.val.toRingHom.toMonoidHom).toAdditive.toIntLinearMap

omit [CharZero B] in
theorem finiteStageUnitIncl_injective (E : FiniteGaloisIntermediateField B (AlgebraicClosure B)) :
    Function.Injective (finiteStageUnitIncl E) := by
  intro x y h
  apply Additive.toMul.injective
  exact Units.map_injective E.toIntermediateField.val.injective (congrArg Additive.toMul h)

omit [CharZero B] in
theorem inclUnit_restrict_equivariant
    (E : FiniteGaloisIntermediateField B (AlgebraicClosure B))
    (s : GA B) (a : Additive Eˣ) :
    finiteStageUnitIncl E
      ((Rep.ofAlgebraAutOnUnits B E).ρ (AlgEquiv.restrictNormalHom E.toIntermediateField s) a) =
      (AbsoluteUnitTop B).ρ s (finiteStageUnitIncl E a) := by
  apply congrArg Additive.ofMul
  apply Units.ext
  change ((AlgEquiv.restrictNormalHom E.toIntermediateField s) a.toMul.val).val = s a.toMul.val.val
  exact AlgEquiv.restrictNormalHom_apply E.toIntermediateField s a.toMul.val

private def inhomToTuple {G : Type} [Group G] (s t : G) : Fin 3 → G :=
  ![1,s,s*t]

private theorem quotientTuple_eq {G H : Type} [Group G] [Group H] (q : G →* H) (s t : G) :
    (fun i => q (inhomToTuple s t i)) = inhomToTuple (q s) (q t) := by
  funext i
  fin_cases i <;> simp [inhomToTuple]

private theorem cocycle_on_surjective_quotient {G H : Type} [Group G] [Group H]
    (A : Rep ℤ H) (U : Rep ℤ G) (q : G →* H) (hq : Function.Surjective q)
    (φ : A →ₗ[ℤ] U) (hi : Function.Injective φ)
    (he : ∀ s x, φ (A.ρ (q s) x) = U.ρ s (φ x))
    (z : H × H → A) (r : G → G → U)
    (hr : ∀ s t, φ (z (q s,q t)) = r s t)
    (hd : ∀ s t u, U.ρ s (r t u) - r (s*t) u + r s (t*u) - r s t = 0) :
    z ∈ cocycles₂ A := by
  apply (mem_cocycles₂_def z).2
  intro a b c
  obtain ⟨s,rfl⟩ := hq a
  obtain ⟨t,rfl⟩ := hq b
  obtain ⟨u,rfl⟩ := hq c
  apply hi
  rw [map_zero,map_sub,map_add,map_sub,he,hr,← map_mul,← map_mul,hr,hr,hr]
  exact hd s t u

/-- Every actual locally constant absolute unit 2-cocycle is precisely
the inflation of a cocycle on an actual finite Galois stage. Finite
argument descent and fixed-field descent of values use the same stage. -/
theorem absolute_two_cocycle_finite_stage (r : GA B → GA B → AbsoluteUnitTop B)
    (hr : IsLocallyConstant (fun p : GA B × GA B => r p.1 p.2))
    (hd : ∀ s t u : GA B, (AbsoluteUnitTop B).ρ s (r t u) - r (s*t) u +
      r s (t*u) - r s t = 0) :
    ∃ E : FiniteGaloisIntermediateField B (AlgebraicClosure B),
      ∃ z : cocycles₂ (Rep.ofAlgebraAutOnUnits B E), ∀ s t : GA B,
        finiteStageUnitIncl E
          (z (AlgEquiv.restrictNormalHom E.toIntermediateField s,
              AlgEquiv.restrictNormalHom E.toIntermediateField t)) = r s t := by
  let X := AbsoluteUnitTop B
  let : IsGalois B (AlgebraicClosure B) := ⟨⟩
  let : CompactSpace (GA B) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B))
  let f (q : Fin 3 → GA B) : Additive (AlgebraicClosure B)ˣ := barTwo X r q
  have hf : IsLocallyConstant f := barTwo_locallyConstant X r hr (absoluteUnitOrbit B)
  have hEqv (g : GA B) (x : Fin 3 → GA B) :
      f (fun i => g * x i) = (g • f x : Additive (AlgebraicClosure B)ˣ) := by
    have h := barTwo_equivariant X r g (fun i => g * x i)
    have hInv : (fun i => g⁻¹ * (g * x i)) = x := by
      funext i
      simp only [inv_mul_cancel_left]
    change X.ρ g (f (fun i => g⁻¹ * (g * x i))) = f (fun i => g * x i) at h
    change f (fun i => g * x i) = X.ρ g (f x)
    rw [hInv] at h
    exact h.symm
  obtain ⟨N,fN,hN⟩ := locallyConstant_equivariant_tuple_factors f hf hEqv
  let E := finiteStageOfOpen N
  let e := finiteStageQuotientEquiv N
  let q : GA B →* Gal(E/B) := AlgEquiv.restrictNormalHom E.toIntermediateField
  let q₀ := QuotientGroup.mk' N.toSubgroup
  have hq (s : GA B) : e (q₀ s) = q s := quotient_equiv_is_restriction N s
  have hqSurj : Function.Surjective q :=
    AlgEquiv.restrictNormalHom_surjective (F := B) (K₁ := E) (E := AlgebraicClosure B)
  let Φ : Additive Eˣ ≃+ fixedA (A := Additive (AlgebraicClosure B)ˣ) N.toSubgroup :=
    fixedFieldUnitsEquiv N.toSubgroup
  let z (t : Gal(E/B) × Gal(E/B)) : Additive Eˣ :=
    Φ.symm ⟨(fN (inhomToTuple (e.symm t.1) (e.symm t.2))).val,
      (fN (inhomToTuple (e.symm t.1) (e.symm t.2))).prop⟩
  have hz (s t : GA B) : finiteStageUnitIncl E (z (q s,q t)) = r s t := by
    have he (s : GA B) : e.symm (q s) = q₀ s := by rw [← hq,e.symm_apply_apply]
    have hEval : f (inhomToTuple s t) = r s t := by
      change X.ρ 1 (r (1⁻¹*s) (s⁻¹*(s*t))) = r s t
      rw [inv_one,one_mul,inv_mul_cancel_left,map_one]
      rfl
    have hAux : finiteStageUnitIncl E (z (q s,q t)) =
        (fN (inhomToTuple (q₀ s) (q₀ t))).val := by
      change (Φ (Φ.symm ⟨(fN (inhomToTuple (e.symm (q s)) (e.symm (q t)))).val,_⟩)).val = _
      rw [Φ.apply_symm_apply,he,he]
    have hTuple : (fN (inhomToTuple (q₀ s) (q₀ t))).val = f (inhomToTuple s t) :=
      (congrArg (fun a => (fN a).val) (quotientTuple_eq q₀ s t).symm).trans (hN _)
    exact hAux.trans (hTuple.trans hEval)
  let A := Rep.ofAlgebraAutOnUnits B E
  let U := AbsoluteUnitRep B
  have hC : (z : Gal(E/B) × Gal(E/B) → A) ∈ cocycles₂ A :=
    cocycle_on_surjective_quotient A U q hqSurj (finiteStageUnitIncl E)
      (finiteStageUnitIncl_injective E) (inclUnit_restrict_equivariant E) z r hz hd
  exact ⟨E,⟨z,hC⟩,hz⟩

#print axioms absolute_two_cocycle_finite_stage

end CasselsAbsoluteFiniteTwoCocyclesScratch
