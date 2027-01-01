/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrimeCurveTameFunction

/-! # Intrinsic normalized tame functions on geometric prime divisors -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order IsLocalRing
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s]

theorem prime_stalk_height (x : X) (hx : coheight x = 1) :
    (maximalIdeal (X.presheaf.stalk x)).height = 1 := by
  have hd : ringKrullDim (X.presheaf.stalk x) = 1 := by rw [ringKrullDim_stalk_eq_coheight,hx]; rfl
  exact WithBot.coe_injective ((IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := X.presheaf.stalk x)).trans hd)

/-- A single element of the residue field at the prime divisor, independent of any
codimension-two center on it. The first boundary uses *all* normalization branches. -/
def schemeTameFunction (x : X) (hx : coheight x = 1) (a b : X.functionFieldˣ) : (X.residueField x)ˣ := by
  let S := X.presheaf.stalk x
  letI : Algebra k S := (ChowPush.stalkScalar s x).hom.toAlgebra
  letI : Algebra.EssFiniteType k S := stalkScalar_essentiallyFiniteType s x
  exact closedTameFunction k S X.functionField (prime_stalk_height x hx) a b

/-- Every specialization reads back the same prime-divisor tame function. On scalars
the comparison is the actual generization of germs followed by evaluation at x. -/
theorem stalk_symbol_eq_scheme_function (z : X) (p : PrimeSpectrum (X.presheaf.stalk z))
    (hp : p.asIdeal.height = 1) (x : X) (he : X.fromSpecStalk z p = x) (h : x ⤳ z)
    (a b : X.functionFieldˣ) :
    let R := X.presheaf.stalk z
    letI : Algebra k R := (ChowPush.stalkScalar s z).hom.toAlgebra
    letI : Algebra.EssFiniteType k R := stalkScalar_essentiallyFiniteType s z
    let hx : coheight x = 1 := he ▸ (stalkFlag_coheight z p).trans hp
    ∃ e : p.asIdeal.ResidueField ≃+* X.residueField x,
      (∀ r : R, e (algebraMap R p.asIdeal.ResidueField r) =
        X.residue x (X.presheaf.stalkSpecializes h r)) ∧
      Units.map e.toMonoidHom (surfaceSymbol k R p hp a b) = schemeTameFunction s x hx a b := by
  subst x
  let R := X.presheaf.stalk z
  let S := X.presheaf.stalk (X.fromSpecStalk z p)
  let ψ := X.presheaf.stalkSpecializes h
  letI : Algebra R S := ψ.hom.toAlgebra
  let e : S ≃ₐ[R] Localization.AtPrime p.asIdeal :=
    { stalkFlagEquiv z p with commutes' := stalkFlagEquiv_specializes z p }
  letI : IsLocalization.AtPrime S p.asIdeal := IsLocalization.isLocalization_of_algEquiv _ e.symm
  letI : IsScalarTower R S X.functionField := IsScalarTower.of_algebraMap_eq (fun r ↦ (generize_algebraMap h r).symm)
  letI : Algebra k R := (ChowPush.stalkScalar s z).hom.toAlgebra
  letI : Algebra.EssFiniteType k R := stalkScalar_essentiallyFiniteType s z
  letI : Algebra k S := (ChowPush.stalkScalar s _).hom.toAlgebra
  letI : Algebra.EssFiniteType k S := stalkScalar_essentiallyFiniteType s _
  exact prime_restriction_to_closed_function k p hp a b (prime_stalk_height _ ((stalkFlag_coheight z p).trans hp))

/-- At the generic point the residue field is the actual rational function field.
This is an isomorphism, not a choice of lift of a rational residue at a closed point. -/
def genericFunctionResidueEquiv (Y : Scheme.{u}) [IsIntegral Y] :
    Y.functionField ≃+* Y.residueField (genericPoint Y) :=
  RingEquiv.ofBijective (Y.residue (genericPoint Y)).hom
    ⟨(Y.residue (genericPoint Y)).hom.injective, IsLocalRing.residue_surjective⟩

/-- The actual rational function on an integral divisor cut out by the first tame
boundary. Both ambient functions may have divisors supported on this component. -/
def primeCurveTameFunction (W : IntegralSubscheme X) (hx : coheight (W.inclusion (genericPoint W.carrier)) = 1)
    (a b : X.functionFieldˣ) : W.carrier.functionFieldˣ :=
  Units.map (genericFunctionResidueEquiv W.carrier).symm.toMonoidHom
    (Units.map (W.inclusion.residueFieldMap (genericPoint W.carrier)).hom.toMonoidHom
      (schemeTameFunction s _ hx a b))

/-- The local second boundary at a flag of a possibly singular geometric surface is
the Weil coefficient of the *same* principal divisor on the integral component.
There is no proper-intersection or Cartier-equation avoidance hypothesis. -/
theorem surfaceFlag_eq_primeCurve_order [_root_.AlgebraicGeometry.IsNoetherian X]
    (W : IntegralSubscheme X) (w : W.carrier) (hz : coheight (W.inclusion w) = 2)
    (hx : coheight (W.inclusion (genericPoint W.carrier)) = 1) (a b : X.functionFieldˣ) :
    let z := W.inclusion w
    let R := X.presheaf.stalk z
    letI : Algebra k R := (ChowPush.stalkScalar s z).hom.toAlgebra
    letI : Algebra.EssFiniteType k R := stalkScalar_essentiallyFiniteType s z
    let hd : ringKrullDim R = 2 := by rw [ringKrullDim_stalk_eq_coheight,hz]; rfl
    surfaceFlag k R hd (stalkKernelPrime W.inclusion w) a b =
      W.carrier.ord (primeCurveTameFunction s W hx a b).val w := by
  let z := W.inclusion w
  let R := X.presheaf.stalk z
  let η := genericPoint W.carrier
  let i := W.inclusion
  let hη := (genericPoint_spec W.carrier).specializes (Set.mem_univ w)
  let h := i.base.hom.map_specializes hη
  let p := stalkKernelPrime i w
  letI : Algebra k R := (ChowPush.stalkScalar s z).hom.toAlgebra
  letI : Algebra.EssFiniteType k R := stalkScalar_essentiallyFiniteType s z
  have hp : p.asIdeal.height = 1 := by rw [← stalkFlag_coheight z p,stalkKernelPrime_point]; exact hx
  have hd : ringKrullDim R = 2 := by rw [ringKrullDim_stalk_eq_coheight,hz]; rfl
  obtain ⟨e,he,ht⟩ := stalk_symbol_eq_scheme_function s z p hp (i η) (stalkKernelPrime_point i w) h a b
  let G := genericFunctionResidueEquiv W.carrier
  let φ := G.symm.toRingHom.comp ((i.residueFieldMap η).hom.comp e.toRingHom)
  have hφ (r : R) : φ (algebraMap R p.asIdeal.ResidueField r) =
      algebraMap (W.carrier.presheaf.stalk w) W.carrier.functionField (i.stalkMap w r) := by
    apply G.injective
    change G (G.symm ((i.residueFieldMap η) (e _))) = G _
    rw [RingEquiv.apply_symm_apply,he]
    have hnat : (i.residueFieldMap η) (X.residue _ (X.presheaf.stalkSpecializes h r)) =
        (W.carrier.residue η) (i.stalkMap η (X.presheaf.stalkSpecializes h r)) :=
      congr($(CommRingCat.hom_ext_iff.mp (Scheme.residue_residueFieldMap i η)) (X.presheaf.stalkSpecializes h r))
    rw [hnat,i.stalkSpecializes_stalkMap_apply η w hη r]
    rfl
  have hbase (r : R ⧸ p.asIdeal) : φ (algebraMap (R ⧸ p.asIdeal) p.asIdeal.ResidueField r) =
      algebraMap (W.carrier.presheaf.stalk w) W.carrier.functionField (closedComponentStalkEquiv W w r) := by
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective r
    exact hφ v
  let t := surfaceSymbol k R p hp a b
  have ht' : φ t.val = (primeCurveTameFunction s W hx a b).val :=
    congrArg (fun u : (X.residueField (i η))ˣ ↦ G.symm ((i.residueFieldMap η) u.val)) ht
  have hw := stalkFlag_component_coheight W w hz hx
  have := surfacePrimeQuotient_krullDimLE hd p hp
  have : Ring.KrullDimLE 1 (W.carrier.presheaf.stalk w) := Ring.krullDimLE_iff.mpr (by
    rw [ringKrullDim_stalk_eq_coheight,hw]; rfl)
  change surfaceFlag k R hd p a b = W.carrier.ord (primeCurveTameFunction s W hx a b).val w
  rw [show surfaceFlag k R hd p a b = DivisorTame.residueOrder p hp hd t by simp [surfaceFlag,hp,t],
    W.carrier.ord_eq_unzero_ordHom hw (primeCurveTameFunction s W hx a b).ne_zero, WithZero.toAdd_unzero_eq_log, ← ht']
  exact congrArg WithZero.log (order_fraction_map (closedComponentStalkEquiv W w) φ hbase t.val).symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
