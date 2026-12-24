/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.AffineBundleChow
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.KrullDimension.PID

/-! # A principal closed point on an integral affine curve
For an actual prime ideal which is principal and maximal of height one, the
divisor of its generator is the single closed point with multiplicity one.
This will remove horizontal components in the affine-line homotopy argument.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme Order IsLocalRing Module
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable (R : CommRingCat.{u}) [IsDomain R] [IsNoetherianRing R]

private theorem length_residue_one (A : Type u) [CommRing A] [IsLocalRing A] :
    length A (A ⧸ maximalIdeal A) = 1 := by
  rw [Module.length_eq_one_iff,
    isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective (S := A ⧸ maximalIdeal A)
      Ideal.Quotient.mk_surjective]
  let := Ideal.Quotient.field (maximalIdeal A)
  exact instIsSimpleModule (A ⧸ maximalIdeal A)

set_option backward.isDefEq.respectTransparency.types false in
theorem principalCycle_of_principal_maximal (p : PrimeSpectrum R)
    (hp : p.asIdeal.height = 1) (hm : p.asIdeal.IsMaximal)
    (a : R) (ha : a ≠ 0) (hspan : Ideal.span {a} = p.asIdeal) :
    principalCycle (algebraMap R (Spec R).functionField a) =
      pointBasisOne (Spec R) (p : Spec R) := by
  let X := Spec R
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
  let q := algebraMap R X.functionField a
  have hq : q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R X.functionField)).mpr ha
  let π (x : X) : X.presheaf.stalk x := StructureSheaf.toStalk R x a
  have hval (x : X) :
      algebraMap (X.presheaf.stalk x) X.functionField (π x) = q :=
    X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x) trivial ((Scheme.ΓSpecIso R).inv a)
  have hn (x : X) : π x ≠ 0 := by
    intro hz
    exact hq ((hval x).symm.trans ((congrArg (algebraMap (X.presheaf.stalk x) X.functionField) hz).trans (map_zero _)))
  ext x
  change X.ord q x = Finsupp.single (p : X) (1 : ℤ) x
  rw [Finsupp.single_apply]
  by_cases he : p = x
  · subst x
    rw [ite_eq_left (Eq.refl _),← hval p,ord_of_local_equation ((idealHeight_eq_coheight R p).symm.trans hp) (hn p)]
    let A := X.presheaf.stalk (p : X)
    let : Algebra R A := (StructureSheaf.toStalk R p).hom.toAlgebra
    have : IsLocalization.AtPrime A p.asIdeal := StructureSheaf.IsLocalization.to_stalk (R := R) p
    have hspan' : Ideal.span {π p} = maximalIdeal A := by
      calc
        _ = (Ideal.span {a}).map (algebraMap R A) := by rw [Ideal.map_span,Set.image_singleton]; rfl
        _ = maximalIdeal A := (congrArg (fun I : Ideal R ↦ I.map (algebraMap R A)) hspan).trans
          (IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal A)
    change ((length A (A ⧸ Ideal.span {π p})).toNat : ℤ) = 1
    rw [hspan',length_residue_one]
    rfl
  · rw [ite_eq_right he]
    by_cases hcod : coheight x = 1
    · rw [← hval x,ord_of_local_equation hcod (hn x)]
      have hx : a ∉ (show PrimeSpectrum R from x).asIdeal := by
        intro h
        apply he
        apply PrimeSpectrum.ext
        exact hm.eq_of_le (show PrimeSpectrum R from x).isPrime.ne_top (by
          rw [← hspan,Ideal.span_le,Set.singleton_subset_iff]
          exact h)
      let A := X.presheaf.stalk x
      let : Algebra R A := (StructureSheaf.toStalk R x).hom.toAlgebra
      have : IsLocalization.AtPrime A (show PrimeSpectrum R from x).asIdeal :=
        StructureSheaf.IsLocalization.to_stalk (R := R) x
      have hu : IsUnit (π x) := IsLocalization.map_units (M := (show PrimeSpectrum R from x).asIdeal.primeCompl)
        A ⟨a,hx⟩
      have ho : Ring.ord A (π x) = 0 := Ring.ord_of_isUnit hu
      exact (congrArg (fun e : ℕ∞ ↦ (e.toNat : ℤ)) ho).trans rfl
    · exact X.ord_eq_zero_of_coheight_neq_one hcod q

private theorem exists_principal_point (p : PrimeSpectrum R)
    (hp : p.asIdeal.height = 1) (hm : p.asIdeal.IsMaximal)
    (a : R) (ha : a ≠ 0) (hspan : Ideal.span {a} = p.asIdeal) :
    ∃ q : (Spec R).functionField, q ≠ 0 ∧ principalCycle q = pointBasisOne (Spec R) p :=
  ⟨algebraMap R (Spec R).functionField a,
    (map_ne_zero_iff _ (IsFractionRing.injective R (Spec R).functionField)).mpr ha,
    principalCycle_of_principal_maximal R p hp hm a ha hspan⟩

/-- Every non-generic point of the polynomial line over an arbitrary field
has an actual rational function whose entire divisor is that point, with
coefficient one even if its residue field is inseparable. -/
theorem affineLine_principal_closedPoint (K : Type u) [Field K] (p : PrimeSpectrum (Polynomial K))
    (hp : p.asIdeal ≠ ⊥) :
    ∃ q : (Spec (.of (Polynomial K))).functionField, q ≠ 0 ∧
      principalCycle q = pointBasisOne (Spec (.of (Polynomial K))) p := by
  classical
  let R := CommRingCat.of (Polynomial K)
  have : IsDomain R := inferInstanceAs (IsDomain (Polynomial K))
  have : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (Polynomial K))
  have hm : p.asIdeal.IsMaximal := p.isPrime.isMaximal_of_ne_bot hp
  have hheight := IsPrincipalIdealRing.height_eq_one_of_isMaximal p.asIdeal (Polynomial.not_isField K)
  let a := Submodule.IsPrincipal.generator p.asIdeal
  have hspan : Ideal.span {a} = p.asIdeal := Ideal.span_singleton_generator _
  have ha : a ≠ 0 := by
    intro hz
    apply hp
    rw [← hspan,hz,Ideal.span_singleton_zero]
  exact exists_principal_point (.of (Polynomial K)) p hheight hm a ha hspan

end TruthMines.Core.Geometry.EtaleMotives
