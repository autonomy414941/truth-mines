/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveReciprocalCharts
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CyclePushFunctor
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldChowNormalization
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Polynomial.Ideal

/-! # Divisor and degree of the projective coordinate
Over any field its simple zero and simple pole are distinct rational points.
Multiplicities are computed using Mathlib's local scheme-theoretic order. -/

@[expose] public noncomputable section
open Classical _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Polynomial
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
universe u
variable (K : Type u) [Field K]
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev originSection : baseScheme K ⟶ affineScheme K :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))
abbrev affineOrigin : affineScheme K := originSection K (⊥ : PrimeSpectrum K)

private theorem origin_ideal : (affineOrigin K).asIdeal = Ideal.span {(Polynomial.X : K[X])} := by
  change RingHom.ker (Polynomial.evalRingHom (0 : K)) = _
  simp [Polynomial.ker_evalRingHom]

private instance origin_maximal : (affineOrigin K).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom (0 : K))
    (fun a ↦ ⟨Polynomial.C a,Polynomial.eval_C⟩)

theorem variable_notMem (p : affineScheme K) (hp : p ≠ affineOrigin K) : Polynomial.X ∉ p.asIdeal := by
  intro h
  apply hp
  apply PrimeSpectrum.ext
  symm
  apply (origin_maximal K).eq_of_le p.isPrime.ne_top
  rw [origin_ideal]
  simpa using h

private theorem affineInc_inj (R : CommRingCat.{u}) [IsDomain R] : Function.Injective (affineInc R) :=
  IsFractionRing.injective R (Spec R).functionField

private theorem affineRatFunction_algebraMap (R : CommRingCat.{u}) [IsDomain R] (a : R) :
    affineRatFunction R (algebraMap R (FractionRing R) a) = affineInc R a :=
  (FractionRing.algEquiv R (Spec R).functionField).commutes a

theorem affineParameter_ne_zero : affineParameter K ≠ 0 := by
  apply (map_ne_zero_iff _ (affineInc_inj (CommRingCat.of K[X]))).2
  exact Polynomial.X_ne_zero

private theorem affine_order_away (p : affineScheme K) (hp : p ≠ affineOrigin K) :
    (affineScheme K).ord (affineParameter K) p = 0 := by
  by_cases h1 : coheight p = 1
  · apply ((affineScheme K).ord_eq_iff h1 (affineParameter_ne_zero K)).mpr
    have : Ring.KrullDimLE 1 ((affineScheme K).presheaf.stalk p) :=
      krullDimLE_of_coheight_le (by simpa using h1.le)
    change Ring.ordFrac _ (affineParameter K) = 1
    rw [show affineParameter K = algebraMap ((affineScheme K).presheaf.stalk p) _
      (StructureSheaf.toStalk (CommRingCat.of K[X]) p Polynomial.X) from (stalk_fraction_tower p Polynomial.X).symm]
    apply Ring.ordFrac_of_isUnit
    let R := CommRingCat.of K[X]
    have he : (StructureSheaf.stalkIso R p) (algebraMap R (Localization.AtPrime p.asIdeal) Polynomial.X) =
        (StructureSheaf.toStalk R p) Polynomial.X := (StructureSheaf.stalkIso R p).commutes Polynomial.X
    exact he ▸ (IsLocalization.map_units (Localization.AtPrime p.asIdeal)
      (⟨Polynomial.X, variable_notMem K p hp⟩ : p.asIdeal.primeCompl)).map (StructureSheaf.stalkIso R p)
  · exact (affineScheme K).ord_eq_zero_of_coheight_neq_one h1 _

private theorem origin_coheight : coheight (affineOrigin K) = 1 := by
  rw [← idealHeight_eq_coheight (CommRingCat.of K[X]) (affineOrigin K)]
  exact IsPrincipalIdealRing.height_eq_one_of_isMaximal _ (Polynomial.not_isField K)

private theorem affine_order_origin : (affineScheme K).ord (affineParameter K) (affineOrigin K) = 1 := by
  let p := (affineOrigin K).asIdeal
  let S := Localization.AtPrime p
  let F := FractionRing K[X]
  have hp : p ≠ ⊥ := by
    rw [show p = _ from origin_ideal K,ne_eq,Ideal.span_singleton_eq_bot]
    exact Polynomial.X_ne_zero
  have : IsDiscreteValuationRing S := (isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mp
    (inferInstance : IsDedekindDomain K[X])).2 p hp inferInstance
  have hpi : Irreducible (algebraMap K[X] S Polynomial.X) := by
    apply IsDiscreteValuationRing.irreducible_iff_uniformizer _ |>.mpr
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := p)]
    conv_lhs => arg 2; rw [show p = _ from origin_ideal K]
    rw [Ideal.map_span,Set.image_singleton]
  have hx : algebraMap K[X] F Polynomial.X ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr Polynomial.X_ne_zero
  rw [show affineParameter K = affineRatFunction (CommRingCat.of K[X]) (algebraMap K[X] F Polynomial.X)
    from (affineRatFunction_algebraMap (.of K[X]) Polynomial.X).symm]
  rw [affine_ord _ (origin_coheight K) _ hx]
  change WithZero.log (Ring.ordFrac S (algebraMap K[X] F Polynomial.X)) = 1
  rw [IsScalarTower.algebraMap_apply K[X] S F,Ring.ordFrac_irreducible hpi,WithZero.log_exp]

abbrev mark (b : Bool) : lineScheme K := chartMap K b (affineOrigin K)

theorem order_own_chart (b : Bool) (p : affineScheme K) :
    (lineScheme K).ord (parameter K b) (chartMap K b p) =
      if p = affineOrigin K then 1 else 0 := by
  rw [← order_restrict_open (chartMap K b),restrict_parameter]
  split_ifs with hp
  · exact hp ▸ affine_order_origin K
  · exact affine_order_away K p hp

private theorem parameter_orders_sum (x : lineScheme K) :
    (lineScheme K).ord (parameter K false) x + (lineScheme K).ord (parameter K true) x = 0 := by
  have h := parameter_mul_opposite K
  have hn : parameter K false ≠ 0 ∧ parameter K true ≠ 0 := mul_ne_zero_iff.mp (h ▸ one_ne_zero)
  rw [← (lineScheme K).ord_mul hn.1 hn.2,h]
  have hh := (lineScheme K).ord_mul (x := x) (f := 1) (g := 1) one_ne_zero one_ne_zero
  simp only [one_mul] at hh
  omega

theorem mark_ne : mark K false ≠ mark K true := by
  intro h
  have h₀ := order_own_chart K false (affineOrigin K)
  have hInf := order_own_chart K true (affineOrigin K)
  have hs := parameter_orders_sum K (mark K true)
  change (lineScheme K).ord _ (mark K false) = _ at h₀
  rw [h] at h₀
  change (lineScheme K).ord _ (mark K true) = _ at hInf
  simp only [ite_true] at h₀ hInf
  omega

private theorem chart_covers_point (x : lineScheme K) : ∃ (b : Bool) (p : affineScheme K), chartMap K b p = x := by
  have hx : x ∈ ⨆ b, openOfChart K b := (charts_cover K).symm ▸ (show x ∈ (⊤ : (lineScheme K).Opens) from trivial)
  obtain ⟨b,hb⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨b,?_⟩
  change x ∈ Proj.basicOpen (grading K) (variableAt K b) at hb
  rw [← chartMap_range K b] at hb
  exact hb

/-- The true principal cycle is the difference of the two rational sections. -/
theorem parameter_divisor : principalCycle (parameter K false) =
    (cycleFiniteEquiv (lineScheme K)).symm (Finsupp.single (mark K false) (1 : ℤ)) -
    (cycleFiniteEquiv (lineScheme K)).symm (Finsupp.single (mark K true) (1 : ℤ)) := by
  classical
  ext x
  change (lineScheme K).ord (parameter K false) x =
    Finsupp.single (mark K false) (1 : ℤ) x - Finsupp.single (mark K true) (1 : ℤ) x
  have ht := mark_ne K
  by_cases h0 : x = mark K false
  · subst x
    simpa [Finsupp.single_apply,ht,Ne.symm ht] using order_own_chart K false (affineOrigin K)
  by_cases hi : x = mark K true
  · subst x
    have hs := parameter_orders_sum K (mark K true)
    have h := order_own_chart K true (affineOrigin K)
    change (lineScheme K).ord _ (mark K true) = _ at h
    simp only [ite_true] at h
    simp [ht]
    omega
  simp only [Finsupp.single_apply,ite_eq_right (Ne.symm h0),ite_eq_right (Ne.symm hi),sub_zero]
  obtain ⟨b,p,rfl⟩ := chart_covers_point K x
  cases b
  · have hp : p ≠ affineOrigin K := fun e ↦ h0 (congrArg (chartMap K false) e)
    simpa [hp] using order_own_chart K false p
  · have hp : p ≠ affineOrigin K := fun e ↦ hi (congrArg (chartMap K true) e)
    have h := order_own_chart K true p
    have hs := parameter_orders_sum K (chartMap K true p)
    simp only [ite_eq_right hp] at h
    omega

abbrev markSection (b : Bool) : baseScheme K ⟶ lineScheme K := originSection K ≫ chartMap K b

@[simp] theorem markSection_toBase (b : Bool) : markSection K b ≫ toBase K = 𝟙 _ := by
  rw [markSection,Category.assoc,chartMap_toBase]
  change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) ≫ _ = _
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact (congrArg (fun h : K →+* K ↦ Spec.map (CommRingCat.ofHom h)) (RingHom.ext (fun x ↦ Polynomial.eval_C))).trans (Spec.map_id _)

/-- Both marked points have residue degree one, since both are genuine
sections over the actual base field. -/
theorem mark_degree (b : Bool) : (toBase K).residueDegree (mark K b) = 1 := by
  let x : baseScheme K := (⊥ : PrimeSpectrum K)
  have h := scheme_residueDegree_comp (markSection K b) (toBase K) x
  rw [markSection_toBase,Scheme.Hom.residueDegree_id] at h
  exact Nat.eq_one_of_mul_eq_one_right h.symm

/-- The divisor of the coordinate has degree zero for the unmodified
Mathlib degree (including genuine residue-field multiplicities). -/
theorem coordinate_degree_zero :
    AlgebraicCycle.degree (toBase K) (principalCycle (parameter K false)) = 0 := by
  classical
  rw [parameter_divisor,map_sub]
  change AlgebraicCycle.degree (toBase K) (Function.locallyFinsuppWithin.single (mark K false) (1 : ℤ)) -
    AlgebraicCycle.degree (toBase K) (Function.locallyFinsuppWithin.single (mark K true) (1 : ℤ)) = 0
  simp [AlgebraicCycle.degree_single,mark_degree]

instance : IsClosedImmersion (originSection K) := IsClosedImmersion.spec_of_surjective _
  (fun a ↦ ⟨Polynomial.C a,Polynomial.eval_C⟩)

private theorem mark_coeff (b : Bool) :
    AlgebraicCycle.mapCoeff (toBase K) (CycleDimensionFunction.ofField (toBase K)).dim
      (CycleDimensionFunction.ofField (𝟙 (baseScheme K))).dim (mark K b) = 1 := by
  let s := markSection K b
  have : LocallyOfFiniteType s := inferInstanceAs (LocallyOfFiniteType (originSection K ≫ chartMap K b))
  let x : baseScheme K := (⊥ : PrimeSpectrum K)
  have h := fieldDimension_image_le s (toBase K) x
  simp only [show s ≫ toBase K = 𝟙 _ from markSection_toBase K b,point_dim] at h
  change (CycleDimensionFunction.ofField (toBase K)).dim (mark K b) ≤ 0 at h
  have hn : 0 ≤ (CycleDimensionFunction.ofField (toBase K)).dim (mark K b) := Int.natCast_nonneg _
  simp [AlgebraicCycle.mapCoeff,le_antisymm h hn,point_dim,mark_degree]

theorem coordinate_push_zero : nativePushHom (toBase K) (CycleDimensionFunction.ofField (toBase K)).dim
    (CycleDimensionFunction.ofField (𝟙 (baseScheme K))).dim (principalCycle (parameter K false)) = 0 := by
  classical
  rw [parameter_divisor,map_sub,nativePushHom_single,nativePushHom_single,mark_coeff,mark_coeff]
  rw [Subsingleton.elim (toBase K (mark K false)) (toBase K (mark K true)),sub_self]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
