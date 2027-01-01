/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperChowPush
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteFiberDegree
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SemilocalDivisorLength
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CompatibleFlatChowPull
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! # Finite flat multiplicities and the trace on Chow groups -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function Algebra
open scoped TensorProduct Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u

/-- A finite free cover of a local Artin ring has total branch multiplicity
equal to its rank times the multiplicity of the base. The branches carry their
actual residue-field degrees, rather than just the lengths of the upper rings. -/
theorem finiteFree_localMultiplicity {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsArtinianRing A] [Algebra A B] [Module.Free A B]
    [Module.Finite A B] :
    ∑ᶠ q : MaximalSpectrum B,
      localRingMultiplicity q.toPrimeSpectrum * (branchDegree (A := A) q : ℕ∞) =
      (Module.finrank A B : ℕ∞) * Module.length A A := by
  let : IsArtinianRing B := IsArtinianRing.of_finite A B
  have hB : IsFiniteLength B B := isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance,inferInstance⟩
  have h := finite_algebra_length (A := A) (B := B) hB
  simp only [localComponentLength_ring] at h
  exact h.symm.trans (Module.length_of_free_of_finite A B)

/-- For the intrinsic grading over a field, a nonzero residue degree already
forces equality of the point dimensions. Thus the native weight filter loses
no finite component and the usual field-degree coefficient can be used. -/
theorem field_mapCoeff_eq_residueDegree {K : Type u} [Field K] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFiniteType f] (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (x : X) :
    AlgebraicCycle.mapCoeff f (CycleDimensionFunction.ofField (f ≫ s)).dim
      (CycleDimensionFunction.ofField s).dim x = f.residueDegree x := by
  by_cases h : f.residueDegree x = 0
  · simp [AlgebraicCycle.mapCoeff,h]
  · let L := Y.residueField (f x)
    let E := X.residueField x
    let : Algebra K L := (pointScalar s (f x)).hom.toAlgebra
    let : Algebra K E := (pointScalar (f ≫ s) x).hom.toAlgebra
    let : Algebra L E := (f.residueFieldMap x).hom.toAlgebra
    let : IsScalarTower K L E :=
      IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (pointScalar_comp f s x).symm)
    have hfin : Module.Finite L E := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h)
    have hc : trdeg K E = trdeg K L := by
      rw [← trdeg_add_eq K L (A := E), trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic L E), add_zero]
    have he : (CycleDimensionFunction.ofField (f ≫ s)).dim x =
        (CycleDimensionFunction.ofField s).dim (f x) :=
      congrArg (fun d : Cardinal ↦ (d.toNat : ℤ)) hc
    simp [AlgebraicCycle.mapCoeff,he]

/-- At every component of an arbitrary finite flat affine map, the sum over
the actual points of the fibre counts their scheme components with both
generic length and residue degree. No constant-rank or reducedness
assumption is needed. -/
theorem finiteFlat_affine_component {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] [Module.Flat A B] [IsNoetherianRing A]
    (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A) :
    ∑ᶠ q : p.asIdeal.primesOver B,
      localRingMultiplicity (⟨q.1,q.property.1⟩ : PrimeSpectrum B) *
        (q.1.inertiaDeg A : ℕ∞) =
      (Module.rankAtStalk B p : ℕ∞) * localRingMultiplicity p := by
  let R := Localization.AtPrime p.asIdeal
  let T := finiteFiberOrder B p.asIdeal
  let : IsArtinianRing R := by
    rw [isArtinianRing_iff_krullDimLE_zero,Ring.krullDimLE_iff,
      IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal R,Ideal.height_eq_zero_iff.mpr hp]
    simp
  let : Module.Free R T := Module.free_of_flat_of_isLocalRing
  let e := (IsLocalizedModule.linearEquiv p.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl B)
    (IsScalarTower.toAlgHom A B T).toLinearMap).extendScalarsOfIsLocalization p.asIdeal.primeCompl R
  have hr : Module.rankAtStalk B p = Module.finrank R T := e.finrank_eq
  rw [hr]
  refine Eq.trans ?_ (finiteFree_localMultiplicity (A := R) (B := T))
  symm
  apply finsum_eq_of_bijective (finiteFiberEquiv (B := B) p.asIdeal) (finiteFiberEquiv p.asIdeal).bijective
  intro m
  rw [finiteFiber_branchDegree p.asIdeal m]
  congr 1
  let e' := IsLocalization.localizationLocalizationAtPrimeIsoLocalization
    (algebraMapSubmonoid B p.asIdeal.primeCompl) m.asIdeal
  exact (length_of_ringEquiv e'.toRingEquiv).symm

private theorem primeMultip_ne_top_iff {A : Type u} [CommRing A] [IsNoetherianRing A]
    (p : PrimeSpectrum A) : localRingMultiplicity p ≠ ⊤ ↔ p.asIdeal ∈ minimalPrimes A := by
  constructor
  · intro h
    have ht := (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp h)).2
    let : IsArtinianRing (Localization.AtPrime p.asIdeal) := ht
    have hd := Ring.krullDimLE_iff.mp (isArtinianRing_iff_krullDimLE_zero.mp ht)
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal (Localization.AtPrime p.asIdeal)] at hd
    apply Ideal.height_eq_zero_iff.mp
    exact le_antisymm (by exact_mod_cast hd) bot_le
  · intro h
    rw [← localComponentLength_ring]
    exact localComponentLength_ne_top p h A

private theorem finiteFlat_prime_component_iff {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] [Module.Flat A B]
    (p : PrimeSpectrum A) (q : p.asIdeal.primesOver B) :
    q.val ∈ minimalPrimes B ↔ p.asIdeal ∈ minimalPrimes A := by
  let := Ideal.primesOver.isPrime p.asIdeal q
  let := Ideal.primesOver.liesOver p.asIdeal q
  constructor
  · intro hq
    refine ⟨⟨p.isPrime,bot_le⟩,fun r hr hrp ↦ ?_⟩
    by_contra hn
    let := hr.1
    obtain ⟨t,ht,htp,_⟩ := Ideal.exists_ideal_lt_liesOver_of_lt q.val (lt_of_le_not_ge hrp hn)
    exact ht.not_ge (hq.2 ⟨htp,bot_le⟩ ht.le)
  · intro hp
    refine ⟨⟨inferInstance,bot_le⟩,fun r hr hrq ↦ ?_⟩
    by_contra hn
    let := hr.1
    have hl := Ideal.IsIntegral.under_lt_under (R := A) (lt_of_le_not_ge hrq hn)
    have he : q.val.under A = p.asIdeal := (Ideal.primesOver.liesOver p.asIdeal q).over.symm
    rw [he] at hl
    exact hl.not_ge (hp.2 ⟨inferInstance,bot_le⟩ hl.le)

/-- The finite-flat rank identity holds coefficientwise on all points, also
away from all generic components, where both cycles have zero coefficient. -/
theorem finiteFlat_affine_multiplicity {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] [Module.Flat A B] [IsNoetherianRing A]
    (p : PrimeSpectrum A) :
    ∑ᶠ q : p.asIdeal.primesOver B,
      (localRingMultiplicity (⟨q.1,q.property.1⟩ : PrimeSpectrum B)).toNat *
        q.1.inertiaDeg A =
      Module.rankAtStalk B p * (localRingMultiplicity p).toNat := by
  classical
  let : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  let : Finite ↥(p.asIdeal.primesOver B) :=
    (Algebra.QuasiFinite.finite_primesOver (R := A) (S := B) p.asIdeal).to_subtype
  let := Fintype.ofFinite ↥(p.asIdeal.primesOver B)
  by_cases h : p.asIdeal ∈ minimalPrimes A
  · have he := congrArg ENat.toNat (finiteFlat_affine_component (B := B) p h)
    rw [finsum_eq_sum_of_fintype,ENat.toNat_sum] at he
    · simpa [finsum_eq_sum_of_fintype] using he
    · intro q _
      apply WithTop.mul_ne_top
      · exact (primeMultip_ne_top_iff _).2 ((finiteFlat_prime_component_iff p q).2 h)
      · exact ENat.natCast_ne_top _
  · have hb : localRingMultiplicity p = ⊤ := not_ne_iff.mp (fun hn ↦ h ((primeMultip_ne_top_iff p).1 hn))
    have hq (q : p.asIdeal.primesOver B) :
        localRingMultiplicity (⟨q.1,q.property.1⟩ : PrimeSpectrum B) = ⊤ :=
      not_ne_iff.mp (fun hn ↦ h ((finiteFlat_prime_component_iff p q).1 ((primeMultip_ne_top_iff _).1 hn)))
    simp [hb,hq]

set_option backward.isDefEq.respectTransparency false
private theorem genericMultiplicity_spec (A : CommRingCat.{u}) (p : PrimeSpectrum A) :
    genericMultiplicity (Spec A) p = (localRingMultiplicity p).toNat :=
  congrArg ENat.toNat (length_of_ringEquiv (Spec.stalkIso A p).commRingCatIsoToRingEquiv)

private theorem genericMultiplicity_open {X Y : Scheme.{u}} (i : X ⟶ Y) [IsOpenImmersion i] (x : X) :
    genericMultiplicity X x = genericMultiplicity Y (i x) :=
  congrArg ENat.toNat (length_of_ringEquiv (asIso (i.stalkMap x)).symm.commRingCatIsoToRingEquiv)

private theorem finiteFlat_multiplicity_spec {A B : CommRingCat.{u}} [IsNoetherianRing A]
    (φ : A ⟶ B) [IsFinite (Spec.map φ)] [_root_.AlgebraicGeometry.Flat (Spec.map φ)] (y : Spec A) :
    ∑ᶠ x : (Spec.map φ) ⁻¹' {y},
      genericMultiplicity (Spec B) x.val * (Spec.map φ).residueDegree x.val =
      (Spec.map φ).finrank y * genericMultiplicity (Spec A) y := by
  let : Algebra A B := φ.hom.toAlgebra
  let : Module.Finite A B := (IsFinite.SpecMap_iff φ).mp inferInstance
  let : Module.Flat A B := _root_.AlgebraicGeometry.Flat.SpecMap_iff.mp inferInstance
  let e : y.asIdeal.primesOver B ≃ ((Spec.map φ) ⁻¹' {y}) :=
    { toFun := fun q ↦ ⟨⟨q.1,q.prop.1⟩,PrimeSpectrum.ext q.prop.2.over.symm⟩
      invFun := fun q ↦ ⟨q.1.asIdeal,q.1.isPrime,⟨(congrArg PrimeSpectrum.asIdeal
        (show (Spec.map φ) q.1 = y from q.prop)).symm⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hd : (Spec.map φ).finrank y = Module.rankAtStalk B y :=
    Scheme.Hom.finrank_SpecMap_algebraMap A B y
  rw [hd,genericMultiplicity_spec A y]
  refine Eq.trans ?_ (finiteFlat_affine_multiplicity (B := B) y)
  symm
  apply finsum_eq_of_bijective e e.bijective
  intro q
  rw [genericMultiplicity_spec B (e q).val]
  change _ = _ * (Spec.map (CommRingCat.ofHom (algebraMap A B))).residueDegree _
  rw [spec_residueDegree_eq_inertiaDeg]
  rfl

/-- A finite flat map pushes the full scheme-theoretic fundamental
multiplicities to rank times the base multiplicity. The rank may vary
between connected components; this includes nonsplit and nonreduced fibres
and arbitrary nonnormal bases, and does not require smoothness. -/
theorem finiteFlat_fundamental_multiplicity {X Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsFinite f] [_root_.AlgebraicGeometry.Flat f] (y : Y) :
    ∑ᶠ x : f ⁻¹' {y}, genericMultiplicity X x.val * f.residueDegree x.val =
      f.finrank y * genericMultiplicity Y y := by
  obtain ⟨_,⟨U,hU,rfl⟩,hyU,-⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ (⊤ : Y.Opens) from trivial) isOpen_univ
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  let A := Γ(Y,U)
  let B := Γ(X,V)
  let : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  let φ : A ⟶ B := f.app U
  let f' := Spec.map φ
  let i := hV.fromSpec
  let j := hU.fromSpec
  have h : f' ≫ j = i ≫ f := by
    change Spec.map (f.app U) ≫ hU.fromSpec = hV.fromSpec ≫ f
    rw [Scheme.Hom.app_eq_appLE,IsAffineOpen.SpecMap_appLE_fromSpec]
  have hr : Set.range i = f ⁻¹' Set.range j := by rw [hV.range_fromSpec,hU.range_fromSpec]; rfl
  have sq : IsPullback i f' f j :=
    (IsOpenImmersion.isPullback f' i j f h.symm (TopologicalSpace.Opens.ext hr.symm)).flip
  have : IsFinite f' := MorphismProperty.IsStableUnderBaseChange.of_isPullback sq inferInstance
  have : _root_.AlgebraicGeometry.Flat f' := MorphismProperty.IsStableUnderBaseChange.of_isPullback sq inferInstance
  obtain ⟨y', rfl⟩ : y ∈ Set.range j := by rw [hU.range_fromSpec]; exact hyU
  rw [← Scheme.Hom.finrank_of_isPullback i f' f j sq y', ← genericMultiplicity_open j y',
    ← finiteFlat_multiplicity_spec φ y']
  symm
  let e := chartFiberEquiv f f' i j h hr y'
  apply finsum_eq_of_bijective e e.bijective
  intro x'
  change genericMultiplicity _ x'.val * f'.residueDegree x'.val =
    genericMultiplicity _ (i x'.val) * f.residueDegree (i x'.val)
  rw [genericMultiplicity_open i]
  congr 1
  have hm := congrArg (fun a : Spec B ⟶ Y ↦ a.residueDegree x'.val) h
  simpa only [scheme_residueDegree_comp,residueDegree_of_surjective_stalk,one_mul,mul_one] using hm

/-- On the genuine fundamental cycle, finite flat pushforward multiplies
its coefficient at each point by the *local* rank of the finite algebra.
Specializing to a constant rank gives the ordinary degree-times-cycle law. -/
theorem finiteFlat_push_fundamental_apply {K : Type u} [Field K] {X Y : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (f : X ⟶ Y) [IsFinite f] [_root_.AlgebraicGeometry.Flat f]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] (y : Y) :
    nativePushHom f (CycleDimensionFunction.ofField (f ≫ s)).dim
      (CycleDimensionFunction.ofField s).dim (fundamentalCycle X) y =
      (f.finrank y : ℤ) * fundamentalCycle Y y := by
  classical
  change (∑ᶠ x ∈ f ⁻¹' {y}, fundamentalCycle X x *
    (AlgebraicCycle.mapCoeff f _ _ x : ℤ)) = _
  rw [← finsum_set_coe_eq_finsum_mem]
  simp only [field_mapCoeff_eq_residueDegree f s, fundamentalCycle_length]
  let := (f.finite_preimage_singleton y).fintype
  have h := finiteFlat_fundamental_multiplicity f y
  rw [finsum_eq_sum_of_fintype] at h ⊢
  change (∑ x : f ⁻¹' {y}, (genericMultiplicity X x.val : ℤ) * (f.residueDegree x.val : ℤ)) =
    (f.finrank y : ℤ) * (genericMultiplicity Y y : ℤ)
  exact_mod_cast h

/-- Over every residue point the finite locally free fibre has total length
equal to the rank, with scheme multiplicities weighted by residue degrees. -/
theorem finiteFlat_fiber_trace {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [_root_.AlgebraicGeometry.Flat f] (y : Y) :
    ∑ᶠ w : f.fiber y, genericMultiplicity (f.fiber y) w *
      f.residueDegree (f.fiberι y w) = f.finrank y := by
  let L := Y.residueField y
  let g := f.fiberToSpecResidueField y
  let t := (default : Spec L)
  have : IsFinite g := MorphismProperty.pullback_snd _ _ (inferInstance : IsFinite f)
  have : _root_.AlgebraicGeometry.Flat g := MorphismProperty.pullback_snd _ _ (inferInstance : _root_.AlgebraicGeometry.Flat f)
  have h := finiteFlat_fundamental_multiplicity g t
  let e : (g ⁻¹' {t}) ≃ (f.fiber y) :=
    { toFun := Subtype.val
      invFun := fun w ↦ ⟨w,Subsingleton.elim (g w) t⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hr : g.finrank t = f.finrank y := by
    change (pullback.snd f (Y.fromSpecResidueField y)).finrank t = _
    rw [Scheme.Hom.finrank_pullback_snd,Y.fromSpecResidueField_apply]
  have h1 : genericMultiplicity (Spec L) t = 1 := by
    rw [Subsingleton.elim t (genericPoint (Spec L))]
    exact genericMultiplicity_of_integral _
  rw [hr,h1,mul_one] at h
  refine Eq.trans ?_ h
  symm
  apply finsum_eq_of_bijective e e.bijective
  intro w
  exact congrArg (genericMultiplicity _ w.val * ·) (fiber_residueDegree f y w.val)

/-- The trace identity on actual integer cycles, even when the finite flat
rank is not constant across the base. The flat pullback counts the actual
scheme fibres, not just their underlying finite sets. -/
theorem finiteFlat_push_pull_apply {K : Type u} [Field K] {X Y : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (f : X ⟶ Y) [IsFinite f] [_root_.AlgebraicGeometry.Flat f] (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (c : AlgebraicCycle Y ℤ) (y : Y) :
    nativePushHom f (CycleDimensionFunction.ofField (f ≫ s)).dim
      (CycleDimensionFunction.ofField s).dim (fiberPullCycle f c) y =
      (f.finrank y : ℤ) * c y := by
  classical
  let := (f.finite_preimage_singleton y).fintype
  let := Fintype.ofEquiv (f ⁻¹' {y}) (f.fiberHomeo y).toEquiv.symm
  have ht := finiteFlat_fiber_trace f y
  rw [finsum_eq_sum_of_fintype] at ht
  have hZ : (∑ w : f.fiber y, (genericMultiplicity _ w : ℤ) * (f.residueDegree (f.fiberι y w) : ℤ)) =
      (f.finrank y : ℤ) := by exact_mod_cast ht
  change (∑ᶠ x ∈ f ⁻¹' {y}, fiberPullCycle f c x *
    (AlgebraicCycle.mapCoeff f _ _ x : ℤ)) = _
  rw [← finsum_set_coe_eq_finsum_mem]
  simp only [field_mapCoeff_eq_residueDegree f s]
  calc
    _ = ∑ᶠ w : f.fiber y, fiberPullCycle f c (f.fiberι y w) * (f.residueDegree (f.fiberι y w) : ℤ) := by
      symm
      exact finsum_eq_of_bijective (f.fiberHomeo y) (f.fiberHomeo y).bijective (fun _ ↦ rfl)
    _ = c y * (f.finrank y : ℤ) := by
      rw [← hZ,Finset.mul_sum,finsum_eq_sum_of_fintype]
      apply Finset.sum_congr rfl
      intro w _
      have he : f (f.fiberι y w) = y := (f.fiberHomeo y w).property
      rw [fiberPullCycle_at,he,fiberPointCycle_at]
      change (c y * (genericMultiplicity _ w : ℤ)) * _ = _
      ring
    _ = _ := mul_comm _ _

/-- A locally quasifinite morphism has pure relative dimension zero,
including the possibility of empty fibres. -/
theorem quasiFinite_pureDimension_zero {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] [LocallyOfFiniteType f] : FibersOfPureDimension f 0 := by
  intro y w
  let g := f.fiberToSpecResidueField y
  have : LocallyQuasiFinite g := MorphismProperty.pullback_snd _ _ (inferInstance : LocallyQuasiFinite f)
  have : LocallyOfFiniteType g := fiber_locallyOfFiniteType f y
  have h := fieldDimension_quasiFinite g (𝟙 (Spec (Y.residueField y))) w.val
  rw [ofField_congr (Category.comp_id g)] at h
  exact h.trans (point_dim (Y.residueField y) _)

/-- Finite flat trace on the actual Chow groups in all dimensions (Stacks,
Lemma 42.15.2). The integer is the rank of the finite locally free algebra;
the scheme theoretic fibre multiplicities already occur in flat pullback. -/
theorem finiteFlat_chow_trace {K : Type u} [Field K] {X Y : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (f : X ⟶ Y) [IsFinite f] [_root_.AlgebraicGeometry.Flat f] (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (d : ℕ) (hd : ∀ y, f.finrank y = d) (p : ℤ) :
    (properChowPush f s p).comp
      (fieldFlatChowPull f s (f ≫ s) rfl (quasiFinite_pureDimension_zero f) p p (by simp)) =
      d • AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  simp only [AddMonoidHom.comp_apply, fieldFlatChowPull_mk, properChowPush_mk]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  ext y
  change nativePushHom f _ _ (fiberPullCycle f b.val) y = _
  rw [finiteFlat_push_pull_apply,hd]
  change (d : ℤ) * b.val y = d • b.val y
  simp

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
