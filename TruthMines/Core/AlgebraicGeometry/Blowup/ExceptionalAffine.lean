/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AffineUniversal
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.HomogeneousNormalPieces
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveGradedQuotient

/-! # The projectivized normal cone as the exceptional divisor -/
@[expose] public noncomputable section
open scoped DirectSum
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup
variable {R : Type*} [CommRing R] (I : Ideal R)

instance normalPiecesGradedMonoid : SetLike.GradedMonoid (normalHomogeneous I) where
  one_mem := by rw [normalHomogeneous_zero,Submodule.mem_one]; exact ⟨1,map_one _⟩
  mul_mem {m n x y} hx hy := by
    rw [← normalHomogeneous_mul]
    exact Submodule.mul_mem_mul hx hy

private def absentCoordinate (n : ℕ) : Submodule (R ⧸ I) (normalRing I) where
  carrier := {x | conormalGrading I x n = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; change conormalGrading I (a+b) n = 0; change conormalGrading I a n = 0 at ha; change conormalGrading I b n = 0 at hb; rw [map_add,DFinsupp.add_apply,ha,hb,add_zero]
  smul_mem' := by
    intro b x hx
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
    change conormalGrading I (algebraMap R (R ⧸ I) r • x) n = 0
    rw [IsScalarTower.algebraMap_smul,conormalGrading_smul]
    change r • (conormalGrading I x n) = 0
    change conormalGrading I x n = 0 at hx
    simp [hx]

theorem initial_monomial_mem {n : ℕ} {x : reesAlgebra I} (hx : x ∈ reesPiece I n) :
    Ideal.Quotient.mk (I.map (algebraMap R (reesAlgebra I))) x ∈ normalHomogeneous I n := by
  obtain ⟨r,hr⟩ := (mem_reesPiece I x).mp hx
  have h : r ∈ I^n := reesAlgebra.monomial_mem.mp (hr.symm ▸ x.property)
  exact ⟨⟨r,h⟩,congrArg (Ideal.Quotient.mk _) (Subtype.ext hr)⟩

theorem normalPieces_internal : DirectSum.IsInternal (normalHomogeneous I) := by
  classical
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro n
    have ho : (⨆ j, ⨆ (_ : j ≠ n), normalHomogeneous I j) ≤ absentCoordinate I n := by
      refine iSup_le fun j ↦ iSup_le fun hj x hx ↦ ?_
      obtain ⟨v,hv⟩ := (mem_normalHomogeneous_iff I j x).mp hx
      change conormalGrading I x n = 0
      rw [hv,DFinsupp.single_eq_of_ne (Ne.symm hj)]
    apply Disjoint.mono_right ho
    rw [Submodule.disjoint_def]
    intro x hx hz
    obtain ⟨v,hv⟩ := (mem_normalHomogeneous_iff I n x).mp hx
    change conormalGrading I x n = 0 at hz
    rw [hv,DFinsupp.single_eq_same] at hz
    apply (conormalGrading I).injective
    simp [hv,hz]
  · apply top_unique
    intro x _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [reesAlgebra.as_sum_support p,map_sum]
    apply Submodule.sum_mem
    intro n _
    exact (le_iSup (normalHomogeneous I) n) (initial_monomial_mem I ⟨p.val.coeff n,rfl⟩)

scoped instance normalGrading : GradedAlgebra (normalHomogeneous I) :=
  (normalPieces_internal I).gradedAlgebra

/-- The quotient of the Rees algebra by the ideal of the centre, preserving every degree. -/
def initialFormMap : reesPiece I →+*ᵍ normalHomogeneous I :=
  { Ideal.Quotient.mk _ with map_mem := by intro n x hx; exact initial_monomial_mem I hx }

theorem initialFormMap_surjective : Function.Surjective (initialFormMap I) :=
  fun b ↦ by obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective b; exact ⟨a,ha⟩

end TruthMines.Core.AlgebraicGeometry.Blowup

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup
open Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {R : Type u} [CommRing R] (I : Ideal R) (a : I)

abbrev normalChart := Away (normalHomogeneous I) (initialFormMap I (parameter I a))

def exceptionalChartMap :=
  @Away.map ℕ (reesAlgebra I) (Submodule R (reesAlgebra I)) _ _ _ _ _ (reesPiece I) (reesGrading I)
    (normalRing I) (Submodule (R ⧸ I) (normalRing I)) _ _ _ (normalHomogeneous I) (normalGrading I)
    (initialFormMap I) (parameter I a)

def frac (n : ℕ) (c : R) (hc : c ∈ I^n) : standardChart I a :=
  Away.mk _ (parameter_mem I a) n (reesMonomial I n c hc)
    (by exact (mem_reesPiece I _).mpr ⟨c,by simp [reesMonomial]⟩)

private theorem frac_surjective (z : standardChart I a) :
    ∃ n c hc, frac I a n c hc = z := by
  obtain ⟨n,x,hx,rfl⟩ := Away.mk_surjective _ (parameter_mem I a) z
  obtain ⟨c,hc⟩ := (mem_reesPiece I x).mp hx
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one] at hc
  have h : c ∈ I^n := reesAlgebra.monomial_mem.mp (hc.symm ▸ x.property)
  have he : reesMonomial I n c h = x := Subtype.ext hc
  exact ⟨n,c,h,by subst x; rfl⟩

def chartScalar (r : R) : standardChart I a :=
  frac I a 0 r (by simp)

private theorem scalar_mul_fraction (n m : ℕ) (c : R) (hc : c ∈ I^n)
    (H : (a:R)^m*c ∈ I^(m+n+1)) :
    frac I a n c hc = chartScalar I a a * frac I a (m+n+1) ((a:R)^m*c) H := by
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mul,chartScalar,frac,Away.val_mk]
  rw [Localization.mk_mul,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul,pow_zero]
  apply Subtype.ext
  change (monomial 1 (a:R))^(m+n+1) * monomial n c =
    (monomial 1 (a:R))^n * (monomial 0 (a:R) * monomial (m+n+1) ((a:R)^m*c))
  simp only [monomial_pow,monomial_mul_monomial]
  congr 1 <;> simp [pow_add, pow_succ, add_comm, mul_comm, mul_left_comm]

private theorem vanishing_order (n : ℕ) (c : R) (hc : c ∈ I^n)
    (H : exceptionalChartMap I a (frac I a n c hc) = 0) :
    ∃ m, (a:R)^m*c ∈ I^(m+n+1) := by
  unfold exceptionalChartMap frac at H
  rw [Away.map_mk] at H
  have h := congrArg HomogeneousLocalization.val H
  rw [Away.val_mk,HomogeneousLocalization.val_zero,Localization.mk_eq_mk'_apply,
    IsLocalization.mk'_eq_zero_iff] at h
  obtain ⟨⟨_,m,rfl⟩,hm⟩ := h
  change (initialFormMap I (parameter I a))^m * (initialFormMap I (reesMonomial I n c hc)) = 0 at hm
  rw [←map_pow,←map_mul] at hm
  have hp := (mem_map_algebraMap_reesAlgebra_iff _).mp (Ideal.Quotient.eq_zero_iff_mem.mp hm) (m+n)
  refine ⟨m,?_⟩
  change ((monomial 1 (a:R))^m * monomial n c).coeff (m+n) ∈ _ at hp
  simpa only [monomial_pow,nsmul_eq_mul,Nat.cast_id,mul_one,monomial_mul_monomial,one_mul,coeff_monomial_same] using hp

/-- The closed immersion of projective normal cone on a standard chart
is cut out by the single actual chart equation, not just its radical. -/
theorem exceptionalChart_kernel :
    RingHom.ker (exceptionalChartMap I a) = Ideal.span {chartScalar I a a} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨n,c,hc,rfl⟩ := frac_surjective I a z
    obtain ⟨m,hm⟩ := vanishing_order I a n c hc hz
    rw [scalar_mul_fraction I a n m c hc hm]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    unfold exceptionalChartMap chartScalar frac
    rw [Away.map_mk]
    apply HomogeneousLocalization.mk_eq_zero_of_num
    exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ a.property))


end TruthMines.Core.AlgebraicGeometry.Blowup

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {R : Type u} [CommRing R] (I : Ideal R) (a : I)

abbrev projectivizedNormal := Proj (normalHomogeneous I)

def exceptionalEmbedding : projectivizedNormal I ⟶ overAffine I :=
  Proj.map (initialFormMap I) (ProjectiveSpace.quotient_irrelevant _ (initialFormMap_surjective I))

instance : IsClosedImmersion (exceptionalEmbedding I) :=
  ProjectiveSpace.isClosedImmersion_projMap _ (initialFormMap_surjective I)

def normalScalar : R ⧸ I →+* normalHomogeneous I 0 :=
  { (algebraMap (R ⧸ I) (normalRing I)) with
    toFun := fun x ↦ ⟨algebraMap _ _ x,by rw [normalHomogeneous_zero,Submodule.mem_one]; exact ⟨x,rfl⟩⟩
    map_zero' := Subtype.ext (map_zero _)
    map_one' := Subtype.ext (map_one _)
    map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
    map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y) }

def exceptionalProjection : projectivizedNormal I ⟶ Spec (.of (R ⧸ I)) :=
  Proj.toSpecZero (normalHomogeneous I) ≫ Spec.map (CommRingCat.ofHom (normalScalar I))

theorem exceptionalEmbedding_chart :
    IsPullback (Spec.map (CommRingCat.ofHom (exceptionalChartMap I a)))
      (Proj.awayι (normalHomogeneous I) _ ((initialFormMap I).map_mem (parameter_mem I a)) zero_lt_one)
      (Proj.awayι (reesPiece I) _ (parameter_mem I a) zero_lt_one) (exceptionalEmbedding I) := by
  apply IsOpenImmersion.isPullback
  · exact Proj.awayι_comp_map _ _ zero_lt_one _ (parameter_mem I a)
  · rw [Proj.opensRange_awayι,Proj.opensRange_awayι]
    rfl

theorem exceptionalChart_surjective : Function.Surjective (exceptionalChartMap I a) := by
  let A := CommRingCat.of (standardChart I a)
  let B := CommRingCat.of (normalChart I a)
  let φ : A ⟶ B := CommRingCat.ofHom (exceptionalChartMap I a)
  have : IsClosedImmersion (Spec.map φ) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (exceptionalEmbedding_chart I a).flip inferInstance
  have sur := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map φ)).2
  intro y
  obtain ⟨x,hx⟩ := sur ((Scheme.ΓSpecIso B).inv y)
  refine ⟨(Scheme.ΓSpecIso A).hom x,?_⟩
  have e := congrArg (fun h : Γ(Spec A,⊤) ⟶ B ↦ h x) (Scheme.ΓSpecIso_naturality φ)
  change (Scheme.ΓSpecIso B).hom ((Spec.map φ).appTop x) = φ ((Scheme.ΓSpecIso A).hom x) at e
  rw [hx] at e
  exact e.symm.trans ((Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.apply_symm_apply y)
/-- Canonical quotient isomorphism, retaining the scheme structure of the exceptional fibre. -/
def exceptionalChartQuotient :
    (standardChart I a ⧸ Ideal.span {chartScalar I a a}) ≃+* normalChart I a :=
  (Ideal.quotEquivOfEq (exceptionalChart_kernel I a).symm).trans
    (RingHom.quotientKerEquivOfSurjective (exceptionalChart_surjective I a))


end TruthMines.Core.AlgebraicGeometry.Blowup

namespace TruthMines.Core.AlgebraicGeometry.Blowup
open CategoryTheory CategoryTheory.Limits HomogeneousLocalization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {R : Type u} [CommRing R] (I : Ideal R) (a : I)
private def reesBase : R →+* standardChart I a :=
  (fromZeroRingHom _ _).comp (scalarZero I)

private theorem reesBase_eq (r : R) : reesBase I a r = chartScalar I a r := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (algebraMap R (reesAlgebra I) r) 1 =
    Localization.mk (reesMonomial I 0 r (by simp)) (⟨(parameter I a)^0,⟨0,rfl⟩⟩ : Submonoid.powers (parameter I a))
  exact congrArg (Localization.mk (algebraMap R (reesAlgebra I) r)) (Subtype.ext (pow_zero _).symm)

private def normalBase : R ⧸ I →+* normalChart I a :=
  (fromZeroRingHom _ _).comp (normalScalar I)

private theorem scalar_square (r : R) :
    exceptionalChartMap I a (reesBase I a r) = normalBase I a (Ideal.Quotient.mk I r) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk ((initialFormMap I) (algebraMap R (reesAlgebra I) r)) _ =
    Localization.mk (algebraMap (R ⧸ I) (normalRing I) (Ideal.Quotient.mk I r)) _
  congr 1

private theorem chart_pushout :
    IsPushout (CommRingCat.ofHom (reesBase I a)) (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom (exceptionalChartMap I a)) (CommRingCat.ofHom (normalBase I a)) := by
  let f := exceptionalChartMap I a
  let C := PushoutCocone (CommRingCat.ofHom (reesBase I a)) (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have kill (c : C) : RingHom.ker f ≤ RingHom.ker c.inl.hom := by
    rw [show RingHom.ker f = _ from exceptionalChart_kernel I a,Ideal.span_singleton_le_iff_mem]
    change c.inl.hom (chartScalar I a a) = 0
    rw [←reesBase_eq]
    have e := congrArg (fun h : CommRingCat.of R ⟶ c.pt ↦ h.hom (a:R)) c.condition
    change c.inl.hom (reesBase I a a) = c.inr.hom (Ideal.Quotient.mk I (a:R)) at e
    rwa [Ideal.Quotient.eq_zero_iff_mem.mpr a.property,map_zero] at e
  let desc (c : C) : CommRingCat.of (normalChart I a) ⟶ c.pt :=
    CommRingCat.ofHom ((Ideal.Quotient.lift _ c.inl.hom (kill c)).comp
      (RingHom.quotientKerEquivOfSurjective (exceptionalChart_surjective I a)).symm.toRingHom)
  have fac (c : C) (x : standardChart I a) : (desc c).hom (f x) = c.inl.hom x := by
    change Ideal.Quotient.lift (RingHom.ker f) c.inl.hom (kill c) ((RingHom.quotientKerEquivOfSurjective (exceptionalChart_surjective I a)).symm (f x)) = _
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply,Ideal.Quotient.lift_mk]
  refine ⟨⟨CommRingCat.hom_ext (RingHom.ext (scalar_square I a))⟩,⟨?_⟩⟩
  refine PushoutCocone.IsColimit.mk _ desc ?_ ?_ ?_
  · intro c; exact CommRingCat.hom_ext (RingHom.ext (fac c))
  · intro c
    apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
    change (desc c).hom (normalBase I a (Ideal.Quotient.mk I r)) = _
    rw [←scalar_square,fac]
    exact congrArg (fun h : CommRingCat.of R ⟶ c.pt ↦ h.hom r) c.condition
  · intro c t ht _
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨x,rfl⟩ := exceptionalChart_surjective I a z
    exact (congrArg (fun h : CommRingCat.of (standardChart I a) ⟶ c.pt ↦ h.hom x) ht).trans (fac c x).symm

end TruthMines.Core.AlgebraicGeometry.Blowup

namespace TruthMines.Core.AlgebraicGeometry.Blowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)

private def standardCover : Scheme.AffineOpenCover.{u} (overAffine I) where
  I₀ := I
  X a := .of (standardChart I a)
  f a := Proj.awayι (reesPiece I) _ (parameter_mem I a) zero_lt_one
  idx x := (TopologicalSpace.Opens.mem_iSup.mp ((affineCharts_cover I).ge (Set.mem_univ x))).choose
  covers x := by
    change x ∈ (Proj.awayι (reesPiece I) _ _ _).opensRange
    rw [Proj.opensRange_awayι]
    exact (TopologicalSpace.Opens.mem_iSup.mp ((affineCharts_cover I).ge (Set.mem_univ x))).choose_spec

private theorem away_blowup_toBase (a : I) :
    Proj.awayι (reesPiece I) _ (parameter_mem I a) zero_lt_one ≫ blowupProjection I =
      Spec.map (CommRingCat.ofHom (reesBase I a)) := by
  rw [blowupProjection,Proj.awayι_toSpecZero_assoc,←Spec.map_comp]
  rfl

private theorem away_normal_toBase (a : I) :
    Proj.awayι (normalHomogeneous I) _ ((initialFormMap I).map_mem (parameter_mem I a)) zero_lt_one ≫
      exceptionalProjection I = Spec.map (CommRingCat.ofHom (normalBase I a)) := by
  rw [exceptionalProjection,Proj.awayι_toSpecZero_assoc,←Spec.map_comp]
  rfl

/-- The exceptional scheme over an arbitrary affine base, including all its
nilpotents, is the projectivization of the actual associated graded algebra. -/
theorem exceptional_cartesian : IsPullback (exceptionalEmbedding I) (exceptionalProjection I)
    (blowupProjection I) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (standardCover I).openCover
  intro a
  change I at a
  let B := (exceptionalEmbedding_chart I a).flip
  let e := B.isoPullback
  have H := isPullback_SpecMap_of_isPushout _ _ _ _ (chart_pushout I a)
  apply H.of_iso e (.refl _) (.refl _) (.refl _)
  · simp only [Iso.refl_hom,Category.comp_id]
    change _ = e.hom ≫ pullback.snd _ _
    exact B.isoPullback_hom_snd.symm
  · simp only [Iso.refl_hom,Category.comp_id]
    change _ = e.hom ≫ pullback.fst _ _ ≫ exceptionalProjection I
    rw [←Category.assoc,B.isoPullback_hom_fst]
    exact (away_normal_toBase I a).symm
  · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
    exact (away_blowup_toBase I a).symm
  · simp

end TruthMines.Core.AlgebraicGeometry.Blowup
