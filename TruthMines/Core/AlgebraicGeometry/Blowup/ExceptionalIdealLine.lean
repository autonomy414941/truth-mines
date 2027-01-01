/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalAffine
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveTwistingModule
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveScalarFunctions
public import TruthMines.Core.AlgebraicGeometry.SchemeModuleKernelSections
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! # The exceptional ideal is the genuine positive Rees twist

For an arbitrary ideal in a commutative ring, including nonreduced rings,
the invertible ideal of the exceptional divisor on the full Rees blowup is the
relative positive twist.  The isomorphism is computed as an inclusion in the
structure sheaf: the section represented by the degree-one element `cT`
maps to the original regular function `c`.  On the homogeneous localization
at a prime, this is multiplication by the fraction `a/(aT)` for any chart
coordinate not in the prime.  This requires neither division by a zero divisor
in the original ring nor passage to the underlying reduced space.

This is the affine-base form of Stacks, Lemma 31.33.4(3) (dual convention).
-/
open _root_.AlgebraicGeometry CategoryTheory Opposite TopCat TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation (normalHomogeneous normalRing)
namespace TruthMines.Core.AlgebraicGeometry.Blowup
public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
open CategoryTheory.Limits TruthMines.Core.AlgebraicGeometry.SchemeModuleSections
section
variable {X : Scheme.{u}} {ι : Type u} (B : ι → X.Opens) (hB : Opens.IsBasis (Set.range B))
  {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P)
  (inj : ∀ i, Function.Injective (f.app (B i)))
  (im : ∀ i, Set.range (f.app (B i)) = { z | g.app (B i) z = 0 })

include hB im in
private theorem basis_kernel_condition : f ≫ g = 0 := by
  apply (Scheme.Modules.toPresheaf X).map_injective
  apply TopCat.Sheaf.hom_ext M.presheaf (⟨P.presheaf,P.isSheaf⟩ : TopCat.Sheaf Ab X) hB
  intro i
  ext z
  change g.app (B i) (f.app (B i) z) = 0
  exact show f.app (B i) z ∈ {y | g.app (B i) y = 0} from
    (im i) ▸ Set.mem_range_self z

private abbrev basisKernelLift := kernel.lift g f (basis_kernel_condition B hB f g im)

private theorem basisKernelLift_value (i : ι) (z : Γ(M,B i)) :
    ((moduleKernelSections g (B i)).hom
      (((sectionEval X (B i)).map (basisKernelLift B hB f g im)) z)).val = f.app (B i) z := by
  let k := basisKernelLift B hB f g im
  let V := B i
  let ev := sectionEval X V
  have hi := congrArg (fun t ↦ ev.map t) (kernel.lift_ι g f (basis_kernel_condition B hB f g im))
  rw [Functor.map_comp] at hi
  have hk := congrArg (fun t : ev.obj (kernel g) ⟶ ev.obj N ↦ t (((ev.map k) z)))
    (moduleKernelSections_ι g V)
  exact hk.trans (congrArg (fun t : ev.obj M ⟶ ev.obj N ↦ t z) hi)

include inj in
private theorem basisKernelLift_bijective (i : ι) :
    Function.Bijective ((sectionEval X (B i)).map (basisKernelLift B hB f g im)) := by
  let k := basisKernelLift B hB f g im
  let ev := sectionEval X (B i)
  let e := moduleKernelSections g (B i)
  have H := basisKernelLift_value B hB f g im i
  constructor
  · intro x y h
    exact inj i ((H x).symm.trans ((congrArg (fun t ↦ (e.hom t).val) h).trans (H y)))
  · intro y
    have hy : (e.hom y).val ∈ Set.range (f.app (B i)) := by
      rw [im]
      exact (e.hom y).property
    obtain ⟨z,hz⟩ := hy
    exact ⟨z,e.toLinearEquiv.injective (Subtype.ext ((H z).trans hz))⟩

include inj in
/-- The canonical map identifies a sheaf with the scheme-module kernel
whenever its sections are precisely the kernel on a topological basis. -/
private theorem isIso_basisKernelLift : IsIso (basisKernelLift B hB f g im) := by
  let k := basisKernelLift B hB f g im
  let α := (SheafOfModules.toSheaf X.ringCatSheaf).map k
  have ha : IsIso α := TopCat.Sheaf.isIso_iff_isIso_basis hB (fun i ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr (basisKernelLift_bijective B hB f g inj im i))
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  have hα : IsIso α.hom := by rwa [ObjectProperty.isIso_hom_iff]
  exact (NatTrans.isIso_iff_isIso_app α.hom).mp hα (op V)

/-- A morphism into a module sheaf identifies its source with the genuine
categorical kernel if it does so on sections of every open in a basis. -/
def moduleIsoKernelOfBasis : M ≅ kernel g :=
  @asIso _ _ _ _ (basisKernelLift B hB f g im) (isIso_basisKernelLift B hB f g inj im)

@[reassoc] theorem moduleIsoKernelOfBasis_ι :
    (moduleIsoKernelOfBasis B hB f g inj im).hom ≫ kernel.ι g = f :=
  kernel.lift_ι _ _ _
end
section
variable {B σ : Type u} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B] (G : ℕ → σ)
  [GradedRing G] (U : (Opens (ProjectiveSpectrum.top G))ᵒᵖ)

private def zeroFractionEmbedding :
    (ProjectiveSpectrum.Proj.structureSheaf G).1.obj U →ₗ[(ProjectiveSpectrum.Proj.structureSheaf G).1.obj U]
      ProjTwist.sections G 0 U where
  toFun r := ⟨fun x ↦ (r.val x).val,by
    intro x
    obtain ⟨V,hV,i,d,a,b,ub,e⟩ := r.prop x
    refine ⟨V,hV,i,d,a,b,ub,fun y ↦ ?_⟩
    exact congrArg HomogeneousLocalization.val (e y)⟩
  map_add' r s := by
    apply Subtype.ext; funext x
    exact HomogeneousLocalization.val_add (r.val x) (s.val x)
  map_smul' r s := by
    apply Subtype.ext; funext x
    exact HomogeneousLocalization.val_mul (r.val x) (s.val x)

private def zeroComparison :
    (ProjectiveSpectrum.Proj.structureSheaf G).1.obj U ≃ₗ[(ProjectiveSpectrum.Proj.structureSheaf G).1.obj U]
      ProjTwist.sections G 0 U :=
  LinearEquiv.ofBijective (zeroFractionEmbedding G U) ⟨fun r s h ↦ Subtype.ext (funext fun x ↦
    HomogeneousLocalization.val_injective _ (congrArg (fun z : ProjTwist.sections G 0 U ↦ z.val x) h)),
    fun f ↦ by
      obtain ⟨r,hr⟩ := ProjTwist.recover_degree_zero G U f
      exact ⟨r,Subtype.ext (funext hr)⟩⟩

private theorem zeroComparison_symm_at (s : ProjTwist.sections G 0 U) (x : U.unop) :
    (((zeroComparison G U).symm s).val x).val = s.val x :=
  congrArg (fun z : ProjTwist.sections G 0 U ↦ z.val x) ((zeroComparison G U).apply_symm_apply s)

end

variable {R : Type u} [CommRing R] (I : Ideal R)
local notation "A" => reesPiece I
private theorem some_parameter (x : Proj A) : ∃ a : I, x ∈ Proj.basicOpen A (parameter I a) :=
  TopologicalSpace.Opens.mem_iSup.mp ((affineCharts_cover I).ge (Set.mem_univ x))

private def shiftAt (x : Proj A) : ProjTwist.fiber A x :=
  let a := (some_parameter I x).choose
  Localization.mk (algebraMap R (reesAlgebra I) a.val) ⟨parameter I a,(some_parameter I x).choose_spec⟩

private theorem shiftAt_eq (x : Proj A) (a : I) (h : x ∈ Proj.basicOpen A (parameter I a)) :
    shiftAt I x = Localization.mk (algebraMap R (reesAlgebra I) a.val) ⟨parameter I a,h⟩ := by
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  apply Subtype.ext
  change Polynomial.monomial 1 _ * Polynomial.C _ = Polynomial.monomial 1 _ * Polynomial.C _
  rw [Polynomial.monomial_mul_C,Polynomial.monomial_mul_C,mul_comm]

private def lowerSection {U : (Proj A).Opens} (z : ProjTwist.sections A 1 (op U)) :
    ProjTwist.sections A 0 (op U) := by
  refine ⟨fun x ↦ shiftAt I x.val * z.val x,fun x ↦ ?_⟩
  obtain ⟨a,ha⟩ := some_parameter I x.val
  obtain ⟨V,hV,i,d,p,q,hq,he⟩ := z.prop x
  let O := Proj.basicOpen A (parameter I a)
  refine ⟨V ⊓ O,⟨hV,ha⟩,Opens.infLELeft _ _ ≫ i,d+1,
    ⟨(scalarZero I a).val*p.val,?_⟩,
    ⟨parameter I a*q.val,?_⟩,fun y ↦ (ProjTwist.compl A y.val).mul_mem y.prop.2 (hq ⟨y.val,y.prop.1⟩),?_⟩
  · simpa only [zero_add,add_zero] using SetLike.mul_mem_graded (scalarZero I a).property p.property
  · simpa only [add_comm 1 d] using SetLike.mul_mem_graded (parameter_mem I a) q.property
  · intro y
    have ee := he ⟨y.val,y.prop.1⟩
    dsimp only at ee
    change shiftAt I y.val * z.val (i ⟨y.val,y.prop.1⟩) = _
    rw [shiftAt_eq I y.val a y.prop.2,ee,Localization.mk_mul]
    rfl

private def lowerLinear (U : (Proj A).Opens) :
    ProjTwist.sections A 1 (op U) →ₗ[(ProjectiveSpectrum.Proj.structureSheaf A).1.obj (op U)] ProjTwist.sections A 0 (op U) where
  toFun := lowerSection I
  map_add' z w := Subtype.ext (funext fun x ↦ mul_add (shiftAt I x.val) (z.val x) (w.val x))
  map_smul' r z := by
    apply Subtype.ext; funext x
    change shiftAt I x.val * ((r.val x).val * z.val x) = (r.val x).val * (shiftAt I x.val * z.val x)
    exact mul_left_comm _ _ _

private def intoStructureAt (U : (Proj A).Opens) :=
  (zeroComparison A (op U)).symm.toLinearMap.comp (lowerLinear I U)

private theorem intoStructureAt_value (U : (Proj A).Opens) (z : ProjTwist.sections A 1 (op U)) (x : U) :
    (((intoStructureAt I U) z).val x).val = shiftAt I x.val * z.val x :=
  zeroComparison_symm_at A (op U) _ x

/-- The morphism of actual sheaves is multiplication by the same fraction on the overlaps. -/
def positiveTwistToStructure : ProjTwist.moduleSheaf A 1 ⟶ SheafOfModules.unit (Proj A).ringCatSheaf where
  val.app := by
    rintro ⟨U⟩
    change ModuleCat.of ((ProjectiveSpectrum.Proj.structureSheaf A).1.obj (op U))
      (ProjTwist.sections A 1 (op U)) ⟶ ModuleCat.of ((ProjectiveSpectrum.Proj.structureSheaf A).1.obj (op U))
        ((ProjectiveSpectrum.Proj.structureSheaf A).1.obj (op U))
    exact ModuleCat.ofHom (intoStructureAt I U)
  val.naturality := by
    rintro ⟨V⟩ ⟨U⟩ j
    ext z
    apply Subtype.ext; funext x; apply HomogeneousLocalization.val_injective
    exact (intoStructureAt_value I U (((ProjTwist.presheaf A 1).map j) z) x).trans
      (intoStructureAt_value I V z (j.unop x)).symm


/-- On a standard affine chart the exceptional ideal inclusion multiplies by
the actual Rees fraction, on arbitrary sections and not only generators. -/
theorem positiveTwistToStructure_value_on_chart (U : (Proj A).Opens)
    (z : ProjTwist.sections A 1 (op U)) (x : U) (a : I)
    (ha : x.val ∈ Proj.basicOpen A (parameter I a)) :
    (((positiveTwistToStructure I).app U z).val x).val =
      Localization.mk (algebraMap R (reesAlgebra I) a.val) ⟨parameter I a,ha⟩ * z.val x := by
  rw [show (((positiveTwistToStructure I).app U z).val x).val = _ from intoStructureAt_value I U z x,
    shiftAt_eq I x.val a ha]

private theorem shift_generator (x : Proj A) (c : I) :
    shiftAt I x * algebraMap (reesAlgebra I) (ProjTwist.fiber A x) (parameter I c) =
      algebraMap (reesAlgebra I) (ProjTwist.fiber A x) (algebraMap R (reesAlgebra I) c.val) := by
  obtain ⟨a,ha⟩ := some_parameter I x
  rw [shiftAt_eq I x a ha,←Localization.mk_one_eq_algebraMap,Localization.mk_mul,
    ←Localization.mk_one_eq_algebraMap,mul_one]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  apply Subtype.ext
  simp only [Submonoid.coe_one,one_mul]
  change Polynomial.C a.val * Polynomial.monomial 1 c.val = Polynomial.monomial 1 a.val * Polynomial.C c.val
  rw [Polynomial.C_mul_monomial,Polynomial.monomial_mul_C]

/-- The constant coefficient as a section on the specified open of the Rees Proj. -/
def regularScalar (r : R) (U : (Proj A).Opens) : Γ(Proj A,U) :=
  (zeroComparison A (op U)).symm
    (ProjTwist.polynomialSection A 0 (op U) (scalarZero I r))

private theorem regularScalar_value (r : R) (U : (Proj A).Opens) (x : U) :
    ((regularScalar I r U).val x).val = algebraMap (reesAlgebra I) (ProjTwist.fiber A x.val)
      (algebraMap R (reesAlgebra I) r) :=
  zeroComparison_symm_at A _ _ x

/-- The structure morphism of the affine blowup sends a base scalar to
the same regular function as the fraction defining its Rees section. -/
theorem blowupProjection_appTop_scalar (r : R) :
    (blowupProjection I).appTop ((Scheme.ΓSpecIso (.of R)).inv r) = regularScalar I r ⊤ := by
  let k : CommRingCat.of R ⟶ CommRingCat.of (reesPiece I 0) := CommRingCat.ofHom (scalarZero I)
  have w := congrArg (fun f : CommRingCat.of R ⟶ Γ(Spec (.of (reesPiece I 0)),⊤) ↦ f r)
    (Scheme.ΓSpecIso_inv_naturality k)
  change (Scheme.ΓSpecIso (.of (reesPiece I 0))).inv (scalarZero I r) = _ at w
  apply Subtype.ext; funext x; apply HomogeneousLocalization.val_injective
  have z := congrArg (fun t : Γ(Spec (.of (reesPiece I 0)),⊤) ↦
    (((Proj.toSpecZero (reesPiece I)).appTop t).val x).val) w.symm
  exact z.trans ((ProjTwist.toSpecZero_value (reesPiece I) (scalarZero I r) x.val).trans
    (regularScalar_value I r ⊤ x).symm)

/-- The map takes every degree-one Rees generator cT to c as an actual
section of the structure sheaf, even away from the chart defined by c. -/
theorem positiveTwistToStructure_generator (c : I) (U : (Proj A).Opens) :
    (positiveTwistToStructure I).app U
      (ProjTwist.polynomialSection A 1 (op U) ⟨parameter I c,parameter_mem I c⟩) =
      regularScalar I c.val U := by
  apply Subtype.ext; funext x; apply HomogeneousLocalization.val_injective
  exact (intoStructureAt_value I U _ x).trans ((shift_generator I x.val c).trans (regularScalar_value I c.val U x).symm)

private theorem standard_scalar (a : I) (r : R) :
    Proj.awayToSection A (parameter I a) (chartScalar I a r) =
      regularScalar I r (Proj.basicOpen A (parameter I a)) := by
  apply Subtype.ext; funext x; apply HomogeneousLocalization.val_injective
  rw [regularScalar_value]
  change Localization.mk (reesMonomial I 0 r (by simp)) _ =
    algebraMap (reesAlgebra I) (ProjTwist.fiber A x.val) (algebraMap R (reesAlgebra I) r)
  rw [←Localization.mk_one_eq_algebraMap]
  apply congrArg (Localization.mk (algebraMap R (reesAlgebra I) r))
  exact Subtype.ext (pow_zero _)

private theorem standard_scalar_restrict (a : I) (r : R) (V : (Proj A).Opens)
    (h : V ≤ Proj.basicOpen A (parameter I a)) :
    (Proj A).presheaf.map (homOfLE h).op (regularScalar I r _) = regularScalar I r V := by
  apply Subtype.ext; funext x; apply HomogeneousLocalization.val_injective
  exact (regularScalar_value I r _ ((homOfLE h) x)).trans (regularScalar_value I r _ x).symm

section
open HomogeneousLocalization
variable {B C σ τ : Type u} [CommRing B] [CommRing C] [SetLike σ B] [SetLike τ C]
  [AddSubgroupClass σ B] [AddSubgroupClass τ C] {G : ℕ → σ} {H : ℕ → τ}
  [GradedRing G] [GradedRing H]

/-- Passage from an actual localized graded map to the section kernel does not require
the *global* homogeneous kernel to be principal. -/
private theorem projective_chart_kernel_of_principal_loc (f : G →+*ᵍ H)
    (surj : Function.Surjective f)
    (a : G 1) (b : Away G a.val)
    (hk : RingHom.ker (Away.map f a.val) = Ideal.span {b}) :
    RingHom.ker ((Proj.map f (ProjectiveSpace.quotient_irrelevant f surj)).app (Proj.basicOpen G a.val)).hom =
      Ideal.span {Proj.awayToSection G a.val b} := by
  let hf := ProjectiveSpace.quotient_irrelevant f surj
  let g := Proj.map f hf
  let E := (Proj.basicOpenIsoAway G a.val a.prop Nat.zero_lt_one).commRingCatIsoToRingEquiv
  let F := (Proj.basicOpenIsoAway H (f a.val) (f.2 a.prop) Nat.zero_lt_one).commRingCatIsoToRingEquiv
  let U := Proj.basicOpen G a.val
  have he (z : Away G a.val) : (g.app U) (E z) = F (Away.map f a.val z) := by
    have e := congrArg (fun v : CommRingCat.of (Away G a.val) ⟶ Γ(Proj H,Proj.basicOpen H (f a.val)) ↦ v z)
      (Proj.awayToSection_comp_appLE f hf a.prop)
    rw [g.app_eq_appLE]
    change (Proj.map f hf).appLE _ _ _ ((Proj.awayToSection G a.val) z) =
      (Proj.awayToSection H (f a.val)) ((Away.map f a.val) z)
    exact e
  ext y
  obtain ⟨x,rfl⟩ := E.surjective y
  change (g.app U) (E x) = 0 ↔ E x ∈ Ideal.span {E b}
  rw [he]
  have hz : F (Away.map f a.val x) = 0 ↔ Away.map f a.val x = 0 :=
    ⟨fun e ↦ F.injective (e.trans F.map_zero.symm),fun e ↦ e ▸ F.map_zero⟩
  refine hz.trans ?_
  change x ∈ RingHom.ker (Away.map f a.val) ↔ _
  rw [hk,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q,rfl⟩; exact ⟨E q,E.map_mul _ _⟩
  · rintro ⟨b',hb⟩; obtain ⟨q,rfl⟩ := E.surjective b'
    exact ⟨q,E.injective (hb.trans (E.map_mul _ _).symm)⟩
end

section
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option backward.defeqAttrib.useBackward false
set_option maxHeartbeats 250000
/-- The scheme-theoretic kernel on the chart is the genuine section c of
the Rees twist; the ideal is principal before taking radicals. -/
private theorem exceptionalSectionKernel (a : I) :
    RingHom.ker ((exceptionalEmbedding I).app (Proj.basicOpen A (parameter I a))).hom =
      Ideal.span {regularScalar I a.val (Proj.basicOpen A (parameter I a))} := by
  rw [←standard_scalar]
  have h := @projective_chart_kernel_of_principal_loc (reesAlgebra I) (normalRing I)
    (Submodule R (reesAlgebra I)) (Submodule (R ⧸ I) (normalRing I))
    _ _ _ _ _ _ (reesPiece I) (normalHomogeneous I) (reesGrading I) (normalGrading I)
    (initialFormMap I) (initialFormMap_surjective I)
    ⟨parameter I a,parameter_mem I a⟩ (chartScalar I a a.val)
  apply h
  dsimp only at *
  change RingHom.ker (exceptionalChartMap I a) = _
  exact exceptionalChart_kernel I a

end

private theorem parameter_cancels (a : I) (z : reesAlgebra I)
    (hz : algebraMap R (reesAlgebra I) a.val * z = 0) : parameter I a * z = 0 := by
  apply Subtype.ext
  change Polynomial.monomial 1 a.val * z.val = 0
  have h : Polynomial.C a.val * z.val = 0 := congrArg Subtype.val hz
  rw [←Polynomial.C_mul_X_eq_monomial,mul_comm (Polynomial.C a.val),mul_assoc,h,mul_zero]

private theorem scalar_regular_on_localization (a : I) (S : Submonoid (reesAlgebra I))
    (ha : parameter I a ∈ S) :
    algebraMap (reesAlgebra I) (Localization S) (algebraMap R (reesAlgebra I) a.val) ∈
      nonZeroDivisors (Localization S) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  obtain ⟨⟨y,t⟩,rfl⟩ := IsLocalization.mk'_surjective S z
  rw [mul_comm,IsLocalization.mul_mk'_eq_mk'_of_mul] at hz
  obtain ⟨c,hc⟩ := (IsLocalization.mk'_eq_zero_iff (S := Localization S) _ _).mp hz
  apply (IsLocalization.mk'_eq_zero_iff (S := Localization S) _ _).mpr
  refine ⟨⟨parameter I a,ha⟩*c,?_⟩
  change (parameter I a * c.val) * y = 0
  rw [mul_assoc]
  exact parameter_cancels I a (c.val * y) (by simpa only [mul_left_comm] using hc)

private theorem standard_scalar_regular (a : I) (V : (Proj A).Opens)
    (h : V ≤ Proj.basicOpen A (parameter I a)) :
    regularScalar I a.val V ∈ nonZeroDivisors Γ(Proj A,V) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  apply Subtype.ext; funext x; apply HomogeneousLocalization.val_injective
  have he := congrArg (fun s : Γ(Proj A,V) ↦ (s.val x).val) hz
  change ((z.val x) * ((regularScalar I a.val V).val x)).val =
    (0 : HomogeneousLocalization.AtPrime A x.val.asHomogeneousIdeal.toIdeal).val at he
  rw [HomogeneousLocalization.val_mul,HomogeneousLocalization.val_zero,regularScalar_value] at he
  change (z.val x).val = (0 : HomogeneousLocalization.AtPrime A x.val.asHomogeneousIdeal.toIdeal).val
  rw [HomogeneousLocalization.val_zero]
  exact (mem_nonZeroDivisors_iff_right.mp
    (scalar_regular_on_localization I a (ProjTwist.compl A x.val) (h x.prop))) _ he

/-- On every subopen of the a-chart, not only the standard affine,
all sections of the positive twist are scalar multiples of its generator. -/
private theorem chart_generator_basis (a : I) (V : (Proj A).Opens)
    (h : V ≤ Proj.basicOpen A (parameter I a)) :
    Function.Bijective (fun r : Γ(Proj A,V) ↦ r •
      ProjTwist.polynomialSection A 1 (op V) ⟨parameter I a,parameter_mem I a⟩) := by
  have he : (⟨(parameter I a)^1,ProjTwist.power_degree A 1
    (⟨parameter I a,parameter_mem I a⟩ : A 1)⟩ : A 1) = ⟨parameter I a,parameter_mem I a⟩ :=
    Subtype.ext (pow_one _)
  have hb := ProjTwist.scaleOn_bijective A 1 (op V) ⟨parameter I a,parameter_mem I a⟩ h
  rw [he] at hb
  exact hb

private abbrev ChartBasis := Σ a : I, {V : (overAffine I).affineOpens //
  V.val ≤ Proj.basicOpen A (parameter I a)}

private abbrev basisOpen (i : ChartBasis I) : (overAffine I).Opens := i.2.val.val

private theorem basis_covers : Opens.IsBasis (Set.range (basisOpen I)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro V x hx
  obtain ⟨a,ha⟩ := some_parameter I x
  obtain ⟨W,hW,hw,hWV⟩ := Opens.isBasis_iff_nbhd.mp (overAffine I).isBasis_affineOpens
    (show x ∈ V ⊓ Proj.basicOpen A (parameter I a) from ⟨hx,ha⟩)
  exact ⟨W,⟨⟨a,⟨⟨W,hW⟩,hWV.trans inf_le_right⟩⟩,rfl⟩,hw,hWV.trans inf_le_left⟩

private theorem kernel_on_basis (i : ChartBasis I) :
    RingHom.ker ((exceptionalEmbedding I).app (basisOpen I i)).hom =
      Ideal.span {regularScalar I i.1.val (basisOpen I i)} := by
  let U : (overAffine I).affineOpens :=
    ⟨Proj.basicOpen A (parameter I i.1),Proj.isAffineOpen_basicOpen _ _ (parameter_mem I i.1) zero_lt_one⟩
  let J := (exceptionalEmbedding I).ker
  have hU : J.ideal U = _ := (Scheme.Hom.ker_apply _ _).trans (exceptionalSectionKernel I i.1)
  rw [←Scheme.Hom.ker_apply (exceptionalEmbedding I) i.2.val,
    ←J.map_ideal (U:=i.2.val) (V:=U) i.2.prop,hU,Ideal.map_span,Set.image_singleton]
  exact congrArg (fun r ↦ Ideal.span {r}) (standard_scalar_restrict I i.1 i.1.val _ i.2.prop)

private theorem principalBasis {B Z : Type u} [CommRing B]
    (basis : B → Z) (hb : Function.Surjective basis) (q : Z → B)
    (c : B) (hc : c ∈ nonZeroDivisors B) (eq : ∀ r, q (basis r) = r*c) :
    Function.Injective q ∧ Set.range q = (Ideal.span {c} : Ideal B) := by
  constructor
  · intro z y e
    obtain ⟨r,rfl⟩ := hb z
    obtain ⟨s,rfl⟩ := hb y
    rw [eq,eq] at e
    exact congrArg basis (sub_eq_zero.mp <| mem_nonZeroDivisors_iff_right.mp hc _ <| by rw [sub_mul,e,sub_self])
  · ext y
    change (∃ z,q z = y) ↔ y ∈ Ideal.span {c}
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨r,rfl⟩ := hb z
      exact ⟨r,(eq r).trans (mul_comm _ _)⟩
    · rintro ⟨r,h⟩
      exact ⟨basis r,(eq r).trans ((mul_comm _ _).trans h.symm)⟩

/-- The inclusion of the twist in the structure sheaf has exactly the true exceptional
kernel on every member of an affine basis, including nonreduced charts. -/
private theorem linear_on_basis (i : ChartBasis I) :
    Function.Injective ((positiveTwistToStructure I).app (basisOpen I i)) ∧
    Set.range ((positiveTwistToStructure I).app (basisOpen I i)) =
      (RingHom.ker ((exceptionalEmbedding I).app (basisOpen I i)).hom : Set Γ(overAffine I,basisOpen I i)) := by
  let V := basisOpen I i
  let a := i.1
  let gen := ProjTwist.polynomialSection A 1 (op V) ⟨parameter I a,parameter_mem I a⟩
  have hgen := chart_generator_basis I a V i.2.prop
  let f := positiveTwistToStructure I
  have formula (r : Γ(overAffine I,V)) : f.app V (r • gen) = r * regularScalar I a.val V := by
    rw [Scheme.Modules.Hom.app_smul,positiveTwistToStructure_generator]; rfl
  rw [kernel_on_basis]
  exact principalBasis (fun r : Γ(overAffine I,V) ↦ r • gen) hgen.surjective
    (f.app V) _ (standard_scalar_regular I a V i.2.prop) formula

/-- Restriction of actual functions along the affine-base exceptional divisor. -/
abbrev exceptionalQuotient : SheafOfModules.unit (overAffine I).ringCatSheaf ⟶
    (Scheme.Modules.pushforward (exceptionalEmbedding I)).obj
      (SheafOfModules.unit (projectivizedNormal I).ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit (exceptionalEmbedding I).toRingCatSheafHom

private theorem affine_actual_kernel (i : ChartBasis I) :
    Set.range ((positiveTwistToStructure I).app (basisOpen I i)) =
      {z | Scheme.Modules.Hom.app (X := overAffine I) (exceptionalQuotient I) (basisOpen I i) z = 0} :=
  (linear_on_basis I i).2

/-- Canonical identification O(1) = O(-E) as genuine module sheaves of the affine-base
blowup, over an arbitrary commutative ring and not only on reduced schemes. -/
def exceptionalIdealIso : ProjTwist.moduleSheaf A 1 ≅ kernel (exceptionalQuotient I) :=
  moduleIsoKernelOfBasis (basisOpen I) (basis_covers I)
    (positiveTwistToStructure I) (exceptionalQuotient I)
    (fun i ↦ (linear_on_basis I i).1) (affine_actual_kernel I)

theorem exceptionalIdealIso_ι : (exceptionalIdealIso I).hom ≫ kernel.ι (exceptionalQuotient I) =
    positiveTwistToStructure I := kernel.lift_ι _ _ _

end
end TruthMines.Core.AlgebraicGeometry.Blowup
