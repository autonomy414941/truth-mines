/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.EtaleTorsionFieldVanishing
public import TruthMines.Core.Geometry.EtaleMotives.EtaleCurveSupport
public import TruthMines.Core.Geometry.EtaleMotives.EtaleCurveGmHigherVanishing
public import TruthMines.Core.Geometry.EtaleMotives.PointClosureCycle
public import Mathlib.Topology.KrullDimension

/-!
# Étale cohomological dimension of curves

For a separated scheme of finite type and dimension at most one over an
algebraically closed field, arbitrary torsion abelian coefficients on
the actual small étale site have no cohomology in degrees above two
(Stacks Project, Theorem 59.83.10, assertion (1)).
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Limits Opposite
open HomologicalComplex TopologicalSpace Order IsLocalRing
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.Geometry.EtaleMotives.EtaleClosedSupport
open TruthMines.Core.Geometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.Geometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.Geometry.EtaleMotives.EtaleHigherDirectImage
open TruthMines.Core.Geometry.EtaleMotives.EtaleGlobalSupportExt
open TruthMines.Core.Geometry.EtaleMotives.AcyclicResolution
open TruthMines.Core.Geometry.EtaleMotives.EtaleGenericDirectStalk
open TruthMines.Core.Geometry.EtaleMotives.EtaleCurveSupport
open TruthMines.Core.Geometry.EtaleMotives.EtaleTorsionCohomology
open TruthMines.Core.Geometry.EtaleMotives.CurveDivisorSupport
open TruthMines.Core.Geometry.EtaleMotives.FiniteDirectImage
open TruthMines.Core.Geometry.EtaleMotives.GeometricStrictHenselization
open TruthMines.Core.FieldTheory.C1

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 400000

namespace TruthMines.Core.Geometry.EtaleMotives.EtaleCurveTorsionDimension

section Tail
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
variable (K : CochainComplex C ℕ)

private abbrev tail : CochainComplex C ℕ :=
  CochainComplex.of (fun n => K.X (n+1)) (fun n => K.d (n+1) (n+2))
    (fun n => K.d_comp_d _ _ _)

private theorem tail_d (n : ℕ) : (tail K).d n (n+1) = K.d (n+1) (n+2) := by
  exact CochainComplex.of_d _ _ _

private def tailShortIso (n : ℕ) :
    (tail K).sc' n (n+1) (n+2) ≅ K.sc' (n+1) (n+2) (n+3) :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [HomologicalComplex.sc',tail_d]) (by simp [HomologicalComplex.sc',tail_d])

private def tailResolution
    (hinj : ∀ n : ℕ, Injective (K.X (n+1)))
    (hex : ∀ n : ℕ, K.ExactAt (n+2)) :
    InjectiveResolution (K.cycles 1) where
  cocomplex := tail K
  injective n := hinj n
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨K.iCycles 1,by
    rw [tail_d]
    exact K.iCycles_d _ _⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros]
      · rw [ShortComplex.exact_and_mono_f_iff_f_is_kernel]
        refine ⟨?_⟩
        let f := (CochainComplex.fromSingle₀Equiv (tail K) (K.cycles 1)).symm
          ⟨K.iCycles 1,by rw [tail_d]; exact K.iCycles_d _ _⟩
        have hf : f.f 0 = K.iCycles 1 := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
        change IsLimit (KernelFork.ofι (f.f 0) _)
        simpa only [hf,tail_d] using K.cyclesIsKernel 1 2 (by simp)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · rw [(tail K).exactAt_iff' n (n+1) (n+2) (by simp) (by simp)]
        apply ShortComplex.exact_of_iso (tailShortIso K n).symm
        exact (K.exactAt_iff' (n+1) (n+2) (n+3) (by simp) (by simp)).1 (hex n)
      · exact CochainComplex.exactAt_succ_single_obj _ _⟩

variable (G : C ⥤ D) [G.Additive]
private def tailMappedHomologyIso (n : ℕ) :
    ((G.mapHomologicalComplex (.up ℕ)).obj (tail K)).homology (n+1) ≅
      ((G.mapHomologicalComplex (.up ℕ)).obj K).homology (n+2) :=
  let J := ((G.mapHomologicalComplex (.up ℕ)).obj (tail K))
  let C := ((G.mapHomologicalComplex (.up ℕ)).obj K)
  J.homologyIsoSc' n (n+1) (n+2) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [J,C,HomologicalComplex.sc',tail_d]) (by simp [J,C,HomologicalComplex.sc',tail_d])) ≪≫
    (C.homologyIsoSc' (n+1) (n+2) (n+3) (by simp) (by simp)).symm
end Tail

section Integral
variable (X : Scheme.{0}) [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
  (hd : krullDim X ≤ 1) (hC1 : IsC1Field X.functionField)
  (hres : ∀ p : ClosedPoint (X:=X), IsSepClosed (X.residueField p.val))

abbrev j := ChowPush.genericMap X

local instance directPreservesInjectives : (etaleDirectImage (C:=Ab.{0}) (j X)).PreservesInjectiveObjects := by
  let L := etaleInverseImage (j X) Ab.{0}
  let : PreservesLimitsOfShape WalkingCospan L :=
    (inverseAbPreservesFiniteLimits (j X)).preservesFiniteLimits WalkingCospan
  let : L.PreservesMonomorphisms := preservesMonomorphisms_of_preservesLimitsOfShape L
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (etaleInverseAdjunction (j X) Ab.{0})

variable (F : Sheaf (ChowPush.genericSpec X).smallEtaleTopology Ab.{0})
  (hF : IsTorsionEtaleSheaf F)

include hd hC1 hres hF in
/-- The direct image of a torsion étale coefficient on the function
field has no cohomology above degree two. -/
theorem genericDirectImageHighCohomology (n : ℕ) :
    Subsingleton (etaleH X ((etaleDirectImage (j X)).obj F) (n+3)) := by
  let D := etaleDirectImage (C:=Ab.{0}) (j X)
  letI : D.Additive := Functor.additive_of_preserves_binary_products _
  let I := injectiveResolution F
  let J := (D.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  have hinj (q : ℕ) : Injective (J.X q) := D.injective_obj_of_injective (I.injective q)
  have hex (q : ℕ) : J.ExactAt (q+2) := (exactAt_iff_isZero_homology _ _).2
    ((higherFieldDirectTorsionZero X.functionField (j X) hC1 F hF q).of_iso
      (I.isoRightDerivedObj D (q+2)).symm)
  have hR : GenericStalkZero (J.homology 1) := by
    intro Ω _ _ s hs
    have hs' : underlyingPoint s = genericPoint X := by
      rwa [genericPoints_eq_singleton,Set.mem_singleton_iff] at hs
    obtain ⟨z,hz⟩ := geometricGenericLift X s hs'
    rw [← hz]
    exact (higherGenericStalkZero z F 0).of_iso
      ((Scheme.pointSmallEtale (z ≫ j X)).sheafFiber.mapIso (I.isoRightDerivedObj D 1).symm)
  let S := J.sc 1
  let Z := J.cycles 1
  let B := image S.toCycles
  let R := tailResolution J (fun q => hinj _) hex
  have hZ (q : ℕ) : Subsingleton (etaleH X Z (q+1)) := by
    let E : resolutionSections (T:=terminalEtale X) J ≅
        resolutionSections (T:=terminalEtale (ChowPush.genericSpec X)) I.cocomplex :=
      (Functor.mapHomologicalComplexCompIso (directImageSectionsIso (j X)) (.up ℕ)).app I.cocomplex
    let e := (injectiveResolutionSectionsHIso R (isTerminalEtale X) (q+1)).symm ≪≫
      tailMappedHomologyIso J (globalSections X) q ≪≫
      (homologyFunctor Ab.{0} (.up ℕ) (q+2)).mapIso E ≪≫
      injectiveResolutionSectionsHIso I (isTerminalEtale (ChowPush.genericSpec X)) (q+2)
    letI := fieldEtaleTorsionH_subsingleton X.functionField hC1 F hF q
    exact e.addCommGroupIsoToAddEquiv.injective.subsingleton
  let S₂ := ShortComplex.mk (image.ι S.toCycles) S.homologyπ
    (image_ι_comp_eq_zero S.toCycles_comp_homologyπ)
  have h₂ : S₂.ShortExact := by
    let T := ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ
    let φ : T ⟶ S₂ :=
      { τ₁ := factorThruImage S.toCycles, τ₂ := 𝟙 _, τ₃ := 𝟙 _,
        comm₁₂ := by simp [T,S₂], comm₂₃ := by simp [T,S₂] }
    have hT : T.Exact := ShortComplex.exact_of_g_is_cokernel _ S.homologyIsCokernel
    exact ⟨(ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 hT,
      inferInstance,inferInstance⟩
  have hB (q : ℕ) : Subsingleton (etaleH X B (q+2)) := by
    have hH := genericZeroCohomology (J.homology 1) hd hres hR q
    refine subsingleton_of_forall_eq 0 (fun x => ?_)
    have hz : Sheaf.H.map S₂.f (q+2) x = 0 := (hZ (q+1)).elim _ _
    obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₁ h₂ x hz rfl
    rw [← hy,hH.elim y 0,map_zero]
  let A : D.obj F ⟶ J.X 0 := D.map (I.ι.f 0)
  have hA : A ≫ J.d 0 1 = 0 := by
    change D.map (I.ι.f 0) ≫ D.map (I.cocomplex.d 0 1) = 0
    rw [← Functor.map_comp,I.ι_f_zero_comp_complex_d,Functor.map_zero]
  have hKer : IsLimit (KernelFork.ofι A hA) := by
    exact KernelFork.mapIsLimit _ I.isLimitKernelFork D
  have hAB : A ≫ factorThruImage S.toCycles = 0 := by
    apply (cancel_mono (image.ι S.toCycles ≫ S.iCycles)).1
    simpa [Category.assoc,S,ShortComplex.toCycles_i] using hA
  let S₁ := ShortComplex.mk A (factorThruImage S.toCycles) hAB
  have h₁ : S₁.ShortExact := by
    let T := ShortComplex.mk A (J.d 0 1) hA
    let φ : S₁ ⟶ T :=
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := image.ι S.toCycles ≫ S.iCycles,
        comm₁₂ := by simp [S₁,T], comm₂₃ := by simp [S₁,T,S,ShortComplex.toCycles_i] }
    have hT : T.Exact := ShortComplex.exact_of_f_is_kernel _ hKer
    letI : Mono A := mono_of_isLimit_fork hKer
    exact ⟨(ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hT,
      inferInstance,inferInstance⟩
  letI := hinj 0
  refine subsingleton_of_forall_eq 0 (fun x => ?_)
  have hz : Sheaf.H.map S₁.f (n+3) x = 0 :=
    Subsingleton.elim (α := etaleH X (J.X 0) (n+3)) _ _
  obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₁ h₁ x hz rfl
  rw [← hy,(hB n).elim y 0,map_zero]

include hd hC1 hres in
/-- The integral Noetherian curve case, with arbitrary torsion abelian
coefficients and the true C1 function field and residue conditions. -/
theorem integralCurveHighCohomology
    (G : Sheaf X.smallEtaleTopology Ab.{0}) (hG : IsTorsionEtaleSheaf G)
    (n : ℕ) : Subsingleton (etaleH X G (n+3)) := by
  let a := (etaleInverseAdjunction (j X) Ab.{0}).unit.app G
  apply highCohomology_of_genericComparison a _ hd hres n
  · intro Ω _ _ s hs
    have hs' : underlyingPoint s = genericPoint X := by
      rwa [genericPoints_eq_singleton,Set.mem_singleton_iff] at hs
    obtain ⟨z,hz⟩ := geometricGenericLift X s hs'
    rw [← hz]
    exact genericUnitStalk_isIso z G
  · exact genericDirectImageHighCohomology X hd hC1 hres _
      (inverseImage_torsion (j X) hG) n
end Integral


section Algebraic
variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]

include f in
private theorem closedResidueSepClosed [AlgebraicGeometry.IsNoetherian X]
    (p : ClosedPoint (X:=X)) : IsSepClosed (X.residueField p.val) :=
  TruthMines.Core.NumberTheory.Transcendence.isSepClosed_transfer
    (residueFieldIsoBase f p.val p.property).commRingCatIsoToRingEquiv

include f in
private theorem integralAlgebraicCurveHighCohomology [IsIntegral X]
    (hd : krullDim X ≤ 1) (F : Sheaf X.smallEtaleTopology Ab.{0})
    (hF : IsTorsionEtaleSheaf F) (n : ℕ) : Subsingleton (etaleH X F (n+3)) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  by_cases hzero : krullDim X ≤ 0
  · have hx (x : X) : x = genericPoint X := by
      have hle : x ≤ genericPoint X := Scheme.le_iff_specializes.mpr (genericPoint_specializes x)
      have hge : genericPoint X ≤ x :=
        (Order.krullDim_nonpos_iff_forall_isMax.mp hzero x) hle
      exact ((Scheme.le_iff_specializes.mp hge).antisymm
        (Scheme.le_iff_specializes.mp hle)).eq
    have hclosed : IsClosed ({genericPoint X} : Set X) := by
      have he : ({genericPoint X} : Set X) = Set.univ :=
        Set.eq_univ_iff_forall.mpr (fun x => hx x)
      rw [he]
      exact isClosed_univ
    let p : ClosedPoint (X:=X) := ⟨genericPoint X,hclosed⟩
    let I := i p
    letI := closedResidueSepClosed f p
    let G := (etaleInverseImage I Ab.{0}).obj F
    have hunit : IsIso ((etaleInverseAdjunction I Ab.{0}).unit.app F) := by
      apply (unitIsIso_iff_outsideTerminal I Ab.{0} F).2
      intro Ω _ _ s hs
      exfalso
      apply hs
      rw [Scheme.range_fromSpecResidueField,Set.mem_singleton_iff]
      exact hx _
    letI := hunit
    letI := subsingleton_etaleH_succ_of_isSepClosed (X.residueField p.val) (n+2) G
    letI := (closedCohomologyEquiv I G (n+3)).injective.subsingleton
    exact ((Sheaf.functorH X.smallEtaleTopology (n+3)).mapIso
      (asIso ((etaleInverseAdjunction I Ab.{0}).unit.app F))).addCommGroupIsoToAddEquiv.injective.subsingleton
  · have hd' : krullDim X = 1 := le_antisymm hd (WithBot.one_le_iff_pos.mpr (lt_of_not_ge hzero))
    letI := (ChowPush.genericScalar f).hom.toAlgebra
    letI : Algebra.EssFiniteType k X.functionField :=
      SingularTame.stalkScalar_essentiallyFiniteType f (genericPoint X)
    have hC1 := isC1Field_of_trdeg_one k X.functionField
      (EtaleAlgebraicCurveGmVanishing.genericTrdegOne f hd')
    exact integralCurveHighCohomology X hd hC1 (closedResidueSepClosed f) F hF n
end Algebraic

section FiniteSum
open TruthMines.Core.Geometry.EtaleMotives.EtaleDirectSumModel
open TruthMines.Core.Geometry.EtaleMotives.EtaleCompactCoproduct
open scoped BigOperators
universe u
variable {X : Scheme.{u}} {ι : Type u} (F : ι → Sheaf X.smallEtaleTopology Ab.{u})

private theorem injProj_self (i : ι) : sheafInj F i ≫ sheafProj F i = 𝟙 _ := by
  apply Sheaf.hom_ext
  change (presheafInj F i ≫ eta F) ≫ (sheafProj F i).hom = _
  rw [Category.assoc,eta_proj]
  ext U x
  exact presheafInj_proj_self F i U x

private theorem injProj_ne (i j : ι) (h : j ≠ i) :
    sheafInj F i ≫ sheafProj F j = 0 := by
  apply Sheaf.hom_ext
  change (presheafInj F i ≫ eta F) ≫ (sheafProj F j).hom = _
  rw [Category.assoc,eta_proj]
  ext U x
  exact presheafInj_proj_ne F i j h U x

variable [Fintype ι]
private theorem sumProjInj_eq_id :
    (∑ i, sheafProj F i ≫ sheafInj F i) = 𝟙 (sumSheaf F) := by
  classical
  apply sheafDesc_ext F
  intro i
  rw [Preadditive.comp_sum,Finset.sum_eq_single i]
  · rw [← Category.assoc,injProj_self,Category.id_comp,Category.comp_id]
  · intro j hj hne
    rw [← Category.assoc,injProj_ne F i j hne,zero_comp]
  · simp

private theorem finiteSumCohomology_zero (n : ℕ)
    (h : ∀ i, Subsingleton (etaleH X (F i) n)) :
    Subsingleton (etaleH X (sumSheaf F) n) := by
  refine subsingleton_of_forall_eq 0 (fun x => ?_)
  let G := Sheaf.functorH X.smallEtaleTopology n
  have he := congrArg G.map (sumProjInj_eq_id F)
  rw [Functor.map_sum,Functor.map_id] at he
  have hzero (i : ι) : G.map (sheafProj F i ≫ sheafInj F i) = 0 := by
    rw [Functor.map_comp]
    ext y
    change G.map (sheafInj F i) (G.map (sheafProj F i) y) = 0
    rw [(h i).elim (G.map (sheafProj F i) y) 0,map_zero]
  simpa [hzero] using congrArg (fun f : G.obj (sumSheaf F) ⟶ G.obj (sumSheaf F) => f x) he.symm

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
private theorem stalkInjIsIso (i : ι)
    (h : ∀ j, j ≠ i → IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj (F j))) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber.map (sheafInj F i)) := by
  classical
  let G := (Scheme.pointSmallEtale s).sheafFiber (A:=Ab.{u})
  letI : G.Additive := Functor.additive_of_preserves_binary_products _
  let a := G.map (sheafInj F i)
  let b := G.map (sheafProj F i)
  have hab : a ≫ b = 𝟙 _ := by
    rw [← Functor.map_comp,injProj_self,Functor.map_id]
  have hba : b ≫ a = 𝟙 _ := by
    have hh := congrArg G.map (sumProjInj_eq_id F)
    rw [Functor.map_sum,Functor.map_id,Finset.sum_eq_single i] at hh
    · exact (G.map_comp _ _).symm.trans hh
    · intro j hj hne
      rw [Functor.map_comp,(h j hne).eq_of_tgt (G.map (sheafProj F j)) 0,zero_comp]
    · simp
  exact ⟨⟨b,hab,hba⟩⟩
end FiniteSum

section Components
open TruthMines.Core.Geometry.EtaleMotives.EtaleDirectSumModel
open TruthMines.Core.Geometry.EtaleMotives.EtaleCompactCoproduct
open scoped BigOperators

variable (X : Scheme.{0}) [AlgebraicGeometry.IsNoetherian X]
local instance : Finite (genericPoints X) :=
  genericPoints.finite NoetherianSpace.finite_irreducibleComponents
noncomputable local instance : Fintype (genericPoints X) := Fintype.ofFinite _

private abbrev componentInclusion (p : genericPoints X) := (pointClosure X p.val).inclusion

private abbrev componentFamily (F : Sheaf X.smallEtaleTopology Ab.{0}) (p : genericPoints X) :=
  (etaleDirectImage (componentInclusion X p)).obj ((etaleInverseImage (componentInclusion X p) Ab.{0}).obj F)

private abbrev componentUnit (F : Sheaf X.smallEtaleTopology Ab.{0}) (p : genericPoints X) :
    F ⟶ componentFamily X F p := (etaleInverseAdjunction (componentInclusion X p) Ab.{0}).unit.app F

private def componentComparison (F : Sheaf X.smallEtaleTopology Ab.{0}) :
    F ⟶ sumSheaf (componentFamily X F) :=
  ∑ p, componentUnit X F p ≫ sheafInj (componentFamily X F) p

private theorem genericPoint_not_mem_other_component (p q : genericPoints X) (hne : q ≠ p) :
    p.val ∉ Set.range (componentInclusion X q) := by
  rw [pointClosure_range]
  intro h
  have hle : closure ({p.val} : Set X) ⊆ closure ({q.val} : Set X) :=
    closure_minimal (Set.singleton_subset_iff.mpr h) isClosed_closure
  have he := le_antisymm hle (p.prop.2 q.prop.1 hle)
  exact hne (Subtype.ext ((inseparable_iff_closure_eq.mpr he.symm).eq))

private theorem componentComparison_isIso_generic
    (F : Sheaf X.smallEtaleTopology Ab.{0}) (Ω : Type) [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (hs : underlyingPoint s ∈ genericPoints X) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber.map (componentComparison X F)) := by
  classical
  let p : genericPoints X := ⟨underlyingPoint s,hs⟩
  let G := (Scheme.pointSmallEtale s).sheafFiber (A:=Ab.{0})
  letI : G.Additive := Functor.additive_of_preserves_binary_products _
  have hother (q : genericPoints X) (hne : q ≠ p) :
      IsZero (G.obj (componentFamily X F q)) := by
    have h := genericPoint_not_mem_other_component X p q hne
    exact outsideStalkZero (componentInclusion X q) s
      (by simpa [p,underlyingPoint,Subsingleton.elim (default : Spec (.of Ω)) (closedPoint Ω)] using h) _
  letI : IsIso (G.map (componentUnit X F p)) := by
    have hx : s default ∈ Set.range (componentInclusion X p) := by
      rw [pointClosure_range,Subsingleton.elim (default : Spec (.of Ω)) (closedPoint Ω)]
      exact subset_closure (Set.mem_singleton _)
    obtain ⟨z,hz,_⟩ := existsUnique_geometricLift (componentInclusion X p) s hx
    let I := componentInclusion X p
    have h := unitStalkIso I Ab.{0} z F
    have h' : IsIso ((Scheme.pointSmallEtale (z ≫ I)).sheafFiber.map (componentUnit X F p) ≫
        (directStalkIso I Ab.{0} z).hom.app ((etaleInverseImage I Ab.{0}).obj F)) :=
      h ▸ inferInstance
    change IsIso ((Scheme.pointSmallEtale s).sheafFiber.map (componentUnit X F p))
    rw [← hz]
    exact (isIso_comp_right_iff _ _).1 h'
  letI := stalkInjIsIso (componentFamily X F) s p hother
  have he : G.map (componentComparison X F) =
      G.map (componentUnit X F p) ≫ G.map (sheafInj (componentFamily X F) p) := by
    rw [componentComparison,Functor.map_sum,Finset.sum_eq_single p]
    · exact G.map_comp _ _
    · intro q hq hne
      rw [Functor.map_comp,(hother q hne).eq_of_tgt (G.map (componentUnit X F q)) 0,zero_comp]
    · simp
  change IsIso (G.map (componentComparison X F))
  rw [he]
  infer_instance

/-- Stacks Project, Theorem 59.83.10 (1): torsion abelian sheaves on
a separated scheme of finite type and dimension at most one over an
algebraically closed field have zero small étale cohomology in every
degree above two. Nilpotents and intersecting components are allowed. -/
private theorem noetherianFiniteTypeCurveTorsionCohomologicalDimension
    {k : Type} [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (hd : krullDim X ≤ 1) (F : Sheaf X.smallEtaleTopology Ab.{0})
    (hF : IsTorsionEtaleSheaf F) (n : ℕ) :
    Subsingleton (etaleH X F (n+3)) := by
  apply highCohomology_of_genericComparison (componentComparison X F)
    (componentComparison_isIso_generic X F) hd (closedResidueSepClosed f) n
  apply finiteSumCohomology_zero
  intro p
  let W := pointClosure X p.val
  let g := W.inclusion
  letI : IsIntegral W.carrier := W.integral
  letI : IsClosedImmersion g := inferInstance
  letI : LocallyOfFiniteType (g ≫ f) := inferInstance
  letI : QuasiCompact (g ≫ f) := inferInstance
  have hdim : krullDim W.carrier ≤ 1 := (Order.krullDim_le_of_strictMono g
    (fun a b h => by
      have hle : g a ≤ g b := Scheme.le_iff_specializes.mpr
        ((Scheme.le_iff_specializes.mp h.le).map g.continuous)
      apply lt_of_le_not_ge hle
      intro hge
      exact h.ne (g.isClosedEmbedding.injective
        ((Scheme.le_iff_specializes.mp hge).antisymm
          (Scheme.le_iff_specializes.mp hle)).eq))).trans hd
  let F' := (etaleInverseImage g Ab.{0}).obj F
  letI := integralAlgebraicCurveHighCohomology (g ≫ f) hdim F' (inverseImage_torsion g hF) n
  exact (closedCohomologyEquiv g F' (n+3)).injective.subsingleton
end Components

/-- Stacks Project, Theorem 59.83.10 (1). For arbitrary torsion
abelian sheaves on the actual small étale site of a separated
finite-type scheme of dimension at most one over an algebraically
closed field, all cohomology above degree two vanishes. -/
theorem finiteTypeCurveTorsionCohomologicalDimension
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (hd : krullDim X ≤ 1) (F : Sheaf X.smallEtaleTopology Ab.{0})
    (hF : IsTorsionEtaleSheaf F) (q : ℕ) (hq : 2 < q) :
    Subsingleton (etaleH X F q) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 3 ≤ q by omega)
  rw [hn,Nat.add_comm]
  exact noetherianFiniteTypeCurveTorsionCohomologicalDimension X f hd F hF n

end TruthMines.Core.Geometry.EtaleMotives.EtaleCurveTorsionDimension
