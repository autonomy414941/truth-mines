module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechResolution
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCoproduct
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteMorphismNeighborhoodRefinement
public import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# EtaleCompactCechAcyclicity

The Čech acyclicity criterion on the compact basis of the small étale site of a noetherian scheme. Local lifts on finite affine covers and Čech exactness yield surjectivity of sections, and dimension shifting proves vanishing of the genuine derived sheaf cohomology. This proves that an arbitrary coproduct of globally acyclic sheaves is globally acyclic.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 600000

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry HomologicalComplex Preadditive
open scoped Simplicial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHigherDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteMorphismNeighborhoodRefinement
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCover TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechResolution TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechCochains

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCechAcyclicity
variable {X : Scheme.{u}}
abbrev cover {U V : X.Etale} (f : V ⟶ U) :=
  Sieve.ofArrows (fun _ : PUnit.{1} => V) (fun _ => f) ∈ X.smallEtaleTopology U
def CompactCechAcyclic (F : Sheaf X.smallEtaleTopology Ab.{u}) : Prop :=
  ∀ {U V : X.Etale} [CompactSpace U.left] [CompactSpace V.left] (f : V ⟶ U), cover f →
    ∀ n, (CechCochain f F).ExactAt (n+1)

theorem injectiveCompactCechAcyclic (F : Sheaf X.smallEtaleTopology Ab.{u}) [Injective F] :
    CompactCechAcyclic F := fun f hf n => injCechAcyclic f hf F n

theorem compactLiftCover {F G : Sheaf X.smallEtaleTopology Ab.{u}} (g : F ⟶ G) [Epi g]
    (U : X.Etale) [CompactSpace U.left] (x : G.obj.obj (op U)) :
    ∃ (V : X.Etale) (_ : IsAffine V.left) (f : V ⟶ U) (_ : cover f)
      (y : F.obj.obj (op V)), g.hom.app (op V) y = G.obj.map f.op x := by
  haveI := (Sheaf.isLocallySurjective_iff_epi' Ab.{u} g).2 inferInstance
  have hS := Presheaf.imageSieve_mem X.smallEtaleTopology g.hom x
  obtain ⟨J,hJ,V,hV,a,ha,hcover⟩ := compactAffineSieve _ hS
  letI : Finite J := hJ
  letI (i : J) : IsAffine (V i).left := hV i
  choose y hy using ha
  let W := sigmaEtale V
  let f := sigmaEtaleDesc V a
  have hW : IsAffine W.left := by change IsAffine (∐ fun i => (V i).left); infer_instance
  have hf : cover f := by
    change Sieve.ofArrows (fun _ : PUnit.{1} => W) (fun _ => f) ∈ X.smallEtaleTopology U
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hcover ⊢
    rw [Set.eq_univ_iff_forall]
    intro z
    obtain ⟨i,t,ht⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ z)
    refine Set.mem_iUnion.2 ⟨PUnit.unit, (sigmaEtaleInclusion V i).left t, ?_⟩
    exact (congrArg (fun m : V i ⟶ U => m.left t) (sigmaEtaleInclusion_desc V a i)).trans ht
  let z := (sigmaEtaleSections V F).symm y
  refine ⟨W,hW,f,hf,z,?_⟩
  apply (sigmaEtaleSections V G).injective
  funext i
  change G.obj.map (sigmaEtaleInclusion V i).op (g.hom.app (op W) z) =
    G.obj.map (sigmaEtaleInclusion V i).op (G.obj.map f.op x)
  rw [← ConcreteCategory.comp_apply,(show g.hom.app (op W) ≫ G.obj.map (sigmaEtaleInclusion V i).op =
       F.obj.map (sigmaEtaleInclusion V i).op ≫ g.hom.app (op (V i)) from
       (g.hom.naturality (sigmaEtaleInclusion V i).op).symm),ConcreteCategory.comp_apply]
  change g.hom.app (op (V i)) ((sigmaEtaleSections V F) z i) = _
  rw [AddEquiv.apply_symm_apply,hy,← ConcreteCategory.comp_apply,← Functor.map_comp,
    ← op_comp,sigmaEtaleInclusion_desc]

theorem compactSectionsSurjective_of_cechAcyclic
    (S : ShortComplex (Sheaf X.smallEtaleTopology Ab.{u})) (hS : S.ShortExact)
    (hF : CompactCechAcyclic S.X₁) (U : X.Etale) [CompactSpace U.left] :
    Function.Surjective (S.g.hom.app (op U)) := by
  classical
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  intro x
  obtain ⟨V,hV,f,hf,y,hy⟩ := compactLiftCover S.g U x
  letI : IsAffine V.left := hV
  letI : CompactSpace V.left := inferInstance
  let p : nerve f 0 ⟶ V := WidePullback.π _ 0
  let b : nerve f 0 ⟶ U := WidePullback.base _
  let z := (freeRepHomAddEquiv U S.X₃).symm x
  let y0 : (CechCochain f S.X₂).X 0 :=
    (cechSectionsEquiv f S.X₂ 0).symm (S.X₂.obj.map p.op y)
  have h_y : y0 ≫ S.g = (cechAug f).f 0 ≫ z := by
    apply (freeRepHomAddEquiv (nerve f 0) S.X₃).injective
    change freeRepHomAddEquiv _ _ (y0 ≫ S.g) = freeRepHomAddEquiv _ _ ((freeAbelianRepresentable X).map b ≫ z)
    rw [freeRepHomAddEquiv_natural,freeRepHomAddEquiv_change]
    change S.g.hom.app (op (nerve f 0)) (cechSectionsEquiv f S.X₂ 0 y0) =
      S.X₃.obj.map b.op (freeRepHomAddEquiv U S.X₃ z)
    rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
    change S.g.hom.app (op (nerve f 0)) (S.X₂.obj.map p.op y) = _
    have hp : p ≫ f = b := WidePullback.π_arrow _ 0
    rw [← hp,op_comp,Functor.map_comp,ConcreteCategory.comp_apply,← hy]
    exact congrArg (fun k => k y) (S.g.hom.naturality p.op)
  have h0 : (cechChain f).d 1 0 ≫ y0 ≫ S.g = 0 := by
    have hz : (cechChain f).d 1 0 ≫ (cechAug f).f 0 = 0 := (augShortComplex f).zero
    rw [h_y,← Category.assoc,hz,zero_comp]
  let c : (cechChain f).X 1 ⟶ S.X₁ := hS.exact.fIsKernel.lift (KernelFork.ofι ((cechChain f).d 1 0 ≫ y0) (by simpa [Category.assoc] using h0))
  have hc : c ≫ S.f = (cechChain f).d 1 0 ≫ y0 :=
    hS.exact.fIsKernel.fac _ WalkingParallelPair.zero
  have hcycle : (CechCochain f S.X₁).d 1 2 c = 0 := by
    change (cechChain f).d 2 1 ≫ c = 0
    apply (cancel_mono S.f).1
    rw [Category.assoc,hc,← Category.assoc,d_comp_d,zero_comp,zero_comp]
  have h := hF f hf 0
  rw [(CechCochain f S.X₁).exactAt_iff' 0 1 2 (by simp) (by simp)] at h
  obtain ⟨b0,hb0⟩ := (ShortComplex.ab_exact_iff _).1 h c hcycle
  change (cechChain f).d 1 0 ≫ b0 = c at hb0
  let y₀ : (cechChain f).X 0 ⟶ S.X₂ := y0
  let b₀ : (cechChain f).X 0 ⟶ S.X₁ := b0
  let y' : (cechChain f).X 0 ⟶ S.X₂ := y₀ - b₀ ≫ S.f
  have hy' : (CechCochain f S.X₂).d 0 1 y' = 0 := by
    change (cechChain f).d 1 0 ≫ y' = 0
    dsimp only [y']
    have hcl : c ≫ S.f = (cechChain f).d 1 0 ≫ y₀ := hc
    rw [comp_sub,← hcl,← Category.assoc]
    rw [show (cechChain f).d 1 0 ≫ b₀ = c from hb0,sub_self]
  obtain ⟨w,hw⟩ := cechDegreeZeroGlue f hf S.X₂ y' hy'
  have hwe : w ≫ S.g = z := by
    letI := (augShortComplex_exact_epi f hf).2
    apply (cancel_epi (augShortComplex f).g).1
    change (cechAug f).f 0 ≫ (w ≫ S.g) = (cechAug f).f 0 ≫ z
    rw [← Category.assoc,hw]
    change y' ≫ S.g = _
    dsimp only [y']
    rw [sub_comp,Category.assoc,S.zero,comp_zero,sub_zero]
    exact h_y
  refine ⟨freeRepHomAddEquiv U S.X₂ w,?_⟩
  calc
    _ = freeRepHomAddEquiv U S.X₃ (w ≫ S.g) := (freeRepHomAddEquiv_natural U S.g w).symm
    _ = x := by rw [hwe,AddEquiv.apply_symm_apply]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCechAcyclicity
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry HomologicalComplex Preadditive
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechResolution TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechCochains TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCechAcyclicity TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechNerveCompact

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechQuotient
variable {X : Scheme.{u}} (S : ShortComplex (Sheaf X.smallEtaleTopology Ab.{u})) (hS : S.ShortExact)
variable {U V : X.Etale} (f : V ⟶ U)
include hS
theorem middleHom_exact (n : ℕ) (x : (CechCochain f S.X₂).X n) (hx : x ≫ S.g = 0) :
    ∃ y : (CechCochain f S.X₁).X n, y ≫ S.f = x := by
  letI := hS.mono_f
  let L := hS.exact.fIsKernel
  let c := KernelFork.ofι x hx
  exact ⟨L.lift c,L.fac c WalkingParallelPair.zero⟩

variable [_root_.AlgebraicGeometry.IsNoetherian X] [CompactSpace U.left] [CompactSpace V.left]
theorem cochainSurj_of_compactCechAcyclic (hF : CompactCechAcyclic S.X₁) (n : ℕ) :
    ∀ x : (CechCochain f S.X₃).X n, ∃ y : (CechCochain f S.X₂).X n, y ≫ S.g = x := by
  intro x
  letI := nerveCompact f n
  obtain ⟨y,hy⟩ := compactSectionsSurjective_of_cechAcyclic S hS hF (nerve f n)
    (cechSectionsEquiv f S.X₃ n x)
  refine ⟨(cechSectionsEquiv f S.X₂ n).symm y,?_⟩
  apply (cechSectionsEquiv f S.X₃ n).injective
  change cechSectionsEquiv f S.X₃ n ((cechCochainMap f S.g).f n ((cechSectionsEquiv f S.X₂ n).symm y)) = _
  rw [cechSectionsEquiv_natural,AddEquiv.apply_symm_apply]
  exact hy

theorem quotientCechExact (hF : CompactCechAcyclic S.X₁) (hI : CompactCechAcyclic S.X₂)
    (hf : cover f) (n : ℕ) : (CechCochain f S.X₃).ExactAt (n+1) := by
  rw [(CechCochain f S.X₃).exactAt_iff' n (n+1) (n+2) (by simp) (by simp)]
  apply (ShortComplex.ab_exact_iff _).2
  intro x hx
  change (cechChain f).d (n+2) (n+1) ≫ x = 0 at hx
  obtain ⟨y,hy⟩ := cochainSurj_of_compactCechAcyclic S hS f hF (n+1) x
  have hz : ((cechChain f).d (n+2) (n+1) ≫ y) ≫ S.g = 0 := by rw [Category.assoc,hy,hx]
  obtain ⟨c,hc⟩ := middleHom_exact S hS f (n+2) ((cechChain f).d (n+2) (n+1) ≫ y) hz
  letI := hS.mono_f
  have hcycle : (CechCochain f S.X₁).d (n+2) (n+3) c = 0 := by
    change (cechChain f).d (n+3) (n+2) ≫ c = 0
    apply (cancel_mono S.f).1
    rw [Category.assoc,hc,← Category.assoc,d_comp_d,zero_comp,zero_comp]
  have H := hF f hf (n+1)
  rw [(CechCochain f S.X₁).exactAt_iff' (n+1) (n+2) (n+3) (by simp) (by simp)] at H
  obtain ⟨b,hb⟩ := (ShortComplex.ab_exact_iff _).1 H c hcycle
  change (cechChain f).d (n+2) (n+1) ≫ b = c at hb
  let y₀ : (cechChain f).X (n+1) ⟶ S.X₂ := y
  let b₀ : (cechChain f).X (n+1) ⟶ S.X₁ := b
  let y' : (cechChain f).X (n+1) ⟶ S.X₂ := y₀ - b₀ ≫ S.f
  have hy' : (CechCochain f S.X₂).d (n+1) (n+2) y' = 0 := by
    change (cechChain f).d (n+2) (n+1) ≫ y' = 0
    dsimp only [y']
    have hcl : c ≫ S.f = (cechChain f).d (n+2) (n+1) ≫ y₀ := hc
    rw [comp_sub,← hcl,← Category.assoc]
    rw [show (cechChain f).d (n+2) (n+1) ≫ b₀ = c from hb,sub_self]
  have H' := hI f hf n
  rw [(CechCochain f S.X₂).exactAt_iff' n (n+1) (n+2) (by simp) (by simp)] at H'
  obtain ⟨z,hz'⟩ := (ShortComplex.ab_exact_iff _).1 H' y' hy'
  change (cechChain f).d (n+1) n ≫ z = y' at hz'
  refine ⟨show (CechCochain f S.X₃).X n from z ≫ S.g,?_⟩
  change (cechChain f).d (n+1) n ≫ z ≫ S.g = x
  rw [← Category.assoc,hz']
  change y' ≫ S.g = x
  dsimp only [y']
  rw [sub_comp,Category.assoc,S.zero,comp_zero,sub_zero]
  exact hy

omit hS in
theorem cohomZero_of_compactCechAcyclic (n : ℕ) (F : Sheaf X.smallEtaleTopology Ab.{u})
    (hF : CompactCechAcyclic F) : Subsingleton (etaleH X F (n+1)) := by
  induction n generalizing F with
  | zero =>
    refine subsingleton_of_forall_eq 0 fun α => ?_
    let ip : InjectivePresentation F := { J := Injective.under F, f := Injective.ι F }
    let S := ip.shortComplex
    have hS : S.ShortExact := ip.shortExact_shortComplex
    have hzero : Sheaf.H.map S.f 1 α = 0 :=
      Subsingleton.elim (α:=etaleH X (Injective.under F) 1) _ _
    obtain ⟨β,hβ⟩ := Sheaf.H.longSequence_exact₁ hS α hzero rfl
    let e₀ := Sheaf.H.equiv₀ S.X₃ (isTerminalEtale X)
    letI : CompactSpace (terminalEtale X).left := inferInstanceAs (CompactSpace X)
    obtain ⟨y,hy⟩ := compactSectionsSurjective_of_cechAcyclic S hS hF (terminalEtale X) (e₀ β)
    have heq : β = Sheaf.H.map S.g 0 ((Sheaf.H.equiv₀ S.X₂ (isTerminalEtale X)).symm y) := by
      apply e₀.injective
      rw [← Sheaf.H.equiv₀_naturality (isTerminalEtale X) S.g]
      simpa using hy.symm
    rw [← hβ,heq]
    exact congrArg (fun f => f.hom ((Sheaf.H.equiv₀ S.X₂ (isTerminalEtale X)).symm y))
      ((Sheaf.H.longSequence_exact hS 0 1 rfl).zero 1)
  | succ n ih =>
    refine subsingleton_of_forall_eq 0 fun α => ?_
    let ip : InjectivePresentation F := { J := Injective.under F, f := Injective.ι F }
    let S := ip.shortComplex
    have hS : S.ShortExact := ip.shortExact_shortComplex
    have hzero : Sheaf.H.map S.f (n+2) α = 0 :=
      Subsingleton.elim (α:=etaleH X (Injective.under F) (n+2)) _ _
    obtain ⟨β,hβ⟩ := Sheaf.H.longSequence_exact₁ hS α hzero rfl
    letI : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    have hI : CompactCechAcyclic S.X₂ := injectiveCompactCechAcyclic S.X₂
    have hQ : CompactCechAcyclic S.X₃ := by
      intro U V _ _ f hf m
      exact quotientCechExact S hS f hF hI hf m
    have hβ0 : β = 0 := @Subsingleton.elim _ (ih S.X₃ hQ) β 0
    rw [← hβ,hβ0,map_zero]
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechQuotient
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry HomologicalComplex Preadditive
open scoped BigOperators
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHigherDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleDirectSumModel TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCoproduct TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechCochains TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechResolution
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCechAcyclicity TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechQuotient TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechNerveCompact

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInjectiveCoproductAcyclicity
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] {ι : Type u}
    (F : ι → Sheaf X.smallEtaleTopology Ab.{u}) [∀ i, Injective (F i)]
theorem sumInjectiveCechAcyclic : CompactCechAcyclic (sumSheaf F) := by
  classical
  intro U V hU hV f hf n
  rw [(CechCochain f (sumSheaf F)).exactAt_iff' n (n+1) (n+2) (by simp) (by simp)]
  apply (ShortComplex.ab_exact_iff _).2
  intro x hx
  change (cechChain f).d (n+2) (n+1) ≫ x = 0 at hx
  letI := nerveCompact f (n+1)
  obtain ⟨s,hs⟩ := section_decompose F (nerve f (n+1)) (cechSectionsEquiv f (sumSheaf F) (n+1) x)
  have hxsum : x = ∑ j ∈ s, (x ≫ sheafProj F j) ≫ sheafInj F j := by
    apply (cechSectionsEquiv f (sumSheaf F) (n+1)).injective
    rw [map_sum,hs]
    apply Finset.sum_congr rfl
    intro j hj
    change (sheafInj F j).hom.app _ ((sheafProj F j).hom.app _ (freeRepHomAddEquiv _ _ x)) =
      freeRepHomAddEquiv _ _ ((x ≫ sheafProj F j) ≫ sheafInj F j)
    rw [freeRepHomAddEquiv_natural,freeRepHomAddEquiv_natural] <;> rfl
  have hsol (j : ι) : ∃ y : (CechCochain f (F j)).X n,
      (cechChain f).d (n+1) n ≫ y = x ≫ sheafProj F j := by
    have h := injCechAcyclic f hf (F j) n
    rw [(CechCochain f (F j)).exactAt_iff' n (n+1) (n+2) (by simp) (by simp)] at h
    apply (ShortComplex.ab_exact_iff _).1 h
    change (cechChain f).d (n+2) (n+1) ≫ x ≫ sheafProj F j = 0
    rw [← Category.assoc,hx,zero_comp]
  choose y hy using hsol
  refine ⟨show (CechCochain f (sumSheaf F)).X n from ∑ j ∈ s, y j ≫ sheafInj F j,?_⟩
  change (cechChain f).d (n+1) n ≫ (∑ j ∈ s, y j ≫ sheafInj F j) = x
  rw [comp_sum,hxsum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Category.assoc,hy]

theorem sumInjectiveCohomZero (n : ℕ) : Subsingleton (etaleH X (sumSheaf F) (n+1)) :=
  cohomZero_of_compactCechAcyclic n _ (sumInjectiveCechAcyclic F)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInjectiveCoproductAcyclicity
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry Preadditive
open scoped BigOperators
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleDirectSumModel TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCoproduct TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCoproductExactness TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInjectiveCoproductAcyclicity

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCoproductCohomology
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] {ι : Type u}

private theorem quotientGlobalAcyclic (S : ShortComplex (Sheaf X.smallEtaleTopology Ab.{u})) (hs : S.ShortExact)
    (h₁ : ∀ n, Subsingleton (etaleH X S.X₁ (n+1)))
    (h₂ : ∀ n, Subsingleton (etaleH X S.X₂ (n+1))) (n : ℕ) :
    Subsingleton (etaleH X S.X₃ (n+1)) := by
  refine subsingleton_of_forall_eq 0 (fun x => ?_)
  have hzero : Sheaf.H.δ hs (n+1) (n+2) rfl x = 0 := (h₁ (n+1)).elim _ _
  obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₃ hs x rfl hzero
  rw [← hy,(h₂ n).elim y 0,map_zero]

private theorem sumSectionSurj (S : ι → ShortComplex (Sheaf X.smallEtaleTopology Ab.{u}))
    (h : ∀ i, (S i).ShortExact)
    (h₁ : ∀ i, Subsingleton (etaleH X (S i).X₁ 1)) :
    Function.Surjective ((sumShortComplex S).g.hom.app (op (terminalEtale X))) := by
  classical
  intro x
  let F := fun i => (S i).X₂
  let G := fun i => (S i).X₃
  change (sumSheaf G).obj.obj (op (terminalEtale X)) at x
  letI : CompactSpace (terminalEtale X).left := inferInstanceAs (CompactSpace X)
  obtain ⟨s,hs⟩ := section_decompose G (terminalEtale X) x
  have hlift (i : ι) : ∃ y : (F i).obj.obj (op (terminalEtale X)),
      (S i).g.hom.app _ y = (sheafProj G i).hom.app _ x := by
    exact Sheaf.H.longSequence_equiv₀_exact₃ (h i) (isTerminalEtale X) _ ((h₁ i).elim _ _)
  choose y hy using hlift
  refine ⟨show (sumSheaf F).obj.obj (op (terminalEtale X)) from
    ∑ i ∈ s, (sheafInj F i).hom.app _ (y i),?_⟩
  rw [map_sum,hs]
  apply Finset.sum_congr rfl
  intro i hi
  change (sumSheafMap (fun j => (S j).g)).hom.app _ ((sheafInj F i).hom.app _ (y i)) =
    (sheafInj G i).hom.app _ ((sheafProj G i).hom.app _ x)
  have e := congrArg (fun k : F i ⟶ sumSheaf G => k.hom.app (op (terminalEtale X)) (y i))
    (sumSheafMap_inj (fun j => (S j).g) i)
  exact e.trans (congrArg ((sheafInj G i).hom.app _) (hy i))

theorem sumGlobalAcyclic (n : ℕ) (F : ι → (Sheaf X.smallEtaleTopology Ab.{u}))
    (hF : ∀ i q, Subsingleton (etaleH X (F i) (q+1))) :
    Subsingleton (etaleH X (sumSheaf F) (n+1)) := by
  induction n generalizing F with
  | zero =>
    refine subsingleton_of_forall_eq 0 (fun x => ?_)
    let ip (i : ι) : InjectivePresentation (F i) := { J := Injective.under (F i), f := Injective.ι (F i) }
    let S := fun i => (ip i).shortComplex
    let T := sumShortComplex S
    have hs (i : ι) : (S i).ShortExact := (ip i).shortExact_shortComplex
    have hT : T.ShortExact := sumShortExact S hs
    letI (i : ι) : Injective ((S i).X₂) := inferInstanceAs (Injective (Injective.under (F i)))
    have hzero : Sheaf.H.map T.f 1 x = 0 :=
      (sumInjectiveCohomZero (fun i => (S i).X₂) 0).elim _ _
    obtain ⟨z,hz⟩ := Sheaf.H.longSequence_exact₁ hT x hzero rfl
    obtain ⟨y,hy⟩ := sumSectionSurj S hs (fun i => hF i 0)
      (Sheaf.H.equiv₀ T.X₃ (isTerminalEtale X) z)
    let b := (Sheaf.H.equiv₀ T.X₂ (isTerminalEtale X)).symm y
    have heq : z = Sheaf.H.map T.g 0 b := by
      apply (Sheaf.H.equiv₀ T.X₃ (isTerminalEtale X)).injective
      rw [← Sheaf.H.equiv₀_naturality (isTerminalEtale X) T.g]
      simpa [b] using hy.symm
    rw [← hz,heq]
    exact congrArg (fun f => f.hom b) ((Sheaf.H.longSequence_exact hT 0 1 rfl).zero 1)
  | succ n ih =>
    refine subsingleton_of_forall_eq 0 (fun x => ?_)
    let ip (i : ι) : InjectivePresentation (F i) := { J := Injective.under (F i), f := Injective.ι (F i) }
    let S := fun i => (ip i).shortComplex
    let T := sumShortComplex S
    have hs (i : ι) : (S i).ShortExact := (ip i).shortExact_shortComplex
    have hT : T.ShortExact := sumShortExact S hs
    letI (i : ι) : Injective ((S i).X₂) := inferInstanceAs (Injective (Injective.under (F i)))
    have hzero : Sheaf.H.map T.f (n+2) x = 0 :=
      (sumInjectiveCohomZero (fun i => (S i).X₂) (n+1)).elim _ _
    obtain ⟨z,hz⟩ := Sheaf.H.longSequence_exact₁ hT x hzero rfl
    have hQ (i : ι) (q : ℕ) : Subsingleton (etaleH X (S i).X₃ (q+1)) :=
      quotientGlobalAcyclic (S i) (hs i) (hF i) (fun r => inferInstance) q
    have hz0 : z = 0 := (ih (fun i => (S i).X₃) hQ).elim _ _
    rw [← hz,hz0,map_zero]
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCoproductCohomology
end
