/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CommonLatticeQuotient
public import TruthMines.Results.YangMills4DMassGap.CommonLocalGasRetained
import Mathlib.Tactic

/-! # Exact universal-cover matching of the rooted occurrence clusters

The genuine rooted short-cluster bijection transfers every occurrence,
including repeated and diameter-zero polymers, and every site of its
union. It preserves the full overlap graph and the activity and order
of each occurrence. It is therefore a native CommonRootedMatching,
not a pressure-equality assumption. -/

@[expose] public noncomputable section
open Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
namespace TruthMines.Results.YangMills4DMassGap.CommonLocalGas

variable {A:Type*}
  (F:CommonLatticeFamily A){L:Fin 4→ℕ}{root:Site4D L}{m:ℕ}
  (c:QuotientShort F L root m)(a:RootedCoordinates F c)

def liftedSites : Finset UniversalSite :=
  Finset.univ.biUnion (liftedTemplate (clusterTemplates F c) a.anchor)

theorem mem_liftedSites_iff (z:UniversalSite):
    z∈liftedSites F c a↔∃ i:Fin c.1.1,∃ u∈clusterTemplates F c i,a.anchor i+u=z:=by
  unfold liftedSites liftedTemplate
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]

theorem liftedSites_root : 0∈liftedSites F c a:=by
  obtain ⟨r,y,hy,hroot⟩:=a.rooted
  exact (mem_liftedSites_iff F c a 0).mpr ⟨r,y,hy,hroot⟩

theorem liftedSites_diameter {z w:UniversalSite}
    (hz:z∈liftedSites F c a)(hw:w∈liftedSites F c a):
    WithinDiameter z w (∑ i:Fin c.1.1,clusterDiameters F c i):=by
  obtain ⟨i,u,hu,rfl⟩:=(mem_liftedSites_iff F c a z).mp hz
  obtain ⟨j,v,hv,rfl⟩:=(mem_liftedSites_iff F c a w).mp hw
  exact a.bound i u hu j v hv

variable {L':Fin 4→ℕ}(root':Site4D L')

theorem liftedSites_projection_injective (hL':∀ i,m≤L' i):
    Set.InjOn (fun z=>root'+projectSite L' z) (liftedSites F c a:Set UniversalSite):=by
  intro z hz w hw he
  apply projectSite_injective_near L'
    (fun i=>by rw [clusterDiameter_sum];exact c.2.2.1.trans_le (hL' i))
    (liftedSites_diameter F c a hz hw)
  exact add_left_cancel he

theorem liftedSites_image_original :
    (liftedSites F c a).image (fun z=>root+projectSite L z)=clusterSites (quotientSupport F L) c.1:=by
  ext z
  constructor
  · rintro hz
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hz
    obtain ⟨i,hi,hw'⟩:=mem_biUnion.mp hw
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ i,?_⟩
    rw [←clusterTemplate_projected F c i,←liftedTemplate_project L _ _ _ root a.compat]
    exact mem_image_of_mem _ hw'
  · intro hz
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hz
    rw [←clusterTemplate_projected F c i,←liftedTemplate_project L _ _ _ root a.compat] at hi
    obtain ⟨z',hz',he⟩:=mem_image.mp hi
    exact mem_image.mpr ⟨z',mem_biUnion.mpr ⟨i,mem_univ i,hz'⟩,he⟩

theorem liftedSites_image_moved (hL:∀ i,m≤L i)(hL':∀ i,m≤L' i):
    (liftedSites F c a).image (fun z=>root'+projectSite L' z)=
      clusterSites (quotientSupport F L') (moveWithCoordinates F c root' a hL hL').1:=by
  ext z
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hz
    obtain ⟨i,hi,hw'⟩:=mem_biUnion.mp hw
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ i,?_⟩
    change root'+projectSite L' w ∈ objectSupport (quotientSupport F L') (movedOccurrences F c root' a i)
    rw [movedOccurrence_support]
    exact mem_image_of_mem _ hw'
  · intro hz
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hz
    change z∈objectSupport (quotientSupport F L') (movedOccurrences F c root' a i) at hi
    rw [movedOccurrence_support] at hi
    obtain ⟨z',hz',he⟩:=mem_image.mp hi
    exact mem_image.mpr ⟨z',mem_biUnion.mpr ⟨i,mem_univ i,hz'⟩,he⟩

def liftSiteEquiv {s:Finset (Site4D L')}(hs:(liftedSites F c a).image
    (fun z=>root'+projectSite L' z)=s)(hL':∀ i,m≤L' i):
    {z:UniversalSite // z∈liftedSites F c a} ≃ {z:Site4D L' // z∈s}:=
  Equiv.ofBijective (fun z=>⟨root'+projectSite L' z.1,hs ▸ mem_image_of_mem _ z.2⟩) (by
    constructor
    · intro z w he
      apply Subtype.ext
      exact liftedSites_projection_injective F c a root' hL' z.2 w.2 (congrArg Subtype.val he)
    · intro z
      have hz:z.1∈(liftedSites F c a).image (fun w=>root'+projectSite L' w):=by
        rw [hs];exact z.2
      obtain ⟨x,hx,he⟩:=mem_image.mp hz
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩)

theorem liftSiteEquiv_apply {s:Finset (Site4D L')}(hs:(liftedSites F c a).image
    (fun z=>root'+projectSite L' z)=s)(hL':∀ i,m≤L' i)
    (z:{w:UniversalSite // w∈liftedSites F c a}):
    ((liftSiteEquiv F c a root' hs hL') z).1=root'+projectSite L' z.1:=rfl

theorem liftSiteEquiv_incidence (hL':∀ i,m≤L' i)
    (z:{w:UniversalSite // w∈liftedSites F c a})(i:Fin c.1.1):
    (root'+projectSite L' z.1)∈(liftedTemplate (clusterTemplates F c) a.anchor i).image
      (fun z=>root'+projectSite L' z)↔z.1∈liftedTemplate (clusterTemplates F c) a.anchor i:=by
  constructor
  · intro h
    obtain ⟨w,hw,he⟩:=mem_image.mp h
    have hwU:w∈liftedSites F c a:=mem_biUnion.mpr ⟨i,mem_univ i,hw⟩
    have heq:=liftedSites_projection_injective F c a root' hL' hwU z.2 he
    rwa [←heq]
  · exact fun h=>mem_image_of_mem _ h

theorem rootedLift_moved (hL:∀ i,m≤L i)(hL':∀ i,m≤L' i):
    Nonempty (RootedLift (quotientSupport F L) (quotientActivity F L) (quotientOrder F L) root
      (quotientSupport F L') (quotientActivity F L') (quotientOrder F L') root' m
      c (moveWithCoordinates F c root' a hL hL')):=by
  let d := moveWithCoordinates F c root' a hL hL'
  let E := liftSiteEquiv F c a root (liftedSites_image_original F c a) hL
  let E' := liftSiteEquiv F c a root' (liftedSites_image_moved F c a root' hL hL') hL'
  have h0 := liftedSites_root F c a
  let z0 : {z:UniversalSite // z∈liftedSites F c a} := ⟨0,h0⟩
  have hz0 : E z0 = ⟨root,c.2.1⟩ := by
    apply Subtype.ext
    change root+projectSite L 0=root
    simp
  have hz0' : E' z0 = ⟨root',d.2.1⟩:=by
    apply Subtype.ext
    change root'+projectSite L' 0=root'
    simp
  refine ⟨{
    slots := Equiv.refl _
    sites := E.symm.trans E'
    root := ?_
    incidence := ?_
    overlap := ?_
    activity := ?_
    order := ?_ }⟩
  · change E' (E.symm ⟨root,c.2.1⟩)=_
    rw [←hz0,E.symm_apply_apply,hz0']
  · intro i v
    let z := E.symm v
    have hv:E z=v:=E.apply_symm_apply _
    change v.1∈objectSupport (quotientSupport F L) (c.1.2 i) ↔
      (E' z).1∈objectSupport (quotientSupport F L') (movedOccurrences F c root' a i)
    rw [←hv,←clusterTemplate_projected F c i,←liftedTemplate_project L _ _ _ root a.compat,
      movedOccurrence_support F c root' a i]
    change (root+projectSite L z.1)∈(liftedTemplate (clusterTemplates F c) a.anchor i).image
      (fun z=>root+projectSite L z) ↔
      (root'+projectSite L' z.1)∈(liftedTemplate (clusterTemplates F c) a.anchor i).image
        (fun z=>root'+projectSite L' z)
    exact (liftSiteEquiv_incidence F c a root hL z i).trans
      (liftSiteEquiv_incidence F c a root' hL' z i).symm
  · change (incompatibilityGraph (gasGraph (quotientSupport F L')) (movedOccurrences F c root' a)).comap
      (Equiv.refl _) = _
    simpa using movedOccurrence_graph F c root' a hL hL'
  · intro i
    change probeWeight (quotientActivity F L) (c.1.2 i)=
      probeWeight (quotientActivity F L') (movedOccurrences F c root' a i)
    rw [probeWeight_eq_kind,probeWeight_eq_kind]
    simp [movedOccurrences]
  · intro i
    change probeOrder (quotientOrder F L) (c.1.2 i)=
      probeOrder (quotientOrder F L') (movedOccurrences F c root' a i)
    rw [probeOrder_eq_kind,probeOrder_eq_kind]
    simp [movedOccurrences]

/-- The common local gas hypothesis of Theorem 11 is now obtained
from one common translation-invariant family of actual Z^4 templates,
rather than assumed as equality of its rooted occurrences. -/
theorem universalQuotient_commonMatching (F:CommonLatticeFamily A)
    (L L':Fin 4→ℕ){m:ℕ}(hL:∀ i,m≤L i)(hL':∀ i,m≤L' i):
    CommonRootedMatching (quotientSupport F L) (quotientActivity F L) (quotientOrder F L)
      (quotientSupport F L') (quotientActivity F L') (quotientOrder F L') m:=by
  intro root root'
  let e:QuotientShort F L root m ≃ QuotientShort F L' root' m := {
    toFun := fun c=>moveRooted F c root' hL hL'
    invFun := fun d=>moveRooted F d root hL' hL
    left_inv := fun c=>moveRooted_inverse F c root' hL hL'
    right_inv := fun d=>moveRooted_inverse F d root hL' hL }
  refine ⟨e,fun c=>?_⟩
  exact rootedLift_moved F c (chosenRootedCoordinates F c) root' hL hL'

end TruthMines.Results.YangMills4DMassGap.CommonLocalGas
end
