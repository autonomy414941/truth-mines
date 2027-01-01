/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CommonLatticeLiftUnique
import Mathlib.Tactic

/-! # A single translation-invariant lattice gas and its periodic quotients

An orbit label is its translated anchor and its common template type.
Distinct types with coinciding projected support remain distinct
incompatible labels in the native polymer partition. Real singleton
templates may have diameter zero; the zero-activity probes keep their
native auxiliary order one. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
namespace TruthMines.Results.YangMills4DMassGap.CommonLocalGas

structure CommonLatticeFamily (A:Type*) where
  template : A→Finset UniversalSite
  diameter : A→ℕ
  activity : A→ℂ
  nonempty : ∀ a,(template a).Nonempty
  bound : ∀ a u,u∈template a→∀ v∈template a,WithinDiameter u v (diameter a)

variable {A:Type*}

abbrev QuotientLabel (L:Fin 4→ℕ) := Site4D L×A
abbrev QuotientObject (L:Fin 4→ℕ) := Site4D L⊕QuotientLabel (A:=A) L

def quotientSupport (F:CommonLatticeFamily A)(L:Fin 4→ℕ)
    (a:QuotientLabel (A:=A) L):Finset (Site4D L) :=
  (F.template a.2).image (fun z=>a.1+projectSite L z)

def quotientOrder (F:CommonLatticeFamily A)(L:Fin 4→ℕ)
    (a:QuotientLabel (A:=A) L):ℕ:=F.diameter a.2

def quotientActivity (F:CommonLatticeFamily A)(L:Fin 4→ℕ)
    (a:QuotientLabel (A:=A) L):ℂ:=F.activity a.2

def objectAnchor {L:Fin 4→ℕ}:QuotientObject (A:=A) L→Site4D L :=
  Sum.elim id Prod.fst

def objectKind {L:Fin 4→ℕ}:QuotientObject (A:=A) L→Option A :=
  Sum.elim (fun _=>none) (fun p=>some p.2)

def makeObject (L:Fin 4→ℕ)(x:Site4D L)(k:Option A):QuotientObject (A:=A) L :=
  match k with
  | none=>Sum.inl x
  | some t=>Sum.inr (x,t)

@[simp] theorem makeObject_anchor (L:Fin 4→ℕ)(x:Site4D L)(k:Option A):
    objectAnchor (makeObject L x k)=x:=by cases k <;> rfl
@[simp] theorem makeObject_kind (L:Fin 4→ℕ)(x:Site4D L)(k:Option A):
    objectKind (makeObject L x k)=k:=by cases k <;> rfl
@[simp] theorem makeObject_self {L:Fin 4→ℕ}(o:QuotientObject (A:=A) L):
    makeObject L (objectAnchor o) (objectKind o)=o:=by
  cases o with
  | inl x=>rfl
  | inr p=>rcases p with ⟨x,t⟩;rfl

def kindTemplate (F:CommonLatticeFamily A):Option A→Finset UniversalSite :=
  fun t=>t.elim {0} F.template
def kindDiameter (F:CommonLatticeFamily A):Option A→ℕ :=
  fun t=>t.elim 1 F.diameter
def kindActivity (F:CommonLatticeFamily A):Option A→ℂ :=
  fun t=>t.elim 0 F.activity

theorem kindTemplate_nonempty (F:CommonLatticeFamily A)(k:Option A):
    (kindTemplate F k).Nonempty:=by cases k <;> simp [kindTemplate,F.nonempty]

theorem kindTemplate_bound (F:CommonLatticeFamily A)(k:Option A)
    {u v:UniversalSite}(hu:u∈kindTemplate F k)(hv:v∈kindTemplate F k):
    WithinDiameter u v (kindDiameter F k):=by
  cases k with
  | none=>
    have hu':u=0:=by simpa [kindTemplate] using hu
    have hv':v=0:=by simpa [kindTemplate] using hv
    subst u v
    intro i;simp [kindDiameter]
  | some t=>exact F.bound t u hu v hv

theorem objectSupport_eq_image (F:CommonLatticeFamily A){L:Fin 4→ℕ}
    (o:QuotientObject (A:=A) L):
    objectSupport (quotientSupport F L) o=
      (kindTemplate F (objectKind o)).image (fun z=>objectAnchor o+projectSite L z):=by
  cases o <;> simp [objectSupport,kindTemplate,objectAnchor,objectKind,quotientSupport]

theorem probeOrder_eq_kind (F:CommonLatticeFamily A){L:Fin 4→ℕ}
    (o:QuotientObject (A:=A) L):
    probeOrder (quotientOrder F L) o=kindDiameter F (objectKind o):=by cases o <;> rfl

theorem probeWeight_eq_kind (F:CommonLatticeFamily A){L:Fin 4→ℕ}
    (o:QuotientObject (A:=A) L):
    probeWeight (quotientActivity F L) o=kindActivity F (objectKind o):=by cases o <;> rfl

theorem quotientObject_nonempty (F:CommonLatticeFamily A){L:Fin 4→ℕ}
    (o:QuotientObject (A:=A) L):
    (objectSupport (quotientSupport F L) o).Nonempty:=by
  rw [objectSupport_eq_image];exact (kindTemplate_nonempty F _).image _

theorem quotient_clusterAdj_iff (F:CommonLatticeFamily A){L:Fin 4→ℕ}
    {n:ℕ}(o:Fin n→QuotientObject (A:=A) L)(i j:Fin n):
    (incompatibilityGraph (gasGraph (quotientSupport F L)) o).Adj i j ↔
      i≠j ∧ ¬Disjoint (objectSupport (quotientSupport F L) (o i))
        (objectSupport (quotientSupport F L) (o j)):=by
  constructor
  · rintro ⟨hne,heq|hdis⟩
    · refine ⟨hne,?_⟩
      rw [heq]
      obtain ⟨z,hz⟩:=quotientObject_nonempty F (o j)
      exact not_disjoint_iff.mpr ⟨z,hz,hz⟩
    · exact ⟨hne,hdis.2⟩
  · rintro ⟨hne,hdis⟩
    by_cases h:o i=o j
    · exact ⟨hne,Or.inl h⟩
    · exact ⟨hne,Or.inr ⟨h,hdis⟩⟩

abbrev QuotientShort (F:CommonLatticeFamily A)(L:Fin 4→ℕ)(root:Site4D L)(m:ℕ):=
  ShortRooted (quotientSupport F L) (quotientOrder F L) root m

variable (F:CommonLatticeFamily A) {L:Fin 4→ℕ}{root:Site4D L}{m:ℕ}
  (c:QuotientShort F L root m)

def clusterTemplates : Fin c.1.1→Finset UniversalSite :=
  fun i=>kindTemplate F (objectKind (c.1.2 i))
def clusterDiameters : Fin c.1.1→ℕ :=
  fun i=>kindDiameter F (objectKind (c.1.2 i))
def clusterAnchors : Fin c.1.1→Site4D L :=
  fun i=>objectAnchor (c.1.2 i)

theorem clusterDiameter_sum :
    (∑ i:Fin c.1.1,clusterDiameters F c i)=clusterOrder (quotientOrder F L) c.1:=by
  unfold clusterOrder clusterDiameters
  apply sum_congr rfl
  intro i _
  exact (probeOrder_eq_kind F (c.1.2 i)).symm

theorem clusterTemplate_projected (i:Fin c.1.1):
    projectedTemplate L (clusterTemplates F c) (clusterAnchors F c) i=
      objectSupport (quotientSupport F L) (c.1.2 i):=
  (objectSupport_eq_image F (c.1.2 i)).symm

theorem clusterTemplate_adj (i j:Fin c.1.1)
    (h:(incompatibilityGraph (gasGraph (quotientSupport F L)) c.1.2).Adj i j):
    ¬Disjoint (projectedTemplate L (clusterTemplates F c) (clusterAnchors F c) i)
      (projectedTemplate L (clusterTemplates F c) (clusterAnchors F c) j):=by
  rw [clusterTemplate_projected,clusterTemplate_projected]
  exact ((quotient_clusterAdj_iff F c.1.2 i j).mp h).2

/-- A normalized lift with actual occurrence anchors, true root
membership and the full diameter bound. -/
structure RootedCoordinates where
  anchor : Fin c.1.1→UniversalSite
  compat : ∀ i,root+projectSite L (anchor i)=clusterAnchors F c i
  rooted : ∃ r y,y∈clusterTemplates F c r ∧ anchor r+y=0
  bound : ∀ i u,u∈clusterTemplates F c i→∀ j v,v∈clusterTemplates F c j→
    WithinDiameter (anchor i+u) (anchor j+v) (∑ k:Fin c.1.1,clusterDiameters F c k)

theorem rootedCoordinates_exists : Nonempty (RootedCoordinates F c):=by
  obtain ⟨r,_,hr⟩:=Finset.mem_biUnion.mp c.2.1
  rw [←clusterTemplate_projected F c r] at hr
  obtain ⟨y,hy,hyroot⟩:=(projectedTemplate_mem_iff L (clusterTemplates F c) (clusterAnchors F c) r root).mp hr
  obtain ⟨a,hcompat,hroot,hbound⟩:=
    exists_rooted_short_lift L _ c.2.2.2 (clusterTemplates F c) (clusterDiameters F c)
      (clusterAnchors F c) root r y hy hyroot
      (fun i u hu v hv=>kindTemplate_bound F _ hu hv)
      (fun i j hij=>by
        obtain ⟨z,hzi,hzj⟩:=not_disjoint_iff.mp (clusterTemplate_adj F c i j hij)
        obtain ⟨u,hu,heu⟩:=(projectedTemplate_mem_iff _ _ _ _ _).mp hzi
        obtain ⟨v,hv,hev⟩:=(projectedTemplate_mem_iff _ _ _ _ _).mp hzj
        exact ⟨u,hu,v,hv,heu.trans hev.symm⟩)
  exact ⟨⟨a,hcompat,⟨r,y,hy,hroot⟩,hbound⟩⟩

def chosenRootedCoordinates : RootedCoordinates F c:=
  Classical.choice (rootedCoordinates_exists F c)

theorem rootedCoordinates_unique (a a':RootedCoordinates F c)
    (hL:∀ i,m≤L i):a.anchor=a'.anchor:=
  rooted_lift_unique L _ c.2.2.2 (clusterTemplates F c) (clusterDiameters F c)
    (clusterAnchors F c) root a.anchor a'.anchor a.compat a'.compat a.rooted a'.rooted
    (fun i u hu v hv=>kindTemplate_bound F _ hu hv) a.bound a'.bound
    (fun i=>by rw [clusterDiameter_sum];exact c.2.2.1.trans_le (hL i))
    (clusterTemplate_adj F c)

variable {L':Fin 4→ℕ}(root':Site4D L')

def movedOccurrences (a:RootedCoordinates F c) :
    Fin c.1.1→QuotientObject (A:=A) L':=
  fun i=>makeObject L' (root'+projectSite L' (a.anchor i)) (objectKind (c.1.2 i))

theorem movedOccurrence_support (a:RootedCoordinates F c)(i:Fin c.1.1):
    objectSupport (quotientSupport F L') (movedOccurrences F c root' a i)=
      (liftedTemplate (clusterTemplates F c) a.anchor i).image (fun z=>root'+projectSite L' z):=by
  rw [objectSupport_eq_image]
  unfold movedOccurrences liftedTemplate clusterTemplates
  rw [makeObject_kind,makeObject_anchor,Finset.image_image]
  apply Finset.image_congr
  intro z _
  simp only [Function.comp_apply]
  rw [projectSite_add,←add_assoc]

theorem movedOccurrence_graph (a:RootedCoordinates F c)
    (hL:∀ i,m≤L i)(hL':∀ i,m≤L' i):
    incompatibilityGraph (gasGraph (quotientSupport F L')) (movedOccurrences F c root' a)=
      incompatibilityGraph (gasGraph (quotientSupport F L)) c.1.2:=by
  have hwidth (i:Fin 4):(∑ k:Fin c.1.1,clusterDiameters F c k)<L i:=by
    rw [clusterDiameter_sum];exact c.2.2.1.trans_le (hL i)
  have hwidth' (i:Fin 4):(∑ k:Fin c.1.1,clusterDiameters F c k)<L' i:=by
    rw [clusterDiameter_sum];exact c.2.2.1.trans_le (hL' i)
  ext i j
  rw [quotient_clusterAdj_iff,quotient_clusterAdj_iff]
  rw [←clusterTemplate_projected F c i,←clusterTemplate_projected F c j,
    projected_overlap_iff_lifted L (clusterTemplates F c) a.anchor (clusterAnchors F c) root a.compat hwidth a.bound i j,
    movedOccurrence_support F c root' a i,movedOccurrence_support F c root' a j]
  let b' := fun k:Fin c.1.1=>root'+projectSite L' (a.anchor k)
  rw [liftedTemplate_project L' _ _ b' root' (fun _=>rfl),
    liftedTemplate_project L' _ _ b' root' (fun _=>rfl)]
  exact and_congr_right fun _=>projected_overlap_iff_lifted L' _ _ b' root' (fun _=>rfl) hwidth' a.bound i j

abbrev moveWithCoordinates (a:RootedCoordinates F c)(hL:∀ i,m≤L i)(hL':∀ i,m≤L' i):
    QuotientShort F L' root' m:=by
  refine ⟨⟨c.1.1,movedOccurrences F c root' a⟩,?_ ,?_ ,?_⟩
  · obtain ⟨r,y,hy,har⟩:=a.rooted
    apply mem_biUnion.mpr
    refine ⟨r,mem_univ r,?_⟩
    rw [movedOccurrence_support]
    exact mem_image.mpr ⟨a.anchor r+y,mem_image.mpr ⟨y,hy,rfl⟩,by rw [har,projectSite_zero,add_zero]⟩
  · have heq:clusterOrder (quotientOrder F L') ⟨c.1.1,movedOccurrences F c root' a⟩ =
      clusterOrder (quotientOrder F L) c.1:=by
      change (∑ i:Fin c.1.1,probeOrder (quotientOrder F L') (movedOccurrences F c root' a i))=
        ∑ i:Fin c.1.1,probeOrder (quotientOrder F L) (c.1.2 i)
      apply sum_congr rfl;intro i _
      rw [probeOrder_eq_kind,probeOrder_eq_kind]
      rw [movedOccurrences,makeObject_kind]
    exact heq.trans_lt c.2.2.1
  · change (incompatibilityGraph (gasGraph (quotientSupport F L')) (movedOccurrences F c root' a)).Connected
    rw [movedOccurrence_graph F c root' a hL hL']
    exact c.2.2.2

def coordinatesMoved (a:RootedCoordinates F c)(hL:∀ i,m≤L i)(hL':∀ i,m≤L' i):
    RootedCoordinates F (moveWithCoordinates F c root' a hL hL'):=by
  refine ⟨a.anchor,?_ ,?_ ,?_⟩
  · intro i
    change root'+projectSite L' (a.anchor i)=objectAnchor (movedOccurrences F c root' a i)
    rw [movedOccurrences,makeObject_anchor]
  · obtain ⟨r,y,hy,har⟩:=a.rooted
    refine ⟨r,y,?_ ,har⟩
    change y∈kindTemplate F (objectKind (movedOccurrences F c root' a r))
    simpa only [movedOccurrences,makeObject_kind,clusterTemplates] using hy
  · intro i u hu j v hv
    change u∈kindTemplate F (objectKind (movedOccurrences F c root' a i)) at hu
    change v∈kindTemplate F (objectKind (movedOccurrences F c root' a j)) at hv
    have hu' : u∈clusterTemplates F c i:=by simpa only [clusterTemplates,movedOccurrences,makeObject_kind] using hu
    have hv' : v∈clusterTemplates F c j:=by simpa only [clusterTemplates,movedOccurrences,makeObject_kind] using hv
    change WithinDiameter (a.anchor i+u) (a.anchor j+v)
      (∑ k:Fin c.1.1,kindDiameter F (objectKind (movedOccurrences F c root' a k)))
    simpa only [movedOccurrences,makeObject_kind,clusterDiameters] using a.bound i u hu' j v hv'

abbrev moveRooted (hL:∀ i,m≤L i)(hL':∀ i,m≤L' i):QuotientShort F L' root' m:=
  moveWithCoordinates F c root' (chosenRootedCoordinates F c) hL hL'

theorem moveRooted_inverse (hL:∀ i,m≤L i)(hL':∀ i,m≤L' i):
    moveRooted F (moveRooted F c root' hL hL') root hL' hL=c:=by
  let a:=chosenRootedCoordinates F c
  let d:=moveRooted F c root' hL hL'
  let a':=chosenRootedCoordinates F d
  have hd:a'.anchor=a.anchor:=
    rootedCoordinates_unique F d a' (coordinatesMoved F c root' a hL hL') hL'
  apply Subtype.ext
  change (⟨c.1.1,movedOccurrences F d root a'⟩ : Σ n,Fin n→QuotientObject (A:=A) L)=c.1
  refine Sigma.ext (by rfl) ?_
  apply heq_of_eq
  funext i
  change makeObject L (root+projectSite L (a'.anchor i))
    (objectKind (movedOccurrences F c root' a i))=c.1.2 i
  rw [hd,show root+projectSite L (a.anchor i)=objectAnchor (c.1.2 i) from a.compat i]
  rw [movedOccurrences,makeObject_kind,makeObject_self]

end TruthMines.Results.YangMills4DMassGap.CommonLocalGas
end
