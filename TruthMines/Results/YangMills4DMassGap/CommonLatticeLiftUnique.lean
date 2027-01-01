/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CommonLatticeLift
import Mathlib.Tactic

/-! The root-anchored short lift is unique. All extra chord overlaps
are preserved by injectivity on the lifted union, so the proof does
not require the overlap graph to be a tree. -/

@[expose] public noncomputable section
open Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
namespace TruthMines.Results.YangMills4DMassGap.CommonLocalGas

variable {V:Type*}[Fintype V][DecidableEq V]

def projectedTemplate (L:Fin 4→ℕ)(T:V→Finset UniversalSite)(b:V→Site4D L)(i:V):
    Finset (Site4D L) := (T i).image (fun z=>b i+projectSite L z)

omit [Fintype V] [DecidableEq V] in
theorem projectedTemplate_mem_iff (L:Fin 4→ℕ)(T:V→Finset UniversalSite)
    (b:V→Site4D L)(i:V)(z:Site4D L):
    z∈projectedTemplate L T b i↔∃ u∈T i,b i+projectSite L u=z:=by
  unfold projectedTemplate
  exact mem_image

omit [Fintype V] [DecidableEq V] in
theorem liftedTemplate_project (L:Fin 4→ℕ)(T:V→Finset UniversalSite)
    (a:V→UniversalSite)(b:V→Site4D L)(root:Site4D L)
    (ha:∀ i,root+projectSite L (a i)=b i)(i:V):
    (liftedTemplate T a i).image (fun z=>root+projectSite L z)=projectedTemplate L T b i:=by
  unfold liftedTemplate projectedTemplate
  rw [Finset.image_image]
  apply Finset.image_congr
  intro z hz
  simp only [Function.comp_apply];rw [projectSite_add,←add_assoc,ha i]

omit [Fintype V] [DecidableEq V] in
theorem projected_overlap_iff_lifted (L:Fin 4→ℕ)(T:V→Finset UniversalSite)
    (a:V→UniversalSite)(b:V→Site4D L)(root:Site4D L)
    (ha:∀ i,root+projectSite L (a i)=b i){d:ℕ}(hL:∀ j,d<L j)
    (hD:∀ i u,u∈T i→∀ j v,v∈T j→WithinDiameter (a i+u) (a j+v) d)
    (i j:V):
    (¬Disjoint (projectedTemplate L T b i) (projectedTemplate L T b j))↔
    ¬Disjoint (liftedTemplate T a i) (liftedTemplate T a j):=by
  rw [Finset.not_disjoint_iff,Finset.not_disjoint_iff]
  constructor
  · rintro ⟨z,hi,hj⟩
    obtain ⟨u,hu,heu⟩:=(projectedTemplate_mem_iff L T b i z).mp hi
    obtain ⟨v,hv,hev⟩:=(projectedTemplate_mem_iff L T b j z).mp hj
    have hep:projectSite L (a i+u)=projectSite L (a j+v):=by
      apply add_left_cancel (a:=root)
      rw [projectSite_add,projectSite_add,←add_assoc,ha i,←add_assoc,ha j,heu,hev]
    have h:=projectSite_injective_near L hL (hD i u hu j v hv) hep
    exact ⟨a i+u,mem_image.mpr ⟨u,hu,rfl⟩,mem_image.mpr ⟨v,hv,h.symm⟩⟩
  · rintro ⟨z,hi,hj⟩
    rw [←liftedTemplate_project L T a b root ha i,←liftedTemplate_project L T a b root ha j]
    exact ⟨root+projectSite L z,mem_image_of_mem _ hi,mem_image_of_mem _ hj⟩

theorem rooted_lift_unique (L:Fin 4→ℕ)(G:SimpleGraph V)(hG:G.Connected)
    (T:V→Finset UniversalSite)(D:V→ℕ)(b:V→Site4D L)(root:Site4D L)
    (a a':V→UniversalSite)
    (ha:∀ i,root+projectSite L (a i)=b i)
    (ha':∀ i,root+projectSite L (a' i)=b i)
    (hr:∃ r y,y∈T r ∧ a r+y=0)
    (hr':∃ r y,y∈T r ∧ a' r+y=0)
    (hD:∀ i u,u∈T i→∀ v∈T i,WithinDiameter u v (D i))
    (hPair:∀ i u,u∈T i→∀ j v,v∈T j→WithinDiameter (a i+u) (a j+v) (∑ k:V,D k))
    (hPair':∀ i u,u∈T i→∀ j v,v∈T j→WithinDiameter (a' i+u) (a' j+v) (∑ k:V,D k))
    (hL:∀ k,(∑ i:V,D i)<L k)
    (hAdj:∀ i j,G.Adj i j→¬Disjoint (projectedTemplate L T b i) (projectedTemplate L T b j)):
    a=a':=by
  obtain ⟨r,y,hy,har⟩:=hr
  obtain ⟨r',y',hy',har'⟩:=hr'
  have hp(i:V):projectSite L (a i)=projectSite L (a' i):=
    add_left_cancel ((ha i).trans (ha' i).symm)
  have hr0 : a' r+y=0:=by
    have he : projectSite L (a' r+y)=projectSite L (a r+y):=by simp [hp r]
    rw [har] at he
    have hdist:=hPair' r y hy r' y' hy'
    rw [har'] at hdist
    exact projectSite_injective_near L hL hdist he
  have hroot : a r=a' r:=by
    apply add_right_cancel (b:=y)
    exact har.trans hr0.symm
  have hstep(i j:V)(hij:G.Adj i j)(hi:a i=a' i):a j=a' j:=by
    have hne:=G.ne_of_adj hij
    have hbound:D i+D j≤∑ k:V,D k:=by
      have H:=Finset.sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j}:Finset V))
        (fun (k:V) _ _=>Nat.zero_le (D k))
      rwa [sum_pair hne] at H
    obtain ⟨z,hzi,hzj⟩:=Finset.not_disjoint_iff.mp
      ((projected_overlap_iff_lifted L T a b root ha hL hPair i j).mp (hAdj i j hij))
    obtain ⟨z',hz'i,hz'j⟩:=Finset.not_disjoint_iff.mp
      ((projected_overlap_iff_lifted L T a' b root ha' hL hPair' i j).mp (hAdj i j hij))
    obtain ⟨u,hu,hzu⟩:=mem_image.mp hzi
    obtain ⟨v,hv,hzv⟩:=mem_image.mp hzj
    obtain ⟨u',hu',hz'u⟩:=mem_image.mp hz'i
    obtain ⟨v',hv',hz'v⟩:=mem_image.mp hz'j
    have eq1 := hzu.trans hzv.symm
    have eq2 := hz'u.trans hz'v.symm
    have hdist:WithinDiameter (a j) (a' j) (D i+D j):=by
      intro k
      have h1:=congrFun eq1 k
      have h2:=congrFun eq2 k
      have h3:=congrFun hi k
      change a i k+u k=a j k+v k at h1
      change a' i k+u' k=a' j k+v' k at h2
      rw [show a j k-a' j k=(u k-u' k)+(v' k-v k) by omega]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hD i u hu u' hu' k)
        (hD j v' hv' v hv k))
    exact projectSite_injective_near L (fun k=>hbound.trans_lt (hL k)) hdist (hp j)
  funext j
  have hreach := (G.reachable_iff_reflTransGen r j).mp (hG.preconnected r j)
  induction hreach with
  | refl=>exact hroot
  | tail hri hij ih=>exact hstep _ _ hij ih

end TruthMines.Results.YangMills4DMassGap.CommonLocalGas
end
