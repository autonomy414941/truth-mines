/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CommonLatticeWindingBound
import Mathlib.Tactic

/-! ## Collision aggregation for a quotient polymer gas

Distinct translation-orbit labels may have the same nonempty projected
site support. They are mutually incompatible in the native hard-core
partition. Summing their activities is exactly equivalent to keeping
the separate labels. The proof is by the native partition recursion;
no approximation or cancellation of long clusters is assumed. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
open TruthMines.Core.MeasureTheory.GaugeTheory
namespace TruthMines.Results.YangMills4DMassGap.CommonLocalGas

variable {X P R:Type*}[DecidableEq X][DecidableEq P][CommSemiring R]

def aggregateActivity (s:P→Finset X)(w:P→R)(U:Finset P)(Q:Finset X):R :=
  ∑ p∈U with s p=Q,w p

theorem aggregateActivity_insert (s:P→Finset X)(w:P→R){U:Finset P}{p:P}
    (hp:p∉U)(Q:Finset X):
    aggregateActivity s w (insert p U) Q =
      (if s p=Q then w p else 0)+aggregateActivity s w U Q:=by
  unfold aggregateActivity
  simp only [sum_filter,sum_insert hp]

omit [DecidableEq P] in
private theorem aggregateActivity_notMem (s:P→Finset X)(w:P→R)(U:Finset P){Q:Finset X}
    (hQ:Q∉U.image s):
    aggregateActivity s w U Q=0:=by
  unfold aggregateActivity
  exact sum_eq_zero fun p hp=>False.elim (hQ (mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩))

omit [DecidableEq X] [DecidableEq P] in
private theorem partition_weight_congr (s:P→Finset X)(U:Finset P)(u v:P→R)
    (h:∀ a∈U,u a=v a):
    polymerPartition (supportGraph s) U u=polymerPartition (supportGraph s) U v:=by
  classical
  unfold polymerPartition
  apply sum_congr rfl
  intro I hI
  exact prod_congr rfl fun a ha=>h a (mem_powerset.mp (mem_filter.mp hI).1 ha)

omit [DecidableEq P] in
open Classical in
private theorem nonadj_filter_eq (s:P→Finset X)(U:Finset P)(p:P)(hp:p∉U):
    U.filter (fun a=>¬(supportGraph s).Adj p a)=U.filter (fun a=>Disjoint (s p) (s a)):=by
  ext a
  simp only [mem_filter]
  constructor
  · rintro ⟨ha,h⟩
    exact ⟨ha,by by_contra H;exact h ⟨fun he=>hp (he.symm ▸ ha),H⟩⟩
  · rintro ⟨ha,h⟩
    exact ⟨ha,fun h'=>h'.2 h⟩

omit [DecidableEq P] in
/-- Exact aggregation over any finite set of native nonempty-support
polymer labels, with arbitrary commutative-semiring activities. -/
theorem polymerPartition_aggregate (s:P→Finset X)(w:P→R)(Λ:Finset P)
    (hne:∀ p,(s p).Nonempty):
    polymerPartition (supportGraph s) Λ w=
      polymerPartition (supportGraph (id:Finset X→Finset X)) (Λ.image s) (aggregateActivity s w Λ):=by
  classical
  induction Λ using Finset.strongInductionOn
  rename_i Λ ih
  by_cases hem:Λ=∅
  · simp [hem]
  obtain ⟨p,hp⟩:=nonempty_iff_ne_empty.mpr hem
  let U:=Λ.erase p
  have hpU:p∉U:=notMem_erase _ _
  have hU:U⊂Λ:=erase_ssubset hp
  let Q:=s p
  let V:Finset (Finset X):=(U.image s).erase Q
  let D:=U.filter (fun a=>Disjoint Q (s a))
  let E:=V.filter (fun T=>Disjoint Q T)
  let wU:=aggregateActivity s w U
  let wΛ:=aggregateActivity s w Λ
  let wD:=aggregateActivity s w D
  let G:=supportGraph (id:Finset X→Finset X)
  have hΛ:insert p U=Λ:=insert_erase hp
  have hImg:Λ.image s=insert Q V:=by
    rw [←hΛ,image_insert]
    simp [V,Q]
  have hDsub:D⊂Λ:=Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) hU
  have hQ:Q∉V:=notMem_erase _ _
  have hQd:¬Disjoint Q Q:=by
    obtain ⟨x,hx⟩:=hne p
    exact not_disjoint_iff.mpr ⟨x,hx,hx⟩
  have hE:D.image s=E:=by
    ext T;constructor
    · intro hT
      obtain ⟨a,ha,he⟩:=mem_image.mp hT
      obtain ⟨haU,haD⟩:=mem_filter.mp ha
      have haT:Disjoint Q T:=by rw [←he];exact haD
      have hne':T≠Q:=fun h=>hQd (h ▸ haT)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne',mem_image.mpr ⟨a,haU,he⟩⟩,haT⟩
    · intro hT
      obtain ⟨hTV,hTd⟩:=mem_filter.mp hT
      obtain ⟨a,ha,he⟩:=mem_image.mp (mem_erase.mp hTV).2
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,he.symm ▸ hTd⟩,he⟩
  have hAgg(T:Finset X):wΛ T=(if Q=T then w p else 0)+wU T:=by
    unfold wΛ wU;rw [←hΛ,aggregateActivity_insert s w hpU]
  have hWv(T:Finset X)(hT:T∈V):wΛ T=wU T:=by
    rw [hAgg,ite_eq_right (fun he=>(mem_erase.mp hT).1 he.symm),zero_add]
  have hWd(T:Finset X)(hT:T∈E):wD T=wU T:=by
    have hDq:Disjoint Q T:=(mem_filter.mp hT).2
    unfold wD wU aggregateActivity
    congr 1
    ext a
    simp only [D,mem_filter]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ hDq⟩,h.2⟩⟩
  have hRec(w':Finset X→R):polymerPartition G (insert Q V) w'=
      polymerPartition G V w'+w' Q*polymerPartition G E w':=by
    have H:=polymerPartition_insert (G:=G) (Λ:=V) (x:=Q) hQ w'
    have hEq:V.filter (fun T=>¬G.Adj Q T)=E:=nonadj_filter_eq id V Q hQ
    rw [hEq] at H
    convert H using 1
    congr 1
    ext t;simp
  have hOld:polymerPartition G (U.image s) wU=
      polymerPartition G V wU+wU Q*polymerPartition G E wU:=by
    by_cases hQimg:Q∈U.image s
    · have he:insert Q V=U.image s:=insert_erase hQimg
      rw [←he];exact hRec wU
    · have hV:V=U.image s:=erase_eq_of_notMem hQimg
      have h0:wU Q=0:=aggregateActivity_notMem s w U hQimg
      rw [hV,h0,zero_mul,add_zero]
  have hL:polymerPartition (supportGraph s) Λ w=
      polymerPartition G (U.image s) wU+w p*polymerPartition G E wD:=by
    have hRec' := polymerPartition_insert (G:=supportGraph s) (Λ:=U) (x:=p) hpU w
    have hEq:U.filter (fun a=>¬(supportGraph s).Adj p a)=D:=nonadj_filter_eq s U p hpU
    rw [hEq] at hRec'
    calc
      _=polymerPartition (supportGraph s) (insert p U) w:=by rw [hΛ]
      _=polymerPartition (supportGraph s) U w+w p*polymerPartition (supportGraph s) D w:=hRec'
      _=_:=by rw [ih U hU,ih D hDsub,hE]
  rw [hL,hOld,hImg,hRec wΛ]
  change _=polymerPartition G V wΛ+wΛ Q*polymerPartition G E wΛ
  rw [partition_weight_congr id V wΛ wU hWv,
    partition_weight_congr id E wΛ wU (fun T hT=>hWv T (mem_filter.mp hT).1),
    partition_weight_congr id E wD wU hWd,hAgg Q,ite_eq_left rfl]
  ring


variable {A:Type*}[Fintype A][DecidableEq A]

/-- The literal periodic quotient gas equals the activity-summed
support gas, even when different translated orbit labels collide. -/
theorem quotientGas_aggregate (F:CommonLatticeFamily A)(L:Fin 4→ℕ)
    [∀ i,NeZero (L i)]:
    gasPartition (quotientSupport F L) (quotientActivity F L)=
      polymerPartition (supportGraph (id:Finset (Site4D L)→Finset (Site4D L)))
        ((univ:Finset (QuotientLabel (A:=A) L)).image (quotientSupport F L))
        (aggregateActivity (quotientSupport F L) (quotientActivity F L) univ):=
  (gasPartition_eq (quotientSupport F L) (quotientActivity F L)).trans
    (polymerPartition_aggregate _ _ _ (fun p=>(F.nonempty p.2).image _))

end TruthMines.Results.YangMills4DMassGap.CommonLocalGas
end
