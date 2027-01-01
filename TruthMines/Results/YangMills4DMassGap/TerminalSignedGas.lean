/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.MandatoryCoverPolynomial
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! # Monomer-subtracted terminal gas and its actual derivative

The mandatory covering indicator is represented by a negative
marked singleton of activity minus one at a bad site. No KP
estimate is imposed on these negative monomers. The exact
derivative of the unforced finite hard-core gas uses the
partition with the support of the inserted object removed. -/

@[expose] public noncomputable section
open Finset
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
namespace TruthMines.Results.YangMills4DMassGap.TerminalSignedGas

variable {X P:Type*} [DecidableEq X] [DecidableEq P]

def signedActivity (bad:Finset X)(K:P→ℂ):X⊕P→ℂ:=
  Sum.elim (fun x=>if x∈bad then -1 else 0) K

omit [DecidableEq P] in
theorem mandatoryGas_signed (Λ:Finset X)(polymers:Finset P)
    (support:P→Finset X)(bad:Finset X)(K:P→ℂ)
    (hb:bad⊆Λ)(hsub:∀ p∈polymers,support p⊆Λ):
    polymerPartition (supportGraph (objectSupport support)) (Λ.disjSum polymers) (signedActivity bad K)=
      mandatoryGas polymers support bad K:=by
  classical
  have H:=unforced_eval_one Λ polymers support bad (fun _=>1) K hb hsub
  change Polynomial.evalRingHom 1 (unforced Λ polymers support bad (fun _=>1) K)=_ at H
  rw [unforced,map_polymerPartition] at H
  have he:(fun o:X⊕P=>Polynomial.evalRingHom 1
      (Polynomial.X*Polynomial.C (objectActivity support bad (fun _=>1) K o)))=signedActivity bad K:=by
    funext o
    cases o with
    | inl x=>by_cases h:x∈bad <;> simp [objectActivity,signedActivity,h]
    | inr p=>simp [objectActivity,signedActivity]
  rw [he] at H
  simpa using H

/-- The original native finite gas with all activities multiplied
by the same complex interpolation parameter. -/
def scaledGas {A:Type*}(G:SimpleGraph A)(Λ:Finset A)(w:A→ℂ)(t:ℂ):ℂ:=
  polymerPartition G Λ (fun a=>t*w a)

open Classical in
def afterInsertion {A:Type*}(G:SimpleGraph A)(Λ:Finset A)(p:A):Finset A:=
  Λ.filter fun q=>q≠p ∧ ¬G.Adj p q

private theorem scaled_prod_deriv {A:Type*}[DecidableEq A](I:Finset A)(w:A→ℂ)(t:ℂ):
    HasDerivAt (fun t:ℂ=>∏ p∈I,t*w p)
      (∑ p∈I,w p*∏ q∈I.erase p,t*w q) t:=by
  classical
  induction I using Finset.induction_on with
  | empty=>simpa using hasDerivAt_const t (1:ℂ)
  | @insert p I hp ih=>
    have h:=((hasDerivAt_id t).mul_const (w p)).mul ih
    simp only [id_eq] at h
    convert h using 1
    · funext u;simp [prod_insert hp]
    · rw [sum_insert hp,erase_insert hp,Finset.mul_sum]
      rw [show (∑ q∈I,w q*∏ r∈(insert p I).erase q,t*w r)=
          ∑ q∈I,(t*w p)*(w q*∏ r∈I.erase q,t*w r) from by
        apply sum_congr rfl
        intro q hq
        have hqp:q≠p:=fun e=>hp (e▸hq)
        have he:(insert p I).erase q=insert p (I.erase q):=by
          ext r
          simp only [mem_erase,mem_insert]
          constructor
          · rintro ⟨hr,hs|hs⟩
            · exact Or.inl hs
            · exact Or.inr ⟨hr,hs⟩
          · rintro (hs|⟨hr,hs⟩)
            · exact ⟨hs.trans_ne hqp.symm,Or.inl hs⟩
            · exact ⟨hr,Or.inr hs⟩
        rw [he,prod_insert (fun h=>hp (mem_erase.mp h).2)]
        ring]
      ring

private theorem indep_insert_iff {A:Type*}[DecidableEq A](G:SimpleGraph A)
    (I:Finset A)(p:A)(hp:p∉I):
    G.IsIndepSet (↑(insert p I):Set A)↔
      G.IsIndepSet (↑I:Set A) ∧ ∀ q∈I,¬G.Adj p q:=by
  rw [coe_insert,SimpleGraph.isIndepSet_iff,SimpleGraph.isIndepSet_iff,
    Set.pairwise_insert_of_notMem (by simpa using hp)]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h,fun q hq=>(h' q hq).1⟩
  · rintro ⟨h,h'⟩
    exact ⟨h,fun q hq=>⟨h' q hq,fun h=>h' q hq h.symm⟩⟩

open Classical in
private theorem scaledGas_deriv_sum {A:Type*}(G:SimpleGraph A)
    (Λ:Finset A)(w:A→ℂ)(t:ℂ):
    (∑ I∈Λ.powerset.filter (fun I:Finset A=>G.IsIndepSet (↑I:Set A)),
      ∑ p∈I,w p*∏ q∈I.erase p,t*w q)=
      ∑ p∈Λ,w p*scaledGas G (afterInsertion G Λ p) w t:=by
  classical
  let F:=Λ.powerset.filter fun I:Finset A=>G.IsIndepSet (↑I:Set A)
  change (∑ I∈F,∑ p∈I,w p*∏ q∈I.erase p,t*w q)=_
  have hsub(I:Finset A)(hI:I∈F):I⊆Λ:=mem_powerset.mp (mem_filter.mp hI).1
  calc
    _=∑ I∈F,∑ p∈Λ,if p∈I then w p*∏ q∈I.erase p,t*w q else 0:=by
      apply sum_congr rfl
      intro I hI
      rw [←sum_filter]
      congr 1
      ext p
      simp only [mem_filter]
      exact ⟨fun hp=>⟨hsub I hI hp,hp⟩,And.right⟩
    _=∑ p∈Λ,∑ I∈F,if p∈I then w p*∏ q∈I.erase p,t*w q else 0:=sum_comm
    _=_:=by
      apply sum_congr rfl
      intro p hp
      rw [←sum_filter,scaledGas,polymerPartition,mul_sum]
      refine sum_nbij' (fun I=>I.erase p) (fun J=>insert p J) ?_ ?_ ?_ ?_ ?_
      · intro I hI
        obtain ⟨hIF,hip⟩:=mem_filter.mp hI
        obtain ⟨hIΛ,hInd⟩:=mem_filter.mp hIF
        refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
        · intro q hq
          rw [SimpleGraph.isIndepSet_iff] at hInd
          exact mem_filter.mpr ⟨(mem_powerset.mp hIΛ (mem_erase.mp hq).2),
            (mem_erase.mp hq).1,fun ha=>hInd hip
              (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm ha⟩
        · exact hInd.mono (by exact_mod_cast erase_subset p I)
      · intro J hJ
        obtain ⟨hJΛ,hJind⟩:=mem_filter.mp hJ
        have hJsub:=mem_powerset.mp hJΛ
        have hpn:p∉J:=fun h=>(mem_filter.mp (hJsub h)).2.1 rfl
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,mem_insert_self _ _⟩
        · exact insert_subset hp fun q hq=>(mem_filter.mp (hJsub hq)).1
        · exact (indep_insert_iff G J p hpn).2 ⟨hJind,fun q hq=>(mem_filter.mp (hJsub hq)).2.2⟩
      · intro I hI
        exact insert_erase (mem_filter.mp hI).2
      · intro J hJ
        have hpn:p∉J:=fun h=>(mem_filter.mp (mem_powerset.mp (mem_filter.mp hJ).1 h)).2.1 rfl
        exact erase_insert hpn
      · intro I hI;rfl

theorem scaledGas_hasDerivAt {A:Type*}(G:SimpleGraph A)
    (Λ:Finset A)(w:A→ℂ)(t:ℂ):
    HasDerivAt (scaledGas G Λ w)
      (∑ p∈Λ,w p*scaledGas G (afterInsertion G Λ p) w t) t:=by
  classical
  rw [←scaledGas_deriv_sum G Λ w t]
  unfold scaledGas polymerPartition
  exact HasDerivAt.fun_sum (fun I _=>scaled_prod_deriv I w t)

end TruthMines.Results.YangMills4DMassGap.TerminalSignedGas
end
