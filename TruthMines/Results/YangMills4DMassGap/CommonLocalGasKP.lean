/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.MandatoryCoverPolynomial
public import TruthMines.Core.Probability.StatMech.ClusterExpansion.Correlations
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # The weighted finite-volume common local gas

The hypothesis is the actual sitewise activity sum in (M).
A zero-activity tagged singleton is introduced at each site only
to test the native Kotecký--Preiss bound. These probes contribute
nothing to the partition function. Cluster order is the sum of
the actual polymer orders, including multiplicities. -/

@[expose] public noncomputable section
open Finset
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
namespace TruthMines.Results.YangMills4DMassGap.CommonLocalGas

variable {X P:Type*} [DecidableEq X] [Fintype X] [DecidableEq P] [Fintype P]

/-- The true finite-torus activity condition, allowing distinct
labels with the same site support. -/
def SiteActivityBound (support:P→Finset X)(z:P→ℂ)(order:P→ℕ)(q:ℝ):Prop:=
  ∀ x:X,∑ p:P, (if x∈support p then
    ‖z p‖*Real.exp (support p).card*q^(order p) else 0)≤1

def probeWeight (z:P→ℂ):X⊕P→ℂ:=Sum.elim (fun _=>0) z

def probeOrder (order:P→ℕ):X⊕P→ℕ:=Sum.elim (fun _=>1) order

def probePenalty (order:P→ℕ)(q:ℝ)(o:X⊕P):ℝ:=(probeOrder order o:ℝ)*Real.log q

def probeCharge (support:P→Finset X)(o:X⊕P):ℝ:=(objectSupport support o).card

def gasGraph (support:P→Finset X):SimpleGraph (X⊕P):=supportGraph (objectSupport support)

def gasPartition (support:P→Finset X)(z:P→ℂ):ℂ:=
  polymerPartition (gasGraph support) Finset.univ (probeWeight z)

/-- Probes are the zero-activity special case of the existing
mandatory-cover polynomial, with no bad sites. -/
theorem gasPartition_eq (support:P→Finset X)(z:P→ℂ):
    gasPartition support z=polymerPartition (supportGraph support) Finset.univ z:=by
  classical
  have H:=unforced_eval_one (R:=ℂ) (Λ := (Finset.univ:Finset X)) (polymers:=Finset.univ)
    support ∅ (fun _=>1) z (by simp) (fun p _=>subset_univ _)
  change Polynomial.evalRingHom 1 (unforced Finset.univ Finset.univ support ∅ (fun _=>1) z) = _ at H
  rw [unforced,map_polymerPartition] at H
  have hact:(fun o:X⊕P=>Polynomial.evalRingHom 1
      (Polynomial.X*Polynomial.C (objectActivity support ∅ (fun _=>1) z o)))=probeWeight z:=by
    funext o;cases o <;> simp [objectActivity,probeWeight]
  rw [hact] at H
  have hU:(Finset.univ:Finset X).disjSum (Finset.univ:Finset P)=Finset.univ:=by
    ext o;cases o <;> simp
  rw [hU] at H
  rw [gasPartition,gasGraph]
  calc
    _=mandatoryGas Finset.univ support ∅ z:=by simpa using H
    _=_:=by
      unfold mandatoryGas polymerPartition
      apply sum_congr
      · ext I;simp
      · intro I _;rfl

omit [DecidableEq X] [Fintype X] [DecidableEq P] [Fintype P] in
private theorem probe_support_nonempty (support:P→Finset X)
    (h:∀ p,(support p).Nonempty)(o:X⊕P):(objectSupport support o).Nonempty:=by
  cases o with
  | inl x=>simp [objectSupport]
  | inr p=>exact h p

omit [DecidableEq P] in
private theorem site_penalty_bound (support:P→Finset X)(z:P→ℂ)(order:P→ℕ)
    {q:ℝ}(hq:1<q)(hM:SiteActivityBound support z order q)(x:X):
    ∑ o:X⊕P, (if x∈objectSupport support o then
      ‖probeWeight z o‖*Real.exp (probePenalty order q o + probeCharge support o) else 0)≤1:=by
  classical
  rw [Fintype.sum_sum_type]
  have hE(p:P):Real.exp (probePenalty (X:=X) order q (.inr p)+probeCharge support (.inr p))=
      Real.exp (support p).card*q^(order p):=by
    simp only [probePenalty,probeOrder,Sum.elim_inr,probeCharge,objectSupport,Real.exp_add,
      Real.exp_nat_mul,Real.exp_log (lt_trans zero_lt_one hq)]
    ring
  simp only [probeWeight,Sum.elim_inl,norm_zero,zero_mul,ite_self,sum_const_zero,zero_add,Sum.elim_inr,
    objectSupport,hE]
  simpa [mul_assoc] using hM x

omit [DecidableEq P] in
theorem siteActivity_KP (support:P→Finset X)(z:P→ℂ)(order:P→ℕ)
    (hne:∀ p,(support p).Nonempty){q:ℝ}(hq:1<q)(hM:SiteActivityBound support z order q):
    KoteckyPreissCondition (gasGraph support)
      (fun o=>‖probeWeight z o‖*Real.exp (probePenalty order q o)) (probeCharge support):=by
  classical
  intro o F hF
  let w:=fun b:X⊕P=>‖probeWeight z b‖*Real.exp (probePenalty order q b+probeCharge support b)
  have hw(b:X⊕P):0≤w b:=by dsimp [w];positivity
  have hval(b:X⊕P):‖‖probeWeight z b‖*Real.exp (probePenalty order q b)‖*
      Real.exp (probeCharge support b)=w b:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_assoc,←Real.exp_add]
  simp only [hval]
  calc
    _≤∑ b∈F, ∑ x∈objectSupport support o, if x∈objectSupport support b then w b else 0:=by
      apply sum_le_sum
      intro b hb
      have hex:∃ x∈objectSupport support o,x∈objectSupport support b:=by
        rcases hF b hb with h|h
        · subst b
          obtain ⟨x,hx⟩:=probe_support_nonempty support hne o
          exact ⟨x,hx,hx⟩
        · have hd:¬Disjoint (objectSupport support o) (objectSupport support b):=
            (show o≠b ∧ ¬Disjoint (objectSupport support o) (objectSupport support b) from h).2
          simpa only [not_disjoint_iff] using hd
      obtain ⟨x,hx,hxb⟩:=hex
      calc
        w b=(if x∈objectSupport support b then w b else 0):=by simp [hxb]
        _≤_:=single_le_sum (f:=fun y:X=>if y∈objectSupport support b then w b else 0) (fun y _=>by split <;> simp [hw]) hx
    _=∑ x∈objectSupport support o,∑ b∈F,if x∈objectSupport support b then w b else 0:=sum_comm
    _≤∑ x∈objectSupport support o,(1:ℝ):=by
      refine sum_le_sum fun x _=>?_
      have HF:∑ b∈F,(if x∈objectSupport support b then w b else 0)≤
          ∑ b:X⊕P,(if x∈objectSupport support b then w b else 0):=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _=>by split <;> simp [hw])
      exact HF.trans (site_penalty_bound support z order hq hM x)
    _=probeCharge support o:=by simp [probeCharge]

/-- All actual sites of an ordered cluster, with repetitions
removed only at the site-union stage. -/
def clusterSites (support:P→Finset X)(c:Σ n,Fin n→X⊕P):Finset X:=
  Finset.univ.biUnion fun i:Fin c.1=>objectSupport support (c.2 i)

def clusterOrder (order:P→ℕ)(c:Σ n,Fin n→X⊕P):ℕ:=
  ∑ i:Fin c.1,probeOrder order (c.2 i)

def clusterWeight (support:P→Finset X)(z:P→ℂ)(c:Σ n,Fin n→X⊕P):ℂ:=
  polymerClusterWeight (gasGraph support) (probeWeight z) c

omit [DecidableEq X] [Fintype X] [DecidableEq P] [Fintype P] in
theorem cluster_penalty_eq (order:P→ℕ){q:ℝ}(hq:1<q)(c:Σ n,Fin n→X⊕P):
    Real.exp (∑ i:Fin c.1,probePenalty order q (c.2 i))=q^(clusterOrder order c):=by
  rw [show (∑ i:Fin c.1,probePenalty order q (c.2 i))=
      (clusterOrder order c:ℝ)*Real.log q by
    simp [probePenalty,clusterOrder,Nat.cast_sum,Finset.sum_mul]]
  rw [Real.exp_nat_mul,Real.exp_log (lt_trans zero_lt_one hq)]

theorem siteActivity_cluster_bound (support:P→Finset X)(z:P→ℂ)(order:P→ℕ)
    (hne:∀ p,(support p).Nonempty){q:ℝ}(hq:1<q)(hM:SiteActivityBound support z order q)(x:X):
    Summable (fun c:{c:Σ n,Fin n→X⊕P // x∈clusterSites support c}=>
      ‖clusterWeight support z c.1‖*q^(clusterOrder order c.1)) ∧
    ∑' c:{c:Σ n,Fin n→X⊕P // x∈clusterSites support c},
      ‖clusterWeight support z c.1‖*q^(clusterOrder order c.1)≤1:=by
  have h:=siteActivity_KP support z order hne hq hM
  have hc(c:Σ n,Fin n→X⊕P)(hx:x∈clusterSites support c):
      ∃ i, c.2 i=Sum.inl x ∨ (gasGraph support).Adj (Sum.inl x) (c.2 i):=by
    classical
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hx
    refine ⟨i,?_⟩
    by_cases he:c.2 i=Sum.inl x
    · exact Or.inl he
    · exact Or.inr ⟨fun h=>he h.symm,fun hd=>disjoint_left.mp hd (by simp [objectSupport]) hi⟩
  have H:=h.weighted_cluster_bound (Sum.inl x) (fun c=>x∈clusterSites support c) hc
  simpa only [probeCharge,objectSupport,card_singleton,Nat.cast_one,clusterWeight,cluster_penalty_eq order hq] using H

end TruthMines.Results.YangMills4DMassGap.CommonLocalGas
end
