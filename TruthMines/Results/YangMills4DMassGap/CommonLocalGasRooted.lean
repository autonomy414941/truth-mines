/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CommonLocalGasKP
import Mathlib.Tactic

/-! # Rooted pressure and the high-order tail

Root a connected cluster at every site of its actual union,
dividing the weight by the cardinality of the union. This counts
each cluster once, irrespective of the number of its polymer
occurrences. The weighted Kotecký--Preiss estimate bounds the
remaining high-order sum directly. -/

@[expose] public noncomputable section
open Finset
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
namespace TruthMines.Results.YangMills4DMassGap.CommonLocalGas

variable {X P:Type*} [DecidableEq X] [Fintype X] [DecidableEq P] [Fintype P]

def gasLog (support:P→Finset X)(z:P→ℂ):ℂ:=
  ∑' c,clusterWeight support z c

omit [DecidableEq P] in
theorem gasLog_summable_and_exp (support:P→Finset X)(z:P→ℂ)(order:P→ℕ)
    (hne:∀ p,(support p).Nonempty){q:ℝ}(hq:1<q)(hM:SiteActivityBound support z order q):
    Summable (fun c=>‖clusterWeight support z c‖) ∧
      Complex.exp (gasLog support z)=gasPartition support z:=by
  have hK:=siteActivity_KP support z order hne hq hM
  have hd(o:X⊕P):0≤probePenalty order q o:=mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hq.le)
  have H:KoteckyPreissCondition (gasGraph support) (probeWeight z) (probeCharge support):=
    hK.of_weighted hd
  obtain ⟨hn,hs,he⟩:=H.finite_volume Finset.univ
  let C:=Σ n,Fin n→X⊕P
  let E:clustersIn ((Finset.univ:Finset (X⊕P)):Set (X⊕P)) ≃ C :=
    {toFun:=Subtype.val,invFun:=fun c=>⟨c,fun i=>by simp⟩,
     left_inv:=fun c=>Subtype.ext rfl,right_inv:=fun _=>rfl}
  have hS:Summable (fun c:C=>‖clusterWeight support z c‖):=E.summable_iff.1 hs
  have hEq:(∑' c:C,clusterWeight support z c)=
      ∑' c:clustersIn ((Finset.univ:Finset (X⊕P)):Set (X⊕P)),polymerClusterWeight
        (gasGraph support) (probeWeight z) c.1:=(E.tsum_eq (clusterWeight support z)).symm
  exact ⟨hS,by unfold gasLog gasPartition;rw [hEq];exact he⟩

def rootQuotient (support:P→Finset X)(z:P→ℂ)(c:Σ n,Fin n→X⊕P):ℂ:=
  clusterWeight support z c / (clusterSites support c).card

def RootWeight (support:P→Finset X)(z:P→ℂ)(x:X)(c:Σ n,Fin n→X⊕P):ℂ:=
  if x∈clusterSites support c then rootQuotient support z c else 0

omit [Fintype X] [DecidableEq P] [Fintype P] in
theorem rootQuotient_norm_le (support:P→Finset X)(z:P→ℂ)
    (c:Σ n,Fin n→X⊕P)(h:(clusterSites support c).Nonempty):
    ‖rootQuotient support z c‖≤‖clusterWeight support z c‖:=by
  rw [rootQuotient,norm_div,Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast card_pos.mpr h)

omit [Fintype X] [DecidableEq P] [Fintype P] in
theorem rootWeight_norm_le (support:P→Finset X)(z:P→ℂ)(x:X)(c:Σ n,Fin n→X⊕P):
    ‖RootWeight support z x c‖≤‖clusterWeight support z c‖:=by
  unfold RootWeight
  split
  · rename_i hx
    exact rootQuotient_norm_le support z c ⟨x,hx⟩
  · simp

omit [Fintype X] [DecidableEq P] [Fintype P] in
theorem clusterWeight_eq_zero_of_empty_sites (support:P→Finset X)(z:P→ℂ)
    (hne:∀ p,(support p).Nonempty)(c:Σ n,Fin n→X⊕P)
    (h:(clusterSites support c)=∅):clusterWeight support z c=0:=by
  by_contra hn
  have hc:(incompatibilityGraph (gasGraph support) c.2).Connected:=
    connected_of_polymerClusterWeight_ne_zero hn
  obtain ⟨i⟩:=hc.nonempty
  obtain ⟨x,hx⟩: (objectSupport support (c.2 i)).Nonempty:=by
    cases e:c.2 i with
    | inl a=>simp [objectSupport]
    | inr p=>exact hne p
  have H:x∈clusterSites support c:=mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  simp [h] at H

omit [DecidableEq P] [Fintype P] in
theorem rootWeight_sum (support:P→Finset X)(z:P→ℂ)(hne:∀ p,(support p).Nonempty)
    (c:Σ n,Fin n→X⊕P):∑ x:X,RootWeight support z x c=clusterWeight support z c:=by
  classical
  simp only [RootWeight,←sum_filter]
  have hf:(Finset.univ:Finset X).filter (fun x=>x∈clusterSites support c)=clusterSites support c:=by
    ext x;simp
  rw [hf,sum_const,nsmul_eq_mul,rootQuotient]
  by_cases h:(clusterSites support c)=∅
  · simp [h,clusterWeight_eq_zero_of_empty_sites support z hne c h]
  · have hcard:(clusterSites support c).card≠0:=card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
    field_simp

def rootedLow (support:P→Finset X)(z:P→ℂ)(order:P→ℕ)(x:X)(m:ℕ):ℂ:=
  ∑' c,if clusterOrder order c<m then RootWeight support z x c else 0

def rootedHigh (support:P→Finset X)(z:P→ℂ)(order:P→ℕ)(x:X)(m:ℕ):ℂ:=
  ∑' c,if m≤clusterOrder order c then RootWeight support z x c else 0

omit [DecidableEq P] in
theorem gasLog_rooted_split (support:P→Finset X)(z:P→ℂ)(order:P→ℕ)
    (hne:∀ p,(support p).Nonempty){q:ℝ}(hq:1<q)(hM:SiteActivityBound support z order q)(m:ℕ):
    gasLog support z=∑ x:X,(rootedLow support z order x m+rootedHigh support z order x m):=by
  have hs:Summable (fun c=>‖clusterWeight support z c‖):=
    (gasLog_summable_and_exp support z order hne hq hM).1
  have hr(x:X):Summable (RootWeight support z x):=
    Summable.of_norm_bounded hs (rootWeight_norm_le support z x)
  have hl(x:X):Summable (fun c=>if clusterOrder order c<m then RootWeight support z x c else 0):=
    Summable.of_norm_bounded hs (fun c=>by split <;> simp [rootWeight_norm_le])
  have hh(x:X):Summable (fun c=>if m≤clusterOrder order c then RootWeight support z x c else 0):=
    Summable.of_norm_bounded hs (fun c=>by split <;> simp [rootWeight_norm_le])
  unfold gasLog rootedLow rootedHigh
  simp_rw [←(hl _).tsum_add (hh _),show (∀ c:Σ n,Fin n→X⊕P,∀ x:X,
      (if clusterOrder order c<m then RootWeight support z x c else 0)+
      (if m≤clusterOrder order c then RootWeight support z x c else 0)=RootWeight support z x c) from by
    intro c x;by_cases h:clusterOrder order c<m <;> simp [h,not_lt.mp,not_le.mpr]]
  rw [←Summable.tsum_finsetSum (fun x _=>hr x)]
  simp_rw [rootWeight_sum support z hne]

theorem rootedHigh_norm_le (support:P→Finset X)(z:P→ℂ)(order:P→ℕ)
    (hne:∀ p,(support p).Nonempty){q:ℝ}(hq:1<q)(hM:SiteActivityBound support z order q)(x:X)(m:ℕ):
    ‖rootedHigh support z order x m‖≤(q^m)⁻¹:=by
  let R:Type _ := {c:Σ n,Fin n→X⊕P // x∈clusterSites support c}
  let w:=fun c:R=>‖clusterWeight support z c.1‖*q^(clusterOrder order c.1)
  obtain ⟨hs,hsum⟩:=siteActivity_cluster_bound support z order hne hq hM x
  have hw:Summable w:=hs
  let v:=fun c:R=>if m≤clusterOrder order c.1 then rootQuotient support z c.1 else 0
  have hq0:0<q:=lt_trans zero_lt_one hq
  have hv(c:R):‖v c‖≤(q^m)⁻¹*w c:=by
    unfold v
    split
    · rename_i h
      have H:q^m≤q^(clusterOrder order c.1):=pow_le_pow_right₀ hq.le h
      have H':1≤(q^m)⁻¹*q^(clusterOrder order c.1):=by
        rw [←div_eq_inv_mul]
        exact (le_div_iff₀ (pow_pos hq0 _)).2 (by simpa using H)
      exact (rootQuotient_norm_le support z c.1 ⟨x,c.2⟩).trans (by
        dsimp [w]
        have :=mul_le_mul_of_nonneg_left H' (norm_nonneg (clusterWeight support z c.1))
        convert this using 1 <;> ring)
    · simp only [norm_zero]
      dsimp [w];positivity
  have hM':Summable (fun c:R=>(q^m)⁻¹*w c):=hw.mul_left _
  have hV:Summable v:=Summable.of_norm_bounded hM' hv
  have hn:Summable (fun c:R=>‖v c‖):=Summable.of_norm_bounded hM' (by simpa using hv)
  have hEq:rootedHigh support z order x m=∑' c:R,v c:=by
    let S:Set (Σ n,Fin n→X⊕P):={c | x∈clusterSites support c}
    let f:=fun c:Σ n,Fin n→X⊕P=>if m≤clusterOrder order c then rootQuotient support z c else 0
    unfold rootedHigh
    calc
      _=∑' c,S.indicator f c:=by
        apply tsum_congr
        intro c
        by_cases h:x∈clusterSites support c <;> by_cases hc:m≤clusterOrder order c <;>
          simp [RootWeight,f,S,Set.indicator,h,hc]
      _=_:=(_root_.tsum_subtype S f).symm
  rw [hEq]
  calc
    _≤∑' c:R,‖v c‖:=norm_tsum_le_tsum_norm hn
    _≤∑' c:R,(q^m)⁻¹*w c:=hn.tsum_le_tsum hv hM'
    _=(q^m)⁻¹*(∑' c:R,w c):=tsum_mul_left
    _≤(q^m)⁻¹:=by
      simpa using mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (pow_nonneg hq0.le _))

end TruthMines.Results.YangMills4DMassGap.CommonLocalGas
end
