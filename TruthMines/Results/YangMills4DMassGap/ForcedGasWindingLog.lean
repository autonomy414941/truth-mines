/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation.ClusterBounds
public import TruthMines.Core.Probability.StatMech.ClusterExpansion.Correlations
import Mathlib.Tactic

/-! # Winding remainder of the unconstrained cluster logarithm

Theorem 2(b): the nonlocal remainder is the actual cluster sum
whose total diameter is at least the injectivity cutoff T.
The weighted site envelope from the forced-gas proof bounds that
sum by epsilon times volume times exp(-kappa T). Equality of
the short lifted coefficients requires the separate common-local
activity and rooted overlap matching. -/

@[expose] public noncomputable section
open Finset Set
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
namespace TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation

variable {P X:Type*}[DecidableEq X]

def clusterDiameter (diam:P→ℝ)(c:Cluster P):ℝ:=∑ i,diam (c.2 i)

def windingClusterLog (polymers:Finset P)(support:P→Finset X)(K diam:P→ℝ)(T:ℝ):ℝ:=
  ∑' c,({c:Cluster P | T≤clusterDiameter diam c}:Set (Cluster P)).indicator
    (clusterOn polymers support K) c

def shortClusterLog (polymers:Finset P)(support:P→Finset X)(K diam:P→ℝ)(T:ℝ):ℝ:=
  ∑' c,({c:Cluster P | clusterDiameter diam c<T}:Set (Cluster P)).indicator
    (clusterOn polymers support K) c

omit [DecidableEq X] in
theorem clusterLog_cutoff (polymers:Finset P)(support:P→Finset X)(K diam:P→ℝ)
    {a:P→ℝ}(h:KoteckyPreissCondition (supportGraph support) K a)(T:ℝ):
    clusterLog polymers support K=shortClusterLog polymers support K diam T+
      windingClusterLog polymers support K diam T:=by
  classical
  have hS:=clusterOn_summable polymers support h
  unfold clusterLog shortClusterLog windingClusterLog
  rw [←(hS.indicator _).tsum_add (hS.indicator _)]
  apply tsum_congr
  intro c
  by_cases h':clusterDiameter diam c<T <;> simp [Set.indicator,h',not_lt.mp,not_le.mpr]

theorem windingClusterLog_bound (polymers:Finset P)(Λ:Finset X)(support:P→Finset X)
    (K diam z:P→ℝ){κ ε:ℝ}(hκ:0≤κ)(hε:ε≤1)
    (hK:∀ p,‖K p‖≤z p)(hz:∀ p,0≤z p)
    (hn:∀ p,(support p).Nonempty)(hsub:∀ p∈polymers,support p⊆Λ)
    (hMajorant:SiteMajorant support diam z κ ε)
    (single:X→P)(hSingle:∀ x,support (single x)={x})(T:ℝ):
    ‖windingClusterLog polymers support K diam T‖≤(Λ.card:ℝ)*ε*Real.exp (-κ*T):=by
  classical
  let d:=kpD support diam κ
  let f:=({c:Cluster P | T≤clusterDiameter diam c}:Set (Cluster P)).indicator
    (clusterOn polymers support K)
  have hSite (x:X):Summable (siteEnvelope support z d x) ∧
      (∑' c,siteEnvelope support z d x c)≤ε:=
    ⟨(source_site_quasilocal support diam z hε hz hn hMajorant single hSingle x).1,
      (source_site_quasilocal support diam z hε hz hn hMajorant single hSingle x).2.1⟩
  have hW(c:Cluster P):‖f c‖≤Real.exp (-κ*T)*∑ x∈Λ,siteEnvelope support z d x c:=by
    by_cases hf:f c=0
    · rw [hf,norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (sum_nonneg fun x _=>siteEnvelope_nonneg _ _ _ _ _)
    have hi:T≤clusterDiameter diam c:=by
      by_contra! h
      exact hf (by simp [f,not_le.mpr h])
    have hc:c∈clustersIn (polymers:Set P):=by
      by_contra h
      exact hf (by simp [f,Set.indicator,hi,clusterOn,h])
    have hfc:f c=clusterReal support K c:=by simp [f,Set.indicator,hi,clusterOn,hc]
    have hnz:clusterReal support K c≠0:=fun h=>hf (hfc.trans h)
    have hCWeight:polymerClusterWeight (supportGraph support) (fun p=>(K p:ℂ)) c≠0:=by
      intro h
      apply hnz
      unfold clusterReal
      rw [h]
      rfl
    have hconn: (incompatibilityGraph (supportGraph support) c.2).Connected:=
      connected_of_polymerClusterWeight_ne_zero hCWeight
    obtain ⟨i⟩:=hconn.nonempty
    obtain ⟨x,hx⟩:=hn (c.2 i)
    have hxΛ:x∈Λ:=hsub (c.2 i) (hc i) hx
    have ht:touches support {x} c:=⟨i,Finset.not_disjoint_iff.mpr ⟨x,hx,by simp⟩⟩
    have hp:κ*T≤∑ j:Fin c.1,d (c.2 j):=by
      have A:κ*T≤κ*clusterDiameter diam c:=mul_le_mul_of_nonneg_left hi hκ
      have B:κ*clusterDiameter diam c≤∑ j:Fin c.1,d (c.2 j):=by
        unfold clusterDiameter
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro j _
        dsimp [d,kpD]
        have C:0≤(κ+3)*size support (c.2 j):=mul_nonneg (by linarith) (size_nonneg _ _)
        linarith
      exact A.trans B
    have he:Real.exp (κ*T)≤Real.exp (∑ j:Fin c.1,d (c.2 j)):=Real.exp_le_exp.mpr hp
    have hm:=clusterReal_weighted_le_envelope support hK hz c (d:=d)
    have H:‖clusterReal support K c‖≤Real.exp (-κ*T)*weightedEnvelope support z d c:=by
      rw [neg_mul,Real.exp_neg]
      apply (le_inv_mul_iff₀ (Real.exp_pos _)).2
      have HH:=(mul_le_mul_of_nonneg_left he (norm_nonneg (clusterReal support K c))).trans hm
      simpa [mul_comm] using HH
    rw [hfc]
    refine H.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have hEnv:siteEnvelope support z d x c=weightedEnvelope support z d c:=by
      simp [siteEnvelope,Set.indicator,ht]
    rw [←hEnv]
    exact single_le_sum (f:=fun y=>siteEnvelope support z d y c)
      (fun y _=>siteEnvelope_nonneg _ _ _ _ _) hxΛ
  have hS:Summable (fun c=>∑ x∈Λ,siteEnvelope support z d x c):=by
    simpa only [Finset.sum_apply] using (summable_sum (s:=Λ) (fun x _=>(hSite x).1))
  have hM:=hS.mul_left (Real.exp (-κ*T))
  have hf:Summable (fun c=>‖f c‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hW hM
  calc
    _≤∑' c,‖f c‖:=norm_tsum_le_tsum_norm hf
    _≤∑' c,Real.exp (-κ*T)*∑ x∈Λ,siteEnvelope support z d x c:=hf.tsum_le_tsum hW hM
    _=Real.exp (-κ*T)*∑ x∈Λ,∑' c,siteEnvelope support z d x c:=by
      rw [tsum_mul_left,Summable.tsum_finsetSum (fun x _=>(hSite x).1)]
    _≤Real.exp (-κ*T)*∑ x∈Λ,ε:=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _=>(hSite x).2) (Real.exp_pos _).le
    _=_:=by simp [nsmul_eq_mul];ring

end TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation
end
