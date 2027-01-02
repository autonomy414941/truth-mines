/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderLimitFamily
import Mathlib.Tactic

/-! Pointed diagonal compactness of the literal realized family:
choose original exteriors approximating the n-th member through
order n on a genuine compact exhaustion, with both horizon distances
at least n. Apply the actual full translated-cylinder extraction to
this single diagonal sequence. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private def NativeCornerStripDiskCover.compactExhaustion {l u:ℝ}
    (D:NativeCornerStripDiskCover l u)(n:ℕ):Set E₂:=
  ⋃j:Fin (n+1),closedBall (D.center j) (D.radius j)

private theorem NativeCornerStripDiskCover.compactExhaustion_isCompact {l u:ℝ}
    (D:NativeCornerStripDiskCover l u)(n:ℕ):IsCompact (D.compactExhaustion n):=
  isCompact_iUnion (fun _=>isCompact_closedBall _ _)

private theorem NativeCornerStripDiskCover.compactExhaustion_subset {l u:ℝ}
    (D:NativeCornerStripDiskCover l u)(n:ℕ):D.compactExhaustion n⊆nativeCornerStrip l u:=by
  intro z hz
  obtain ⟨i,hi⟩:=mem_iUnion.mp hz
  exact D.closedBall_four_subset i (closedBall_subset_closedBall (by linarith [D.positive i]) hi)

private theorem NativeCornerStripDiskCover.compactExhaustion_eventually {l u:ℝ}
    (D:NativeCornerStripDiskCover l u){K:Set E₂}(hK:IsCompact K)(hKU:K⊆nativeCornerStrip l u):
    ∀ᶠ n in atTop,K⊆D.compactExhaustion n:=by
  obtain ⟨s,hs⟩:=D.finite_subcover hK hKU
  filter_upwards [(eventually_all_finset s).mpr (fun j _=>eventually_ge_atTop j)] with n hn z hz
  have H:=hs hz
  simp only [mem_iUnion] at H
  obtain ⟨j,hj,hzj⟩:=H
  exact mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_of_le (hn j hj)⟩,ball_subset_closedBall hzj⟩

theorem actualTranslatedCylinderLimitFamily_seqcompact {η Λ J a0 A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    (w:ℕ→Fin 4→E₂→ℝ)(hw:∀n,w n∈ActualTranslatedCylinderLimitFamily η Λ J a0 A):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃v∈ActualTranslatedCylinderLimitFamily η Λ J a0 A,
      TranslatedCylinderJetConvergence η (fun n=>w (ψ n)) v:=by
  classical
  obtain ⟨D⟩:=exists_nativeCornerStripDiskCover (show -η<Real.pi+η by linarith [Real.pi_pos])
  let K:=D.compactExhaustion
  have hK(n:ℕ):IsCompact (K n):=D.compactExhaustion_isCompact n
  have hKU(n:ℕ):K n⊆nativeCornerStrip (-η) (Real.pi+η):=D.compactExhaustion_subset n
  have hex(n:ℕ):∃Q:ActualTranslatedCylinderSequence Λ J a0 A,
      TranslatedCylinderJetConvergence η Q.profiles (w n):=(hw n).2.2
  choose Q hQ using hex
  have hchoose(n:ℕ):∃j:ℕ,(n:ℝ)≤(Q n).c j∧
      (n:ℝ)≤((Q n).S j).μ*Real.pi-(Q n).c j∧
      (∀i:Fin 4,∀z∈K n,dist (w n i z) ((Q n).profiles j i z)<1/((n:ℝ)+1))∧
      ∀(i:Fin 4)(k:ℕ),k≤n→∀z∈K n,
        dist (iteratedFDeriv ℝ k (w n i) z)
          (iteratedFDeriv ℝ k ((Q n).profiles j i) z)<1/((n:ℝ)+1):=by
    have he:0<1/((n:ℝ)+1):=by positivity
    have H₁:∀ᶠ j in atTop,∀i:Fin 4,∀z∈K n,
        dist (w n i z) ((Q n).profiles j i z)<1/((n:ℝ)+1):=
      eventually_all.mpr (fun i=>Metric.tendstoUniformlyOn_iff.mp
        (hQ n i (K n) (hK n) (hKU n)).1 _ he)
    have H₂:∀ᶠ j in atTop,∀(i:Fin 4)(k:Fin (n+1)),∀z∈K n,
        dist (iteratedFDeriv ℝ (k:ℕ) (w n i) z)
          (iteratedFDeriv ℝ (k:ℕ) ((Q n).profiles j i) z)<1/((n:ℝ)+1):=
      eventually_all.mpr (fun i=>eventually_all.mpr (fun k=>Metric.tendstoUniformlyOn_iff.mp
        ((hQ n i (K n) (hK n) (hKU n)).2 k) _ he))
    have H:∀ᶠ j in atTop,(n:ℝ)≤(Q n).c j∧
      (n:ℝ)≤((Q n).S j).μ*Real.pi-(Q n).c j∧
      (∀i:Fin 4,∀z∈K n,dist (w n i z) ((Q n).profiles j i z)<1/((n:ℝ)+1))∧
      ∀(i:Fin 4)(k:ℕ),k≤n→∀z∈K n,
        dist (iteratedFDeriv ℝ k (w n i) z)
          (iteratedFDeriv ℝ k ((Q n).profiles j i) z)<1/((n:ℝ)+1):=by
      filter_upwards [(Q n).left_escape.eventually (eventually_ge_atTop (n:ℝ)),
        (Q n).right_escape.eventually (eventually_ge_atTop (n:ℝ)),H₁,H₂] with j hl hr h1 h2
      exact ⟨hl,hr,h1,fun i k hk=>h2 i ⟨k,Nat.lt_succ_of_le hk⟩⟩
    exact H.exists
  choose j hj using hchoose
  let P:ActualTranslatedCylinderSequence Λ J a0 A:={
    S:=fun n=>(Q n).S (j n)
    T:=fun n=>(Q n).T (j n)
    c:=fun n=>(Q n).c (j n)
    center_interior:=fun n=>(Q n).center_interior (j n)
    left_escape:=tendsto_atTop_mono (fun n=>(hj n).1) tendsto_natCast_atTop_atTop
    right_escape:=tendsto_atTop_mono (fun n=>(hj n).2.1) tendsto_natCast_atTop_atTop
    cosmological:=fun n=>(Q n).cosmological (j n)
    spin:=fun n=>(Q n).spin (j n)
    area_floor:=fun n=>(Q n).area_floor (j n)
    left_ceiling:=fun n=>(Q n).left_ceiling (j n)
    right_ceiling:=fun n=>(Q n).right_ceiling (j n)}
  obtain ⟨ψ,hψ,v,hv,hP⟩:=P.exists_family_limit hΛ hJ hδ hδπ hη hηπ ha0
  refine ⟨ψ,hψ,v,hv,?_⟩
  intro i L hL hLU
  have hb:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0):=by
    simpa only [one_div,Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  have hKlarge:=hψ.tendsto_atTop.eventually (D.compactExhaustion_eventually hL hLU)
  have HE(ε:ℝ)(hε:0<ε):∀ᶠ n in atTop,1/((ψ n:ℝ)+1)<ε/2:=
    (hb.comp hψ.tendsto_atTop).eventually (gt_mem_nhds (by positivity))
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hKlarge,HE ε hε,Metric.tendstoUniformlyOn_iff.mp
      (hP i L hL hLU).1 (ε/2) (by positivity)] with n hn hE hV z hz
    have hA:dist (w (ψ n) i z) (P.profiles (ψ n) i z)<1/((ψ n:ℝ)+1):=
      (hj (ψ n)).2.2.1 i z (hn hz)
    have hB:=hV z hz
    calc
      dist (v i z) (w (ψ n) i z)≤dist (v i z) (P.profiles (ψ n) i z)+
          dist (P.profiles (ψ n) i z) (w (ψ n) i z):=dist_triangle _ _ _
      _<ε:=by rw [dist_comm (P.profiles (ψ n) i z)];linarith only [hA,hB,hE]
  · intro k
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hKlarge,HE ε hε,hψ.tendsto_atTop.eventually (eventually_ge_atTop k),
      Metric.tendstoUniformlyOn_iff.mp ((hP i L hL hLU).2 k) (ε/2) (by positivity)] with n hn hE hk hV z hz
    let a:=iteratedFDeriv ℝ k (v i) z
    let b:=iteratedFDeriv ℝ k (P.profiles (ψ n) i) z
    let c:=iteratedFDeriv ℝ k (w (ψ n) i) z
    have hA:dist c b<1/((ψ n:ℝ)+1):=(hj (ψ n)).2.2.2 i k hk z (hn hz)
    have hB:dist a b<ε/2:=hV z hz
    calc
      dist a c≤dist a b+dist b c:=dist_triangle _ _ _
      _<ε:=by rw [dist_comm b c];linarith only [hA,hB,hE]

/-- Pointed sequential closedness on the signed strip. Values of the
functions away from that strip do not enter the conclusion. -/
theorem actualTranslatedCylinderLimitFamily_seqclosed {η Λ J a0 A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    (w:ℕ→Fin 4→E₂→ℝ)(hw:∀n,w n∈ActualTranslatedCylinderLimitFamily η Λ J a0 A)
    (v:Fin 4→E₂→ℝ)
    (hconv:∀i (K:Set E₂),IsCompact K→K⊆nativeCornerStrip (-η) (Real.pi+η)→
      TendstoUniformlyOn (fun n=>w n i) (v i) atTop K):
    v∈ActualTranslatedCylinderLimitFamily η Λ J a0 A:=by
  obtain ⟨ψ,hψ,u,hu,hU⟩:=actualTranslatedCylinderLimitFamily_seqcompact hΛ hJ hδ hδπ hη hηπ ha0 w hw
  refine actualTranslatedCylinderLimitFamily_congr hη hu (fun i z hz=>?_ )
  have H:=((hconv i {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at
    (mem_singleton z)).comp hψ.tendsto_atTop
  exact tendsto_nhds_unique H (hU.point i hz)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
