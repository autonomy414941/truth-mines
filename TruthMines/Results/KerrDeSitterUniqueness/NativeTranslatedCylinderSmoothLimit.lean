/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripSmoothJetExhaustion
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalTargetCoordinates
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRegularRouthian
import Mathlib.Tactic

/-! # Pointed smooth extraction of actual translated cylinder profiles

The physical shift is taken before pulling back by the actual modulus.
The lapse is normalized at the midpoint of the central meridian.
All-order derivative ceilings and actual positive local floors are
explicit inputs. The common subsequence retains the literal regular
twist profile, the two polar reflections and the strut-free axes.
This chapter does not establish the ceilings or the lapse Harnack
estimate, transport the PDE, or infer modulus bounds.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 350000
open Set Filter Metric Real
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def translatedCylinderPoint (S:Space)(c:ℝ)(z:E₂):OrbitPlane :=
  physicalTargetPoint S (z+microscopicEuclidean (c,0))

theorem translatedCylinderPoint_eq (S:Space)(c:ℝ)(z:E₂):
    translatedCylinderPoint S c z=((z 0+c)/S.μ,z 1):=by
  unfold translatedCylinderPoint physicalTargetPoint horizonOrbit
  simp [euclideanPlane_apply,PiLp.add_apply,microscopicEuclidean]

theorem translatedCylinderPoint_packed (S:Space)(c x y:ℝ):
    translatedCylinderPoint S c (microscopicEuclidean (x,y))=((x+c)/S.μ,y):=by
  rw [translatedCylinderPoint_eq]
  rfl

private theorem translatedCylinderPoint_smooth (S:Space)(c:ℝ):
    ContDiff ℝ ∞ (translatedCylinderPoint S c):=
  (physicalTargetPoint_smooth S).comp (contDiff_id.add contDiff_const)

/-- The four genuine regular profiles on a physically recentered
meridian: normalized lapse, regular axial radius, conformal log,
and fourth-order regular twist. -/
def translatedCylinderProfile (S:Space)(T:GlobalTwist S)(c:ℝ)(i:Fin 4)(z:E₂):ℝ :=
  let p:=translatedCylinderPoint S c z
  ![S.U p/S.U (translatedCylinderPoint S c (microscopicEuclidean (0,Real.pi/2))),
    S.v₀ p,S.a p,(nativeRegularFields S T).W p] i

theorem translatedCylinderProfile_smooth (S:Space)(T:GlobalTwist S)(c:ℝ)(i:Fin 4):
    ContDiff ℝ ∞ (translatedCylinderProfile S T c i):=by
  have hp:=translatedCylinderPoint_smooth S c
  fin_cases i
  · exact ((U_smooth S).comp hp).div_const _
  · exact S.v₀_smooth.comp hp
  · exact S.a_smooth.comp hp
  · exact (nativeRegularFields S T).W_smooth.comp hp

theorem translatedCylinderProfile_normalized (S:Space)(T:GlobalTwist S){c:ℝ}
    (hc:c∈Ioo 0 (S.μ*Real.pi)):
    translatedCylinderProfile S T c 0 (microscopicEuclidean (0,Real.pi/2))=1:=by
  change S.U (translatedCylinderPoint S c (microscopicEuclidean (0,Real.pi/2))) /
    S.U (translatedCylinderPoint S c (microscopicEuclidean (0,Real.pi/2)))=1
  apply div_self
  apply (U_pos S ?_).ne'
  rw [translatedCylinderPoint_packed,zero_add]
  exact ⟨⟨div_pos hc.1 S.μ_pos,(div_lt_iff₀ S.μ_pos).mpr (by linarith [hc.2])⟩,
    ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩⟩

private theorem translatedCylinderProfile_reflect (S:Space)(T:GlobalTwist S)
    (c:ℝ)(i:Fin 4)(x y:ℝ):
    translatedCylinderProfile S T c i (microscopicEuclidean (x,-y))=
      translatedCylinderProfile S T c i (microscopicEuclidean (x,y)) ∧
    translatedCylinderProfile S T c i (microscopicEuclidean (x,2*Real.pi-y))=
      translatedCylinderProfile S T c i (microscopicEuclidean (x,y)):=by
  let t:ℝ:=(x+c)/S.μ
  fin_cases i
  · have hU1:S.U (t,-y)=S.U (t,y):=by
      unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
      rw [(S.u₀_reflected t y).2.2.1]
    have hU2:S.U (t,2*Real.pi-y)=S.U (t,y):=by
      unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
      rw [(S.u₀_reflected t y).2.2.2]
    simpa [translatedCylinderProfile,translatedCylinderPoint_packed,t] using
      And.intro (congrArg (fun v=>v/S.U (translatedCylinderPoint S c (microscopicEuclidean (0,Real.pi/2)))) hU1)
        (congrArg (fun v=>v/S.U (translatedCylinderPoint S c (microscopicEuclidean (0,Real.pi/2)))) hU2)
  · exact ⟨by simpa [translatedCylinderProfile,translatedCylinderPoint_packed,t] using (S.v₀_reflected t y).2.2.1,
      by simpa [translatedCylinderProfile,translatedCylinderPoint_packed,t] using (S.v₀_reflected t y).2.2.2⟩
  · exact ⟨by simpa [translatedCylinderProfile,translatedCylinderPoint_packed,t] using (S.a_reflected t y).2.2.1,
      by simpa [translatedCylinderProfile,translatedCylinderPoint_packed,t] using (S.a_reflected t y).2.2.2⟩
  · exact ⟨by simpa [translatedCylinderProfile,translatedCylinderPoint_packed,t] using ((nativeRegularFields S T).W_reflected t y).2.2.1,
      by simpa [translatedCylinderProfile,translatedCylinderPoint_packed,t] using ((nativeRegularFields S T).W_reflected t y).2.2.2⟩

/-- The physical principal strip includes both axes. -/
def translatedCylinderPrincipal : Set E₂:={z|z 1∈Icc 0 Real.pi}

/-- Reconstruct the actual twist with the original fixed signed jump
from a regular limiting fourth-order profile. -/
def translatedCylinderTwist (J:ℝ)(v:Fin 4→E₂→ℝ)(z:E₂):ℝ:=
  referenceTwist J (euclideanPlane z)+(Real.sin (z 1))^4*v 3 z

theorem translatedCylinderTwist_axes (J:ℝ)(v:Fin 4→E₂→ℝ)(x:ℝ):
    translatedCylinderTwist J v (microscopicEuclidean (x,0))= -4*J ∧
    translatedCylinderTwist J v (microscopicEuclidean (x,Real.pi))=4*J:=by
  constructor <;> simp [translatedCylinderTwist,referenceTwist,euclideanPlane_apply,microscopicEuclidean] <;> ring

private theorem translatedCylinderTwist_actual (S:Space)(T:GlobalTwist S)
    (c:ℝ)(z:E₂):
    T.Y (translatedCylinderPoint S c z)=
      translatedCylinderTwist T.J (translatedCylinderProfile S T c) z:=by
  have h:=(congrFun (nativeRegularFields_twist S T) (translatedCylinderPoint S c z)).symm
  simpa [RegularTrialFields.twist,translatedCylinderTwist,translatedCylinderProfile,
    referenceTwist,translatedCylinderPoint_eq,euclideanPlane_apply] using h

/-- The literal translated profiles admit a common pointed-smooth
subsequence throughout a fixed signed neighborhood of the principal
strip. The positive floors on every compact principal window,
normalization, polar symmetries and elementary-flat trace pass to
the limit. All estimates on the original sequence remain premises. -/
theorem exists_translatedCylinder_smooth_limit {η J:ℝ}(hη:0<η)
    (S:ℕ→Space)(T:(n:ℕ)→GlobalTwist (S n))(c:ℕ→ℝ)
    (hc:∀n,c n∈Ioo 0 ((S n).μ*Real.pi))
    (hleft:Tendsto c atTop atTop)
    (hright:Tendsto (fun n=>(S n).μ*Real.pi-c n) atTop atTop)
    (hJ:∀n,(T n).J=J)
    (hcap:∀ (i:Fin 4)(m:ℕ)(K:Set E₂),IsCompact K→K⊆nativeCornerStrip (-η) (Real.pi+η)→
      ∃M≥0,∀ᶠ n in atTop,∀k≤m,∀z∈K,
        ‖iteratedFDeriv ℝ k (translatedCylinderProfile (S n) (T n) (c n) i) z‖≤M)
    (hfloor:∀K:Set E₂,IsCompact K→K⊆translatedCylinderPrincipal→
      ∃m>0,∀ᶠ n in atTop,∀z∈K,
        m≤translatedCylinderProfile (S n) (T n) (c n) 0 z ∧
        m≤translatedCylinderProfile (S n) (T n) (c n) 1 z):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃v:Fin 4→E₂→ℝ,
      (∀i,ContDiffOn ℝ ∞ (v i) (nativeCornerStrip (-η) (Real.pi+η)))∧
      (∀i (K:Set E₂),IsCompact K→K⊆nativeCornerStrip (-η) (Real.pi+η)→
        TendstoUniformlyOn (fun n=>translatedCylinderProfile (S (ψ n)) (T (ψ n)) (c (ψ n)) i)
          (v i) atTop K∧
        ∀k:ℕ,TendstoUniformlyOn
          (fun n=>iteratedFDeriv ℝ k (translatedCylinderProfile (S (ψ n)) (T (ψ n)) (c (ψ n)) i))
          (iteratedFDeriv ℝ k (v i)) atTop K)∧
      v 0 (microscopicEuclidean (0,Real.pi/2))=1∧
      (∀K:Set E₂,IsCompact K→K⊆translatedCylinderPrincipal→
        ∃m>0,∀z∈K,m≤v 0 z∧m≤v 1 z)∧
      (∀i x y,microscopicEuclidean (x,y)∈nativeCornerStrip (-η) (Real.pi+η)→
        (microscopicEuclidean (x,-y)∈nativeCornerStrip (-η) (Real.pi+η)→
          v i (microscopicEuclidean (x,-y))=v i (microscopicEuclidean (x,y)))∧
        (microscopicEuclidean (x,2*Real.pi-y)∈nativeCornerStrip (-η) (Real.pi+η)→
          v i (microscopicEuclidean (x,2*Real.pi-y))=v i (microscopicEuclidean (x,y))))∧
      (∀x:ℝ,v 1 (microscopicEuclidean (x,0))=Real.exp (v 2 (microscopicEuclidean (x,0)))∧
        v 1 (microscopicEuclidean (x,Real.pi))=Real.exp (v 2 (microscopicEuclidean (x,Real.pi))))∧
      ContDiffOn ℝ ∞ (translatedCylinderTwist J v) (nativeCornerStrip (-η) (Real.pi+η))∧
      (∀z∈nativeCornerStrip (-η) (Real.pi+η),
        Tendsto (fun n=>(T (ψ n)).Y (translatedCylinderPoint (S (ψ n)) (c (ψ n)) z))
          atTop (𝓝 (translatedCylinderTwist J v z)))∧
      ∀x:ℝ,translatedCylinderTwist J v (microscopicEuclidean (x,0))= -4*J ∧
        translatedCylinderTwist J v (microscopicEuclidean (x,Real.pi))=4*J:=by
  let U:=nativeCornerStrip (-η) (Real.pi+η)
  let q(n:ℕ)(i:Fin 4):E₂→ℝ:=translatedCylinderProfile (S n) (T n) (c n) i
  have hU: -η<Real.pi+η:=by linarith [Real.pi_pos]
  obtain ⟨ψ,hψ,v,hv,hconv⟩:=exists_smooth_jet_strip_exhaustion hU q
    (fun n i=>translatedCylinderProfile_smooth (S n) (T n) (c n) i) hcap
  have hPU:translatedCylinderPrincipal⊆U:=by
    intro z hz
    change 0≤z 1∧z 1≤Real.pi at hz
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have point(i:Fin 4)(z:E₂)(hz:z∈U):Tendsto (fun n=>q (ψ n) i z) atTop (𝓝 (v i z)):=
    ((hconv i {z} isCompact_singleton (singleton_subset_iff.mpr hz)).1).tendsto_at (mem_singleton z)
  have hp(x y:ℝ)(hy:y∈Icc 0 Real.pi):microscopicEuclidean (x,y)∈U:=
    hPU hy
  have h0:microscopicEuclidean (0,Real.pi/2)∈U:=
    hp _ _ ⟨(half_pos Real.pi_pos).le,(half_lt_self Real.pi_pos).le⟩
  have hnorm: v 0 (microscopicEuclidean (0,Real.pi/2))=1:=
    tendsto_nhds_unique (point _ _ h0)
      (tendsto_const_nhds.congr (fun n=>(translatedCylinderProfile_normalized (S (ψ n)) (T (ψ n)) (hc (ψ n))).symm))
  refine ⟨ψ,hψ,v,hv,hconv,hnorm,?_,?_,?_,?_,?_,translatedCylinderTwist_axes J v⟩
  · intro K hK hKP
    obtain ⟨m,hm,H⟩:=hfloor K hK hKP
    refine ⟨m,hm,fun z hz=>⟨?_,?_⟩⟩
    · exact ge_of_tendsto (point 0 z (hPU (hKP hz)))
        ((hψ.tendsto_atTop.eventually H).mono (fun n hn=>(hn z hz).1))
    · exact ge_of_tendsto (point 1 z (hPU (hKP hz)))
        ((hψ.tendsto_atTop.eventually H).mono (fun n hn=>(hn z hz).2))
  · intro i x y hy
    constructor
    · intro hz
      exact tendsto_nhds_unique (point i _ hz)
        ((point i _ hy).congr (fun n=>(translatedCylinderProfile_reflect (S (ψ n)) (T (ψ n)) (c (ψ n)) i x y).1.symm))
    · intro hz
      exact tendsto_nhds_unique (point i _ hz)
        ((point i _ hy).congr (fun n=>(translatedCylinderProfile_reflect (S (ψ n)) (T (ψ n)) (c (ψ n)) i x y).2.symm))
  · intro x
    have hX:∀ᶠ n in atTop, (x+c (ψ n))/(S (ψ n)).μ∈Icc 0 Real.pi:=by
      have hL:∀ᶠ n in atTop,-x≤c (ψ n):=
        (hleft.comp hψ.tendsto_atTop).eventually (eventually_ge_atTop _)
      have hR:∀ᶠ n in atTop,x≤(S (ψ n)).μ*Real.pi-c (ψ n):=
        (hright.comp hψ.tendsto_atTop).eventually (eventually_ge_atTop _)
      filter_upwards [hL,hR] with n hnL hnR
      exact ⟨div_nonneg (by linarith) (S (ψ n)).μ_pos.le,
        (div_le_iff₀ (S (ψ n)).μ_pos).mpr (by linarith)⟩
    have htrace(y:ℝ)(hy:y∈Icc 0 Real.pi)
        (he:∀n,∀X∈Icc 0 Real.pi,(S n).v₀ (X,y)=Real.exp ((S n).a (X,y))):
        v 1 (microscopicEuclidean (x,y))=Real.exp (v 2 (microscopicEuclidean (x,y))):=by
      have hz:=hp x y hy
      have HH:∀ᶠ n in atTop,q (ψ n) 1 (microscopicEuclidean (x,y))=
          Real.exp (q (ψ n) 2 (microscopicEuclidean (x,y))):=by
        filter_upwards [hX] with n hn
        simpa [q,translatedCylinderProfile,translatedCylinderPoint_packed] using he (ψ n) _ hn
      exact tendsto_nhds_unique (point 1 _ hz)
        ((Real.continuous_exp.continuousAt.tendsto.comp (point 2 _ hz)).congr' (HH.mono (fun _ h=>h.symm)))
    exact ⟨htrace 0 ⟨le_rfl,Real.pi_pos.le⟩ (fun n X hX=>((S n).strut_free_axes X hX).1),
      htrace Real.pi ⟨Real.pi_pos.le,le_rfl⟩ (fun n X hX=>((S n).strut_free_axes X hX).2)⟩
  · unfold translatedCylinderTwist
    have h1:ContDiff ℝ ∞ (fun z:E₂=>referenceTwist J (euclideanPlane z)):=
      (referenceTwist_smooth J).comp euclideanPlane.contDiff
    have hp:ContDiff ℝ ∞ (fun z:E₂=>z 1):=by
      change ContDiff ℝ ∞ (fun z:E₂=>(euclideanPlane z).2)
      exact euclideanPlane.contDiff.snd
    have h2:ContDiff ℝ ∞ (fun z:E₂=>Real.sin (z 1)^4):=hp.sin.pow 4
    exact h1.contDiffOn.add (h2.contDiffOn.mul (hv 3))
  · intro z hz
    have H:=((point 3 z hz).const_mul ((Real.sin (z 1))^4)).const_add (referenceTwist J (euclideanPlane z))
    apply H.congr
    intro n
    rw [translatedCylinderTwist_actual,hJ]
    rfl

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
