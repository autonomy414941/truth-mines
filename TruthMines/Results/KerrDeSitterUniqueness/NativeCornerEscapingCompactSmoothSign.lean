/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedPatch
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import Mathlib.Tactic

/-! # Actual smooth superharmonic corner potentials on fixed compact sets

Every compact subset of either wider reflected strip eventually lies
in the region where the translated logarithmic time is positive.
There the normalized physical potentials are smooth and
superharmonic. Their actual germs on the compact set admit global
smooth extensions; there is no extension of the sign assumption
outside that compact region.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem cornerEscaping_smooth_sign_at (S:Space)(T:GlobalTwist S)
    (left north upper:Bool){r0 B M t:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)
    (hry:r0<Real.pi)(hB:0≤B)(hM:0<M)
    (hb:∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B)
    {z:E₂}(ht:0≤t+z 0)
    (hz:z∈if upper then nativeCornerStrip (Real.pi/12) (11*Real.pi/12)
      else nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12)):
    let f:=cornerNormalizedPull M t (cornerRetainedOrbitW S T left north upper r0 B)
    ContDiffAt ℝ ∞ f z∧Laplacian.laplacian f z≤0:=by
  let W:=cornerRetainedOrbitW S T left north upper r0 B
  let p:=cornerShiftEquiv t z
  have hp0:0≤p.1:=by rw [show p=(t+z 0,z 1) from cornerShiftEquiv_apply t z];exact ht
  have hp1:p.2=z 1:=by rw [show p=(t+z 0,z 1) from cornerShiftEquiv_apply t z]
  have H:ContDiffAt ℝ ∞ W p∧conformalLaplacian 1 W p≤0:=by
    cases upper
    · change -(5*Real.pi/12)<z 1∧z 1<5*Real.pi/12 at hz
      have hθ:p.2∈Ioo (-(Real.pi/2)) (Real.pi/2):=by
        rw [hp1]
        exact ⟨by linarith [hz.1,Real.pi_pos],by linarith [hz.2,Real.pi_pos]⟩
      exact ⟨logCornerW_reflected_smoothAt S T left north hr hrx hry (axisSquareEta B) hp0 hθ,
        logCornerW_reflected_superharmonic S T left north hr hrx hry hB hb hp0 hθ⟩
    · change Real.pi/12<z 1∧z 1<11*Real.pi/12 at hz
      have hθ:p.2∈Ioo 0 Real.pi:=by
        rw [hp1]
        exact ⟨by linarith [hz.1,Real.pi_pos],by linarith [hz.2,Real.pi_pos]⟩
      exact ⟨logCornerw_reflected_smoothAt S T left north hr hrx hry hp0 hθ,
        logCornerw_reflected_superharmonic S T left north hr hrx hry hp0 hθ⟩
  refine ⟨cornerNormalizedPull_smoothAt M t H.1,?_⟩
  rw [cornerNormalizedPull_laplacian M t H.1]
  exact div_nonpos_of_nonpos_of_nonneg H.2 hM.le

private theorem cornerEscaping_compact_time_eventually {K:Set E₂}(hK:IsCompact K)
    (t:ℕ→ℝ)(ht:Tendsto t atTop atTop):
    ∀ᶠ n in atTop,∀z∈K,0<t n+z 0:=by
  obtain ⟨R,hR⟩:=hK.isBounded.subset_closedBall (0:E₂)
  filter_upwards [tendsto_atTop.1 ht (R+1)] with n hn z hz
  have H:‖z‖≤R:=by simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hR hz
  have H0:|z 0|≤R:=(microscopic_coordinate_abs_le z 0).trans H
  linarith [(abs_le.mp H0).1]

private theorem cornerEscaping_smooth_sign_at_sequence
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north upper:Bool)
    {r0 δ B d:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hB:0≤B)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (t:ℕ→ℝ)(n:ℕ){z:E₂}(htz:0≤t n+z 0)
    (hz:z∈if upper then nativeCornerStrip (Real.pi/12) (11*Real.pi/12)
      else nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12)):
    let q:=cornerNormalizedPull (nativeCornerSequenceNormalization S T r0 δ B d n) (t n)
      (cornerRetainedOrbitW (S n) (T n) left north upper r0 B)
    ContDiffAt ℝ ∞ q z∧Laplacian.laplacian q z≤0:=by
  have hM:0<nativeCornerSequenceNormalization S T r0 δ B d n:=
    (by norm_num:(0:ℝ)<1).trans_le (nativeCornerSequenceNormalization_ge_one S T r0 δ B d n)
  have hrx:r0<(S n).μ*Real.pi:=by nlinarith [(hparam n).1,(S n).μ_pos,Real.pi_pos,
    mul_pos (S n).μ_pos Real.pi_pos]
  have hrY:r0<Real.pi:=by linarith [Real.pi_pos]
  have hb:∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist (S n) (T n) north p|≤B:=by
    intro p hp
    apply (hparam n).2 north p
    cases north
    · change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-r0) Real.pi at hp
      change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-δ) Real.pi
      exact ⟨hp.1,by linarith [hp.2.1],hp.2.2⟩
    · change p∈Icc 0 Real.pi×ˢ Icc 0 r0 at hp
      change p∈Icc 0 Real.pi×ˢ Icc 0 δ
      exact ⟨hp.1,hp.2.1,hp.2.2.trans hrδ⟩
  exact cornerEscaping_smooth_sign_at (S n) (T n) left north upper hr hrx hrY hB hM hb htz hz

/-- The actual normalized potentials, on every compact subset of
their respective wide strip, eventually have smooth germs and
nonpositive Euclidean Laplacian. -/
theorem nativeCornerEscaping_compact_smooth_sign
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north upper:Bool)
    {r0 δ B d:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (_hδ:0<δ)(_hδπ:δ<Real.pi)(hB:0≤B)(_hd:0<d)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (t:ℕ→ℝ)(ht:Tendsto t atTop atTop){K:Set E₂}(hK:IsCompact K)
    (hKD:K⊆if upper then nativeCornerStrip (Real.pi/12) (11*Real.pi/12)
      else nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12)):
    let q:=fun n=>cornerNormalizedPull (nativeCornerSequenceNormalization S T r0 δ B d n) (t n)
      (cornerRetainedOrbitW (S n) (T n) left north upper r0 B)
    ∀ᶠ n in atTop,∀z∈K,ContDiffAt ℝ ∞ (q n) z∧Laplacian.laplacian (q n) z≤0:=by
  filter_upwards [cornerEscaping_compact_time_eventually hK t ht] with n hn z hz
  exact cornerEscaping_smooth_sign_at_sequence S T left north upper hr hry hrδ hB
    hparam t n (hn z hz).le (hKD hz)

/-- Global smooth representatives preserving the actual germs
eventually at every point of the compact subset. No sign or PDE is
imposed on their values outside these germs. -/
theorem nativeCornerEscaping_compact_globalSmoothExtension
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north upper:Bool)
    {r0 δ B d:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (_hδ:0<δ)(_hδπ:δ<Real.pi)(hB:0≤B)(_hd:0<d)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (t:ℕ→ℝ)(ht:Tendsto t atTop atTop){K:Set E₂}(hK:IsCompact K)
    (hKD:K⊆if upper then nativeCornerStrip (Real.pi/12) (11*Real.pi/12)
      else nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12)):
    let q:=fun n=>cornerNormalizedPull (nativeCornerSequenceNormalization S T r0 δ B d n) (t n)
      (cornerRetainedOrbitW (S n) (T n) left north upper r0 B)
    ∃Q:ℕ→E₂→ℝ,(∀n,ContDiff ℝ ∞ (Q n))∧
      ∀ᶠ n in atTop,∀z∈K,Q n=ᶠ[𝓝 z] q n:=by
  let D:=if upper then nativeCornerStrip (Real.pi/12) (11*Real.pi/12)
    else nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12)
  let U:ℕ→Set E₂:=fun n=>D∩{z|0<t n+z 0}
  let q:=fun n=>cornerNormalizedPull (nativeCornerSequenceNormalization S T r0 δ B d n) (t n)
    (cornerRetainedOrbitW (S n) (T n) left north upper r0 B)
  change ∃Q:ℕ→E₂→ℝ,(∀n,ContDiff ℝ ∞ (Q n))∧
    ∀ᶠ n in atTop,∀z∈K,Q n=ᶠ[𝓝 z] q n
  have hD:IsOpen D:=by cases upper <;> exact nativeCornerStrip_open _ _
  have hU(n:ℕ):IsOpen (U n):=hD.inter
    (isOpen_lt continuous_const (continuous_const.add (EuclideanSpace.proj (0:Fin 2)).continuous))
  have hKU:∀ᶠ n in atTop,K⊆U n:=(cornerEscaping_compact_time_eventually hK t ht).mono
    (fun n hn z hz=>⟨hKD hz,hn z hz⟩)
  have hg(n:ℕ):∃g:E₂→ℝ,ContDiff ℝ ∞ g∧(K⊆U n→∀z∈K,g=ᶠ[𝓝 z] q n):=by
    by_cases hn:K⊆U n
    · have hq:∀z∈U n,ContDiffAt ℝ ∞ (q n) z:=fun z hz=>
        (cornerEscaping_smooth_sign_at_sequence S T left north upper hr hry hrδ hB
          hparam t n hz.2.le hz.1).1
      obtain ⟨g,hg,_,he⟩:=exists_compact_smooth_extension hK (hU n) hn hq
      exact ⟨g,hg,fun _=>he⟩
    · exact ⟨fun _=>0,contDiff_const,fun h=>False.elim (hn h)⟩
  choose Q hQ hE using hg
  exact ⟨Q,hQ,hKU.mono fun n hn=>hE n hn⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
