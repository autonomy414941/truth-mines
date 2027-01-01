/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFixedReflectedChartDecay
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRadiusMassTransfer
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerBoundedOuterMasses
public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarPointwiseGradientZero
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import all TruthMines.Results.KerrDeSitterUniqueness.NativePolarWindowNormalization
import Mathlib.Tactic

/-! # The actual bounded-time corner reflection

Enlarge the corner radius by 5/4. The negative time seam is then
at time zero in the enlarged chart, and the two original half
masses are exactly the translated masses. The usual reflected
patch estimates apply with the original normalization, not the
normalization of the enlarged chart.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeBoundedCornerOpen (L:ℝ):Set E₂:=
  {z| -Real.log (5/4)<z 0 ∧ z 0<L ∧ -(Real.pi/6)<z 1 ∧ z 1<Real.pi/6}

theorem nativeBoundedCornerOpen_open (L:ℝ):IsOpen (nativeBoundedCornerOpen L):=by
  unfold nativeBoundedCornerOpen
  exact (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    ((isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const)))

theorem nativeBoundedCornerOpen_nonempty {L:ℝ}(hL:0<L):(nativeBoundedCornerOpen L).Nonempty:=by
  refine ⟨0,?_⟩
  change -Real.log (5/4)<0∧0<L∧ -(Real.pi/6)<0∧0<Real.pi/6
  have h:=Real.log_pos (show (1:ℝ)<5/4 by norm_num)
  exact ⟨by linarith,hL,by linarith [Real.pi_pos],by positivity⟩

theorem nativeBoundedCorner_enlarged_patch (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 δ B d L:ℝ}(hr:0<r0)(hrx:r0≤S.μ*Real.pi/2)(hry:r0≤Real.pi/3)
    (hrδ:(5/4)*r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hdr:d≤r0/4)
    (hL:0≤L)(hb:∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B):
    let τ:=Real.log (5/4)
    let D:=euclideanPlane ⁻¹' (Icc (-τ) 0×ˢ Icc 0 (Real.pi/6))
    let M:=nativePolarNormalization S T r0 δ B d
    let K:ℝ:=max ((2/r0)*((⌈r0⌉₊:ℝ)+1)+(5/2)*(volume:Measure E₂).real D+((⌈L⌉₊:ℝ)+1))
      (((⌈r0⌉₊:ℝ)+1)+((⌈L⌉₊:ℝ)+1))
    ReflectedCornerPatchBounds M (2*K) (axisDefectConstant B) (Icc 0 (L+τ)×ˢ Icc (-(Real.pi/6)) (Real.pi/6))
      (logCornerW S T left north ((5/4)*r0) (axisSquareEta B)) (logCornerSigma S left north ((5/4)*r0)):=by
  dsimp only
  let τ:=Real.log (5/4)
  let D:=euclideanPlane ⁻¹' (Icc (-τ) 0×ˢ Icc 0 (Real.pi/6))
  let M:=nativePolarNormalization S T r0 δ B d
  let K:ℝ:=max ((2/r0)*((⌈r0⌉₊:ℝ)+1)+(5/2)*(volume:Measure E₂).real D+((⌈L⌉₊:ℝ)+1))
      (((⌈r0⌉₊:ℝ)+1)+((⌈L⌉₊:ℝ)+1))
  have hrδ0:r0≤δ:=by linarith
  have hr':0<(5/4)*r0:=by positivity
  have hrx':(5/4)*r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hry':(5/4)*r0<Real.pi:=by linarith [Real.pi_pos]
  have hB':∀p∈relativeAxisCollar north ((5/4)*r0),|nativeAxisNormalizedTwist S T north p|≤B:=
    fun p hp=>hb north p (relativeAxisCollar_mono' north hrδ hp)
  obtain ⟨hF,hH,_,_,hFM,hHM⟩:=nativeLogCorner_bounded_outer_axis_masses S T left north
    hr hrx (by linarith [Real.pi_pos]) hrδ0 hδ hδπ hB hd hdr hb hL
  have hs:∀p∈Icc (-τ+τ) (L+τ)×ˢ Icc 0 (Real.pi/6),
      ContDiffAt ℝ ∞ (logCornerW S T left north ((5/4)*r0) (axisSquareEta B)) p:=by
    intro p hp
    apply logCornerW_reflected_smoothAt S T left north hr' hrx' hry'
    · linarith [hp.1.1]
    · exact ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩
  obtain ⟨hF',hH',hFQ,hHQ⟩:=logCorner_radius_shift_half_masses (show (0:ℝ)<5/4 by norm_num)
    S T left north (a:= -τ) (b:=L) (u:=Real.pi/6) hr hs hF hH
  have hT:(-τ+Real.log (5/4))=0:=by simp [τ]
  rw [hT] at hF' hH' hFQ hHQ
  have hK:0≤K:=le_trans (by positivity : (0:ℝ)≤((⌈r0⌉₊:ℝ)+1)+((⌈L⌉₊:ℝ)+1)) (le_max_right _ _)
  apply logCornerAxis_reflected_patch_of_half S T left north hr' hrx' hry' hB hB'
    (nativePolarNormalization_pos S T r0 δ B d) hK le_rfl (by positivity) (by linarith [Real.pi_pos]) hF' hH'
  · rw [hFQ]
    exact hFM.trans (le_max_left _ _)
  · rw [hHQ]
    exact hHM.trans (le_max_right _ _)

theorem nativeBoundedCorner_chart_decay
    {Λ J A r0 δ B d L:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/3)
    (hrδ:(5/4)*r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hdr:d≤r0/4)(hL:0<L)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north:Bool)
    (hfamily:∀n,(S n).Λ=Λ∧(T n).J=J∧(S n).horizonAreaLeft≤A∧(S n).horizonAreaRight≤A)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (hM:Tendsto (nativeCornerSequenceNormalization S T r0 δ B d) atTop atTop):
    let sigma:=nativeCornerNormalizedSigmaFamily S T left north r0 δ B d (fun _=>0)
    let q:=nativeCornerNormalizedAxisFamily S T left north r0 δ B d (fun _=>0)
    ∃ψ:ℕ→ℕ,StrictMono ψ ∧ ∀K:Set E₂,IsCompact K→K⊆nativeBoundedCornerOpen L→
      Tendsto (fun n=>∫z in K,‖planarGradient (sigma (ψ n)) z‖) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫z in K,‖planarGradient (q (ψ n)) z‖) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫z in K,-Laplacian.laplacian (q (ψ n)) z) atTop (𝓝 0):=by
  let tau:=Real.log (5/4)
  let M:=nativeCornerSequenceNormalization S T r0 δ B d
  let K0:=euclideanPlane ⁻¹' (Icc (-tau) 0×ˢ Icc 0 (Real.pi/6))
  let K:ℝ:=max ((2/r0)*((⌈r0⌉₊:ℝ)+1)+(5/2)*(volume:Measure E₂).real K0+((⌈L⌉₊:ℝ)+1))
      (((⌈r0⌉₊:ℝ)+1)+((⌈L⌉₊:ℝ)+1))
  let U:=nativeBoundedCornerOpen L
  let V:=Icc 0 (L+tau)×ˢ Icc (-(Real.pi/6)) (Real.pi/6)
  let f:=fun n=>logCornerW (S n) (T n) left north ((5/4)*r0) (axisSquareEta B)
  let s:=fun n=>logCornerSigma (S n) left north ((5/4)*r0)
  let q:=nativeCornerNormalizedAxisFamily S T left north r0 δ B d (fun _=>0)
  let sigma:=nativeCornerNormalizedSigmaFamily S T left north r0 δ B d (fun _=>0)
  have hU:=nativeBoundedCornerOpen_open L
  obtain ⟨D⟩:=exists_nativeOpenCornerDiskCover hU (nativeBoundedCornerOpen_nonempty hL)
  have hp(n:ℕ):ReflectedCornerPatchBounds (M n) (2*K) (axisDefectConstant B) V (f n) (s n):=
    nativeBoundedCorner_enlarged_patch (S n) (T n) left north hr (hparam n).1 hry hrδ hδ hδπ hB hd hdr hL.le (hparam n).2
  have hsub:U⊆cornerShiftEquiv tau ⁻¹' V:=by
    intro z hz
    change -Real.log (5/4)<z 0 ∧ z 0<L ∧ -(Real.pi/6)<z 1 ∧ z 1<Real.pi/6 at hz
    change cornerShiftEquiv tau z∈V
    rw [cornerShiftEquiv_apply]
    exact ⟨⟨by dsimp [tau];linarith [hz.1],by dsimp [tau];linarith [hz.2.1]⟩,
      hz.2.2.1.le,hz.2.2.2.le⟩
  have eq: (fun n=>cornerNormalizedPull (M n) tau (f n))=q:=by
    funext n
    have e:=(cornerNormalizedPull_mul_radius_timeShift (show (0:ℝ)<5/4 by norm_num)
      (S n) (T n) left north r0 (axisSquareEta B) (M n) 0).2.1
    simpa only [zero_add,tau,f,q,nativeCornerNormalizedAxisFamily,M] using e
  have es: (fun n=>cornerNormalizedPull (M n) tau (s n))=sigma:=by
    funext n
    have e:=(cornerNormalizedPull_mul_radius_timeShift (show (0:ℝ)<5/4 by norm_num)
      (S n) (T n) left north r0 (axisSquareEta B) (M n) 0).1
    simpa only [zero_add,tau,s,sigma,nativeCornerNormalizedSigmaFamily,M] using e
  have hK:0≤K:=le_trans (by positivity : (0:ℝ)≤((⌈r0⌉₊:ℝ)+1)+((⌈L⌉₊:ℝ)+1)) (le_max_right _ _)
  have hM1(n:ℕ):1≤M n:=nativePolarNormalization_pos (S n) (T n) r0 δ B d
  have hlocal(j:ℕ):NativeCornerLocalDiskInputs q sigma (D.center j) (D.radius j):=by
    rw [←eq,←es]
    exact cornerEscaping_one_disk M (fun _=>tau) f s hM hM1 (D.center j) (D.positive j)
      (mul_nonneg (by norm_num) hK) (axisDefectConstant_nonneg B) (fun _=>V)
      (Eventually.of_forall fun n=>⟨hp n,(D.enlarged j).trans hsub⟩)
  have hs:∀n,ContDiff ℝ ∞ (sigma n):=nativeCornerNormalizedSigmaFamily_smooth S T left north hr δ B d (fun _=>0)
  have hq(K':Set E₂)(_hK':IsCompact K')(hKU:K'⊆U):∀ᶠ n in atTop,∀z∈K',
      ContDiffAt ℝ ∞ (q n) z∧Laplacian.laplacian (q n) z≤0:=by
    refine Eventually.of_forall fun n z hz=>?_
    have h:=hsub (hKU hz)
    have hSm:ContDiffAt ℝ ∞ (f n) (cornerShiftEquiv tau z):=(hp n).smooth _ h
    have hSn:conformalLaplacian 1 (f n) (cornerShiftEquiv tau z)≤0:=neg_nonneg.mp ((hp n).sourceNonneg _ h)
    rw [←eq]
    refine ⟨cornerNormalizedPull_smoothAt _ _ hSm,?_⟩
    rw [cornerNormalizedPull_laplacian _ _ hSm]
    exact div_nonpos_of_nonpos_of_nonneg hSn ((by norm_num : (0:ℝ)≤1).trans (hM1 n))
  have hpt:∀z∈U,z 1≠0→Tendsto (fun n=>planarGradient (sigma n) z) atTop (𝓝 0):=by
    intro z hz hne
    change -Real.log (5/4)<z 0 ∧ z 0<L ∧ -(Real.pi/6)<z 1 ∧ z 1<Real.pi/6 at hz
    exact nativeBoundedCorner_normalizedSigma_pointwise_gradient_zero hΛ hJ hr hry S T left north
      hfamily (fun n=>(hparam n).1) hM z hz.1.le (abs_pos.mpr hne) (abs_lt.mpr hz.2.2)
  exact fixed_reflectedChart_gradient_source_decay hU D q sigma hs hlocal hq hpt

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
