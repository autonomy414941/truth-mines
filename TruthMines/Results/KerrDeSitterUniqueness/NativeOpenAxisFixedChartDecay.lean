/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFixedReflectedChartDecay
public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarPointwiseGradientZero
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisExtendedReflectedPatch
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import Mathlib.Tactic

/-! # The actual fixed-size open-axis chart

The physical translated interval may reach into either reverse
corner seam. The genuine extended reflected patch bound applies
with the original normalization. Off the axis the actual common
gradient vanishes pointwise, and the fixed-chart compactness
argument then removes both the gradient and source mass.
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

def nativeOpenAxisFixedChart (l u r0:ℝ):Set E₂:=
  {z|l<z 0∧z 0<u∧ -(r0/16)<z 1∧z 1<r0/16}

theorem nativeOpenAxisFixedChart_open (l u r0:ℝ):IsOpen (nativeOpenAxisFixedChart l u r0):=by
  unfold nativeOpenAxisFixedChart
  exact (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    ((isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const)))

theorem nativeOpenAxisFixedChart_nonempty {l u r0:ℝ}(hlu:l<u)(hr:0<r0):
    (nativeOpenAxisFixedChart l u r0).Nonempty:=by
  refine ⟨microscopicEuclidean ((l+u)/2,0),?_⟩
  change l<(l+u)/2∧(l+u)/2<u∧ -(r0/16)<0∧0<r0/16
  exact ⟨by linarith,by linarith,by linarith,by positivity⟩

def nativeOpenAxisNormalizedWFamily (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(north:Bool)
    (r0 δ B d:ℝ)(a:ℕ→ℝ)(n:ℕ)(z:E₂):ℝ:=
  nativeOpenAxisReflectedW (S n) (T n) north (a n) B z/nativeCornerSequenceNormalization S T r0 δ B d n

theorem nativeOpenAxis_fixedChart_decay
    {Λ J A r0 δ B d l u:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hLower:r0/8≤d)(hUpper:d≤r0/4)
    (hlu:l<u)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(north:Bool)(a:ℕ→ℝ)
    (hfamily:∀n,(S n).Λ=Λ∧(T n).J=J∧(S n).horizonAreaLeft≤A∧(S n).horizonAreaRight≤A)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (hinterval:∀ᶠ n in atTop,r0/8≤a n+l ∧ a n+u≤(S n).μ*Real.pi-r0/8)
    (hM:Tendsto (nativeCornerSequenceNormalization S T r0 δ B d) atTop atTop):
    let sigma:=nativeOpenAxisNormalizedSigmaFamily S T north r0 δ B d a
    let q:=nativeOpenAxisNormalizedWFamily S T north r0 δ B d a
    ∃ψ:ℕ→ℕ,StrictMono ψ ∧ ∀K:Set E₂,IsCompact K→K⊆nativeOpenAxisFixedChart l u r0→
      Tendsto (fun n=>∫z in K,‖planarGradient (sigma (ψ n)) z‖) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫z in K,‖planarGradient (q (ψ n)) z‖) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫z in K,-Laplacian.laplacian (q (ψ n)) z) atTop (𝓝 0):=by
  let M:=nativeCornerSequenceNormalization S T r0 δ B d
  let C:ℝ:=(⌈Real.log 8⌉₊:ℝ)+1
  let K:ℝ:=2*max C (r0*(C+volume.real logCornerInnerAxisRect))+((⌈u-l⌉₊:ℝ)+1)
  let U:=nativeOpenAxisFixedChart l u r0
  let V:=Icc l u×ˢ Icc (-(r0/16)) (r0/16)
  let f:=fun n=>nativeOpenAxisReflectedW (S n) (T n) north (a n) B∘microscopicEuclidean
  let s:=fun n=>nativeOpenAxisReflectedSigma (S n) north (a n)∘microscopicEuclidean
  let q:=nativeOpenAxisNormalizedWFamily S T north r0 δ B d a
  let sigma:=nativeOpenAxisNormalizedSigmaFamily S T north r0 δ B d a
  have hU:=nativeOpenAxisFixedChart_open l u r0
  obtain ⟨D⟩:=exists_nativeOpenCornerDiskCover hU (nativeOpenAxisFixedChart_nonempty hlu hr)
  have hp:∀ᶠ n in atTop,ReflectedCornerPatchBounds (M n) (2*K) (axisDefectConstant B) V (f n) (s n):=by
    filter_upwards [hinterval] with n hn
    have hlen:(a n+u)-(a n+l)≤u-l:=by ring_nf;exact le_rfl
    have hab:a n+l≤a n+u:=by linarith
    have H:=nativeOpenAxis_extended_reflected_patch_bounds (S n) (T n) north
      (c:=a n) hr (hparam n).1 hry hrδ hδ hδπ hB hd hLower hUpper (hparam n).2
      hn.1 hab hn.2 hlen
    have el:a n+l-a n=l:=by ring
    have eu:a n+u-a n=u:=by ring
    simpa only [el,eu,M,K,V,f,s,C,nativeCornerSequenceNormalization] using H
  have hsub:U⊆cornerShiftEquiv 0 ⁻¹' V:=by
    intro z hz
    change l<z 0∧z 0<u∧ -(r0/16)<z 1∧z 1<r0/16 at hz
    change cornerShiftEquiv 0 z∈V
    rw [cornerShiftEquiv_apply,zero_add]
    exact ⟨⟨hz.1.le,hz.2.1.le⟩,hz.2.2.1.le,hz.2.2.2.le⟩
  have e0(z:E₂):microscopicEuclidean (cornerShiftEquiv 0 z)=z:=by
    rw [cornerShiftEquiv_apply,zero_add]
    ext i
    fin_cases i <;> rfl
  have eq: (fun n=>cornerNormalizedPull (M n) 0 (f n))=q:=by
    funext n z
    change nativeOpenAxisReflectedW (S n) (T n) north (a n) B (microscopicEuclidean (cornerShiftEquiv 0 z))/M n=
      nativeOpenAxisReflectedW (S n) (T n) north (a n) B z/M n
    rw [e0]
  have es: (fun n=>cornerNormalizedPull (M n) 0 (s n))=sigma:=by
    funext n z
    change nativeOpenAxisReflectedSigma (S n) north (a n) (microscopicEuclidean (cornerShiftEquiv 0 z))/M n=
      nativeOpenAxisReflectedSigma (S n) north (a n) z/M n
    rw [e0]
  have hK:0≤K:=by
    have hC:0≤C:=by dsimp [C];positivity
    dsimp [K]
    exact add_nonneg (mul_nonneg (by norm_num) (hC.trans (le_max_left _ _))) (by positivity)
  have hM1(n:ℕ):1≤M n:=nativePolarNormalization_pos (S n) (T n) r0 δ B d
  have hlocal(j:ℕ):NativeCornerLocalDiskInputs q sigma (D.center j) (D.radius j):=by
    rw [←eq,←es]
    apply cornerEscaping_one_disk M (fun _=>0) f s hM hM1 (D.center j) (D.positive j)
      (mul_nonneg (show (0:ℝ)≤2 by norm_num) hK) (axisDefectConstant_nonneg B) (fun _=>V)
    exact hp.mono fun n hn=>⟨hn,(D.enlarged j).trans hsub⟩
  have hs:∀n,ContDiff ℝ ∞ (sigma n):=nativeOpenAxisNormalizedSigmaFamily_smooth S T north r0 δ B d a
  have hq(K':Set E₂)(_hK':IsCompact K')(hKU:K'⊆U):∀ᶠ n in atTop,∀z∈K',
      ContDiffAt ℝ ∞ (q n) z∧Laplacian.laplacian (q n) z≤0:=by
    filter_upwards [hp] with n hn
    intro z hz
    have h:=hsub (hKU hz)
    have hSm:ContDiffAt ℝ ∞ (f n) (cornerShiftEquiv 0 z):=hn.smooth _ h
    have hSn:conformalLaplacian 1 (f n) (cornerShiftEquiv 0 z)≤0:=neg_nonneg.mp (hn.sourceNonneg _ h)
    rw [←eq]
    refine ⟨cornerNormalizedPull_smoothAt _ _ hSm,?_⟩
    rw [cornerNormalizedPull_laplacian _ _ hSm]
    exact div_nonpos_of_nonpos_of_nonneg hSn ((by norm_num : (0:ℝ)≤1).trans (hM1 n))
  have hpt:∀z∈U,z 1≠0→Tendsto (fun n=>planarGradient (sigma n) z) atTop (𝓝 0):=by
    intro z hz hne
    change l<z 0∧z 0<u∧ -(r0/16)<z 1∧z 1<r0/16 at hz
    apply nativeOpenAxis_normalizedSigma_pointwise_gradient_zero hΛ hJ S T north a hfamily hM z
    · filter_upwards [hinterval] with n hn
      exact ⟨by linarith [hn.1,hz.1],by linarith [hn.2,hz.2.1]⟩
    · exact abs_pos.mpr hne
    · exact (abs_lt.mpr hz.2.2).trans (by linarith [Real.pi_pos])
  exact fixed_reflectedChart_gradient_source_decay hU D q sigma hs hlocal hq hpt

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
