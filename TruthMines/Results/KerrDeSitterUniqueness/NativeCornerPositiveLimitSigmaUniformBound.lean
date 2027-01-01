/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitUniformMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedSigmaInteriorHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitSignedConformalExtension
import Mathlib.Tactic

/-! # Actual uniform conformal value bounds on the positive limiting strip

The interior matched conformal estimate and the actual positive-window
gauge bound yield an absolute bound for the centrally normalized
conformal limit on every fixed interior angular band, independent of
the translated time. The already chosen genuine signed conformal fields
supply the remaining two edge bands. This is only a value bound and
does not require uniform Hessian estimates or higher regularity.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual positive-window conformal limit is bounded on any
fixed closed interior angular band, uniformly in the full time
coordinate. The limit hypothesis is actual locally uniform values. -/
theorem nativeCornerD0Normalized_positive_limit_sigma_interior_uniform_bound
    {Λ r0 δ B d Mmax dstar η:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(hη:0<η)(hη':η<Real.pi/4)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hwin:∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
      dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))
    (σ:E₂→ℝ)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)) σ atTop K):
    ∃N≥0,∀z:E₂,z 1∈Icc η (Real.pi/2-η)→|σ z|≤N:=by
  obtain ⟨G,hG,HG⟩:=nativeCorner_positive_window_reference_gauge_bound hΛ hr hry hrδ hδ hδπ
    hB hd hMmax hdstar left north S T t ht hclass hwin
  obtain ⟨tmin,_,r,hr',M,hM,H,HM⟩:=nativeCorner_matchedSigma_interior_C1_Holder_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax (L:=0) (by norm_num) hη hη' left north
  let N:=M+G/2
  refine ⟨N,by positivity,?_⟩
  intro z hz
  let s:=z 0
  let θ:=z 1
  let z₀:=microscopicEuclidean (0,θ)
  let f:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
  have h0:z₀∈cornerPackedRect 0 0 η (Real.pi/2-η):=by
    change (0:ℝ)∈Icc 0 0∧θ∈Icc η (Real.pi/2-η)
    exact ⟨⟨le_rfl,le_rfl⟩,hz⟩
  have he:∀ᶠ n in atTop,|f n z|≤N:=by
    filter_upwards [ht.eventually_ge_atTop (tmin-s),hclass,HG s] with n hn hcl hg
    let τ:=t n+s
    let m:=nativeCornerRetainedReference (S n) (T n) left north r0 τ
    let D:=nativeCornerDensityMoment (S n) (T n) left north r0 (t n)
    let w:=fun y:E₂=>cornerNormalizedPull 1 τ (logCornerSigma (S n) left north r0) y-m/2
    have hτ:tmin≤τ:=by dsimp [τ];linarith
    have hw:|w z₀|≤M:=(HM (S n) (T n) τ hτ hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2 z₀
      (by simpa using h0)).2.1 z₀ (mem_closedBall_self hr'.le) |>.1
    have hshift:cornerShiftEquiv (t n) z=cornerShiftEquiv τ z₀:=by
      rw [cornerShiftEquiv_apply,cornerShiftEquiv_apply]
      change (t n+z 0,z 1)=(τ+0,θ)
      simp [τ,s,θ]
    have hgw:|m-Real.log D|≤G:=hg
    have hEq:f n z=w z₀+(m-Real.log D)/2:=by
      dsimp only [f,nativeCornerD0NormalizedSigma,w,cornerNormalizedPull,D]
      rw [hshift]
      ring
    rw [hEq]
    have HH:=abs_add_le (w z₀) ((m-Real.log D)/2)
    rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at HH
    dsimp [N]
    linarith only [HH,hw,hgw]
  have hz':z∈nativeCornerStrip 0 (Real.pi/2):=
    ⟨hη.trans_le hz.1,by linarith [hz.2]⟩
  have J:Tendsto (fun n=>f n z) atTop (𝓝 (σ z)):=
    (hlim {z} isCompact_singleton (singleton_subset_iff.mpr hz')).tendsto_at (by simp)
  exact le_of_tendsto J.abs he

/-- Uniform upper and lower bounds on the full actual open positive
limiting strip. The chosen conformal representatives are the same new
signed fields already used at the edges. Only their verified value
bounds and positive-side matching are used, not old totalized values
or any uniform higher-derivative bound. -/
theorem nativeCornerD0Normalized_positive_limit_sigma_uniform_bound
    {Λ r0 δ B d Mmax dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hwin:∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
      dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))
    (σ:E₂→ℝ)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)) σ atTop K)
    {R M:ℝ}(hR:0<R)(hM:0≤M)(conf:Bool→E₂→ℝ)
    (hBSc:∀upper:Bool,∀z:E₂,|z 1|≤R/4→|conf upper z|≤M)
    (heSc:∀upper:Bool,∀z∈nativeCornerStrip 0 (R/2),
      conf upper z=σ (polarAffine 0 (cornerNormalOffset upper) upper z)):
    ∃N≥0,∀z∈nativeCornerStrip 0 (Real.pi/2),|σ z|≤N:=by
  let η:=min (R/8) (Real.pi/8)
  have hη:0<η:=lt_min (by positivity) (by positivity)
  have hηR:η≤R/8:=min_le_left _ _
  have hηπ:η<Real.pi/4:=(min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  obtain ⟨N,hN,HN⟩:=nativeCornerD0Normalized_positive_limit_sigma_interior_uniform_bound
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hη hηπ left north S T t ht hclass hwin σ hlim
  refine ⟨max M N,hM.trans (le_max_left _ _),?_⟩
  intro z hz
  by_cases h0:z 1≤η
  · have hz':z∈nativeCornerStrip 0 (R/2):=⟨hz.1,by linarith⟩
    have hb:|z 1|≤R/4:=by rw [abs_of_pos hz.1];linarith
    have hE:polarAffine 0 (cornerNormalOffset false) false z=z:=by
      ext i
      fin_cases i
      · change (polarAffine 0 (cornerNormalOffset false) false z) 0=z 0
        rw [(polarAffine_coords _ _ _ _).1,zero_add]
      · change (polarAffine 0 (cornerNormalOffset false) false z) 1=z 1
        rw [(polarAffine_coords _ _ _ _).2]
        simp [cornerNormalOffset]
    rw [←hE,←heSc false z hz']
    exact (hBSc false z hb).trans (le_max_left _ _)
  by_cases h1:Real.pi/2-η≤z 1
  · let w:=microscopicEuclidean (z 0,Real.pi/2-z 1)
    have hw:w∈nativeCornerStrip 0 (R/2):=by
      change 0<Real.pi/2-z 1∧Real.pi/2-z 1<R/2
      constructor <;> linarith [hz.2]
    have hb:|w 1|≤R/4:=by
      change |Real.pi/2-z 1|≤R/4
      rw [abs_of_pos (sub_pos.mpr hz.2)]
      linarith
    have hE:polarAffine 0 (cornerNormalOffset true) true w=z:=by
      ext i
      fin_cases i
      · change (polarAffine 0 (cornerNormalOffset true) true w) 0=z 0
        rw [(polarAffine_coords _ _ _ _).1]
        change 0+z 0=z 0;ring
      · change (polarAffine 0 (cornerNormalOffset true) true w) 1=z 1
        rw [(polarAffine_coords _ _ _ _).2]
        change Real.pi/2+ -(Real.pi/2-z 1)=z 1
        ring
    rw [←hE,←heSc true w hw]
    exact (hBSc true w hb).trans (le_max_left _ _)
  · exact (HN z ⟨le_of_not_ge h0,le_of_not_ge h1⟩).trans (le_max_right _ _)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
