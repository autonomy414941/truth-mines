/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerNormalizedWindowUniform
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDifferenceEquations
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerLocalDiskBounds
import Mathlib.Tactic

/-! # The genuine middle difference has a uniform quadratic moment

On the common angular rectangle of the two reflected patches, the
two regular fields have the identical reference level. Their true
difference therefore has a quadratic value and gradient bound
independent of the magnitude of that reference level.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem restrict_nonnegative_moment {K L:Set E₂} {f:E₂→ℝ} {N:ℝ}
    (hKL:K⊆L)(h0:∀z,0≤f z)
    (h:IntegrableOn f L ∧ (∫z in L,f z)≤N):
    IntegrableOn f K ∧ (∫z in K,f z)≤N :=
  ⟨h.1.mono_set hKL,(setIntegral_mono_set h.1 (ae_of_all _ h0)
    (ae_of_all _ fun _ hz=>hKL hz)).trans h.2⟩

/-- The actual difference P minus A on the fixed middle rectangle,
with the entire reference level canceled and the actual two
Dirichlet moments controlling the gradient of the difference. -/
theorem nativeCorner_middle_difference_H1_uniform {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax):
    ∃ tmin≥2,∃ N≥0,∀ (S:Space)(T:GlobalTwist S)(left north:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀ north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      let K:=cornerPackedRect (-1) 1 (Real.pi/10) (Real.pi/3)
      let h:=cornerNormalizedPull 1 t (logCornerDifference S T left north r0)
      IntegrableOn (fun z=>(h z)^2) K ∧ IntegrableOn (fun z=>‖planarGradient h z‖^2) K ∧
      (∫ z in K,(h z)^2)+(∫ z in K,‖planarGradient h z‖^2)≤N := by
  obtain ⟨tmin,htmin,N,hN,H⟩:=nativeCorner_normalized_window_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax
  refine ⟨tmin,htmin,8*N,by positivity,?_⟩
  intro S T left north t ht hS hrx hb hM K h
  let A:=cornerNormalizedPull 1 t (logCornerA S left north r0)
  let P:=cornerNormalizedPull 1 t (logCornerP S T left north r0)
  let m:=nativeCornerRetainedReference S T left north r0 t
  let KA:=cornerPackedRect (-1) 1 0 (Real.pi/3)
  let KP:=cornerPackedRect (-1) 1 (Real.pi/10) (Real.pi/2)
  have hK:IsCompact K:=cornerPackedRect_compact _ _ _ _
  have hKA:K⊆KA:=by
    intro z hz
    exact ⟨hz.1,⟨by linarith [hz.2.1,Real.pi_pos],hz.2.2⟩⟩
  have hKP:K⊆KP:=by
    intro z hz
    exact ⟨hz.1,⟨hz.2.1,by linarith [hz.2.2,Real.pi_pos]⟩⟩
  have h0:=H S T left north false t ht hS hrx hb hM
  have h1:=H S T left north true t ht hS hrx hb hM
  have e1:cornerAnchorLower true+cornerAnchorWidth true=Real.pi/2:=by
    simp [cornerAnchorLower,cornerAnchorWidth]
  have hAv : IntegrableOn (fun z=>(A z-m/2)^2) KA ∧
      (∫ z in KA,(A z-m/2)^2)≤N:=by
    simpa [KA,A,m,cornerRetainedOrbitA,cornerAnchorLower,cornerAnchorWidth] using h0.2.2.1
  have hAg : IntegrableOn (fun z=>‖planarGradient A z‖^2) KA ∧
      (∫ z in KA,‖planarGradient A z‖^2)≤N:=by
    simpa [KA,A,cornerRetainedOrbitA,cornerAnchorLower,cornerAnchorWidth] using h0.2.2.2.1
  have hPv : IntegrableOn (fun z=>(P z-m/2)^2) KP ∧
      (∫ z in KP,(P z-m/2)^2)≤N:=by
    have J:=h1.2.2.1
    rw [e1] at J
    simpa [KP,P,m,cornerRetainedOrbitA,cornerAnchorLower] using J
  have hPg : IntegrableOn (fun z=>‖planarGradient P z‖^2) KP ∧
      (∫ z in KP,‖planarGradient P z‖^2)≤N:=by
    have J:=h1.2.2.2.1
    rw [e1] at J
    simpa [KP,P,cornerRetainedOrbitA,cornerAnchorLower] using J
  have hAvK:=restrict_nonnegative_moment hKA (fun _=>sq_nonneg _) hAv
  have hAgK:=restrict_nonnegative_moment hKA (fun _=>sq_nonneg _) hAg
  have hPvK:=restrict_nonnegative_moment hKP (fun _=>sq_nonneg _) hPv
  have hPgK:=restrict_nonnegative_moment hKP (fun _=>sq_nonneg _) hPg
  have hq : h=fun z=>P z-A z:=by
    funext z
    simp [h,P,A,cornerNormalizedPull,logCornerDifference]
  have hrx':r0<S.μ*Real.pi:=by nlinarith [mul_pos S.μ_pos Real.pi_pos]
  have hry':r0<Real.pi:=by linarith [Real.pi_pos]
  have ht2:2≤t:=htmin.trans ht
  have hAs (z:E₂)(hz:z∈K):
      ContDiffAt ℝ ∞ (logCornerA S left north r0) (cornerShiftEquiv t z):=by
    have hz0:(-1:ℝ)≤z 0:=hz.1.1
    rw [show cornerShiftEquiv t z=(t+z 0,z 1) from cornerShiftEquiv_apply t z]
    exact logCornerA_reflected_smoothAt S T left north hr hrx' hry'
      (by dsimp;linarith only [ht2,hz0])
      ⟨by dsimp;linarith [hz.2.1,Real.pi_pos],by dsimp;linarith [hz.2.2,Real.pi_pos]⟩
  have hPs (z:E₂)(hz:z∈K):
      ContDiffAt ℝ ∞ (logCornerP S T left north r0) (cornerShiftEquiv t z):=by
    have hz0:(-1:ℝ)≤z 0:=hz.1.1
    rw [show cornerShiftEquiv t z=(t+z 0,z 1) from cornerShiftEquiv_apply t z]
    exact logCornerP_reflected_smoothAt S T left north hr hrx' hry'
      (by dsimp;linarith only [ht2,hz0])
      ⟨by dsimp;linarith [hz.2.1,Real.pi_pos],by dsimp;linarith [hz.2.2,Real.pi_pos]⟩
  have hs (z:E₂)(hz:z∈K):ContDiffAt ℝ ∞ h z:=
    cornerNormalizedPull_smoothAt 1 t ((hPs z hz).sub (hAs z hz))
  have hgrad (z:E₂)(hz:z∈K):
      planarGradient h z=planarGradient P z-planarGradient A z:=
    (cornerNormalizedPull_gradient_difference 1 t (hPs z hz) (hAs z hz)).symm
  have hiV : IntegrableOn (fun z=>(h z)^2) K:=
    (show ContinuousOn (fun z=>(h z)^2) K from
      fun z hz=>((hs z hz).continuousAt.pow 2).continuousWithinAt).integrableOn_compact hK
  have hiG : IntegrableOn (fun z=>‖planarGradient h z‖^2) K:=
    (show ContinuousOn (fun z=>‖planarGradient h z‖^2) K from
      fun z hz=>((planarGradient_continuousAt' (hs z hz)).norm.pow 2).continuousWithinAt).integrableOn_compact hK
  have hVpt (z:E₂) : (h z)^2≤2*((P z-m/2)^2+(A z-m/2)^2):=by
    rw [hq]
    nlinarith only [sq_nonneg ((P z-m/2)+(A z-m/2))]
  have hGpt (z:E₂)(hz:z∈K) : ‖planarGradient h z‖^2≤
      2*(‖planarGradient P z‖^2+‖planarGradient A z‖^2):=by
    rw [hgrad z hz]
    calc
      _≤(‖planarGradient P z‖+‖planarGradient A z‖)^2:=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      _≤_:=by nlinarith only [sq_nonneg (‖planarGradient P z‖-‖planarGradient A z‖)]
  have hVbound : (∫z in K,(h z)^2)≤4*N:=by
    have J:=setIntegral_mono_on hiV ((hPvK.1.add hAvK.1).const_mul 2)
      hK.measurableSet (fun z _=>hVpt z)
    change (∫z in K,(h z)^2)≤∫z in K,2*((P z-m/2)^2+(A z-m/2)^2) at J
    rw [integral_const_mul,integral_add hPvK.1 hAvK.1] at J
    linarith only [J,hPvK.2,hAvK.2]
  have hGbound : (∫z in K,‖planarGradient h z‖^2)≤4*N:=by
    have J:=setIntegral_mono_on hiG ((hPgK.1.add hAgK.1).const_mul 2)
      hK.measurableSet hGpt
    change (∫z in K,‖planarGradient h z‖^2)≤
      ∫z in K,2*(‖planarGradient P z‖^2+‖planarGradient A z‖^2) at J
    rw [integral_const_mul,integral_add hPgK.1 hAgK.1] at J
    linarith only [J,hPgK.2,hAgK.2]
  exact ⟨hiV,hiG,by linarith only [hVbound,hGbound]⟩

/-- The same uniform estimate restricts to each measurable subset of
the middle rectangle, in particular any contained annulus. -/
theorem nativeCorner_middle_difference_H1_uniform_on_subset {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax):
    ∃ tmin≥2,∃ N≥0,∀ (S:Space)(T:GlobalTwist S)(left north:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀ north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀ K:Set E₂,MeasurableSet K→K⊆cornerPackedRect (-1) 1 (Real.pi/10) (Real.pi/3) →
      let h:=cornerNormalizedPull 1 t (logCornerDifference S T left north r0)
      IntegrableOn (fun z=>(h z)^2) K ∧ IntegrableOn (fun z=>‖planarGradient h z‖^2) K ∧
      (∫ z in K,(h z)^2)+(∫ z in K,‖planarGradient h z‖^2)≤N := by
  obtain ⟨tmin,htmin,N,hN,H⟩:=nativeCorner_middle_difference_H1_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax
  refine ⟨tmin,htmin,N,hN,?_⟩
  intro S T left north t ht hS hrx hb hM K _hK hsub h
  obtain ⟨hiV,hiG,hBoth⟩:=H S T left north t ht hS hrx hb hM
  refine ⟨hiV.mono_set hsub,hiG.mono_set hsub,?_⟩
  exact (add_le_add
    (setIntegral_mono_set hiV (ae_of_all _ fun _=>sq_nonneg _) (ae_of_all _ fun _ hz=>hsub hz))
    (setIntegral_mono_set hiG (ae_of_all _ fun _=>sq_nonneg _) (ae_of_all _ fun _ hz=>hsub hz))).trans hBoth

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
