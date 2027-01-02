/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerUniformRawRectangleAnchor
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedMeansFromAnchors
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRawRegularGradient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRegularRectangleAnchor
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerConformalValueBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarNormalizationUpper
import Mathlib.Tactic

/-! # Uniform translated corner windows with the common density normalization

The true raw edge moments, common reference matching, regular-field
Dirichlet moments and fixed reference Poincare inequality give all
three centered field moments on the two overlapping angular strips.
No bound on the magnitude of the logarithmic reference is assumed.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The simultaneous value and gradient moments on a translated unit-sized
corner window, with the actual shared Whitney reference. -/
theorem nativeCorner_normalized_window_uniform {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax):
    ∃tmin≥2,∃N≥0,∀(S:Space)(T:GlobalTwist S)(left north upper:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      let K:=cornerPackedRect (-1) 1 (cornerAnchorLower upper)
        (cornerAnchorLower upper+cornerAnchorWidth upper)
      let q:=cornerNormalizedPull 1 t (cornerRetainedOrbitW S T left north upper r0 B)
      let a:=cornerNormalizedPull 1 t (cornerRetainedOrbitA S T left north upper r0)
      let s:=cornerNormalizedPull 1 t (logCornerSigma S left north r0)
      let m:=nativeCornerRetainedReference S T left north r0 t
      (IntegrableOn (fun z=>|q z-m|^(3/2:ℝ)) K ∧ (∫z in K,|q z-m|^(3/2:ℝ))≤N)∧
      (IntegrableOn (fun z=>‖planarGradient q z‖^(3/2:ℝ)) K ∧
        (∫z in K,‖planarGradient q z‖^(3/2:ℝ))≤N)∧
      (IntegrableOn (fun z=>(a z-m/2)^2) K ∧ (∫z in K,(a z-m/2)^2)≤N)∧
      (IntegrableOn (fun z=>‖planarGradient a z‖^2) K ∧ (∫z in K,‖planarGradient a z‖^2)≤N)∧
      (IntegrableOn (fun z=>|s z-m/2|^(3/2:ℝ)) K ∧ (∫z in K,|s z-m/2|^(3/2:ℝ))≤N)∧
      (IntegrableOn (fun z=>‖planarGradient s z‖^(3/2:ℝ)) K ∧
        (∫z in K,‖planarGradient s z‖^(3/2:ℝ))≤N)∧
      Real.exp m≤N:=by
  have hab:(-1:ℝ)<1:=by norm_num
  obtain ⟨t0,ht0,Nw,hNw,HW⟩:=nativeCorner_uniform_raw_rectangle_anchor
    hr hry hrδ hδ hδπ hB hd hMmax hab
  obtain ⟨Cm,hCm,HM⟩:=nativeCorner_matched_reference_means hΛ hB hNw hMmax
  obtain ⟨Ng,hNg,HG⟩:=nativeCorner_raw_regular_gradient_sq_bound hB hMmax
  have ha:(-1:ℝ)≤ -(Real.pi/512):=by linarith [Real.pi_lt_four]
  have hb0:Real.pi/512≤(1:ℝ):=by linarith [Real.pi_lt_four]
  choose Na hNa HA using fun upper:Bool=>nativeCorner_regular_rectangle_sq_anchor upper hab hNg hCm ha hb0
  let NaMax:=max (Na false) (Na true)
  have hNaMax:0≤NaMax:=(hNa false).trans (le_max_left _ _)
  have hNA (u:Bool):Na u≤NaMax:=by
    cases u
    · exact le_max_left _ _
    · exact le_max_right _ _
  let K (u:Bool):Set E₂:=cornerPackedRect (-1) 1 (cornerAnchorLower u)
    (cornerAnchorLower u+cornerAnchorWidth u)
  let V:=max (volume.real (K false)) (volume.real (K true))
  have hV:0≤V:=measureReal_nonneg.trans (le_max_left _ _)
  have hVK(u:Bool):volume.real (K u)≤V:=by
    cases u
    · exact le_max_left _ _
    · exact le_max_right _ _
  choose Cs hCs HS using fun upper:Bool=>nativeCorner_raw_rectangle_conformal_value_bound
    upper hNw hNaMax hV hB
  let CsMax:=max (Cs false) (Cs true)
  have hCsMax:0≤CsMax:=(hCs false).trans (le_max_left _ _)
  have hCS(u:Bool):Cs u≤CsMax:=by
    cases u
    · exact le_max_left _ _
    · exact le_max_right _ _
  let N:=Nw+Cm+Ng+NaMax+CsMax
  refine ⟨max 2 t0,le_max_left _ _,N,by dsimp [N]; positivity,?_⟩
  intro S T left north upper t ht hS hrx hb hM
  have ht2:2≤t:=(le_max_left _ _).trans ht
  have htt:t0≤t:=(le_max_right _ _).trans ht
  have hx:r0<S.μ*Real.pi:=by linarith [S.μ_pos,Real.pi_pos,mul_pos S.μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  have h0:=HW S T left north false t htt hrx hb hM
  have h1:=HW S T left north true t htt hrx hb hM
  have e1:cornerAnchorLower true+cornerAnchorWidth true=Real.pi/2:=by
    simp [cornerAnchorLower,cornerAnchorWidth]
  have H0:=h0.2.2
  have H1:=h1.2.2
  rw [e1] at H1
  have H0' : IntegrableOn (fun z=>|cornerNormalizedPull 1 t
      (logCornerW S T left north r0 (axisSquareEta B)) z-nativeCornerRetainedReference S T left north r0 t|^(3/2:ℝ))
      (cornerPackedRect (-1) 1 0 (Real.pi/3)) ∧
      (∫z in cornerPackedRect (-1) 1 0 (Real.pi/3),
        |cornerNormalizedPull 1 t (logCornerW S T left north r0 (axisSquareEta B)) z-
          nativeCornerRetainedReference S T left north r0 t|^(3/2:ℝ))≤Nw:=by
    simpa [cornerRetainedOrbitW,cornerAnchorLower,cornerAnchorWidth] using H0
  have H1' : IntegrableOn (fun z=>|cornerNormalizedPull 1 t
      (logCornerw S T left north r0) z-nativeCornerRetainedReference S T left north r0 t|^(3/2:ℝ))
      (cornerPackedRect (-1) 1 (Real.pi/10) (Real.pi/2)) ∧
      (∫z in cornerPackedRect (-1) 1 (Real.pi/10) (Real.pi/2),
        |cornerNormalizedPull 1 t (logCornerw S T left north r0) z-
          nativeCornerRetainedReference S T left north r0 t|^(3/2:ℝ))≤Nw:=by
    simpa [cornerRetainedOrbitW,cornerAnchorLower] using H1
  have hm:=HM S T left north hS hr hrx hry hrδ hδ hδπ hd hb hM (by linarith)
    H0'.1 H0'.2 H1'.1 H1'.2
  have hg:=HG S T left north upper hr hrx hry hrδ hδ hδπ hd hb hM ht2
  let m:=nativeCornerRetainedReference S T left north r0 t
  have hmean:|(∫z in nativeCornerRelativeReferenceDisk,
      cornerNormalizedPull 1 t (if upper then logCornerP S T left north r0 else logCornerA S left north r0) z)/
      volume.real nativeCornerRelativeReferenceDisk-m/2|≤Cm:=by
    cases upper
    · exact hm.2.1
    · exact hm.2.2.1
  have hsq:=HA upper S T left north r0 t m hr hx hy (by linarith) hg.1 hg.2 hmean
  have hsq':IntegrableOn (fun z=>(cornerNormalizedPull 1 t (cornerRetainedOrbitA S T left north upper r0) z-m/2)^2) (K upper)∧
      (∫z in K upper,(cornerNormalizedPull 1 t (cornerRetainedOrbitA S T left north upper r0) z-m/2)^2)≤NaMax:=
    ⟨hsq.1,hsq.2.trans (hNA upper)⟩
  have htw:∀z∈K upper,upper=false→|logCornerB S T left north r0 (cornerShiftEquiv t z)|≤B:=by
    intro z hz hu
    subst upper
    have hz':z 0∈Icc (-1:ℝ) 1 ∧ z 1∈Icc 0 (Real.pi/3):=by
      simpa [K,cornerPackedRect,cornerAnchorLower,cornerAnchorWidth] using hz
    have hbr:∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B:=by
      intro p hp
      apply hb north p
      cases north <;> simp [relativeAxisCollar,relativeAxisCollarLower,relativeAxisCollarUpper] at hp ⊢
      · exact ⟨hp.1,by linarith [hp.2.1],hp.2.2⟩
      · exact ⟨hp.1,hp.2.1,hp.2.2.trans hrδ⟩
    apply logCornerB_reflected_bound S T left north hr hx hy hB hbr
    · rw [cornerShiftEquiv_apply]
      dsimp
      linarith [hz'.1.1]
    · rw [cornerShiftEquiv_apply]
      exact ⟨by linarith [hz'.2.1,Real.pi_pos],by linarith [hz'.2.2,Real.pi_pos]⟩
  have hW:=HW S T left north upper t htt hrx hb hM
  have hs:=HS upper S T left north r0 t m (-1) 1 hr hW.2.2.1 hW.2.2.2
    hsq'.1 hsq'.2 (hVK upper) htw
  have hnw:Nw≤N:=by dsimp [N]; linarith
  have hng:Ng≤N:=by dsimp [N]; linarith
  have hna:NaMax≤N:=by dsimp [N]; linarith
  have hnc:CsMax≤N:=by dsimp [N]; linarith
  have hnm:Cm≤N:=by dsimp [N]; linarith
  exact ⟨⟨hW.2.2.1,hW.2.2.2.trans hnw⟩,⟨hW.1.1,hW.1.2.trans hnw⟩,
    ⟨hsq'.1,hsq'.2.trans hna⟩,⟨hg.1,hg.2.trans hng⟩,
    ⟨hs.1,hs.2.trans ((hCS upper).trans hnc)⟩,⟨hW.2.1.1,hW.2.1.2.trans hnw⟩,hm.2.2.2.trans hnm⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
