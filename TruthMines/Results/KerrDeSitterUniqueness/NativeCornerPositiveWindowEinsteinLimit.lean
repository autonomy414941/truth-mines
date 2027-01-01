/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveWindowStaticLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeStaticPackedCoordinates
import Mathlib.Tactic

/-! # Actual interior positive-window Einstein coordinate metric

The genuine limit of the positive long windows satisfies all scalar
and both trace-free equations. The actual positive diagonal circular
metric in the interior coordinates therefore has Ricci equal to
the metric times the positive rescaled cosmological constant.
This does not fill the collapsed circles or establish completeness.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Actual local Einstein equation of the static limit on the
interior of the original long positive windows. The actual
signed density and convergence data are retained. -/
theorem nativeCornerD0Normalized_positive_window_einstein_limit
    {Λ r0 δ B d Mmax dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(left north:Bool)(Tstar:ℝ)
    (hfail:∀L:ℝ,0<L→∃(S:Space)(T:GlobalTwist S)(a:ℝ),Tstar≤a∧
      S.Λ=Λ∧r0≤S.μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)∧
      nativePolarNormalization S T r0 δ B d≤Mmax∧
      ∀t∈Icc a (a+2*L),dstar≤nativeCornerDensityMoment S T left north r0 t):
    let U:=nativeCornerStrip 0 (Real.pi/2)
    let V:=nativeCornerStrip (-(Real.pi/2)) Real.pi
    ∃Dstar≥dstar,0<Dstar∧∃(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ),
      (∀n,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
        (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
        nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)∧
      Tendsto t atTop atTop∧
      Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 Dstar)∧
      (∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
        dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))∧
      ∃v p σ:E₂→ℝ, ContDiffOn ℝ 1 v V∧ContDiffOn ℝ ∞ v U∧ContDiffOn ℝ ∞ p U∧ContDiffOn ℝ ∞ σ U∧
        (∀z∈U,0<v z)∧
        (∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)∧
        (∀c∈V,∃r>0,closedBall c r⊆V∧∃H:ℝ≥0,
          HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ v) (closedBall c r))∧
        (∀s θ:ℝ,microscopicEuclidean (s,θ)∈V→microscopicEuclidean (s,-θ)∈V→
          v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))∧
        (∀s θ:ℝ,microscopicEuclidean (s,θ)∈V→microscopicEuclidean (s,Real.pi-θ)∈V→
          v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))∧
        (∀K:Set E₂,IsCompact K→K⊆V→
          let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
          TendstoUniformlyOn q v atTop K∧
          TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) (fderiv ℝ v) atTop K)∧
        (∀K:Set E₂,IsCompact K→K⊆U→
          let P:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
          let sConf:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
          TendstoUniformlyOn P p atTop K∧
          TendstoUniformlyOn (fun n=>fderiv ℝ (P n)) (fderiv ℝ p) atTop K∧
          TendstoUniformlyOn sConf σ atTop K∧
          TendstoUniformlyOn (fun n=>fderiv ℝ (sConf n)) (fderiv ℝ σ) atTop K)∧
        (∃c>0,∃C≥0,∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
          c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧
          v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))∧
        let Q:=fun z=>2*Λ*Dstar*Real.exp (2*σ z)
        (∀z∈U,Δ v z= -Q z*v z)∧
        (∀z∈U,Δ p z=cornerStaticDrift v p z-Q z/2)∧
        (∀z∈U,Δ σ z= -cornerStaticDrift v p z-‖planarGradient p z‖^2)∧
        (∀z∈U,tracelessSecond v z=cornerStaticTracelessSource v p σ z∧
          mixedSecond v z=cornerStaticMixedSource v p σ z)∧
        let g:=StaticCircular.staticMetric (v∘microscopicEuclidean) (p∘microscopicEuclidean) (σ∘microscopicEuclidean)
        ∀(x:Vec4),orbitProj x∈(univ:Set ℝ)×ˢIoo 0 (Real.pi/2)→∀i j:Fin 4,
          ricci4 g x i j=(Λ*Dstar)*g x i j:=by
  intro U V
  obtain ⟨Dstar,hDstar,hDp,S,T,t,hclass,ht,hD,hwin,v,p,σ,hv,hvSmooth,hp,hσ,hpos,hedge,hHolder,hodd₀,hodd₁,hlimq,hlimp,Hsin,hQ,hP,hS,hTF⟩:=
    nativeCornerD0Normalized_positive_window_static_limit hΛ hr hry hrδ hδ hδπ hB hd hMmax
      hdstar left north Tstar hfail
  have hQ' : ∀z∈U,Δ v z= -(2*(Λ*Dstar)*Real.exp (2*σ z))*v z:=by
    intro z hz
    rw [hQ z hz]
    ring
  have hP' : ∀z∈U,Δ p z=cornerStaticDrift v p z-(Λ*Dstar)*Real.exp (2*σ z):=by
    intro z hz
    rw [hP z hz]
    ring
  have hXX : ∀z∈U,partialDeriv 0 (partialDeriv 0 v) z-partialDeriv 1 (partialDeriv 1 v) z=
      2*(partialDeriv 0 σ z*partialDeriv 0 v z-partialDeriv 1 σ z*partialDeriv 1 v z)+
      2*(partialDeriv 0 v z*partialDeriv 0 p z-partialDeriv 1 v z*partialDeriv 1 p z)-
      2*v z*((partialDeriv 0 p z)^2-(partialDeriv 1 p z)^2):=by
    intro z hz
    change tracelessSecond v z=_
    rw [(hTF z hz).1]
    unfold cornerStaticTracelessSource cornerTracelessFirstPair
    ring
  have hXY : ∀z∈U,partialDeriv 0 (partialDeriv 1 v) z=
      partialDeriv 0 σ z*partialDeriv 1 v z+partialDeriv 1 σ z*partialDeriv 0 v z+
      partialDeriv 0 v z*partialDeriv 1 p z+partialDeriv 1 v z*partialDeriv 0 p z-
      2*v z*partialDeriv 0 p z*partialDeriv 1 p z:=by
    intro z hz
    change mixedSecond v z=_
    rw [(hTF z hz).2]
    unfold cornerStaticMixedSource cornerMixedFirstPair
    ring
  have hRic (x:Vec4)(hx:orbitProj x∈(univ:Set ℝ)×ˢIoo 0 (Real.pi/2))(i j:Fin 4):
      let g:=StaticCircular.staticMetric (v∘microscopicEuclidean) (p∘microscopicEuclidean) (σ∘microscopicEuclidean)
      ricci4 g x i j=(Λ*Dstar)*g x i j:=
    StaticCircular.staticCircular_einstein_of_packed_fields v p σ (Λ*Dstar)
      hvSmooth hp hσ hpos hQ' hP' hS hXX hXY x hx i j
  exact ⟨Dstar,hDstar,hDp,S,T,t,hclass,ht,hD,hwin,v,p,σ,hv,hvSmooth,hp,hσ,hpos,hedge,hHolder,hodd₀,hodd₁,
    hlimq,hlimp,Hsin,hQ,hP,hS,hTF,hRic⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end

