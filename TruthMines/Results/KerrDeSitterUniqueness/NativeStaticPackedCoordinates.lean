/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeStaticCircularEinstein
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRetainedDiskScaling
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0StaticPLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDiskCover
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDifferencePointwise
import Mathlib.Tactic

/-! # Transfer of the actual packed static equations

The genuine Euclidean identification of the orbit plane transports the
first and both second coordinate derivatives of locally smooth scalar
fields. Thus the actual Euclidean scalar equations and both polynomial
trace-free constraints imply the coordinate Einstein equation of the
positive diagonal circular metric on the corresponding open orbit strip.
This is only a local coordinate transfer. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped ContDiff Topology Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.StaticCircular

/-- Both second partials commute with the actual packed coordinate
identification, including the mixed derivative. -/
theorem packedStatic_orbDD_at {U : Set E₂} (hU : IsOpen U)
    {f : E₂→ℝ} (hf : ContDiffOn ℝ ∞ f U) {z : OrbitPlane}
    (hz : microscopicEuclidean z∈U) (i j : OrbitSlot) :
    orbD i (orbD j (f∘microscopicEuclidean)) z =
      partialDeriv i (partialDeriv j f) (microscopicEuclidean z) := by
  have hs := hf.contDiffAt (hU.mem_nhds hz)
  have he : orbD j (f∘microscopicEuclidean) =ᶠ[𝓝 z]
      partialDeriv j f∘microscopicEuclidean := by
    filter_upwards [(hU.preimage microscopicEuclidean_smooth.continuous).mem_nhds hz] with x hx
    exact retainedPacked_orbD_at
      ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) j
  have hd : DifferentiableAt ℝ (partialDeriv j f) (microscopicEuclidean z) :=
    ((hs.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  calc
    _ = orbD i (partialDeriv j f∘microscopicEuclidean) z := by
      unfold orbD
      rw [he.fderiv_eq]
    _ = _ := retainedPacked_orbD_at hd i

/-- The ordinary conformal Laplacian at unit modulus is the native
Euclidean Laplacian after the actual orbit identification. -/
theorem packedStatic_flatLap_at {U : Set E₂} (hU : IsOpen U)
    {f : E₂→ℝ} (hf : ContDiffOn ℝ ∞ f U) {z : OrbitPlane}
    (hz : microscopicEuclidean z∈U) :
    staticFlatLap (f∘microscopicEuclidean) z = Δ f (microscopicEuclidean z) := by
  have H := retainedPacked_laplacianOn hU hf hz
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 (f∘microscopicEuclidean)) z+
    orbD 1 (orbD 1 (f∘microscopicEuclidean)) z = _ at H
  simpa [staticFlatLap,Fin.sum_univ_two] using H

theorem packedStatic_strip_preimage (l u : ℝ) :
    microscopicEuclidean ⁻¹' nativeCornerStrip l u =
      (univ : Set ℝ) ×ˢ Ioo l u := by
  ext z
  change (l<z.2∧z.2<u) ↔ z∈(univ : Set ℝ) ×ˢ Ioo l u
  simp [Set.mem_prod]

/-- The three native packed scalar equations and both native packed
trace-free constraints give the actual coordinate Einstein equation on
the corresponding orbit strip. The functions are only assumed smooth
on that open strip, and no boundary extension is asserted. -/
theorem staticCircular_einstein_of_packed_fields
    {l u : ℝ} (q p σ : E₂→ℝ) (κ : ℝ)
    (hq : ContDiffOn ℝ ∞ q (nativeCornerStrip l u))
    (hp : ContDiffOn ℝ ∞ p (nativeCornerStrip l u))
    (hσ : ContDiffOn ℝ ∞ σ (nativeCornerStrip l u))
    (hpos : ∀z∈nativeCornerStrip l u,0<q z)
    (hQ : ∀z∈nativeCornerStrip l u,Δ q z= -(2*κ*Real.exp (2*σ z))*q z)
    (hP : ∀z∈nativeCornerStrip l u,Δ p z=cornerStaticDrift q p z-κ*Real.exp (2*σ z))
    (hS : ∀z∈nativeCornerStrip l u,Δ σ z= -cornerStaticDrift q p z-‖planarGradient p z‖^2)
    (hXX : ∀z∈nativeCornerStrip l u,partialDeriv 0 (partialDeriv 0 q) z-
        partialDeriv 1 (partialDeriv 1 q) z=
      2*(partialDeriv 0 σ z*partialDeriv 0 q z-partialDeriv 1 σ z*partialDeriv 1 q z)+
      2*(partialDeriv 0 q z*partialDeriv 0 p z-partialDeriv 1 q z*partialDeriv 1 p z)-
      2*q z*((partialDeriv 0 p z)^2-(partialDeriv 1 p z)^2))
    (hXY : ∀z∈nativeCornerStrip l u,partialDeriv 0 (partialDeriv 1 q) z=
      partialDeriv 0 σ z*partialDeriv 1 q z+partialDeriv 1 σ z*partialDeriv 0 q z+
      partialDeriv 0 q z*partialDeriv 1 p z+partialDeriv 1 q z*partialDeriv 0 p z-
      2*q z*partialDeriv 0 p z*partialDeriv 1 p z)
    (x : Vec4) (hx : orbitProj x ∈ (univ : Set ℝ) ×ˢ Ioo l u) (i j : Fin 4) :
    let g:=staticMetric (q∘microscopicEuclidean) (p∘microscopicEuclidean) (σ∘microscopicEuclidean)
    ricci4 g x i j=κ*g x i j := by
  intro g
  let U:=nativeCornerStrip l u
  let O:=microscopicEuclidean ⁻¹' U
  have hU : IsOpen U := nativeCornerStrip_open l u
  have hO : IsOpen O := hU.preimage microscopicEuclidean_smooth.continuous
  have hxO : orbitProj x∈O := by
    change orbitProj x∈microscopicEuclidean ⁻¹' nativeCornerStrip l u
    rwa [packedStatic_strip_preimage]
  have hcomp (f : E₂→ℝ) (hf : ContDiffOn ℝ ∞ f U) :
      ContDiffOn ℝ ∞ (f∘microscopicEuclidean) O :=
    hf.comp microscopicEuclidean_smooth.contDiffOn (fun _ hz=>hz)
  have D (f : E₂→ℝ) (hf : ContDiffOn ℝ ∞ f U) {z : OrbitPlane} (hz : z∈O)
      (i : OrbitSlot) :
      orbD i (f∘microscopicEuclidean) z=partialDeriv i f (microscopicEuclidean z) :=
    retainedPacked_orbD_at ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) i
  have hpositive : ∀z∈O,0<(q∘microscopicEuclidean) z := fun z hz=>hpos _ hz
  refine staticCircular_einstein_of_scalar_traceless hO _ _ _ κ
    (hcomp q hq) (hcomp p hp) (hcomp σ hσ) hpositive ?_ ?_ ?_ ?_ ?_ x hxO i j
  · intro z hz
    rw [packedStatic_flatLap_at hU hq hz]
    exact hQ _ hz
  · intro z hz
    rw [packedStatic_flatLap_at hU hp hz,hP _ hz]
    simp only [cornerStaticDrift,Function.comp_apply,D q hq hz,D p hp hz]
  · intro z hz
    rw [packedStatic_flatLap_at hU hσ hz,hS _ hz,planarGradient_sq_eq_gradSq]
    simp only [cornerStaticDrift,neg_neg,gradSq,Function.comp_apply,D q hq hz,D p hp hz]
  · intro z hz
    rw [packedStatic_orbDD_at hU hq hz,packedStatic_orbDD_at hU hq hz]
    simpa only [Function.comp_apply,D σ hσ hz,D q hq hz,D p hp hz] using hXX _ hz
  · intro z hz
    rw [packedStatic_orbDD_at hU hq hz]
    simpa only [Function.comp_apply,D σ hσ hz,D q hq hz,D p hp hz] using hXY _ hz

end TruthMines.Results.KerrDeSitterUniqueness.StaticCircular
