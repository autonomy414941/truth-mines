/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripSelection
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalTargetCoordinates
import Mathlib.Tactic

/-! # Actual affine microscopic coordinates

The rescaled longitudinal coordinate is ξ=x/ell, hence the
normalized orbit coordinate is θ=π ξ. The transverse coordinate
is η=(y-c)/ell. Both standard Euclidean directional derivatives
and the actual Euclidean Laplacian have the exact scaling factors. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators Laplacian Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def microscopicPlane (S : Space) (c : ℝ) (z : OrbitPlane) : OrbitPlane :=
  (Real.pi*z.1,c+(S.μ*Real.pi)*z.2)

def microscopicPoint (S : Space) (c : ℝ) (z : E₂) : OrbitPlane :=
  microscopicPlane S c (euclideanPlane z)

def microscopicPull (S : Space) (c : ℝ) (f : OrbitPlane→ℝ) (z : E₂) : ℝ :=
  f (microscopicPoint S c z)

def microscopicPlaneD (S : Space) : OrbitPlane →L[ℝ] OrbitPlane :=
  (Real.pi • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((S.μ*Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem microscopicPlane_hasFDerivAt (S : Space) (c : ℝ) (z : OrbitPlane) :
    HasFDerivAt (microscopicPlane S c) (microscopicPlaneD S) z := by
  have a := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul Real.pi (x:=z)
  have b := (hasFDerivAt_const c z).add
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (S.μ*Real.pi) (x:=z))
  have H := a.prodMk b
  convert H using 1
  · rfl
  · unfold microscopicPlaneD
    rw [zero_add]

theorem microscopicPlane_smooth (S : Space) (c : ℝ) :
    ContDiff ℝ ∞ (microscopicPlane S c) :=
  (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))

theorem microscopicPoint_smooth (S : Space) (c : ℝ) :
    ContDiff ℝ ∞ (microscopicPoint S c) :=
  (microscopicPlane_smooth S c).comp euclideanPlane.contDiff

theorem microscopicPull_partial (S : Space) (c : ℝ) {f : OrbitPlane→ℝ} {z : E₂}
    (hf : DifferentiableAt ℝ f (microscopicPoint S c z)) (i : Fin 2) :
    partialDeriv i (microscopicPull S c f) z=(S.μ*Real.pi)*d S.μ i f (microscopicPoint S c z) := by
  have H := hf.hasFDerivAt.comp (euclideanPlane z) (microscopicPlane_hasFDerivAt S c (euclideanPlane z))
  change partialDeriv i ((f∘microscopicPlane S c)∘euclideanPlane) z=_
  rw [plane_partial H.differentiableAt i]
  unfold orbD
  rw [H.fderiv]
  change fderiv ℝ f (microscopicPoint S c z) (microscopicPlaneD S (planarBasis i))=_
  rcases (show i=0∨i=1 by omega) with rfl|rfl
  · rw [show microscopicPlaneD S (planarBasis 0)=Real.pi • planarBasis 0 by ext <;> simp [microscopicPlaneD,planarBasis],
      map_smul,smul_eq_mul,d0]
    change Real.pi*fderiv ℝ f (microscopicPoint S c z) (planarBasis 0)=
      S.μ*Real.pi*(S.μ⁻¹*fderiv ℝ f (microscopicPoint S c z) (planarBasis 0))
    field_simp [S.μ_pos.ne']
  · rw [show microscopicPlaneD S (planarBasis 1)=(S.μ*Real.pi) • planarBasis 1 by
      ext <;> simp [microscopicPlaneD,planarBasis],map_smul,smul_eq_mul,d1]
    rfl

theorem microscopicPull_smoothOn (S : Space) (c : ℝ) {f : OrbitPlane→ℝ}
    {D : Set OrbitPlane} (hf : ContDiffOn ℝ ∞ f D) :
    ContDiffOn ℝ ∞ (microscopicPull S c f) (microscopicPoint S c ⁻¹' D) :=
  hf.comp (microscopicPoint_smooth S c).contDiffOn (fun _ h=>h)

theorem microscopicPull_partial_partial (S : Space) (c : ℝ)
    {f : OrbitPlane→ℝ} {D : Set OrbitPlane} (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ f D) {z : E₂} (hz : microscopicPoint S c z∈D)
    (i : Fin 2) :
    partialDeriv i (partialDeriv i (microscopicPull S c f)) z =
      (S.μ*Real.pi)^2*d S.μ i (d S.μ i f) (microscopicPoint S c z) := by
  have hO : IsOpen (microscopicPoint S c ⁻¹' D) :=
    hD.preimage (microscopicPoint_smooth S c).continuous
  have eq : partialDeriv i (microscopicPull S c f)=ᶠ[𝓝 z]
      fun w=>(S.μ*Real.pi)*microscopicPull S c (d S.μ i f) w := by
    filter_upwards [hO.mem_nhds hz] with w hw
    exact microscopicPull_partial S c ((hf.contDiffAt (hD.mem_nhds hw)).differentiableAt (by simp)) i
  have hd := d_smoothAt S.μ i (hf.contDiffAt (hD.mem_nhds hz))
  have ff : DifferentiableAt ℝ (microscopicPull S c (d S.μ i f)) z :=
    (hd.differentiableAt (by simp)).comp z ((microscopicPoint_smooth S c).differentiable (by simp) z)
  have k : partialDeriv i (fun w=>(S.μ*Real.pi)*microscopicPull S c (d S.μ i f) w) z=
      (S.μ*Real.pi)*partialDeriv i (microscopicPull S c (d S.μ i f)) z := by
    unfold partialDeriv
    rw [(ff.hasFDerivAt.const_mul (S.μ*Real.pi)).fderiv]
    rfl
  have ee := congrArg (fun A:E₂→L[ℝ]ℝ=>A (stdBasis i)) eq.fderiv_eq
  change partialDeriv i (partialDeriv i (microscopicPull S c f)) z=
    partialDeriv i (fun w=>(S.μ*Real.pi)*microscopicPull S c (d S.μ i f) w) z at ee
  rw [ee,k,microscopicPull_partial S c (hd.differentiableAt (by simp)) i]
  ring

theorem microscopicPull_laplacian (S : Space) (c : ℝ) {f : OrbitPlane→ℝ}
    {D : Set OrbitPlane} (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    {z : E₂} (hz : microscopicPoint S c z∈D) :
    Δ (microscopicPull S c f) z=(S.μ*Real.pi)^2*laplacian S.μ f (microscopicPoint S c z) := by
  have hO : IsOpen (microscopicPoint S c ⁻¹' D) := hD.preimage (microscopicPoint_smooth S c).continuous
  rw [euclidean_laplacian_eq_partial_sum
    ((microscopicPull_smoothOn S c hf).contDiffAt (hO.mem_nhds hz))]
  unfold laplacian divergence
  simp only [Fin.sum_univ_two,microscopicPull_partial_partial S c hD hf hz]
  ring

theorem microscopicPull_gradient (S : Space) (c : ℝ)
    {f : OrbitPlane→ℝ} {z : E₂} (hf : DifferentiableAt ℝ f (microscopicPoint S c z)) :
    (∑ i : Fin 2,(partialDeriv i (microscopicPull S c f) z)^2)=
      (S.μ*Real.pi)^2*targetGradientDot S.μ f f (microscopicPoint S c z) := by
  unfold targetGradientDot
  simp only [Fin.sum_univ_two,microscopicPull_partial S c hf]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness

/-- Literal iterated rescaled integral over the half-period strip.
The angular change of variable is y=c+ell η, longitudinal θ=π ξ. -/
def microscopicWeightedIntegral (S : Space) (c a b : ℝ) (F : OrbitPlane→ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, ∫ t in (a-c)/(S.μ*Real.pi)..(b-c)/(S.μ*Real.pi),
    microscopicWeight t*F (RadialLift.microscopicPlane S c (x,t))

theorem microscopicWeightedIntegral_eq (S : Space) (c a b : ℝ) (hab : a≤b)
    (F : OrbitPlane→ℝ)
    (hf : IntegrableOn (fun z=>microscopicCentreWeight (S.μ*Real.pi) c z.2*F z)
      (Icc (0:ℝ) Real.pi ×ˢ Icc a b) volume) :
    microscopicWeightedIntegral S c a b F =
      Real.pi⁻¹*(∫ z in Icc (0:ℝ) Real.pi ×ˢ Icc a b,
        microscopicCentreWeight (S.μ*Real.pi) c z.2*F z) := by
  let ell := S.μ*Real.pi
  have ep : 0<ell := mul_pos S.μ_pos Real.pi_pos
  have ha : ell*((a-c)/ell)+c=a := by field_simp [ep.ne'];ring
  have hb : ell*((b-c)/ell)+c=b := by field_simp [ep.ne'];ring
  let G (x t : ℝ) := microscopicWeight ((t-c)/ell)*F (x,t)
  have eq (x : ℝ) :
      (∫ t in (a-c)/ell..(b-c)/ell,microscopicWeight t*F (RadialLift.microscopicPlane S c (x,t)))=
      ∫ t in a..b,microscopicCentreWeight ell c t*F (Real.pi*x,t) := by
    have e : (fun t=>microscopicWeight t*F (RadialLift.microscopicPlane S c (x,t)))=
        fun t=>G (Real.pi*x) (ell*t+c) := by
      funext t
      have H : (ell*t+c-c)/ell=t := by field_simp [ep.ne'];ring
      unfold G
      rw [H]
      change _ * F (Real.pi*x,c+ell*t)=_ * F (Real.pi*x,ell*t+c)
      rw [add_comm c (ell*t)]
    rw [e,intervalIntegral.integral_comp_mul_add _ ep.ne' c,ha,hb,smul_eq_mul,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    unfold G microscopicCentreWeight
    ring
  unfold microscopicWeightedIntegral
  change (∫ x in (0:ℝ)..1,∫ t in (a-c)/ell..(b-c)/ell,
    microscopicWeight t*F (RadialLift.microscopicPlane S c (x,t)))=_
  simp_rw [eq]
  rw [intervalIntegral.integral_comp_mul_left (f:=fun x=>∫ t in a..b,microscopicCentreWeight ell c t*F (x,t))
    Real.pi_pos.ne',smul_eq_mul,mul_zero,mul_one]
  rw [Measure.volume_eq_prod ℝ ℝ] at hf ⊢
  rw [setIntegral_prod _ hf,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le Real.pi_pos.le]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  change (∫ t in a..b,microscopicCentreWeight ell c t*F (x,t))=∫ t in Icc a b,microscopicCentreWeight ell c t*F (x,t)
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab]

end TruthMines.Results.KerrDeSitterUniqueness
