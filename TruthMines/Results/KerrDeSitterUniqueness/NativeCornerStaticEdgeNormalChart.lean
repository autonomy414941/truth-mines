/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedPatch
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReferenceGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialHalfRectEnergy
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedPatch
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTwistRadial3
import Mathlib.Tactic

/-! # Static edge normal-first chart

The actual translated corner normal chart has the same signed
permutation as the existing reference geometry. Its first derivatives,
conductivity divergence, and quadratic gradient are transported by
that signed permutation, including the genuine product-coordinate
Lebesgue measure. All differential statements are local on the
positive open strip. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def staticEdgeOrbitChart (t0:ℝ)(upper:Bool)(p:OrbitPlane):E₂:=
  microscopicEuclidean (cornerNormalOrbit upper (p+(0,t0)))

theorem staticEdgeOrbitChart_coords (t0:ℝ)(upper:Bool)(p:OrbitPlane):
    staticEdgeOrbitChart t0 upper p=
      microscopicEuclidean (t0+p.2,if upper then Real.pi/2-p.1 else p.1):=by
  unfold staticEdgeOrbitChart
  rw [cornerNormalOrbit_apply]
  congr 1
  cases upper <;> ext <;> simp [cornerNormalOffset,cornerNormalSign] <;> ring

theorem staticEdgeOrbitChart_smooth (t0:ℝ)(upper:Bool):ContDiff ℝ ∞ (staticEdgeOrbitChart t0 upper):=
  microscopicEuclidean_smooth.comp ((cornerNormalOrbit_smooth upper).comp (contDiff_id.add contDiff_const))

def staticEdgeOrbitEquiv (t0:ℝ)(upper:Bool):OrbitPlane≃ᵐ E₂:=
  (microscopicMeasureEquiv.trans (cornerNormalPlaneEquiv upper)).trans (horizonAffineEquiv t0 0 false)

theorem staticEdgeOrbitEquiv_apply (t0:ℝ)(upper:Bool)(p:OrbitPlane):
    staticEdgeOrbitEquiv t0 upper p=staticEdgeOrbitChart t0 upper p:=by
  change horizonAffine t0 0 false (cornerNormalPlaneEquiv upper (microscopicEuclidean p))=_
  rw [cornerNormalPlaneEquiv_apply,microscopicEuclidean_plane,cornerNormalOrbit_apply,
    staticEdgeOrbitChart_coords]
  obtain ⟨h0,h1⟩:=horizonAffine_coords t0 0 false
    (microscopicEuclidean (p.2,cornerNormalOffset upper+cornerNormalSign upper*p.1))
  ext i
  fin_cases i
  · exact h0
  · change (horizonAffine t0 0 false (microscopicEuclidean (p.2,cornerNormalOffset upper+cornerNormalSign upper*p.1))) 1 = _
    rw [h1]
    change 0+(cornerNormalOffset upper+cornerNormalSign upper*p.1)=(if upper then Real.pi/2-p.1 else p.1)
    cases upper <;> simp [cornerNormalOffset,cornerNormalSign,sub_eq_add_neg]

theorem staticEdgeOrbitEquiv_preserving (t0:ℝ)(upper:Bool):
    MeasurePreserving (staticEdgeOrbitEquiv t0 upper) volume volume:=
  (horizonAffine_preserving t0 0 false).comp
    ((cornerNormalPlaneEquiv_preserving upper).comp microscopicMeasureEquiv_preserving)

theorem staticEdgeOrbit_partial (t0:ℝ)(upper:Bool){f:E₂→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f (staticEdgeOrbitChart t0 upper p))(i:Fin 2):
    orbD i (f∘staticEdgeOrbitChart t0 upper) p=
      if i=0 then cornerNormalSign upper*partialDeriv 1 f (staticEdgeOrbitChart t0 upper p)
      else partialDeriv 0 f (staticEdgeOrbitChart t0 upper p):=by
  let w:=p+(0,t0)
  have hf':DifferentiableAt ℝ (f∘microscopicEuclidean) (cornerNormalOrbit upper w):=
    hf.comp (cornerNormalOrbit upper w) (microscopicEuclidean_smooth.differentiable (by simp) _)
  change fderiv ℝ (fun z=>((f∘microscopicEuclidean)∘cornerNormalOrbit upper) (z+(0,t0))) p
    (planarBasis i)=_
  rw [fderiv_comp_add_right]
  change orbD i ((f∘microscopicEuclidean)∘cornerNormalOrbit upper) w=_
  rw [cornerNormal_partial upper hf' i,retainedPacked_orbD_at hf]
  fin_cases i <;> simp [cornerNormalCoefficient,cornerNormalSlot,staticEdgeOrbitChart]

theorem staticEdgeOrbit_gradSq (t0:ℝ)(upper:Bool){f:E₂→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f (staticEdgeOrbitChart t0 upper p)):
    (orbD 0 (f∘staticEdgeOrbitChart t0 upper) p)^2+
      (orbD 1 (f∘staticEdgeOrbitChart t0 upper) p)^2 =
      gradSq f (staticEdgeOrbitChart t0 upper p):=by
  rw [staticEdgeOrbit_partial t0 upper hf 0,staticEdgeOrbit_partial t0 upper hf 1]
  unfold gradSq
  cases upper <;> simp [cornerNormalSign,Fin.sum_univ_two] <;> ring

/-- Exact local transport of the scalar conductivity divergence. -/
theorem staticEdgeOrbit_conductivity (t0:ℝ)(upper:Bool){U:Set E₂}(hU:IsOpen U)
    {q h:E₂→ℝ}(hq:ContDiffOn ℝ ∞ q U)(hh:ContDiffOn ℝ ∞ h U)
    {p:OrbitPlane}(hp:staticEdgeOrbitChart t0 upper p∈U):
    conformalDiv 1 (q∘staticEdgeOrbitChart t0 upper) (h∘staticEdgeOrbitChart t0 upper) p=
      conductivityDiv q h (staticEdgeOrbitChart t0 upper p):=by
  let E:=staticEdgeOrbitChart t0 upper
  let z:=E p
  let F:=fun i:Fin 2=>fun x=>q x*partialDeriv i h x
  have qs:=hq.contDiffAt (hU.mem_nhds hp)
  have hs:=hh.contDiffAt (hU.mem_nhds hp)
  have Es:ContDiff ℝ ∞ E:=staticEdgeOrbitChart_smooth t0 upper
  have qC:ContDiffAt ℝ ∞ (q∘E) p:=qs.comp p Es.contDiffAt
  have hC:ContDiffAt ℝ ∞ (h∘E) p:=hs.comp p Es.contDiffAt
  have Fs(i:Fin 2):ContDiffAt ℝ ∞ (F i) z:=
    qs.mul ((hs.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)
  have hn:∀ᶠ w in 𝓝 p,E w∈U:=(hU.preimage Es.continuous).mem_nhds hp
  have E0:(fun w=>q (E w)*orbD 0 (h∘E) w)=ᶠ[𝓝 p]
      fun w=>cornerNormalSign upper*(F 1 (E w)):=by
    filter_upwards [hn] with w hw
    rw [staticEdgeOrbit_partial t0 upper ((hh.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp))]
    simp [E,F]
    ring
  have E1:(fun w=>q (E w)*orbD 1 (h∘E) w)=ᶠ[𝓝 p] F 0∘E:=by
    filter_upwards [hn] with w hw
    rw [staticEdgeOrbit_partial t0 upper ((hh.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp))]
    simp [E,F]
  have D0:orbD 0 (fun w=>q (E w)*orbD 0 (h∘E) w) p=partialDeriv 1 (F 1) z:=by
    calc
      _=orbD 0 (fun w=>cornerNormalSign upper*(F 1 (E w))) p:=directional_congr _ E0
      _=cornerNormalSign upper*orbD 0 (F 1∘E) p:=
        orbD_scale_local 0 _ (show DifferentiableAt ℝ (F 1∘E) p from
          ((Fs 1).comp p Es.contDiffAt).differentiableAt (by simp))
      _=_:=by
        rw [staticEdgeOrbit_partial t0 upper ((Fs 1).differentiableAt (by simp))]
        cases upper <;> simp [cornerNormalSign,z,E]
  have D1:orbD 1 (fun w=>q (E w)*orbD 1 (h∘E) w) p=partialDeriv 0 (F 0) z:=by
    calc
      _=orbD 1 (F 0∘E) p:=directional_congr _ E1
      _=_:=by
        rw [staticEdgeOrbit_partial t0 upper ((Fs 0).differentiableAt (by simp))]
        rfl
  rw [orbDiv1_eq qC hC]
  change orbD 0 (fun w=>q (E w)*orbD 0 (h∘E) w) p+
    orbD 1 (fun w=>q (E w)*orbD 1 (h∘E) w) p=conductivityDiv q h z
  rw [D0,D1,conductivityDiv,Fin.sum_univ_two]
  exact add_comm _ _

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
