/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonRadialEquation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialEuclidean
import Mathlib.Tactic

/-! # Actual interior conductivity in physical Euclidean coordinates -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def euclideanPlane:E₂→L[ℝ]OrbitPlane:=
  (EuclideanSpace.proj (0:Fin 2)).prod (EuclideanSpace.proj (1:Fin 2))

theorem euclideanPlane_apply (z:E₂):euclideanPlane z=(z 0,z 1):=rfl

theorem plane_partial {f:OrbitPlane→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (euclideanPlane z))(i:Fin 2):
    partialDeriv i (f∘euclideanPlane) z=orbD i f (euclideanPlane z):=by
  unfold partialDeriv orbD
  rw [(hf.hasFDerivAt.comp z euclideanPlane.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  congr 1
  fin_cases i <;> simp [euclideanPlane_apply,planarBasis,stdBasis]

def interiorDomain2 (S:Space):Set E₂:=
  euclideanPlane ⁻¹' (Ioo 0 (S.μ*Real.pi) ×ˢ Ioo (0:ℝ) Real.pi)

theorem interiorDomain2_open (S:Space):IsOpen (interiorDomain2 S):=
  (isOpen_Ioo.prod isOpen_Ioo).preimage euclideanPlane.continuous

theorem interiorDomain2_convex (S:Space):Convex ℝ (interiorDomain2 S):=
  ((convex_Ioo _ _).prod (convex_Ioo _ _)).linear_preimage euclideanPlane.toLinearMap

def interiorConductivity2 (S:Space)(z:E₂):ℝ:=
  z 0*horizonConductivity S false (euclideanPlane z)

def interiorTwist2 (S:Space)(Q:GlobalTwist S):E₂→ℝ:=
  horizonTwist S Q false∘euclideanPlane

theorem interiorConductivity2_smoothOn (S:Space):
    ContDiffOn ℝ ∞ (interiorConductivity2 S) (interiorDomain2 S):=by
  have H:ContDiffOn ℝ ∞ (horizonConductivity S false)
      (Ioo 0 (S.μ*Real.pi) ×ˢ Ioo (0:ℝ) Real.pi):=
    fun _ hp=>(horizonConductivityProfile_smoothAt S false hp.2).contDiffWithinAt
  exact (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff.contDiffOn.mul
    (H.comp euclideanPlane.contDiff.contDiffOn (fun _ hp=>hp))

theorem interiorConductivity2_pos (S:Space){z:E₂}(hz:z∈interiorDomain2 S):
    0 < interiorConductivity2 S z:=by
  have H:euclideanPlane z∈Ioo 0 (S.μ*Real.pi) ×ˢ Ioo (0:ℝ) Real.pi:=hz
  exact mul_pos H.1.1 (div_pos (horizonNumerator_pos S false ⟨H.1.1.le,H.1.2⟩)
    (horizonDenominator_pos S false H.2))

theorem interiorTwist2_smooth (S:Space)(Q:GlobalTwist S):ContDiff ℝ ∞ (interiorTwist2 S Q):=
  (horizonTwist_smooth S Q false).comp euclideanPlane.contDiff

theorem interiorConductivity2_equation (S:Space)(Q:GlobalTwist S){z:E₂}(hz:z∈interiorDomain2 S):
    conductivityDiv (interiorConductivity2 S) (interiorTwist2 S Q) z=0:=by
  let p:=euclideanPlane z
  let a:=horizonConductivity S false
  let u:=horizonTwist S Q false
  have H:p∈Ioo 0 (S.μ*Real.pi) ×ˢ Ioo (0:ℝ) Real.pi:=hz
  let F:=fun i:Fin 2=>fun q:OrbitPlane=>q.1*a q*orbD i u q
  have fs(i:Fin 2):ContDiffAt ℝ ∞ (F i) p:=
    (contDiffAt_fst.mul (horizonConductivityProfile_smoothAt S false H.2)).mul
      ((orbD_smooth (horizonTwist_smooth S Q false) i).contDiffAt)
  have E(i:Fin 2):(fun w=>interiorConductivity2 S w*partialDeriv i (interiorTwist2 S Q) w)=F i∘euclideanPlane:=by
    funext w
    change _*partialDeriv i (u∘euclideanPlane) w=_
    rw [plane_partial ((horizonTwist_smooth S Q false).differentiable (by simp) _) i]
    rfl
  unfold conductivityDiv
  simp only [Fin.sum_univ_two,E]
  rw [plane_partial ((fs 0).differentiableAt (by simp)) 0,
    plane_partial ((fs 1).differentiableAt (by simp)) 1]
  exact horizonWeightedEquation S Q false H.1 H.2

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
