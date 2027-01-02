/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTransverseSplitCoordinate
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedSpatialSubstatic
public import TruthMines.Core.Geometry.Lorentzian.CoordinateLowerTensorPullback
import all TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedScalarJetLimit
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! Actual covariant transport for the principal transverse split
chart. All Hessian and curvature entries use the coordinate connection
of the genuine pulled-back metric; the inverse-metric contractions are
ordinary finite matrix traces. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Filter Function Matrix
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def splitCoordinateGamma (g:OrbitPlane→OrbitMatrix)(p:OrbitPlane)(k i j:OrbitSlot):ℝ:=
  Coordinate.christoffel (Coordinate.partialAlong planarBasis) g p k i j

def splitCoordinateRicci (g:OrbitPlane→OrbitMatrix)(p:OrbitPlane)(i j:OrbitSlot):ℝ:=
  Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong planarBasis)
    (splitCoordinateGamma g)) p i j

def splitCoordinateHess (g:OrbitPlane→OrbitMatrix)(f:OrbitPlane→ℝ)(p:OrbitPlane)(i j:OrbitSlot):ℝ:=
  orbitD i (orbitD j f) p - ∑ k:OrbitSlot,splitCoordinateGamma g p k i j*orbitD k f p

def splitCoordinateTrace (g:OrbitPlane→OrbitMatrix)(f:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  ((g p)⁻¹ * Matrix.of (fun i j=>splitCoordinateHess g f p i j)).trace

def splitCoordinateDot (g:OrbitPlane→OrbitMatrix)(f h:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  ((g p)⁻¹ * Matrix.of (fun i j=>orbitD i f p*orbitD j h p)).trace

/-- A scalar field in the actual transverse chart, with the original
packed-to-plane coordinate conversion. -/
def transversePackedPull (Φ:OrbitPlane→OrbitPlane)(f:E₂→ℝ):OrbitPlane→ℝ:=
  f∘microscopicEuclidean∘transverseSplitMap Φ

private theorem coordGamma_horizontal (g:OrbitPlane→OrbitMatrix)(p:OrbitPlane)(k i j:OrbitSlot):
    splitCoordinateGamma g p k i j=horizontalΓ g p k i j:=by
  simp [splitCoordinateGamma,Coordinate.christoffel,Coordinate.partialAlong,horizontalΓ,baseΓ,blockSymbol,firstBlock]

private theorem coordRicci_horizontal (g:OrbitPlane→OrbitMatrix)(p:OrbitPlane)(i j:OrbitSlot):
    splitCoordinateRicci g p i j=horizontalRic g p j i:=by
  unfold splitCoordinateRicci Coordinate.ricci Coordinate.riemann horizontalRic
  simp only [coordGamma_horizontal,Coordinate.partialAlong]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem unit_conformal_inverse (a:OrbitPlane→ℝ)(p:OrbitPlane):
    (conformalBase 1 a p)⁻¹=Ernst.CircularNative.sym2 (Real.exp (2*a p))⁻¹ 0 (Real.exp (2*a p))⁻¹:=by
  unfold conformalBase
  rw [show (1:ℝ)^2*Real.exp (2*a p)=Real.exp (2*a p) by ring,sym2_inverse]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ernst.CircularNative.sym2,cof2]

private theorem sum_arrow_one (F:(Fin 1→OrbitSlot)→ℝ):
    (∑ x,F x)=∑ i:OrbitSlot,F (fun _=>i):=by
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) OrbitSlot)
  intro j
  congr 1
  funext k
  fin_cases k
  rfl

/-- Actual inverse-metric contraction under a nonsingular Jacobian. -/
private theorem trace_congruence (G J P:OrbitMatrix)(hJ:J.det≠0):
    (((J.transpose*G*J)⁻¹)*(J.transpose*P*J)).trace=(G⁻¹*P).trace:=by
  have h: IsUnit J.det:=isUnit_iff_ne_zero.mpr hJ
  have ht:IsUnit J.transpose.det:=by rwa [Matrix.det_transpose]
  have E:(J.transpose*G*J)⁻¹*(J.transpose*P*J)=J⁻¹*(G⁻¹*P)*J:=by
    rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev]
    calc
      _=J⁻¹*(G⁻¹*((J.transpose)⁻¹*J.transpose)*P)*J:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [Matrix.nonsing_inv_mul _ ht,Matrix.mul_one]
  rw [E,Matrix.trace_mul_comm,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ h,Matrix.one_mul]

/-- Native packed Hessian and conformal-base Ricci are the same genuine
finite-coordinate tensors. No formal replacement for the Euclidean
derivatives is used. -/
theorem packed_splitCoordinateHess {σ f:E₂→ℝ}{z:E₂}
    (hσ:ContDiffAt ℝ ∞ σ z)(hf:ContDiffAt ℝ ∞ f z)(i j:OrbitSlot):
    splitCoordinateHess (conformalBase 1 (σ∘microscopicEuclidean))
      (f∘microscopicEuclidean) (euclideanPlane z) i j=physicalSubstaticHess σ f z i j:=by
  have hs:ContDiffAt ℝ ∞ (σ∘microscopicEuclidean) (euclideanPlane z):=
    (show ContDiffAt ℝ ∞ σ (microscopicEuclidean (euclideanPlane z)) by
      rw [microscopicEuclidean_leftInv];exact hσ).comp _ microscopicEuclidean_smooth.contDiffAt
  unfold splitCoordinateHess physicalSubstaticHess
  rw [show orbitD i (orbitD j (f∘microscopicEuclidean)) (euclideanPlane z)=_ from packed_second_jet hf i j]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [coordGamma_horizontal,horizontal_conformal_symbol (by norm_num : (1:ℝ)≠0)
    (hs.differentiableAt (by simp))]
  rw [show orbitD 0 (σ∘microscopicEuclidean) (euclideanPlane z)=_ from packed_first_jet hσ 0,
    show orbitD 1 (σ∘microscopicEuclidean) (euclideanPlane z)=_ from packed_first_jet hσ 1,
    show orbitD k (f∘microscopicEuclidean) (euclideanPlane z)=_ from packed_first_jet hf k]
  rfl

theorem packed_splitCoordinateRicci {σ:E₂→ℝ}{z:E₂}
    (hσ:ContDiffAt ℝ ∞ σ z)(i j:OrbitSlot):
    splitCoordinateRicci (conformalBase 1 (σ∘microscopicEuclidean)) (euclideanPlane z) i j=
      physicalSubstaticRicci σ z i j:=by
  have hs:ContDiffAt ℝ ∞ (σ∘microscopicEuclidean) (euclideanPlane z):=
    (show ContDiffAt ℝ ∞ σ (microscopicEuclidean (euclideanPlane z)) by
      rw [microscopicEuclidean_leftInv];exact hσ).comp _ microscopicEuclidean_smooth.contDiffAt
  have E:conformalLaplacian 1 (σ∘microscopicEuclidean) (euclideanPlane z)=Δ σ z:=by
    rw [euclidean_laplacian_eq_partial_sum hσ,Fin.sum_univ_two]
    change 1⁻¹^2*orbitD 0 (orbitD 0 (σ∘microscopicEuclidean)) (euclideanPlane z)+
      orbitD 1 (orbitD 1 (σ∘microscopicEuclidean)) (euclideanPlane z)=_
    rw [show orbitD 0 (orbitD 0 (σ∘microscopicEuclidean)) (euclideanPlane z)=_ from packed_second_jet hσ 0 0,
      show orbitD 1 (orbitD 1 (σ∘microscopicEuclidean)) (euclideanPlane z)=_ from packed_second_jet hσ 1 1]
    norm_num
  rw [coordRicci_horizontal,conformal_base_ric (by norm_num : (1:ℝ)≠0) (hs.of_le (by simp)),E]
  unfold physicalSubstaticRicci
  fin_cases i <;> fin_cases j <;> simp

theorem packed_splitCoordinateTrace {σ f:E₂→ℝ}{z:E₂}
    (hσ:ContDiffAt ℝ ∞ σ z)(hf:ContDiffAt ℝ ∞ f z):
    splitCoordinateTrace (conformalBase 1 (σ∘microscopicEuclidean))
      (f∘microscopicEuclidean) (euclideanPlane z)=physicalSubstaticTrace σ f z:=by
  unfold splitCoordinateTrace
  rw [unit_conformal_inverse]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
    packed_splitCoordinateHess hσ hf,Ernst.CircularNative.sym2]
  simp [physicalSubstaticHess,physicalSubstaticGamma,RawCircular.conformalSymbols,Function.comp_apply,
    microscopicEuclidean_leftInv,physicalSubstaticTrace,euclidean_laplacian_eq_partial_sum hf,Fin.sum_univ_two]
  ring

theorem packed_splitCoordinateDot {σ f h:E₂→ℝ}{z:E₂}
    (hf:ContDiffAt ℝ ∞ f z)(hh:ContDiffAt ℝ ∞ h z):
    splitCoordinateDot (conformalBase 1 (σ∘microscopicEuclidean))
      (f∘microscopicEuclidean) (h∘microscopicEuclidean) (euclideanPlane z)=physicalSubstaticDot σ f h z:=by
  unfold splitCoordinateDot
  rw [unit_conformal_inverse]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
    Ernst.CircularNative.sym2]
  simp [physicalSubstaticDot,physicalGradientDot,Function.comp_apply,microscopicEuclidean_leftInv,
    show ∀i:OrbitSlot,orbitD i (f∘microscopicEuclidean) (euclideanPlane z)=partialDeriv i f z from packed_first_jet hf,
    show ∀i:OrbitSlot,orbitD i (h∘microscopicEuclidean) (euclideanPlane z)=partialDeriv i h z from packed_first_jet hh,
    Fin.sum_univ_two]
  ring

namespace ActualTranslatedCylinderMinimumMeridian.TransverseSplitChartData
variable {η Λ J a0 A:ℝ}{M:ActualTranslatedCylinderMinimumMeridian η Λ J a0 A}
variable {X:Set ℝ}{Φ:OrbitPlane→OrbitPlane}{u:ℝ→ℝ}
variable (C:M.TransverseSplitChartData X Φ u)
include C
local notation "O" => (Set.prod (Ioo (-1:ℝ) 1) X)
local notation "B" => (Set.prod (univ:Set ℝ) (Ioo 0 Real.pi))
local notation "Ψ" => (transverseSplitMap Φ)
local notation "G" => (conformalBase 1 (M.v 2∘microscopicEuclidean))
local notation "g" => M.transverseSplitMetric
local notation "jac" => (Coordinate.jacobian planarBasis transverseCoordinateProj Ψ)

/-- Native connection pullback with all hypotheses discharged by the
actual transverse chart. -/
theorem transverse_connection_pullback {p:OrbitPlane}(hp:p∈O)(k i j:OrbitSlot):
    orbitD i (fun q=>jac q k j) p =
      (∑ r:OrbitSlot,jac p k r*splitCoordinateGamma g p r i j)-
      ∑ a:OrbitSlot,∑ b:OrbitSlot,splitCoordinateGamma G (Ψ p) k a b*jac p a i*jac p b j :=
  Coordinate.christoffel_pullback_c2 planarBasis transverseCoordinateProj transverseCoordinate_frame
    C.domain_open (isOpen_univ.prod isOpen_Ioo) (C.map_smooth.of_le (by simp)) C.image
    (fun i j=>(C.native_metric_smooth i j).differentiableOn (by norm_num)) C.native_metric_symm
    C.metric_pullback hp (C.metric_det p hp).ne' (C.native_metric_det p hp).ne' k i j

theorem transverse_ricci_pullback {p:OrbitPlane}(hp:p∈O)(i j:OrbitSlot):
    splitCoordinateRicci g p i j=
      ∑ a:OrbitSlot,∑ b:OrbitSlot,splitCoordinateRicci G (Ψ p) a b*jac p a i*jac p b j :=
  Coordinate.ricci_pullback_c3 planarBasis transverseCoordinateProj transverseCoordinate_frame
    C.domain_open (isOpen_univ.prod isOpen_Ioo) (C.map_smooth.of_le (by simp)) C.image
    C.native_metric_smooth C.native_metric_symm C.metric_smooth C.metric_pullback hp
    (C.metric_det p hp).ne' (C.native_metric_det p hp).ne' i j

theorem transverse_first_pullback {f:OrbitPlane→ℝ}{p:OrbitPlane}(hp:p∈O)
    (hf:DifferentiableAt ℝ f (Ψ p))(i:OrbitSlot):
    orbitD i (f∘Ψ) p=∑ a:OrbitSlot,jac p a i*orbitD a f (Ψ p):=
  Coordinate.partialAlong_comp_at planarBasis transverseCoordinateProj transverseCoordinate_frame
    ((C.map_smooth.contDiffAt (C.domain_open.mem_nhds hp)).differentiableAt (by simp)) hf i

theorem transverse_hess_pullback {f:OrbitPlane→ℝ}{p:OrbitPlane}(hp:p∈O)
    (hf:ContDiffAt ℝ 2 f (Ψ p))(i j:OrbitSlot):
    splitCoordinateHess g (f∘Ψ) p i j=
      ∑ a:OrbitSlot,∑ b:OrbitSlot,splitCoordinateHess G f (Ψ p) a b*jac p a i*jac p b j := by
  let T:OrbitPlane→(Fin 1→OrbitSlot)→ℝ:=fun z a=>orbitD (a 0) f z
  let T':OrbitPlane→(Fin 1→OrbitSlot)→ℝ:=fun z a=>orbitD (a 0) (f∘Ψ) z
  have diff(a:Fin 1→OrbitSlot):DifferentiableAt ℝ (fun y=>T y a) (Ψ p):=
    (directional_contDiffAt (n:=1) (planarBasis (a 0)) hf).differentiableAt (by norm_num)
  have E:∀ᶠ z in 𝓝 p,∀ a:Fin 1→OrbitSlot,T' z a=
      CoordinateTensor.lowerTensorPull (fun k b=>jac z k b) (T (Ψ z)) a:=by
    filter_upwards [C.domain_open.mem_nhds hp,
      (C.map_smooth.contDiffAt (C.domain_open.mem_nhds hp)).continuousAt.tendsto.eventually
        (hf.eventually (by norm_num))] with z hz hs a
    unfold CoordinateTensor.lowerTensorPull
    rw [sum_arrow_one]
    simp only [CoordinateTensor.lowerWeight,Fin.prod_univ_one,T',T]
    exact C.transverse_first_pullback hz (hs.differentiableAt (by norm_num)) _
  have H:=CoordinateTensor.coordinateCovariantLower_pullback_c2 planarBasis transverseCoordinateProj
    transverseCoordinate_frame C.domain_open (isOpen_univ.prod isOpen_Ioo)
    (C.map_smooth.of_le (by simp)) C.image
    (fun i j=>(C.native_metric_smooth i j).differentiableOn (by norm_num)) C.native_metric_symm
    C.metric_pullback hp (C.metric_det p hp).ne' (C.native_metric_det p hp).ne'
    diff E i (fun _:Fin 1=>j)
  unfold CoordinateTensor.coordinateCovariantLower at H
  simp only [Fin.sum_univ_one,Function.update_self,CoordinateTensor.lowerWeight,Fin.prod_univ_one,T',T] at H
  rw [sum_arrow_one] at H
  change splitCoordinateHess g (f∘Ψ) p i j=
    ∑ b:OrbitSlot,jac p b j*∑ a:OrbitSlot,jac p a i*splitCoordinateHess G f (Ψ p) a b at H
  rw [H]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring

theorem transverse_trace_pullback {f:OrbitPlane→ℝ}{p:OrbitPlane}(hp:p∈O)
    (hf:ContDiffAt ℝ 2 f (Ψ p)):
    splitCoordinateTrace g (f∘Ψ) p=splitCoordinateTrace G f (Ψ p):=by
  unfold splitCoordinateTrace
  have H:Matrix.of (fun i j=>splitCoordinateHess g (f∘Ψ) p i j)=
      (jac p).transpose*Matrix.of (fun i j=>splitCoordinateHess G f (Ψ p) i j)*jac p:=by
    ext i j
    rw [Matrix.of_apply,Coordinate.pullback_entry]
    exact C.transverse_hess_pullback hp hf i j
  rw [H,C.metric_pullback p hp]
  exact trace_congruence _ _ _ (C.jacobian_det p hp)

theorem transverse_dot_pullback {f h:OrbitPlane→ℝ}{p:OrbitPlane}(hp:p∈O)
    (hf:DifferentiableAt ℝ f (Ψ p))(hh:DifferentiableAt ℝ h (Ψ p)):
    splitCoordinateDot g (f∘Ψ) (h∘Ψ) p=splitCoordinateDot G f h (Ψ p):=by
  unfold splitCoordinateDot
  have H:Matrix.of (fun i j=>orbitD i (f∘Ψ) p*orbitD j (h∘Ψ) p)=
      (jac p).transpose*Matrix.of (fun i j=>orbitD i f (Ψ p)*orbitD j h (Ψ p))*jac p:=by
    ext i j
    rw [Matrix.of_apply,Coordinate.pullback_entry,C.transverse_first_pullback hp hf,
      C.transverse_first_pullback hp hh,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _=>?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _=>?_
    simp only [Matrix.of_apply]
    ring
  rw [H,C.metric_pullback p hp]
  exact trace_congruence _ _ _ (C.jacobian_det p hp)

end ActualTranslatedCylinderMinimumMeridian.TransverseSplitChartData
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
