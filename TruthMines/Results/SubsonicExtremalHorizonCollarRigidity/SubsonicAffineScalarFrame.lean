/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFrameMetricKoszul
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicScalarWavePullback

/-!
# Scalar wave in a genuinely non-coordinate finite frame

For any actual smooth frame, the covariant scalar Hessian uses
the full moving connection, including the derivative of its
basis. Contracting with the inverse frame Gram recovers the
ordinary scalar wave. The result applies in particular to the
calibrated scaled frame.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

lemma affineScalarHessian_frame {U:Set E} (hU:IsOpen U) (g:MetricField)
    {B:MetricField} {f:E→ℝ} (hB:∀ i j,ContDiffOn ℝ ∞ (fun y=>B y i j) U)
    (hdB:∀ z∈U,(B z).det≠0) (hf:ContDiffOn ℝ ∞ f U) {z:E} (hz:z∈U) (i j:I) :
    cylDirection (frameColumn B i) (cylDirection (frameColumn B j) f) z-
      ∑ s:I,directionalMovingConnection g B i z s j*cylDirection (frameColumn B s) f z=
      ∑ a:I,∑ b:I,B z a i*B z b j*chartScalarHessian g f z a b := by
  let C:=directionalMovingConnection g B
  let E0:=frameColumn B
  have hD (a:I):D a (cylDirection (E0 j) f) z=
      ∑ b:I,(D a (fun y=>B y b j) z*D b f z+B z b j*D a (D b f) z) := by
    change D a (fun y=>∑ b:I,B y b j*D b f y) z=_
    rw [show D a (fun y=>∑ b:I,B y b j*D b f y) z=
      ∑ b:I,D a (fun y=>B y b j*D b f y) z from
      Coordinate.partialAlong_sum e univ
        (f:=fun b y=>B y b j*D b f y)
        (fun b _=>(((hB b j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).fun_mul
          (((D_smooth hU hf b).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))) a]
    exact Finset.sum_congr rfl fun b _=>Coordinate.partialAlong_mul e
      (((hB b j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
      (((D_smooth hU hf b).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) a
  have hC:=connectionAlong_gauge (Γ:=coordinateLCMatrix g) (F:=B)
    (X:=E0 i) (hdB z hz)
  change B z*C i z=matrixDirection (E0 i) B z+
    connectionAlong (coordinateLCMatrix g) (E0 i) z*B z at hC
  have hc(k:I):
      (∑ s:I,B z k s*C i z s j)=
        ∑ a:I,B z a i*(D a (fun y=>B y k j) z+
          ∑ b:I,Coordinate.christoffel D g z k a b*B z b j) := by
    have he:=congrFun (congrFun hC k) j
    change (∑ s:I,B z k s*C i z s j)=
      (∑ a:I,B z a i*D a (fun y=>B y k j) z)+
        ∑ b:I,(∑ a:I,B z a i*Coordinate.christoffel D g z k a b)*B z b j at he
    rw [he]
    simp only [Finset.mul_sum,Finset.sum_mul,mul_add,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring
  have hsub :
      (∑ s:I,C i z s j*cylDirection (E0 s) f z)=
      ∑ k:I,(∑ a:I,B z a i*(D a (fun y=>B y k j) z+
          ∑ b:I,Coordinate.christoffel D g z k a b*B z b j))*D k f z := by
    change (∑ s:I,C i z s j*∑ k:I,B z k s*D k f z)=_
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _=>by
      calc
        _=(∑ s:I,B z k s*C i z s j)*D k f z:=by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _=>by ring
        _=_:=by rw [hc];simp only [Finset.sum_mul]
  change (∑ a:I,B z a i*D a (cylDirection (E0 j) f) z)-
    (∑ s:I,C i z s j*cylDirection (E0 s) f z)=_
  rw [hsub]
  simp only [hD,chartScalarHessian,Finset.mul_sum,Finset.sum_mul,mul_add,mul_sub,
    add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have h1:(∑ a:I,∑ b:I,B z a i*(D a (fun y=>B y b j) z*D b f z))=
      ∑ b:I,∑ a:I,B z a i*D a (fun y=>B y b j) z*D b f z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _=>Finset.sum_congr rfl fun a _=>by ring
  have h2:(∑ k:I,∑ a:I,∑ b:I,B z a i*(Coordinate.christoffel D g z k a b*B z b j)*D k f z)=
      ∑ a:I,∑ b:I,∑ k:I,B z a i*B z b j*(Coordinate.christoffel D g z k a b*D k f z) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _=>?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _=>Finset.sum_congr rfl fun k _=>by ring
  rw [h1]
  rw [h2]
  have h3:(∑ a:I,∑ b:I,B z a i*(B z b j*D a (D b f) z))=
      ∑ a:I,∑ b:I,B z a i*B z b j*D a (D b f) z :=
    Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring
  rw [h3]
  ring

theorem coordinateScalarWave_frame {U:Set E} (hU:IsOpen U) (g:MetricField)
    {B:MetricField} {f:E→ℝ} (hB:∀ i j,ContDiffOn ℝ ∞ (fun y=>B y i j) U)
    (hdg:∀ z∈U,(g z).det≠0) (hdB:∀ z∈U,(B z).det≠0)
    (hf:ContDiffOn ℝ ∞ f U) {z:E} (hz:z∈U) :
    coordinateScalarWave g f z=
      ∑ a:I,∑ b:I,(movingGram g B z)⁻¹ a b*
        (cylDirection (frameColumn B a) (cylDirection (frameColumn B b) f) z-
          ∑ s:I,directionalMovingConnection g B a z s b*cylDirection (frameColumn B s) f z) := by
  simp_rw [affineScalarHessian_frame hU g hB hdB hf hz]
  let H:Matrix I I ℝ:=fun a b=>chartScalarHessian g f z a b
  change (∑ a:I,∑ b:I,(g z)⁻¹ a b*H a b)=
    ∑ a:I,∑ b:I,(movingGram g B z)⁻¹ a b*
      (∑ p:I,∑ q:I,B z p a*B z q b*H p q)
  rw [frame_contraction5,show B z*(movingGram g B z)⁻¹*(B z)ᵀ=(g z)⁻¹ from
    nativeFrameInverse_congruence5 _ _ (hdg z hz) (hdB z hz)]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

