/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingFrameDerivative5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeScalarDivergence5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

def nativeFrameMetric5 (g B : Sym2Field5) (x : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  (B x).transpose*g x*B x

lemma nativeFrameInverse_congruence5 (M B : Matrix (Fin 5) (Fin 5) ℝ)
    (hM : M.det≠0) (hB : B.det≠0) :
    B*(B.transpose*M*B)⁻¹*B.transpose=M⁻¹ := by
  let G:=B.transpose*M*B
  have hd : G.det≠0 := by
    unfold G
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hB hM) hB
  have hBt : (B.transpose).det≠0 := by simpa using hB
  have he : G*(B⁻¹*M⁻¹*(B.transpose)⁻¹)=1 := by
    unfold G
    calc
      _ = (B.transpose*M*(B*B⁻¹))*M⁻¹*(B.transpose)⁻¹ := by noncomm_ring
      _ = B.transpose*(M*M⁻¹)*(B.transpose)⁻¹ := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),Matrix.mul_one,Matrix.mul_assoc B.transpose M M⁻¹]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),Matrix.mul_one,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hBt)]
  have h := congrArg (fun K=>G⁻¹*K) he
  rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mul,Matrix.mul_one] at h
  change B*G⁻¹*B.transpose=_
  rw [←h]
  calc
    _ = (B*B⁻¹)*M⁻¹*((B.transpose)⁻¹*B.transpose) := by noncomm_ring
    _ = _ := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hBt),Matrix.one_mul,Matrix.mul_one]

lemma frame_contraction5 (N B X : Matrix (Fin 5) (Fin 5) ℝ) :
    (∑ i : Fin 5,∑ j : Fin 5,N i j*(∑ a : Fin 5,∑ b : Fin 5,B a i*B b j*X a b))=
      ∑ a : Fin 5,∑ b : Fin 5,(B*N*B.transpose) a b*X a b := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : Fin 5,∑ a : Fin 5,∑ b : Fin 5,∑ i : Fin 5,N i j*(B a i*B b j*X a b) := by
      refine Finset.sum_congr rfl fun j _=>?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _=>?_
      exact Finset.sum_comm
    _ = ∑ a : Fin 5,∑ b : Fin 5,∑ j : Fin 5,∑ i : Fin 5,N i j*(B a i*B b j*X a b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _=>?_
      exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>
      Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun i _=>by ring

lemma frameConnection_intertwines5 {g B : Sym2Field5} {x : Vec5} (hd : (B x).det≠0)
    (i k j : Fin 5) :
    (∑ s : Fin 5,B x k s*movingFrameConnection5 g B x i s j)=
      ∑ a : Fin 5,B x a i*nativeFrameCovDeriv5 g B x a k j := by
  have h : B x*movingFrameConnection5 g B x i=∑ a : Fin 5,B x a i • nativeFrameCovDeriv5 g B x a := by
    unfold movingFrameConnection5
    rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mul]
  exact congrFun (congrFun h k) j

/-- Actual scalar Hessian in the moving frame. Its connection
subtraction is derived from the true Levi-Civita connection rather
than treating the boosted basis as coordinate vectors. -/
lemma nativeMovingScalarHessian5 {U : Set Vec5} (hu : IsOpen U) (g : Sym2Field5)
    {B : Sym2Field5} {f : Vec5→ℝ}
    (hB : ∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) U) (hd : ∀ z∈U,(B z).det≠0)
    (hf : ContDiffOn ℝ ∞ f U) {x : Vec5} (hx : x∈U) (i j : Fin 5) :
    frameDirectional5 B (fun z=>frameDirectional5 B f z j) x i-
      ∑ s : Fin 5,movingFrameConnection5 g B x i s j*frameDirectional5 B f x s=
      ∑ a : Fin 5,∑ b : Fin 5,B x a i*B x b j*
        (pderiv5 a (pderiv5 b f) x-∑ k : Fin 5,christoffel5 g x k a b*pderiv5 k f x) := by
  have hDiff (a b : Fin 5) := ((hB a b).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hdf (b : Fin 5) := ((contDiffOn_pderiv5_of_isOpen hu hf b).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have he (a : Fin 5) : pderiv5 a (fun z=>frameDirectional5 B f z j) x=
      ∑ b : Fin 5,(pderiv5 a (fun z=>B z b j) x*pderiv5 b f x+B x b j*pderiv5 a (pderiv5 b f) x) := by
    unfold frameDirectional5
    rw [pderiv5_sum univ (fun b _=>(hDiff b j).fun_mul (hdf b))]
    simp_rw [pderiv5_mul (hDiff _ j) (hdf _)]
  have hc : (∑ s : Fin 5,movingFrameConnection5 g B x i s j*frameDirectional5 B f x s)=
      ∑ k : Fin 5,(∑ a : Fin 5,B x a i*nativeFrameCovDeriv5 g B x a k j)*pderiv5 k f x := by
    unfold frameDirectional5
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _=>?_
    have he:=frameConnection_intertwines5 (g:=g) (hd x hx) i k j
    calc
      _ = (∑ s : Fin 5,B x k s*movingFrameConnection5 g B x i s j)*pderiv5 k f x := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _=>by ring
      _ = _ := by rw [he,Finset.sum_mul]
  rw [hc]
  change (∑ a : Fin 5,B x a i*pderiv5 a (fun z=>frameDirectional5 B f z j) x)-_=_
  simp_rw [he,nativeFrameCovDeriv5,Finset.mul_sum,Finset.sum_mul,mul_add,mul_sub,add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have h₁ : (∑ a : Fin 5,∑ b : Fin 5,B x a i*(pderiv5 a (fun z=>B z b j) x*pderiv5 b f x))=
      ∑ b : Fin 5,∑ a : Fin 5,B x a i*pderiv5 a (fun z=>B z b j) x*pderiv5 b f x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _=>Finset.sum_congr rfl fun a _=>by ring
  have h₂ : (∑ k : Fin 5,∑ a : Fin 5,∑ b : Fin 5,B x a i*(christoffel5 g x k a b*B x b j)*pderiv5 k f x)=
      ∑ a : Fin 5,∑ b : Fin 5,∑ k : Fin 5,B x a i*B x b j*(christoffel5 g x k a b*pderiv5 k f x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _=>?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _=>Finset.sum_congr rfl fun k _=>by ring
  rw [h₁]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [h₂]
  have h3 : (∑ a : Fin 5,∑ b : Fin 5,B x a i*(B x b j*pderiv5 a (pderiv5 b f) x))=
      ∑ a : Fin 5,∑ b : Fin 5,B x a i*B x b j*pderiv5 a (pderiv5 b f) x :=
    Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring
  rw [h3]
  ring

/-- Contraction of the actual noncoordinate scalar Hessian is
precisely the native scalar wave. -/
theorem nativeMovingScalarWave_eq5 {U : Set Vec5} (hu : IsOpen U) (g : Sym2Field5)
    {B : Sym2Field5} {f : Vec5→ℝ}
    (hB : ∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) U) (hd : ∀ z∈U,(B z).det≠0)
    (hf : ContDiffOn ℝ ∞ f U) {x : Vec5} (hx : x∈U) (hg : (g x).det≠0) :
    (∑ i : Fin 5,∑ j : Fin 5,(nativeFrameMetric5 g B x)⁻¹ i j*
      (frameDirectional5 B (fun z=>frameDirectional5 B f z j) x i-
        ∑ s : Fin 5,movingFrameConnection5 g B x i s j*frameDirectional5 B f x s))=
      nativeScalarWave5 g f x := by
  simp_rw [nativeMovingScalarHessian5 hu g hB hd hf hx]
  rw [frame_contraction5 (nativeFrameMetric5 g B x)⁻¹ (B x) (fun a b=>pderiv5 a (pderiv5 b f) x-∑ k,christoffel5 g x k a b*pderiv5 k f x)]
  unfold nativeFrameMetric5 nativeScalarWave5
  rw [nativeFrameInverse_congruence5 _ _ hg (hd x hx)]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
