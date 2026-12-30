/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKTransportPhysical5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostTensorBounds5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeRayJacobian5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive

def nativeRadialTensor5 (S : CompactT2HorizonShell3) (x : Vec5) : IKTensor5 0 :=
  fun k _ => S.radialDir5 x k

def nativeRadialDerivTensor5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec5) : IKTensor5 1 :=
  fun k i => covDerivVec10_5 g S.radialDir5 x (i 0) k

def nativeRadialDeriv2Tensor5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec5) : IKTensor5 2 :=
  fun k i => covDeriv2Vec10_5 g S.radialDir5 x (i 0) (i 1) k

theorem nativeRadialDerivTensor_eq5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x : Vec5) (k : Fin 5) (i : Fin 1 → Fin 5) :
    nativeTensorDerivative5 g (nativeRadialTensor5 S) x k i = nativeRadialDerivTensor5 S g x k i := by
  unfold nativeTensorDerivative5 coordinateCovariant covariantSlot nativeRadialTensor5
    nativeRadialDerivTensor5 covDerivVec10_5 Coordinate.covariant christoffel5
  rw [Fin.sum_univ_zero,sub_zero]
  rfl

theorem nativeRadialDeriv2Tensor_eq5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x : Vec5) (k : Fin 5) (i : Fin 2 → Fin 5) :
    nativeTensorDerivative5 g (nativeRadialDerivTensor5 S g) x k i = nativeRadialDeriv2Tensor5 S g x k i := by
  unfold nativeTensorDerivative5 coordinateCovariant covariantSlot nativeRadialDerivTensor5
    nativeRadialDeriv2Tensor5 covDeriv2Vec10_5 covDeriv11_5
  rw [Fin.sum_univ_one]
  simp [Fin.tail,Function.update,pderiv5,christoffel5]
  rw [show pderiv5 = Coordinate.partialAlong basisVec5 from rfl]

/-- The true normal dilation sends the physical gradient direction
to h times itself. The directional Hessian term vanishes by the
existing exact normal-ray geometry. -/
theorem nativeDilation4_push_radial5 (S : CompactT2HorizonShell3) {h : ℝ}
    (hh : |h|≤1) {X : Vec4} (hx : X∈S.U_shell) :
    fderiv ℝ (nativeDilation4 S h) X (S.gradR4 X) =
      h • S.gradR4 (nativeDilation4 S h X) := by
  have hr := ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hν := ((S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hd := (hasFDerivAt_id X).add ((hr.const_mul (h-1)).smul hν)
  change HasFDerivAt (nativeDilation4 S h) _ X at hd
  rw [hd.fderiv,nativeDilation4_normal S hh hx]
  simp only [_root_.add_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply,smul_eq_mul,radialGradient_dot,gradR4_normal_deriv5 S hx,
    S.inner_gradR4_self hx,mul_one,smul_zero]
  module

theorem nativeDilation5_push_radial5 (S : CompactT2HorizonShell3) {h : ℝ}
    (hh : |h|≤1) {x : Vec5} (hx : x∈S.collarDomain5) :
    fderiv ℝ (nativeBoostDilation5 S h) x (S.radialDir5 x) =
      h • S.radialDir5 (nativeBoostDilation5 S h x) := by
  rw [nativeBoostDilation5_deriv S h hx]
  unfold CompactT2HorizonShell3.radialDir5
  rw [embed4_5_zero,zero_div,proj4_embed4_5,nativeDilation4_push_radial5 S hh hx]
  unfold nativeBoostDilation5
  rw [proj4_embed4_5]
  ext i
  fin_cases i <;> simp [embed4_5,mkVec5]

private theorem nativeRadialDeriv_smooth5 (S : CompactT2HorizonShell3) {g : Sym2Field5}
    (hg : ∀ a b, ContDiffOn ℝ ∞ (fun x=>g x a b) S.collarDomain5)
    (hd : ∀ x∈S.collarDomain5,(g x).det≠0) (k : Fin 5) (i : Fin 1 → Fin 5) :
    ContDiffOn ℝ ∞ (fun x=>nativeRadialDerivTensor5 S g x k i) S.collarDomain5 := by
  unfold nativeRadialDerivTensor5 covDerivVec10_5 Coordinate.covariant
  exact (contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5 (contDiffOn_radialDir5_coord S k) (i 0)).add
    (ContDiffOn.sum fun l _=>(contDiffOn_christoffel5 S.isOpen_collarDomain5 hg hd k (i 0) l).mul
      (contDiffOn_radialDir5_coord S l))

/-- True pushforward of the radial vector and its two covariant
derivatives with the same constant c. This includes negative dilation,
and the co-rotating stationary chart (c = 1). -/
theorem nativeRadialTensor_intertwines5
    (S : CompactT2HorizonShell3) {g : Sym2Field5} {F : Vec5 → Vec5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    (hf : ContDiffOn ℝ ∞ F S.collarDomain5)
    (hm : MapsTo F S.collarDomain5 S.collarDomain5)
    (hG : ∀ a b,ContDiffOn ℝ ∞ (fun z=>pullbackSym2_5 F g z a b) S.collarDomain5)
    (hdG : ∀ z∈S.collarDomain5,(pullbackSym2_5 F g z).det≠0)
    (c : ℝ) (hpush : ∀ z∈S.collarDomain5, fderiv ℝ F z (S.radialDir5 z)=c • S.radialDir5 (F z))
    {x : Vec5} (hx : x∈S.collarDomain5) :
    let G:=pullbackSym2_5 F g
    let J:=fun a b=>jacobianMat5 F x a b
    (∀ k i,vectorPush J (nativeRadialTensor5 S x) k i =
      lowerPull J (fun s j=>c*nativeRadialTensor5 S (F x) s j) k i) ∧
    (∀ k i,vectorPush J (nativeRadialDerivTensor5 S G x) k i =
      lowerPull J (fun s j=>c*nativeRadialDerivTensor5 S g (F x) s j) k i) ∧
    (∀ k i,vectorPush J (nativeRadialDeriv2Tensor5 S G x) k i =
      lowerPull J (fun s j=>c*nativeRadialDeriv2Tensor5 S g (F x) s j) k i) := by
  intro G J
  have hu:=S.isOpen_collarDomain5
  have hdg : ∀ y∈S.collarDomain5,(g y).det≠0 := fun y hy=>(hg.lorentzian y hy).det_neg.ne
  have hs : ∀ y∈S.collarDomain5,(g y).IsSymm := fun y hy=>(hg.lorentzian y hy).isSymm
  have h0 (z : Vec5) (hz : z∈S.collarDomain5) (k : Fin 5) (i : Fin 0→Fin 5) :
      vectorPush (fun a b=>jacobianMat5 F z a b) (nativeRadialTensor5 S z) k i =
        lowerPull (fun a b=>jacobianMat5 F z a b) (fun s j=>c*nativeRadialTensor5 S (F z) s j) k i := by
    have he := congrFun (jacobianMat5_mulVec_deriv
      ((hf.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)) (S.radialDir5 z)) k
    rw [hpush z hz] at he
    unfold vectorPush lowerPull lowerWeight nativeRadialTensor5
    simp only [Fin.prod_univ_zero,one_mul,Finset.sum_const,Finset.card_univ,
      Fintype.card_fun,Fintype.card_fin,pow_zero,one_nsmul]
    simpa only [Matrix.mulVec,dotProduct,PiLp.smul_apply,smul_eq_mul] using he
  have hLs (k : Fin 5) (i : Fin 0→Fin 5) :
      ContDiffOn ℝ ∞ (fun z=>nativeRadialTensor5 S z k i) S.collarDomain5 :=
    contDiffOn_radialDir5_coord S k
  have hEq (z : Vec5) (hz : z∈S.collarDomain5) (k : Fin 5) (i : Fin 1→Fin 5) :
      vectorPush (fun a b=>jacobianMat5 F z a b) (nativeRadialDerivTensor5 S G z) k i =
        lowerPull (fun a b=>jacobianMat5 F z a b) (fun s j=>c*nativeRadialDerivTensor5 S g (F z) s j) k i := by
    have he := nativeTensorDerivative_pullback5 hu hu hf hm hg.smooth hs hdG hdg hLs
      (fun k i=>contDiffOn_const.mul (hLs k i)) h0 hz k i
    have h1 : nativeTensorDerivative5 G (nativeRadialTensor5 S) = nativeRadialDerivTensor5 S G := by
      funext z a i
      exact nativeRadialDerivTensor_eq5 S G z a i
    have h2 : nativeTensorDerivative5 g (fun z s j=>c*nativeRadialTensor5 S z s j) (F z) =
        fun s j=>c*nativeRadialDerivTensor5 S g (F z) s j := by
      funext s j
      rw [nativeIKTensorDerivative_mulScalar5 g (fun _=>c) _ _
        (differentiableAt_const c)
        (fun k i=>((hLs k i).contDiffAt (hu.mem_nhds (hm hz))).differentiableAt (by simp)),
        pderiv5_const,zero_mul,zero_add,nativeRadialDerivTensor_eq5]
    rw [h1,h2] at he
    exact he
  have hEq2 (k : Fin 5) (i : Fin 2→Fin 5) :
      vectorPush J (nativeRadialDeriv2Tensor5 S G x) k i =
        lowerPull J (fun s j=>c*nativeRadialDeriv2Tensor5 S g (F x) s j) k i := by
    have hdLs := nativeRadialDeriv_smooth5 S hg.smooth hdg
    have he := nativeTensorDerivative_pullback5 hu hu hf hm hg.smooth hs hdG hdg
      (nativeRadialDeriv_smooth5 S hG hdG) (fun k i=>contDiffOn_const.mul (hdLs k i)) hEq hx k i
    have h1 : nativeTensorDerivative5 G (nativeRadialDerivTensor5 S G) = nativeRadialDeriv2Tensor5 S G := by
      funext z a i
      exact nativeRadialDeriv2Tensor_eq5 S G z a i
    have h2 : nativeTensorDerivative5 g (fun z s j=>c*nativeRadialDerivTensor5 S g z s j) (F x) =
        fun s j=>c*nativeRadialDeriv2Tensor5 S g (F x) s j := by
      funext s j
      rw [nativeIKTensorDerivative_mulScalar5 g (fun _=>c) _ _
        (differentiableAt_const c)
        (fun k i=>((hdLs k i).contDiffAt (hu.mem_nhds (hm hx))).differentiableAt (by simp)),
        pderiv5_const,zero_mul,zero_add,nativeRadialDeriv2Tensor_eq5]
    rw [h1,h2] at he
    exact he
  exact ⟨h0 x hx,hEq x hx,hEq2⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
