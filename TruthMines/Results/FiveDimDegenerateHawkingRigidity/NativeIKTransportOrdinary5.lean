/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKRadialStationary5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingWaveLowerOrder5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKFrameWaveBound5

@[expose] public noncomputable section

open Finset Matrix Set
open scoped ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive IKTransportExpr5

/-- Components of the actual vector rL in the moving frame. -/
def nativeIKMovingDirection5 (F : Sym2Field5) (L : VecField5) (r : Vec5→ℝ) (x : Vec5) : Fin 5→ℝ :=
  (F x)⁻¹ *ᵥ (fun a=>r x*L x a)

private theorem nativeIKMovingDirection_coord5
    (F : Sym2Field5) (L : VecField5) (r : Vec5→ℝ) (x : Vec5)
    (hF : (F x).det≠0) (a : Fin 5) :
    (∑ b : Fin 5,nativeIKMovingDirection5 F L r x b*F x a b)=r x*L x a := by
  have he : F x *ᵥ nativeIKMovingDirection5 F L r x=(fun a=>r x*L x a) := by
    unfold nativeIKMovingDirection5
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF),Matrix.one_mulVec]
  have ha := congrFun he a
  simpa [Matrix.mulVec,dotProduct,mul_comm] using ha

private theorem nativeIKMovingDirection_sum5
    (F : Sym2Field5) (L : VecField5) (r : Vec5→ℝ) (x : Vec5)
    (hF : (F x).det≠0) (f : Fin 5→ℝ) :
    (∑ b : Fin 5,nativeIKMovingDirection5 F L r x b*(∑ a : Fin 5,F x a b*f a)) =
      ∑ a : Fin 5,(r x*L x a)*f a := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _=>?_
  rw [←nativeIKMovingDirection_coord5 F L r x hF a,Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _=>by ring

/-- The literal direction component agrees with the weighted L tag
of the actual IK data in the same frame. -/
theorem nativeIKMovingDirection_eq_data5 (F : Sym2Field5) (g : Sym2Field5)
    (Z L : VecField5) (A : Sym2Field5) (r : Vec5→ℝ) (x : Vec5) (a : Fin 5) :
    nativeIKMovingDirection5 F L r x a =
      scaleIKTransportData5 (r x) (transformIKTransportData5 (F x)
        (nativeIKTransportData5 g Z L A x)) .L a ![] := by
  unfold nativeIKMovingDirection5 scaleIKTransportData5 transformIKTransportData5
    nativeIKTransportData5 ikTransportFieldWeight5 frameTensor mixedPull vectorPush lowerPull lowerWeight
  simp only [Fin.prod_univ_zero,one_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fun,Fintype.card_fin,pow_zero,one_nsmul,pow_one,Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _=>by ring

/-- Exact moving-frame conversion of the true covariant derivative
along rL to the ordinary coordinate derivative of the actual frame
components plus all Levi-Civita slot actions. -/
theorem nativeIKMovingTransport_eq5 {n : ℕ} {U : Set Vec5}
    (hu : IsOpen U) (g : Sym2Field5) {F : Sym2Field5} (L : VecField5)
    (r : Vec5→ℝ) {T : Vec5→IKTensor5 n}
    (hF : ∀ a b,ContDiffOn ℝ ∞ (fun z=>F z a b) U)
    (hdF : ∀ z∈U,(F z).det≠0)
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) U)
    {x : Vec5} (hx : x∈U) (k : Fin 5) (i : Fin n→Fin 5) :
    frameTensor (F x) (fun s j=>r x*nativeIKTransportDerivative5 g L x n T s j) k i =
      r x*nativeIKRadialRate5 L (fun z=>frameTensor (F z) (T z) k i) x +
      ∑ a : Fin 5,nativeIKMovingDirection5 F L r x a*
        frameSlotAction5 (movingFrameConnection5 g F x a) (frameTensor (F x) (T x)) k i := by
  let t:=fun z=>frameTensor (F z) (T z)
  have h1 :
      (∑ b : Fin 5,nativeIKMovingDirection5 F L r x b*
        movingFrameCovDerivative5 g F t x k (Fin.cons b i)) =
      frameTensor (F x) (fun s j=>r x*nativeIKTransportDerivative5 g L x n T s j) k i := by
    simp only [t,movingFrameCovDerivative_eq5 hu g hF hdF hT hx,frameTensor_cons5]
    rw [nativeIKMovingDirection_sum5 F L r x (hdF x hx)]
    rw [frameTensor_const_mul5]
    unfold nativeIKTransportDerivative5
    rw [frameTensor_weighted_sum5,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _=>by ring
  rw [←h1]
  simp only [movingFrameCovDerivative_cons5,mul_add,Finset.sum_add_distrib]
  unfold frameDirectional5
  rw [nativeIKMovingDirection_sum5 F L r x (hdF x hx)]
  unfold nativeIKRadialRate5
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _=>by ring

/-- Ordinary transported frame field for the six physically weighted
IK unknowns. No moving-frame derivative of the basis is discarded. -/
def nativeIKFrameUnknown5 {n : ℕ} (q : IKTransportEquation5 n)
    (g : Sym2Field5) (Z L : VecField5) (A F : Sym2Field5) (r : Vec5→ℝ)
    (x : Vec5) : IKTensor5 n :=
  frameTensor (F x) (scaleIKTransportData5 (r x) (nativeIKTransportData5 g Z L A x) q.tag)

def nativeIKOrdinaryDerivative5 {n : ℕ} (q : IKTransportEquation5 n)
    (g : Sym2Field5) (Z L : VecField5) (A F : Sym2Field5) (r : Vec5→ℝ)
    (x : Vec5) : IKTensor5 n :=
  fun k i=>r x*nativeIKRadialRate5 L (fun z=>nativeIKFrameUnknown5 q g Z L A F r z k i) x

/-- The precise ordinary transport RHS, including the whole connection
slot action from the genuine covariant transport equation. -/
def ikTransportOrdinaryRHS5 {n : ℕ} (q : IKTransportEquation5 n)
    (d : IKTransportData5) (rate : ℝ) (C : Fin 5→Matrix (Fin 5) (Fin 5) ℝ) : IKTensor5 n :=
  fun k i=>eval d (q.rhs rate) k i -
    ∑ a : Fin 5,d .L a ![] * frameSlotAction5 (C a) (d q.tag) k i

theorem nativeIKFrameUnknown_eq_data5 {n : ℕ} (q : IKTransportEquation5 n)
    (g : Sym2Field5) (Z L : VecField5) (A F : Sym2Field5) (r : Vec5→ℝ)
    (x : Vec5) (k : Fin 5) (i : Fin n→Fin 5) :
    nativeIKFrameUnknown5 q g Z L A F r x k i =
      scaleIKTransportData5 (r x) (transformIKTransportData5 (F x)
        (nativeIKTransportData5 g Z L A x)) q.tag k i := by
  unfold nativeIKFrameUnknown5
  change frameTensor (F x) (fun s j=>(r x)^(ikTransportFieldWeight5 q.tag) *
    nativeIKTransportData5 g Z L A x q.tag s j) k i=_
  rw [frameTensor_const_mul5]
  rfl

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
