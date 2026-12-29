/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo.BalancedEndpoint
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-!
# Exact endpoint commutator corner traces

Left and right shifts give different mixed-sign triples. The identities
are proved by actual unitary re-basing and group-word normalization,
not by sampling configurations in a finite box.
-/

@[expose] public noncomputable section
open scoped Matrix BigOperators
open Matrix TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DStationaryGap

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo

local notation "qInner" => quatMatInner

private theorem sun_inverse_matrix (g : SUN 2) : (g⁻¹).1 = (g.1)ᴴ := by
  change (star g).1 = (g.1)ᴴ
  simp [Matrix.star_eq_conjTranspose]

private theorem sun_adjoint_matrix (g : SUN 2) : (g.1)ᴴ = (g⁻¹).1 :=
  (sun_inverse_matrix g).symm

def cornerTrace (U : LinkField (SUN 2)) (x : SiteZ4) (a b c : SignedDir) : ℝ :=
  (((signedPlaquetteSUN U x a b).1-1)*((signedPlaquetteSUN U x b c).1-1)*
    ((signedPlaquetteSUN U x c a).1-1)).trace.re/2

/-- Local left-left commutator on positive-direction endpoint curvature. -/
def endpointLeftCurvatureCommutator (U : LinkField (SUN 2)) (i j k : Fin 4) : EndpointField :=
  endpointLeft U j (endpointLeftAdj U k (endpointCurvature U i k)) -
    endpointLeftAdj U k (endpointLeft U j (endpointCurvature U i k))

/-- Local right-right commutator on positive-direction endpoint curvature. -/
def endpointRightCurvatureCommutator (U : LinkField (SUN 2)) (i j k : Fin 4) : EndpointField :=
  endpointRight U (endpointUnit i) j (endpointRightAdj U (endpointUnit i) k (endpointCurvature U i k)) -
    endpointRightAdj U (endpointUnit i+endpointUnit j) k
      (endpointRight U (endpointUnit i+endpointUnit k) j (endpointCurvature U i k))

theorem endpoint_curvature_commutator_split (U : LinkField (SUN 2)) (i j k : Fin 4) :
    endpointCurvatureCommutator U i j k =
      endpointLeftCurvatureCommutator U i j k+endpointRightCurvatureCommutator U i j k := by
  let F := endpointCurvature U i k
  have hLR := endpoint_left_rightAdj_comm U (endpointUnit i) j k F
  have hRL := endpoint_right_leftAdj_comm U (endpointUnit i+endpointUnit k) j k F
  rw [add_sub_cancel_right] at hRL
  funext x
  have ha := congrFun hLR x
  have hb := congrFun hRL x
  simp only [endpointLeft,endpointRight,endpointLeftAdj,endpointRightAdj] at ha hb
  simp only [endpointCurvatureCommutator,endpointCurvatureDerivative,endpointDivergenceTerm,
    endpointDifference,endpointDifferenceAdj,endpointLeftCurvatureCommutator,
    endpointRightCurvatureCommutator,endpointLeft,endpointRight,endpointLeftAdj,endpointRightAdj,
    Pi.add_apply,Pi.sub_apply,Matrix.sub_mul,Matrix.mul_sub]
  rw [ha,hb]
  abel

/-- The exact matrix re-basing computation for the left endpoint. -/
private theorem leftCornerAlgebra (A B C Ab Ac Ba Bc Cb Ca : SUN 2) :
    qInner ((Ab*Ba⁻¹).1-(B⁻¹*A).1)
      (((B⁻¹*C).1-(Cb*Bc⁻¹).1)*((Ac*Ca⁻¹).1-(C⁻¹*A).1)) =
        -((((A*Ba*Ab⁻¹*B⁻¹).1-1)*((B*Cb*Bc⁻¹*C⁻¹).1-1)*
          ((C*Ac*Ca⁻¹*A⁻¹).1-1)).trace.re/2) := by
  let P := A*Ba*Ab⁻¹*B⁻¹
  let Q := B*Cb*Bc⁻¹*C⁻¹
  let R := C*Ac*Ca⁻¹*A⁻¹
  let F := (Ab*Ba⁻¹).1-(B⁻¹*A).1
  let G := (B⁻¹*C).1-(Cb*Bc⁻¹).1
  let H := (Ac*Ca⁻¹).1-(C⁻¹*A).1
  have hF : B.1*F*(A⁻¹).1 = (P⁻¹).1-1 := by
    simp only [F,Matrix.mul_sub,Matrix.sub_mul,← Submonoid.coe_mul]
    have h1 : B*(Ab*Ba⁻¹)*A⁻¹=P⁻¹ := by dsimp [P]; group
    have h2 : B*(B⁻¹*A)*A⁻¹=1 := by group
    rw [h1,h2]; rfl
  have hG : B.1*G*(C⁻¹).1 = 1-Q.1 := by
    simp only [G,Matrix.mul_sub,Matrix.sub_mul,← Submonoid.coe_mul]
    have h1 : B*(B⁻¹*C)*C⁻¹=1 := by group
    have h2 : B*(Cb*Bc⁻¹)*C⁻¹=Q := by dsimp [Q]; group
    rw [h1,h2]; rfl
  have hH : C.1*H*(A⁻¹).1 = R.1-1 := by
    simp only [H,Matrix.mul_sub,Matrix.sub_mul,← Submonoid.coe_mul]
    have h1 : C*(Ac*Ca⁻¹)*A⁻¹=R := by dsimp [R]; group
    have h2 : C*(C⁻¹*A)*A⁻¹=1 := by group
    rw [h1,h2]; rfl
  have hC : (C⁻¹).1*C.1=1 := congrArg Subtype.val (inv_mul_cancel C)
  have hGH : B.1*(G*H)*(A⁻¹).1=(1-Q.1)*(R.1-1) := by
    calc
      _ = B.1*G*((C⁻¹).1*C.1)*H*(A⁻¹).1 := by rw [hC,Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = (B.1*G*(C⁻¹).1)*(C.1*H*(A⁻¹).1) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hG,hH]
  change qInner F (G*H) = -(((P.1-1)*(Q.1-1)*(R.1-1)).trace.re/2)
  calc
    _ = qInner (B.1*F*(A⁻¹).1) (B.1*(G*H)*(A⁻¹).1) := by
      rw [quatMatInner_mul_right_unitary,quatMatInner_mul_left_unitary]
    _ = _ := by
      rw [hF,hGH,quatMatInner_comm]
      unfold quatMatInner
      have hp : ((P⁻¹).1-1)ᴴ=P.1-1 := by rw [sun_inverse_matrix]; simp
      rw [hp,Matrix.trace_mul_comm]
      have hm : (P.1-1)*((1-Q.1)*(R.1-1)) = -((P.1-1)*(Q.1-1)*(R.1-1)) := by noncomm_ring
      rw [hm,Matrix.trace_neg,Complex.neg_re]
      ring

/-- The exact re-basing at the right endpoint, with both full link
transport factors preserved. -/
private theorem rightCornerAlgebra (A B C Ab Ac Ba Bc Cb Ca : SUN 2) :
    qInner ((A⁻¹*B).1-(Ba*Ab⁻¹).1)
      (((A⁻¹*C).1-(Ca*Ac⁻¹).1)*((C⁻¹*B).1-(Bc*Cb⁻¹).1)) =
        -((((A*Ba*Ab⁻¹*B⁻¹).1-1)*((B*Cb*Bc⁻¹*C⁻¹).1-1)*
          ((C*Ac*Ca⁻¹*A⁻¹).1-1)).trace.re/2) := by
  let P := A*Ba*Ab⁻¹*B⁻¹
  let Q := B*Cb*Bc⁻¹*C⁻¹
  let R := C*Ac*Ca⁻¹*A⁻¹
  let F := (A⁻¹*B).1-(Ba*Ab⁻¹).1
  let G := (A⁻¹*C).1-(Ca*Ac⁻¹).1
  let H := (C⁻¹*B).1-(Bc*Cb⁻¹).1
  have hF : A.1*F*(B⁻¹).1 = 1-P.1 := by
    simp only [F,Matrix.mul_sub,Matrix.sub_mul,← Submonoid.coe_mul]
    have h1 : A*(A⁻¹*B)*B⁻¹=1 := by group
    have h2 : A*(Ba*Ab⁻¹)*B⁻¹=P := by dsimp [P]; group
    rw [h1,h2]; rfl
  have hG : A.1*G*(C⁻¹).1 = 1-(R⁻¹).1 := by
    simp only [G,Matrix.mul_sub,Matrix.sub_mul,← Submonoid.coe_mul]
    have h1 : A*(A⁻¹*C)*C⁻¹=1 := by group
    have h2 : A*(Ca*Ac⁻¹)*C⁻¹=R⁻¹ := by dsimp [R]; group
    rw [h1,h2]; rfl
  have hH : C.1*H*(B⁻¹).1 = 1-(Q⁻¹).1 := by
    simp only [H,Matrix.mul_sub,Matrix.sub_mul,← Submonoid.coe_mul]
    have h1 : C*(C⁻¹*B)*B⁻¹=1 := by group
    have h2 : C*(Bc*Cb⁻¹)*B⁻¹=Q⁻¹ := by dsimp [Q]; group
    rw [h1,h2]; rfl
  have hC : (C⁻¹).1*C.1=1 := congrArg Subtype.val (inv_mul_cancel C)
  have hGH : A.1*(G*H)*(B⁻¹).1=(1-(R⁻¹).1)*(1-(Q⁻¹).1) := by
    calc
      _ = A.1*G*((C⁻¹).1*C.1)*H*(B⁻¹).1 := by rw [hC,Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = (A.1*G*(C⁻¹).1)*(C.1*H*(B⁻¹).1) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hG,hH]
  change qInner F (G*H) = -(((P.1-1)*(Q.1-1)*(R.1-1)).trace.re/2)
  calc
    _ = qInner (A.1*F*(B⁻¹).1) (A.1*(G*H)*(B⁻¹).1) := by
      rw [quatMatInner_mul_right_unitary,quatMatInner_mul_left_unitary]
    _ = _ := by
      rw [hF,hGH]
      unfold quatMatInner
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
        sun_adjoint_matrix,inv_inv]
      have hm : (1-P.1)*((1-Q.1)*(1-R.1)) = -((P.1-1)*(Q.1-1)*(R.1-1)) := by noncomm_ring
      rw [hm,Matrix.trace_neg,Complex.neg_re]
      ring

theorem unShiftSite_eq_sub_endpointUnit (x : SiteZ4) (i : Fin 4) :
    unShiftSiteZ4 x i=x-endpointUnit i := by
  have h := shiftSiteZ4_unShiftSiteZ4 x i
  rw [shiftSite_eq_add_endpointUnit] at h
  exact eq_sub_of_add_eq h

private theorem signedStep_endpointUnit (x : SiteZ4) (a : SignedDir) :
    stepSiteZ4 x a = if a.1 then x+endpointUnit a.2 else x-endpointUnit a.2 := by
  simp [stepSiteZ4,shiftSite_eq_add_endpointUnit,unShiftSite_eq_sub_endpointUnit]

private theorem signedLink_endpointUnit (U : LinkField (SUN 2)) (x : SiteZ4) (a : SignedDir) :
    signedLinkSUN U x a = if a.1 then U (x,a.2) else (U (x-endpointUnit a.2,a.2))⁻¹ := by
  simp [signedLinkSUN,unShiftSite_eq_sub_endpointUnit]

/-- Exact left commutator trace at the mixed corner `x+e_j`. -/
theorem endpoint_left_corner_trace (U : LinkField (SUN 2)) (x : SiteZ4) (i j k : Fin 4) :
    qInner (endpointCurvature U i j x) (endpointLeftCurvatureCommutator U i j k x) =
      -cornerTrace U (x+endpointUnit j) (true,i) (false,j) (false,k) := by
  let y := x+endpointUnit j
  let a : SignedDir := (true,i)
  let b : SignedDir := (false,j)
  let c : SignedDir := (false,k)
  have h := leftCornerAlgebra (signedLinkSUN U y a) (signedLinkSUN U y b) (signedLinkSUN U y c)
    (signedLinkSUN U (stepSiteZ4 y b) a) (signedLinkSUN U (stepSiteZ4 y c) a)
    (signedLinkSUN U (stepSiteZ4 y a) b) (signedLinkSUN U (stepSiteZ4 y c) b)
    (signedLinkSUN U (stepSiteZ4 y b) c) (signedLinkSUN U (stepSiteZ4 y a) c)
  change _ = -cornerTrace U y a b c
  unfold cornerTrace signedPlaquetteSUN
  simp only [y,a,b,c,signedStep_endpointUnit,signedLink_endpointUnit,Bool.false_eq_true,
    ite_true,ite_false,add_sub_cancel_right,inv_inv,Submonoid.coe_mul] at h ⊢
  simp only [endpointCurvature,endpointLeftCurvatureCommutator,Pi.sub_apply,endpointLeft,
    endpointLeftAdj,commMat,stepSiteZ4,signedLinkSUN,ite_true,shiftSite_eq_add_endpointUnit]
  -- The translation equalities are independent of the three axis choices.
  simp only [show x+endpointUnit j+endpointUnit i-endpointUnit j=x+endpointUnit i by abel,
    show x+endpointUnit j-endpointUnit k-endpointUnit j=x-endpointUnit k by abel,
    show x+endpointUnit j+endpointUnit i-endpointUnit k=x+endpointUnit j-endpointUnit k+endpointUnit i by abel,
    show x-endpointUnit k+endpointUnit j=x+endpointUnit j-endpointUnit k by abel] at h ⊢
  simp only [sub_add_cancel,← Matrix.mul_assoc] at h ⊢
  rw [← Matrix.sub_mul]
  exact h

/-- Exact right commutator trace at the mixed corner `x+e_i`. -/
theorem endpoint_right_corner_trace (U : LinkField (SUN 2)) (x : SiteZ4) (i j k : Fin 4) :
    qInner (endpointCurvature U i j x) (endpointRightCurvatureCommutator U i j k x) =
      -cornerTrace U (x+endpointUnit i) (false,i) (true,j) (true,k) := by
  let y := x+endpointUnit i
  let a : SignedDir := (false,i)
  let b : SignedDir := (true,j)
  let c : SignedDir := (true,k)
  have h := rightCornerAlgebra (signedLinkSUN U y a) (signedLinkSUN U y b) (signedLinkSUN U y c)
    (signedLinkSUN U (stepSiteZ4 y b) a) (signedLinkSUN U (stepSiteZ4 y c) a)
    (signedLinkSUN U (stepSiteZ4 y a) b) (signedLinkSUN U (stepSiteZ4 y c) b)
    (signedLinkSUN U (stepSiteZ4 y b) c) (signedLinkSUN U (stepSiteZ4 y a) c)
  change _ = -cornerTrace U y a b c
  unfold cornerTrace signedPlaquetteSUN
  simp only [y,a,b,c,signedStep_endpointUnit,signedLink_endpointUnit,Bool.false_eq_true,
    ite_true,ite_false,add_sub_cancel_right,inv_inv,Submonoid.coe_mul] at h ⊢
  simp only [endpointCurvature,endpointRightCurvatureCommutator,Pi.sub_apply,endpointRight,
    endpointRightAdj,commMat,stepSiteZ4,signedLinkSUN,ite_true,shiftSite_eq_add_endpointUnit]
  simp only [← add_assoc,show x+endpointUnit i+endpointUnit j-endpointUnit i=x+endpointUnit j by abel,
    show x+endpointUnit i+endpointUnit k-endpointUnit i=x+endpointUnit k by abel,
    Matrix.mul_assoc] at h ⊢
  rw [← Matrix.mul_sub]
  exact h

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo
