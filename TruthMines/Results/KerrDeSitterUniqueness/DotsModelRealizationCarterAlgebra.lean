/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationCarterFrame
import Mathlib.Tactic
/-! Off-shell curvature of the actual separable Carter Gram jets,
including zero spin. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Carter
open ScalarJet

def cSigma (r u a D1 H1 kx ky vx vy : ℝ) : ScalarJet :=
  sigJ a (radialJet r vx kx D1) (angularJet u vy ky H1)

def cHorizontal (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ) (i j : OrbitSlot) :=
  horizontalFrame (cSigma r u a D1 H1 kx ky vx vy) kx ky
    (gramFrameMetricInv r u a xi Dr H) (cFirst r u a xi Dr D1 H H1 vx vy)
    (cSecond r u a xi Dr D1 D2 H H1 H2 kx ky vx vy) i j

def cCyclic (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ) :=
  cyclicFrame (cSigma r u a D1 H1 kx ky vx vy) kx ky
    (gramFrameMetricInv r u a xi Dr H) (cFirst r u a xi Dr D1 H H1 vx vy)
    (cSecond r u a xi Dr D1 D2 H H1 H2 kx ky vx vy)

def HExpected (r u a Dr D1 D2 H H1 H2 kx ky : ℝ) : OrbitMatrix :=
  sym2 (kx^2*sig r u a*radialCurv r u a Dr D1 D2 H H1) 0
    (ky^2*sig r u a*angularCurv r u a Dr D1 H H1 H2)
def CExpected (r u a xi Dr D1 D2 H H1 H2 : ℝ) : OrbitMatrix :=
  (frameDen r u a xi)⁻¹ • sym2 (H*angularCurv r u a Dr D1 H H1 H2) 0
    (-Dr*radialCurv r u a Dr D1 D2 H H1)

set_option maxHeartbeats 500000 in
private theorem horizontal_00 (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ)
    (hs : sig r u a≠0) (hx : xi≠0) (hD : Dr≠0) (hH : H≠0)
    (hkx : kx≠0) (hky : ky≠0)
    (hvx : vx^2=kx^2*Dr) (hvy : vy^2=ky^2*H) :
    cHorizontal r u a xi Dr D1 D2 H H1 H2 kx ky vx vy 0 0=HExpected r u a Dr D1 D2 H H1 H2 kx ky 0 0 := by
  unfold sig at hs
  simp [cHorizontal,HExpected,horizontalFrame,cSigma,conformalQJet,conformalInv,conformalBaseRicci,
    covHess,baseΓ,blockSymbol,jetFirst,jetSym,
    gramFrameMetricInv,cFirst,cSecond,frameR,frameU,frameRR,frameDen,tRate,vRate,
    sig,sym2,radialCurv,angularCurv,curvatureCombination,
    sigJ,radialJet,angularJet,ScalarJet.const,ScalarJet.add,ScalarJet.mul,ScalarJet.sq,
    Matrix.trace,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hs,hx,hD,hH,hkx,hky]
  ring_nf
  simp only [hvx,hvy]
  ring

set_option maxHeartbeats 500000 in
private theorem horizontal_01 (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ)
    (hs : sig r u a≠0) (hx : xi≠0) (hD : Dr≠0) (hH : H≠0)
    (hkx : kx≠0) (hky : ky≠0)
    (_hvx : vx^2=kx^2*Dr) (_hvy : vy^2=ky^2*H) :
    cHorizontal r u a xi Dr D1 D2 H H1 H2 kx ky vx vy 0 1=HExpected r u a Dr D1 D2 H H1 H2 kx ky 0 1 := by
  unfold sig at hs
  simp [cHorizontal,HExpected,horizontalFrame,cSigma,conformalQJet,conformalInv,conformalBaseRicci,
    covHess,baseΓ,blockSymbol,jetFirst,jetSym,
    gramFrameMetricInv,cFirst,cSecond,frameR,frameU,frameRU,frameDen,tRate,vRate,
    sig,sym2,radialCurv,angularCurv,curvatureCombination,
    sigJ,radialJet,angularJet,ScalarJet.const,ScalarJet.add,ScalarJet.mul,ScalarJet.sq,
    Matrix.trace,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hs,hx,hD,hH,hkx,hky]
  ring_nf

set_option maxHeartbeats 500000 in
private theorem horizontal_10 (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ)
    (hs : sig r u a≠0) (hx : xi≠0) (hD : Dr≠0) (hH : H≠0)
    (hkx : kx≠0) (hky : ky≠0)
    (_hvx : vx^2=kx^2*Dr) (_hvy : vy^2=ky^2*H) :
    cHorizontal r u a xi Dr D1 D2 H H1 H2 kx ky vx vy 1 0=HExpected r u a Dr D1 D2 H H1 H2 kx ky 1 0 := by
  unfold sig at hs
  simp [cHorizontal,HExpected,horizontalFrame,cSigma,conformalQJet,conformalInv,conformalBaseRicci,
    covHess,baseΓ,blockSymbol,jetFirst,jetSym,
    gramFrameMetricInv,cFirst,cSecond,frameR,frameU,frameRU,frameDen,tRate,vRate,
    sig,sym2,radialCurv,angularCurv,curvatureCombination,
    sigJ,radialJet,angularJet,ScalarJet.const,ScalarJet.add,ScalarJet.mul,ScalarJet.sq,
    Matrix.trace,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hs,hx,hD,hH,hkx,hky]
  ring_nf

set_option maxHeartbeats 500000 in
private theorem horizontal_11 (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ)
    (hs : sig r u a≠0) (hx : xi≠0) (hD : Dr≠0) (hH : H≠0)
    (hkx : kx≠0) (hky : ky≠0)
    (hvx : vx^2=kx^2*Dr) (hvy : vy^2=ky^2*H) :
    cHorizontal r u a xi Dr D1 D2 H H1 H2 kx ky vx vy 1 1=HExpected r u a Dr D1 D2 H H1 H2 kx ky 1 1 := by
  unfold sig at hs
  simp [cHorizontal,HExpected,horizontalFrame,cSigma,conformalQJet,conformalInv,conformalBaseRicci,
    covHess,baseΓ,blockSymbol,jetFirst,jetSym,
    gramFrameMetricInv,cFirst,cSecond,frameR,frameU,frameUU,frameDen,tRate,vRate,
    sig,sym2,radialCurv,angularCurv,curvatureCombination,
    sigJ,radialJet,angularJet,ScalarJet.const,ScalarJet.add,ScalarJet.mul,ScalarJet.sq,
    Matrix.trace,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hs,hx,hD,hH,hkx,hky]
  ring_nf
  simp only [hvx,hvy]
  ring

theorem horizontal_formula (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ)
    (hs : sig r u a≠0) (hx : xi≠0) (hD : Dr≠0) (hH : H≠0)
    (hkx : kx≠0) (hky : ky≠0)
    (hvx : vx^2=kx^2*Dr) (hvy : vy^2=ky^2*H) (i j : OrbitSlot) :
    cHorizontal r u a xi Dr D1 D2 H H1 H2 kx ky vx vy i j=HExpected r u a Dr D1 D2 H H1 H2 kx ky i j := by
  fin_cases i <;> fin_cases j
  · exact horizontal_00 r u a xi Dr D1 D2 H H1 H2 kx ky vx vy hs hx hD hH hkx hky hvx hvy
  · exact horizontal_01 r u a xi Dr D1 D2 H H1 H2 kx ky vx vy hs hx hD hH hkx hky hvx hvy
  · exact horizontal_10 r u a xi Dr D1 D2 H H1 H2 kx ky vx vy hs hx hD hH hkx hky hvx hvy
  · exact horizontal_11 r u a xi Dr D1 D2 H H1 H2 kx ky vx vy hs hx hD hH hkx hky hvx hvy

set_option maxHeartbeats 500000 in
private theorem cyclic_00 (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ)
    (hs : sig r u a≠0) (hx : xi≠0) (hD : Dr≠0) (hH : H≠0)
    (hkx : kx≠0) (hky : ky≠0)
    (hvx : vx^2=kx^2*Dr) (hvy : vy^2=ky^2*H) :
    cCyclic r u a xi Dr D1 D2 H H1 H2 kx ky vx vy 0 0=CExpected r u a xi Dr D1 D2 H H1 H2 0 0 := by
  unfold sig at hs
  simp [cCyclic,CExpected,cyclicFrame,cSigma,conformalInv,
    
    gramFrameMetricInv,cFirst,cSecond,frameR,frameU,frameRR,frameUU,frameRU,frameDen,tRate,vRate,
    sig,sym2,radialCurv,angularCurv,curvatureCombination,
    sigJ,radialJet,angularJet,ScalarJet.const,ScalarJet.add,ScalarJet.mul,ScalarJet.sq,
    Matrix.trace,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hs,hx,hD,hH,hkx,hky]
  ring_nf
  simp only [hvx,hvy]
  ring

set_option maxHeartbeats 500000 in
private theorem cyclic_01 (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ)
    (hs : sig r u a≠0) (hx : xi≠0) (hD : Dr≠0) (hH : H≠0)
    (hkx : kx≠0) (hky : ky≠0)
    (hvx : vx^2=kx^2*Dr) (hvy : vy^2=ky^2*H) :
    cCyclic r u a xi Dr D1 D2 H H1 H2 kx ky vx vy 0 1=CExpected r u a xi Dr D1 D2 H H1 H2 0 1 := by
  unfold sig at hs
  simp [cCyclic,CExpected,cyclicFrame,cSigma,conformalInv,
    
    gramFrameMetricInv,cFirst,cSecond,frameR,frameU,frameRR,frameUU,frameRU,frameDen,tRate,vRate,
    sig,sym2,radialCurv,angularCurv,curvatureCombination,
    sigJ,radialJet,angularJet,ScalarJet.const,ScalarJet.add,ScalarJet.mul,ScalarJet.sq,
    Matrix.trace,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hs,hx,hD,hH,hkx,hky]
  ring_nf
  simp only [hvx,hvy]
  ring

set_option maxHeartbeats 500000 in
private theorem cyclic_10 (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ)
    (hs : sig r u a≠0) (hx : xi≠0) (hD : Dr≠0) (hH : H≠0)
    (hkx : kx≠0) (hky : ky≠0)
    (hvx : vx^2=kx^2*Dr) (hvy : vy^2=ky^2*H) :
    cCyclic r u a xi Dr D1 D2 H H1 H2 kx ky vx vy 1 0=CExpected r u a xi Dr D1 D2 H H1 H2 1 0 := by
  unfold sig at hs
  simp [cCyclic,CExpected,cyclicFrame,cSigma,conformalInv,
    
    gramFrameMetricInv,cFirst,cSecond,frameR,frameU,frameRR,frameUU,frameRU,frameDen,tRate,vRate,
    sig,sym2,radialCurv,angularCurv,curvatureCombination,
    sigJ,radialJet,angularJet,ScalarJet.const,ScalarJet.add,ScalarJet.mul,ScalarJet.sq,
    Matrix.trace,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hs,hx,hD,hH,hkx,hky]
  ring_nf
  simp only [hvx,hvy]
  ring

set_option maxHeartbeats 500000 in
private theorem cyclic_11 (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ)
    (hs : sig r u a≠0) (hx : xi≠0) (hD : Dr≠0) (hH : H≠0)
    (hkx : kx≠0) (hky : ky≠0)
    (hvx : vx^2=kx^2*Dr) (hvy : vy^2=ky^2*H) :
    cCyclic r u a xi Dr D1 D2 H H1 H2 kx ky vx vy 1 1=CExpected r u a xi Dr D1 D2 H H1 H2 1 1 := by
  unfold sig at hs
  simp [cCyclic,CExpected,cyclicFrame,cSigma,conformalInv,
    
    gramFrameMetricInv,cFirst,cSecond,frameR,frameU,frameRR,frameUU,frameRU,frameDen,tRate,vRate,
    sig,sym2,radialCurv,angularCurv,curvatureCombination,
    sigJ,radialJet,angularJet,ScalarJet.const,ScalarJet.add,ScalarJet.mul,ScalarJet.sq,
    Matrix.trace,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hs,hx,hD,hH,hkx,hky]
  ring_nf
  simp only [hvx,hvy]
  ring

theorem cyclic_formula (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ)
    (hs : sig r u a≠0) (hx : xi≠0) (hD : Dr≠0) (hH : H≠0)
    (hkx : kx≠0) (hky : ky≠0)
    (hvx : vx^2=kx^2*Dr) (hvy : vy^2=ky^2*H) (i j : OrbitSlot) :
    cCyclic r u a xi Dr D1 D2 H H1 H2 kx ky vx vy i j=CExpected r u a xi Dr D1 D2 H H1 H2 i j := by
  fin_cases i <;> fin_cases j
  · exact cyclic_00 r u a xi Dr D1 D2 H H1 H2 kx ky vx vy hs hx hD hH hkx hky hvx hvy
  · exact cyclic_01 r u a xi Dr D1 D2 H H1 H2 kx ky vx vy hs hx hD hH hkx hky hvx hvy
  · exact cyclic_10 r u a xi Dr D1 D2 H H1 H2 kx ky vx vy hs hx hD hH hkx hky hvx hvy
  · exact cyclic_11 r u a xi Dr D1 D2 H H1 H2 kx ky vx vy hs hx hD hH hkx hky hvx hvy

theorem expectedRicci_frame (r u a xi Dr D1 D2 H H1 H2 kx ky : ℝ) (i j : OrbitSlot) :
    gramCongruence (gramFrame r u a) (CExpected r u a xi Dr D1 D2 H H1 H2) i j =
      expectedRicci r u a xi Dr D1 D2 H H1 H2 kx ky (.inr i) (.inr j) := by
  fin_cases i <;> fin_cases j <;>
    simp [gramCongruence,gramFrame,CExpected,expectedRicci,frameDen,sym2,Matrix.mul_apply,
      Matrix.transpose_apply,Fin.sum_univ_two] <;> ring

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Carter
