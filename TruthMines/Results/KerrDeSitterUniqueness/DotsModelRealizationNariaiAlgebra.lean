/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationNariaiJets
import Mathlib.Tactic
/-! Exact curvature of the smooth rotating Nariai-type Gram block.
No Einstein equation on the angular polynomial is used in the
following algebraic contraction. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Nariai
open ScalarJet

def sigmaV (rs p u : ℝ) := rs*(1+p*u^2)
def nRadialCurv (rs p u H H1 kx : ℝ) :=
  1/(kx^2*sigmaV rs p u)+rs*p*(H-u*H1)/(sigmaV rs p u)^2
def nAngularCurv (rs p u H H1 H2 : ℝ) :=
  -H2/(2*sigmaV rs p u)-rs*p*(H-u*H1)/(sigmaV rs p u)^2

def nHExpected (rs p u H H1 H2 kx ky : ℝ) : OrbitMatrix :=
  sym2 (kx^2*sigmaV rs p u*nRadialCurv rs p u H H1 kx) 0
    (ky^2*sigmaV rs p u*nAngularCurv rs p u H H1 H2)
def nCExpected (rs p u H H1 H2 kx ky vy si co uc vc : ℝ) : OrbitMatrix :=
  sym2 ((nV rs p u H H1 H2 ky vy vc).v*nAngularCurv rs p u H H1 H2) 0
    (-(nU rs p u H1 ky vy si co uc).v*nRadialCurv rs p u H H1 kx)

set_option maxHeartbeats 500000 in
private theorem horiz_00 (rs p u H H1 H2 kx ky vy si co uc vc w : ℝ)
    (hrs : rs≠0) (hS : 1+p*u^2≠0) (hx : kx≠0) (hy : ky≠0)
    (hH : H≠0) (hsi : si≠0) (huc : uc≠0) (hvc : vc≠0)
    (_htrig : co^2=1-si^2) (hvy : vy^2=ky^2*H)
    (hw : w^2=4*kx^2*rs^2*p*uc/vc) :
    nHorizontal rs p u H H1 H2 kx ky vy si co uc vc w 0 0=nHExpected rs p u H H1 H2 kx ky 0 0 := by
  simp [nHorizontal,nHExpected,horizontalFrame,nSigma,nU,nV,nOmega,sinJet,cosJet,
    Triangular.inverseDiag,Triangular.first,Triangular.second,Carter.angularJet,Carter.angPolyJet,
    conformalQJet,conformalInv,conformalBaseRicci,covHess,baseΓ,blockSymbol,jetFirst,jetSym,
    sigmaV,nRadialCurv,nAngularCurv,sym2,ScalarJet.const,ScalarJet.add,ScalarJet.mul,
    ScalarJet.sq,ScalarJet.inv,ScalarJet.div,Matrix.trace,
    Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hrs,hS,hx,hy,hH,hsi,huc,hvc]
  ring_nf
  simp only [hvy,hw]
  field_simp [hvc]
  ring

set_option maxHeartbeats 500000 in
private theorem horiz_01 (rs p u H H1 H2 kx ky vy si co uc vc w : ℝ)
    (hrs : rs≠0) (hS : 1+p*u^2≠0) (hx : kx≠0) (_hy : ky≠0)
    (_hH : H≠0) (hsi : si≠0) (huc : uc≠0) (_hvc : vc≠0)
    (_htrig : co^2=1-si^2) (_hvy : vy^2=ky^2*H)
    (_hw : w^2=4*kx^2*rs^2*p*uc/vc) :
    nHorizontal rs p u H H1 H2 kx ky vy si co uc vc w 0 1=nHExpected rs p u H H1 H2 kx ky 0 1 := by
  simp [nHorizontal,nHExpected,horizontalFrame,nSigma,nU,nV,nOmega,sinJet,cosJet,
    Triangular.inverseDiag,Triangular.first,Triangular.second,Carter.angularJet,Carter.angPolyJet,
    conformalQJet,conformalInv,conformalBaseRicci,covHess,baseΓ,blockSymbol,jetFirst,jetSym,
    sigmaV,nRadialCurv,nAngularCurv,sym2,ScalarJet.const,ScalarJet.add,ScalarJet.mul,
    ScalarJet.sq,ScalarJet.inv,ScalarJet.div,Matrix.trace,
    Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hrs,hS,hx,hsi,huc]
  ring_nf


set_option maxHeartbeats 500000 in
private theorem horiz_10 (rs p u H H1 H2 kx ky vy si co uc vc w : ℝ)
    (hrs : rs≠0) (hS : 1+p*u^2≠0) (hx : kx≠0) (_hy : ky≠0)
    (_hH : H≠0) (hsi : si≠0) (huc : uc≠0) (_hvc : vc≠0)
    (_htrig : co^2=1-si^2) (_hvy : vy^2=ky^2*H)
    (_hw : w^2=4*kx^2*rs^2*p*uc/vc) :
    nHorizontal rs p u H H1 H2 kx ky vy si co uc vc w 1 0=nHExpected rs p u H H1 H2 kx ky 1 0 := by
  simp [nHorizontal,nHExpected,horizontalFrame,nSigma,nU,nV,nOmega,sinJet,cosJet,
    Triangular.inverseDiag,Triangular.first,Triangular.second,Carter.angularJet,Carter.angPolyJet,
    conformalQJet,conformalInv,conformalBaseRicci,covHess,baseΓ,blockSymbol,jetFirst,jetSym,
    sigmaV,nRadialCurv,nAngularCurv,sym2,ScalarJet.const,ScalarJet.add,ScalarJet.mul,
    ScalarJet.sq,ScalarJet.inv,ScalarJet.div,Matrix.trace,
    Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hrs,hS,hx,hsi,huc]
  ring_nf


set_option maxHeartbeats 500000 in
private theorem horiz_11 (rs p u H H1 H2 kx ky vy si co uc vc w : ℝ)
    (hrs : rs≠0) (hS : 1+p*u^2≠0) (_hx : kx≠0) (hy : ky≠0)
    (hH : H≠0) (hsi : si≠0) (huc : uc≠0) (hvc : vc≠0)
    (_htrig : co^2=1-si^2) (hvy : vy^2=ky^2*H)
    (_hw : w^2=4*kx^2*rs^2*p*uc/vc) :
    nHorizontal rs p u H H1 H2 kx ky vy si co uc vc w 1 1=nHExpected rs p u H H1 H2 kx ky 1 1 := by
  simp [nHorizontal,nHExpected,horizontalFrame,nSigma,nU,nV,nOmega,sinJet,cosJet,
    Triangular.inverseDiag,Triangular.first,Triangular.second,Carter.angularJet,Carter.angPolyJet,
    conformalQJet,conformalInv,conformalBaseRicci,covHess,baseΓ,blockSymbol,jetFirst,jetSym,
    sigmaV,nRadialCurv,nAngularCurv,sym2,ScalarJet.const,ScalarJet.add,ScalarJet.mul,
    ScalarJet.sq,ScalarJet.inv,ScalarJet.div,Matrix.trace,
    Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hrs,hS,hy,hH,hsi,huc,hvc]
  ring_nf
  simp only [hvy]
  field_simp [hvc]
  ring

theorem horiz_formula (rs p u H H1 H2 kx ky vy si co uc vc w : ℝ)
    (hrs : rs≠0) (hS : 1+p*u^2≠0) (hx : kx≠0) (hy : ky≠0)
    (hH : H≠0) (hsi : si≠0) (huc : uc≠0) (hvc : vc≠0)
    (htrig : co^2=1-si^2) (hvy : vy^2=ky^2*H)
    (hw : w^2=4*kx^2*rs^2*p*uc/vc) (i j : OrbitSlot) :
    nHorizontal rs p u H H1 H2 kx ky vy si co uc vc w i j=nHExpected rs p u H H1 H2 kx ky i j := by
  fin_cases i <;> fin_cases j
  · exact horiz_00 rs p u H H1 H2 kx ky vy si co uc vc w hrs hS hx hy hH hsi huc hvc htrig hvy hw
  · exact horiz_01 rs p u H H1 H2 kx ky vy si co uc vc w hrs hS hx hy hH hsi huc hvc htrig hvy hw
  · exact horiz_10 rs p u H H1 H2 kx ky vy si co uc vc w hrs hS hx hy hH hsi huc hvc htrig hvy hw
  · exact horiz_11 rs p u H H1 H2 kx ky vy si co uc vc w hrs hS hx hy hH hsi huc hvc htrig hvy hw

set_option maxHeartbeats 500000 in
private theorem cyclic_00 (rs p u H H1 H2 kx ky vy si co uc vc w : ℝ)
    (hrs : rs≠0) (hS : 1+p*u^2≠0) (hx : kx≠0) (hy : ky≠0)
    (hH : H≠0) (hsi : si≠0) (huc : uc≠0) (hvc : vc≠0)
    (_htrig : co^2=1-si^2) (hvy : vy^2=ky^2*H)
    (hw : w^2=4*kx^2*rs^2*p*uc/vc) :
    nCyclic rs p u H H1 H2 kx ky vy si co uc vc w 0 0=nCExpected rs p u H H1 H2 kx ky vy si co uc vc 0 0 := by
  simp [nCyclic,nCExpected,cyclicFrame,nSigma,nU,nV,nOmega,sinJet,cosJet,
    Triangular.inverseDiag,Triangular.first,Triangular.second,Carter.angularJet,Carter.angPolyJet,
    conformalInv,
    sigmaV,nRadialCurv,nAngularCurv,sym2,ScalarJet.const,ScalarJet.add,ScalarJet.mul,
    ScalarJet.sq,ScalarJet.inv,ScalarJet.div,Matrix.trace,
    Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hrs,hS,hx,hy,hH,hsi,huc,hvc]
  ring_nf
  simp only [hvy,hw]
  field_simp [hvc]
  ring

set_option maxHeartbeats 500000 in
private theorem cyclic_01 (rs p u H H1 H2 kx ky vy si co uc vc w : ℝ)
    (hrs : rs≠0) (hS : 1+p*u^2≠0) (_hx : kx≠0) (_hy : ky≠0)
    (_hH : H≠0) (hsi : si≠0) (huc : uc≠0) (_hvc : vc≠0)
    (_htrig : co^2=1-si^2) (_hvy : vy^2=ky^2*H)
    (_hw : w^2=4*kx^2*rs^2*p*uc/vc) :
    nCyclic rs p u H H1 H2 kx ky vy si co uc vc w 0 1=nCExpected rs p u H H1 H2 kx ky vy si co uc vc 0 1 := by
  simp [nCyclic,nCExpected,cyclicFrame,nSigma,nU,nV,nOmega,sinJet,cosJet,
    Triangular.inverseDiag,Triangular.first,Triangular.second,Carter.angularJet,Carter.angPolyJet,
    conformalInv,
    sigmaV,nRadialCurv,nAngularCurv,sym2,ScalarJet.const,ScalarJet.add,ScalarJet.mul,
    ScalarJet.sq,ScalarJet.inv,ScalarJet.div,Matrix.trace,
    Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hrs,hS,hsi,huc]
  norm_num

set_option maxHeartbeats 500000 in
private theorem cyclic_10 (rs p u H H1 H2 kx ky vy si co uc vc w : ℝ)
    (hrs : rs≠0) (hS : 1+p*u^2≠0) (_hx : kx≠0) (_hy : ky≠0)
    (_hH : H≠0) (hsi : si≠0) (huc : uc≠0) (_hvc : vc≠0)
    (_htrig : co^2=1-si^2) (_hvy : vy^2=ky^2*H)
    (_hw : w^2=4*kx^2*rs^2*p*uc/vc) :
    nCyclic rs p u H H1 H2 kx ky vy si co uc vc w 1 0=nCExpected rs p u H H1 H2 kx ky vy si co uc vc 1 0 := by
  simp [nCyclic,nCExpected,cyclicFrame,nSigma,nU,nV,nOmega,sinJet,cosJet,
    Triangular.inverseDiag,Triangular.first,Triangular.second,Carter.angularJet,Carter.angPolyJet,
    conformalInv,
    sigmaV,nRadialCurv,nAngularCurv,sym2,ScalarJet.const,ScalarJet.add,ScalarJet.mul,
    ScalarJet.sq,ScalarJet.inv,ScalarJet.div,Matrix.trace,
    Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hrs,hS,hsi,huc]
  norm_num

set_option maxHeartbeats 500000 in
private theorem cyclic_11 (rs p u H H1 H2 kx ky vy si co uc vc w : ℝ)
    (hrs : rs≠0) (hS : 1+p*u^2≠0) (hx : kx≠0) (hy : ky≠0)
    (hH : H≠0) (hsi : si≠0) (huc : uc≠0) (hvc : vc≠0)
    (_htrig : co^2=1-si^2) (hvy : vy^2=ky^2*H)
    (hw : w^2=4*kx^2*rs^2*p*uc/vc) :
    nCyclic rs p u H H1 H2 kx ky vy si co uc vc w 1 1=nCExpected rs p u H H1 H2 kx ky vy si co uc vc 1 1 := by
  simp [nCyclic,nCExpected,cyclicFrame,nSigma,nU,nV,nOmega,sinJet,cosJet,
    Triangular.inverseDiag,Triangular.first,Triangular.second,Carter.angularJet,Carter.angPolyJet,
    conformalInv,
    sigmaV,nRadialCurv,nAngularCurv,sym2,ScalarJet.const,ScalarJet.add,ScalarJet.mul,
    ScalarJet.sq,ScalarJet.inv,ScalarJet.div,Matrix.trace,
    Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,smul_eq_mul]
  field_simp [hrs,hS,hx,hy,hH,hsi,huc,hvc]
  ring_nf
  simp only [hvy,hw]
  field_simp [hvc]
  ring

theorem cyclic_formula (rs p u H H1 H2 kx ky vy si co uc vc w : ℝ)
    (hrs : rs≠0) (hS : 1+p*u^2≠0) (hx : kx≠0) (hy : ky≠0)
    (hH : H≠0) (hsi : si≠0) (huc : uc≠0) (hvc : vc≠0)
    (htrig : co^2=1-si^2) (hvy : vy^2=ky^2*H)
    (hw : w^2=4*kx^2*rs^2*p*uc/vc) (i j : OrbitSlot) :
    nCyclic rs p u H H1 H2 kx ky vy si co uc vc w i j=nCExpected rs p u H H1 H2 kx ky vy si co uc vc i j := by
  fin_cases i <;> fin_cases j
  · exact cyclic_00 rs p u H H1 H2 kx ky vy si co uc vc w hrs hS hx hy hH hsi huc hvc htrig hvy hw
  · exact cyclic_01 rs p u H H1 H2 kx ky vy si co uc vc w hrs hS hx hy hH hsi huc hvc htrig hvy hw
  · exact cyclic_10 rs p u H H1 H2 kx ky vy si co uc vc w hrs hS hx hy hH hsi huc hvc htrig hvy hw
  · exact cyclic_11 rs p u H H1 H2 kx ky vy si co uc vc w hrs hS hx hy hH hsi huc hvc htrig hvy hw

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Nariai
