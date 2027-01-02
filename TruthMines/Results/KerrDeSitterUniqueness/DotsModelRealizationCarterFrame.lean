/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationRicciFrame
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationCarterJets
import Mathlib.Tactic
/-! Exact separable Carter Gram coframe and transformed first and
second coordinate jets. These identities are valid off shell. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Carter
open ScalarJet

def gramFrame (r u a : ℝ) : OrbitMatrix := !![rad r a,-a;-a*axis u,1]
def gramFrameInv (r u a : ℝ) : OrbitMatrix :=
  (sig r u a)⁻¹ • !![1,a;a*axis u,rad r a]
def frameDen (r u a xi : ℝ) := xi^2*sig r u a
def gramFrameMetricInv (r u a xi Dr H : ℝ) : OrbitMatrix :=
  frameDen r u a xi • sym2 H⁻¹ 0 (-Dr⁻¹)

theorem gramFrame_mul_inv (r u a : ℝ) (hs : sig r u a≠0) :
    gramFrame r u a*gramFrameInv r u a=1 := by
  unfold sig at hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramFrame,gramFrameInv,rad,axis,sig,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp [hs] <;> ring

theorem cycInv_frame (r u a xi Dr H : ℝ) (hs : sig r u a≠0)
    (hx : xi≠0) (hD : Dr≠0) (hH : H≠0) :
    cycInv r u a xi Dr H=
      gramFrameInv r u a*gramFrameMetricInv r u a xi Dr H*(gramFrameInv r u a)ᵀ := by
  unfold sig at hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycInv,gramFrameInv,gramFrameMetricInv,frameDen,rad,axis,sig,sym2,
      Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp [hs,hx,hD,hH] <;> ring

def tRate (r u a : ℝ) := 2*r/sig r u a
def vRate (r u a : ℝ) := 2*a*u/sig r u a

def frameR (r u a Dr D1 H : ℝ) : OrbitMatrix :=
  let t := tRate r u a
  sym2 (t*H) (a*t*H) (-D1+t*Dr)
def frameU (r u a Dr H H1 : ℝ) : OrbitMatrix :=
  let v := vRate r u a
  sym2 (H1-a*v*H) (-v*Dr) (-a*v*Dr)
def frameRR (r u a Dr D1 D2 H : ℝ) : OrbitMatrix :=
  let t := tRate r u a
  let tr := 2/sig r u a-t^2
  sym2 ((tr+t^2)*H) (a*(tr+t^2)*H) (-D2+(tr-t^2)*Dr+2*t*D1+2*a^2*t^2*H)
def frameUU (r u a Dr H H1 H2 : ℝ) : OrbitMatrix :=
  let v := vRate r u a
  let vu := 2*a/sig r u a-a*v^2
  sym2 (H2-a*vu*H-2*a*v*H1+a^2*v^2*H-2*v^2*Dr)
    ((-vu-a*v^2)*Dr) ((-a*vu-a^2*v^2)*Dr)
def frameRU (r u a Dr D1 H H1 : ℝ) : OrbitMatrix :=
  let t := tRate r u a
  let v := vRate r u a
  sym2 (t*H1) (a*t*H1-a^2*v*t*H+v*(-D1+t*Dr)) (-a*v*D1)

def cFirst (r u a xi Dr D1 H H1 vx vy : ℝ) : OrbitSlot→OrbitMatrix :=
  ![(vx/frameDen r u a xi) • frameR r u a Dr D1 H,
    (vy/frameDen r u a xi) • frameU r u a Dr H H1]
def cSecond (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ) :
    OrbitSlot→OrbitSlot→OrbitMatrix :=
  fun i j=>
    if i=0 ∧ j=0 then (frameDen r u a xi)⁻¹ •
      (vx^2 • frameRR r u a Dr D1 D2 H+(kx^2*D1/2) • frameR r u a Dr D1 H)
    else if i=1 ∧ j=1 then (frameDen r u a xi)⁻¹ •
      (vy^2 • frameUU r u a Dr H H1 H2+(ky^2*H1/2) • frameU r u a Dr H H1)
    else (vx*vy/frameDen r u a xi) • frameRU r u a Dr D1 H H1

set_option maxHeartbeats 500000 in
theorem cycJet_first_frame (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ)
    (hs : sig r u a≠0) (hx : xi≠0) :
    let G := cycJet a xi (radialJet r vx kx D1) (angularJet u vy ky H1)
      (radPolyJet Dr D1 D2 vx kx) (angPolyJet H H1 H2 vy ky)
    jetFirst G=fun k=>gramCongruence (gramFrame r u a)
      (cFirst r u a xi Dr D1 H H1 vx vy k) := by
  dsimp only
  unfold sig at hs
  funext d
  ext i j
  fin_cases d <;> fin_cases i <;> fin_cases j <;>
    simp [jetFirst,jetSym,cycJet,sigJ,radJ,axisJ,radialJet,angularJet,radPolyJet,angPolyJet,
      ScalarJet.const,ScalarJet.add,ScalarJet.sub,ScalarJet.mul,ScalarJet.div,ScalarJet.inv,ScalarJet.sq,
      gramCongruence,gramFrame,cFirst,frameR,frameU,frameDen,tRate,vRate,sig,rad,axis,sym2,
      Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail] <;>
    field_simp [hs,hx] <;> ring

set_option maxHeartbeats 800000 in
theorem cycJet_second_frame (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ)
    (hs : sig r u a≠0) (hx : xi≠0) :
    let G := cycJet a xi (radialJet r vx kx D1) (angularJet u vy ky H1)
      (radPolyJet Dr D1 D2 vx kx) (angPolyJet H H1 H2 vy ky)
    jetSecond G=fun k l=>gramCongruence (gramFrame r u a)
      (cSecond r u a xi Dr D1 D2 H H1 H2 kx ky vx vy k l) := by
  dsimp only
  unfold sig at hs
  funext d e
  ext i j
  fin_cases d <;> fin_cases e <;> fin_cases i <;> fin_cases j <;>
    simp [jetSecond,jetSym,cycJet,sigJ,radJ,axisJ,radialJet,angularJet,radPolyJet,angPolyJet,
      ScalarJet.const,ScalarJet.add,ScalarJet.sub,ScalarJet.mul,ScalarJet.div,ScalarJet.inv,ScalarJet.sq,
      gramCongruence,gramFrame,cSecond,frameR,frameU,frameRR,frameUU,frameRU,frameDen,tRate,vRate,sig,rad,axis,sym2,
      Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail] <;>
    field_simp [hs,hx] <;> ring

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Carter
