/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationMatrixJets
import Mathlib.Tactic
@[expose] public noncomputable section
open Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
open ScalarJet
namespace Carter

def radialJet (r vx k D1 : ℝ) : ScalarJet :=
  ⟨r,![vx,0],fun i j=>if i=0 ∧ j=0 then k^2*D1/2 else 0⟩
def angularJet (u vy k H1 : ℝ) : ScalarJet :=
  ⟨u,![0,vy],fun i j=>if i=1 ∧ j=1 then k^2*H1/2 else 0⟩
def radPolyJet (Dr D1 D2 vx k : ℝ) : ScalarJet :=
  ⟨Dr,![D1*vx,0],fun i j=>if i=0 ∧ j=0 then D2*vx^2+D1*(k^2*D1/2) else 0⟩
def angPolyJet (H H1 H2 vy k : ℝ) : ScalarJet :=
  ⟨H,![0,H1*vy],fun i j=>if i=1 ∧ j=1 then H2*vy^2+H1*(k^2*H1/2) else 0⟩

def sigJ (a : ℝ) (r u : ScalarJet) := add (sq r) (mul (const (a^2)) (sq u))
def radJ (a : ℝ) (r : ScalarJet) := add (sq r) (const (a^2))
def axisJ (u : ScalarJet) := sub (const 1) (sq u)

def baseJet (a kx ky : ℝ) (r u : ScalarJet) : JetMatrix :=
  jetSym (mul (const (kx^2)) (sigJ a r u)) (const 0)
    (mul (const (ky^2)) (sigJ a r u))

def cycJet (a xi : ℝ) (r u D H : ScalarJet) : JetMatrix :=
  let R := radJ a r
  let b := axisJ u
  let den := mul (const (xi^2)) (sigJ a r u)
  jetSym
    (div (sub (mul (sq R) H) (mul (mul (const (a^2)) (sq b)) D)) den)
    (div (mul (const a) (sub (mul b D) (mul R H))) den)
    (div (sub (mul (const (a^2)) H) D) den)

def sig (r u a : ℝ) := r^2+a^2*u^2
def rad (r a : ℝ) := r^2+a^2
def axis (u : ℝ) := 1-u^2

def baseInv (r u a kx ky : ℝ) : OrbitMatrix :=
  sym2 ((kx^2*sig r u a)⁻¹) 0 ((ky^2*sig r u a)⁻¹)

def cycInv (r u a xi Dr H : ℝ) : OrbitMatrix :=
  sym2 ((Dr-a^2*H)*xi^2/(sig r u a*Dr*H))
    (a*(axis u*Dr-rad r a*H)*xi^2/(sig r u a*Dr*H))
    ((a^2*axis u^2*Dr-(rad r a)^2*H)*xi^2/(sig r u a*Dr*H))

def curvatureCombination (r u a Dr D1 H H1 : ℝ) :=
  r*D1-a^2*u*H1-Dr+a^2*H

def radialCurv (r u a Dr D1 D2 H H1 : ℝ) :=
  -D2/(2*sig r u a)+curvatureCombination r u a Dr D1 H H1/(sig r u a)^2
def angularCurv (r u a Dr D1 H H1 H2 : ℝ) :=
  -H2/(2*sig r u a)-curvatureCombination r u a Dr D1 H H1/(sig r u a)^2

def expectedRicci (r u a xi Dr D1 D2 H H1 H2 kx ky : ℝ) : Matrix CircularSlot CircularSlot ℝ :=
  let LR := radialCurv r u a Dr D1 D2 H H1
  let LP := angularCurv r u a Dr D1 H H1 H2
  let s := sig r u a
  let b := axis u
  let R := rad r a
  Matrix.fromBlocks
    (sym2 (kx^2*s*LR) 0 (ky^2*s*LP)) 0 0
    (sym2 ((R^2*H*LP-a^2*b^2*Dr*LR)/(xi^2*s))
      (a*(b*Dr*LR-R*H*LP)/(xi^2*s)) ((a^2*H*LP-Dr*LR)/(xi^2*s)))

end Carter
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
