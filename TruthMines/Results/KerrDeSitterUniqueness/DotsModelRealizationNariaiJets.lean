/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationTriangularFrame
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationCarterJets
import Mathlib.Tactic
/-! Exact off-shell scalar jets for the coalescent rotating metric. -/
@[expose] public noncomputable section
open Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Nariai
open ScalarJet

def sinJet (s c : ℝ) : ScalarJet := ⟨s,![c,0],fun i j=>if i=0 ∧ j=0 then -s else 0⟩
def cosJet (s c : ℝ) : ScalarJet := ⟨c,![-s,0],fun i j=>if i=0 ∧ j=0 then -c else 0⟩
def nSigma (rs p u H1 ky vy : ℝ) : ScalarJet :=
  mul (const rs) (add (const 1) (mul (const p) (sq (Carter.angularJet u vy ky H1))))
def nU (rs p u H1 ky vy si co uc : ℝ) : ScalarJet :=
  mul (const uc) (mul (sq (sinJet si co)) (nSigma rs p u H1 ky vy))
def nV (rs p u H H1 H2 ky vy vc : ℝ) : ScalarJet :=
  div (mul (const vc) (Carter.angPolyJet H H1 H2 vy ky)) (nSigma rs p u H1 ky vy)
def nOmega (si co w : ℝ) : ScalarJet := mul (const w) (cosJet si co)

def nHorizontal (rs p u H H1 H2 kx ky vy si co uc vc w : ℝ) (i j : OrbitSlot) : ℝ :=
  let S := nSigma rs p u H1 ky vy
  let U := nU rs p u H1 ky vy si co uc
  let V := nV rs p u H H1 H2 ky vy vc
  let O := nOmega si co w
  horizontalFrame S kx ky (Triangular.inverseDiag U.v V.v)
    (Triangular.first U V O) (Triangular.second U V O) i j

def nCyclic (rs p u H H1 H2 kx ky vy si co uc vc w : ℝ) : OrbitMatrix :=
  let S := nSigma rs p u H1 ky vy
  let U := nU rs p u H1 ky vy si co uc
  let V := nV rs p u H H1 H2 ky vy vc
  let O := nOmega si co w
  cyclicFrame S kx ky (Triangular.inverseDiag U.v V.v)
    (Triangular.first U V O) (Triangular.second U V O)

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Nariai
