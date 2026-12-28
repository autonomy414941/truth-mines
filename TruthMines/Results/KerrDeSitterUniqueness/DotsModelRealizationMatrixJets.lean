/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationScalarJets
import Mathlib.Tactic
@[expose] public noncomputable section
open Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
open ScalarJet
abbrev JetMatrix := Matrix OrbitSlot OrbitSlot ScalarJet

def jetSym (a b c : ScalarJet) : JetMatrix := !![a,b;b,c]

def jetVal (J : JetMatrix) : OrbitMatrix := Matrix.of (fun i j=>(J i j).v)
def jetFirst (J : JetMatrix) (d : OrbitSlot) : OrbitMatrix := Matrix.of (fun i j=>(J i j).d d)
def jetSecond (J : JetMatrix) (d e : OrbitSlot) : OrbitMatrix := Matrix.of (fun i j=>(J i j).dd d e)

theorem actual_block_value (Q : OrbitPlane→OrbitMatrix) (p : OrbitPlane) (J : JetMatrix)
    (h : ∀ i j,actual (fun z=>Q z i j) p=J i j) : Q p=jetVal J := by
  ext i j
  exact congrArg ScalarJet.v (h i j)
theorem actual_block_first (Q : OrbitPlane→OrbitMatrix) (p : OrbitPlane) (J : JetMatrix)
    (h : ∀ i j,actual (fun z=>Q z i j) p=J i j) (d : OrbitSlot) : firstBlock Q p d=jetFirst J d := by
  ext i j
  exact congrArg (fun t:ScalarJet=>t.d d) (h i j)
theorem actual_block_second (Q : OrbitPlane→OrbitMatrix) (p : OrbitPlane) (J : JetMatrix)
    (h : ∀ i j,actual (fun z=>Q z i j) p=J i j) (d e : OrbitSlot) : secondBlock Q p d e=jetSecond J d e := by
  ext i j
  exact congrArg (fun t:ScalarJet=>t.dd d e) (h i j)

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
