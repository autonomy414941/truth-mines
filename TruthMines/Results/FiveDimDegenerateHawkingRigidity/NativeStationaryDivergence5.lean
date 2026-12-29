/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeScalarDivergence5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryWaveFields5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma pderiv5_stationary_zero5
    {S : CompactT2HorizonShell3} {f : Vec5→ℝ}
    (hf : ContDiffOn ℝ ∞ f S.collarDomain5)
    (hInv : ∀ s : ℝ,∀ z∈S.collarDomain5,f (z+s • basisVec5 0)=f z)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    pderiv5 0 f x=0 := by
  have h := hasDerivAt_along_basis5 S.isOpen_collarDomain5 hf hx 0
  have he : (fun s : ℝ=>f (x+s • basisVec5 0))=fun _=>f x := funext fun s=>hInv s x hx
  rw [he] at h
  simpa using h.deriv.symm

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
