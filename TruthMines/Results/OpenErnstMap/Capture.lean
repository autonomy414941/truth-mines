module

public import TruthMines.Results.OpenErnstMap.Scalar

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.OpenErnstMap

/-! # The normal component and the two winding alternatives -/

open Frozen

variable {g : Sym2Field4} {U : Set Vec4} {ψ : Scalar} {p : Vec4} {Z : Height}
  {n : ℕ}

def normal (g : Sym2Field4) (p : Vec4) (Z : Height) :=
  entry g 2 ∘ diskMap Z p

lemma entry_eq (g : Sym2Field4) (p : Vec4) (Z : Height) (i : Jx) :
    entry g i ∘ diskMap Z p = component (onDisk g Z) (0,p) i.succ := by
  funext w
  exact (state_entry g i (diskMap Z p w)).symm

lemma discrepancy_order {a z : Plane → ℂ} (ha : ContinuousAt a 0) (hz : Order n z) :
    Order n (fun w => discrepancyTerm (a w) (z w)) :=
  (mapped (mapped hz Complex.reCLM) Complex.ofRealCLM).add
    (order_mul_continuous_left ha (mapped (mapped hz Complex.imCLM) Complex.ofRealCLM))

namespace Lifted
variable (h : Lifted g U ψ p Z)
include h

lemma symbol_zero : coefficient (onDisk g Z) (0,p) 0 = symb g p := by
  change symb g (diskMap Z p 0) = _
  rw [disk_zero h.lift]

end Lifted

def Term (a : ℂ) (F : Plane → ℂ) (n : ℕ) :=
  ∃ b : ℂ, b ≠ 0 ∧ Order (n+1) (fun w => F w - b * lin a w ^ n)

def EitherDisk (a : ℂ) (F V : Plane → ℂ) :=
  (∃ n, 0 < n ∧ Term a F n) ∨ (∃ k, 0 < k ∧ Order (2*k+1) F ∧ Term a V k)

end TruthMines.Results.OpenErnstMap
end
