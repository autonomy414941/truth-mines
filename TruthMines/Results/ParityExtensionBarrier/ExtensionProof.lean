module
public import TruthMines.Results.ParityExtensionBarrier.Support
public import TruthMines.Results.ParityExtensionBarrier.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite counterexamples for exact parity extensions. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.ParityExtensionBarrier
noncomputable section

public theorem selective_verified : Claim.selective :=
  selective_from_support support_verified

public theorem simultaneous_verified : Claim.simultaneous :=
  simultaneous_from_support support_verified

public theorem zero_verified : Claim.zero := by
  intro n E _ _ _ F _ _ _ T V C hp hd hi hc hnn
  by_contra! hn
  apply hd.not_ge
  apply selective_verified n E F T V hp hi
  intro s y hy
  obtain ⟨a,ha,hz⟩ := hc s y hy
  exact ⟨a,hz,fun x hx hne => lt_of_le_of_ne (hnn s a ha x hx) (hn s a ha x hx hne).symm⟩

public theorem example_size_verified : Claim.example_size := by
  unfold Claim.example_size
  norm_num

end
end TruthMines.Results.ParityExtensionBarrier
