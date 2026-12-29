module

public import TruthMines.Results.SwapCodes.Code

/-!
# An alphabet-sensitive space lower bound for swap-only consensus

A nondeterministic solo-terminating protocol on b bits and t trits
with q proposal values yields q+1 words separated by at least n−1.
Apply the mixed Plotkin bound. In particular, even binary consensus
needs at least ⌈3(n−1)/2⌉ binary swap-only objects.
-/

@[expose] public section

namespace TruthMines.Results.SwapCodes

open MixedHammingCodes.BinarySections

variable {n b t q : ℕ} {S C : Type}

/-- The tradeoff for q proposal values. Both kinds of objects
support only swaps, and the algorithm can have arbitrary private
state and private choices. -/
theorem lower_proof (hn : 2 ≤ n) (hq : 2 ≤ q)
    (M : Protocol n b t q S C) (hs : M.Safe) (ht : M.SoloTerminating) :
    (q+1) * (q * (n-1)) ≤
      b * (((q+1)*(q+1)) / 2) + t * ((2*((q+1)*(q+1))) / 3) := by
  obtain ⟨_,h⟩ := Protocol.code hn hq hs ht
  simpa [cap] using plotkin h

/-- For binary inputs the exact coefficients are 2 per bit
and 3 per trit against a requirement of 3(n−1). -/
theorem binary_proof (hn : 2 ≤ n) (M : Protocol n b t 2 S C)
    (hs : M.Safe) (ht : M.SoloTerminating) :
    3 * (n-1) ≤ 2*b + 3*t := by
  have := lower_proof hn (by decide) M hs ht
  omega

end TruthMines.Results.SwapCodes
