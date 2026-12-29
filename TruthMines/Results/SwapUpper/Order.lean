module

public import TruthMines.Results.SwapUpper.Transfer

/-!
# Sharp order for swap-only consensus

For n processes and a q-element alphabet the number of binary
swap-only objects is of order n + log q. The existential upper
and universal lower statements use the same operation semantics.
-/

@[expose] public section

namespace TruthMines.Results.SwapUpper

open MixedHammingCodes.BinarySections

/-- A deterministic implementation using at most m binary swaps
exists for some m ≤ 25n + 3h + 1 when q proposals fit in h bits.
Every implementation on b bits must have 2b ≥ 3(n-1) and 2^b ≥ q+1,
even allowing private choices and existential solo termination. -/
theorem bounds_proof (n q h : ℕ) (hn : 2 ≤ n) (hq : 2 ≤ q) (size : q ≤ 2^h) :
    (∃ (m : ℕ) (S : Type) (M : SwapCodes.Protocol n m 0 q S Unit),
      m ≤ 25*n + 3*h + 1 ∧ M.Safe ∧ M.SoloTerminating) ∧
    ∀ (b : ℕ) (S C : Type) (M : SwapCodes.Protocol n b 0 q S C),
      M.Safe → M.SoloTerminating → 3 * (n-1) ≤ 2*b ∧ q+1 ≤ 2^b := by
  refine ⟨unified n q h size,?_⟩
  intro b S C M safe solo
  obtain ⟨w,sep⟩ := SwapCodes.Protocol.code hn hq safe solo
  constructor
  · let f : Fin 3 → Fin (q+1) := Fin.castLE (by omega)
    have inj : Function.Injective f := fun _ _ e => Fin.ext (congrArg (@Fin.val (q+1)) e)
    have bound := plotkin (w := w ∘ f) (d := n-1) (fun i j ne => sep _ _ (inj.ne ne))
    unfold cap at bound
    omega
  have inj : Function.Injective w := by
    intro i j e
    by_contra ne
    have := sep i j ne
    rw [e] at this
    simp [distance,hamming] at this
    omega
  simpa [MixedHammingCodes.BinarySections.Word] using Fintype.card_le_of_injective w inj

end TruthMines.Results.SwapUpper
