module

public import TruthMines.Results.ChainSandglass.Statement
import TruthMines.Results.ChainSandglass.Upper

/-!
# The Sandglass Conjecture on products of odd-sized chains

Allow arbitrary and unequal chain sizes 2kᵢ+1, including
one-element factors. A full sandglass centered at the tuple
of middle elements attains the largest product under recovery.
The upper bound even holds for fixed-opposite-message decoding.
-/

noncomputable section

namespace TruthMines.Results.ChainSandglass

open Finset Real TruthMines.ChainSandglass
open scoped Classical

section Helpers

variable {I : Type*} [Fintype I] (k : I → ℕ)

private theorem mem_top (a : OddBox k) :
    a ∈ topHalf k ↔ center k ≤ a := by
  simp only [topHalf,Fintype.mem_piFinset,mem_Ici]
  rfl

private theorem mem_bottom (b : OddBox k) :
    b ∈ bottomHalf k ↔ b ≤ center k := by
  simp only [bottomHalf,Fintype.mem_piFinset,mem_Iic]
  rfl

private theorem top_card : (topHalf k).card = ∏ i, (k i+1) := by
  rw [topHalf,Fintype.card_piFinset]
  apply prod_congr rfl
  intro i _
  rw [Fin.card_Ici]
  change 2*k i+1-k i = _
  omega

private theorem bottom_card : (bottomHalf k).card = ∏ i, (k i+1) := by
  rw [bottomHalf,Fintype.card_piFinset]
  exact prod_congr rfl fun i _ ↦ Fin.card_Iic _

end Helpers

/-- Each chain with m elements costs at most ((m+1)/2)².
The fixed-opposite-message condition suffices. -/
public theorem cancels_bound.{u} : Claim.cancels_bound.{u} :=
  fun h ↦ TruthMines.ChainSandglass.cancels_bound h

public theorem optimal.{u} : Claim.optimal.{u} := by
  intro I _ k F G h
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_prod]
  refine (TruthMines.ChainSandglass.cancels_bound h).trans_eq ?_
  apply prod_congr rfl
  intro i _
  push_cast
  ring

/-- Attainment by the full sandglass, and the bound for every
recovering pair in the sense of Ahlswede and Simonyi. -/
public theorem odd_sandglass.{u} : Claim.odd_sandglass.{u} := by
  intro I _ k
  have he : (topHalf k).card * (bottomHalf k).card = ∏ i, (k i+1)^2 := by
    rw [top_card,bottom_card,prod_pow,pow_two]
  refine ⟨?_,he,?_⟩
  · intro a ha b hb
    have hh := ((mem_bottom k b).mp hb).trans ((mem_top k a).mp ha)
    exact ⟨sup_eq_left.mpr hh,inf_eq_right.mpr hh⟩
  intro F G h
  rw [he]
  exact optimal k ⟨fun b hb a ha a' ha' ↦ (h a ha b hb a' ha' b hb).1,
    fun a ha b hb b' hb' ↦ (h a ha b hb a ha b' hb').2⟩

end TruthMines.Results.ChainSandglass
