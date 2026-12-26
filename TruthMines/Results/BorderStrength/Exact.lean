module

public import TruthMines.Results.BorderStrength.Representation
public import TruthMines.Results.BorderStrength.Obstruction

/-! Exact strength from the obstruction for the quadratic map. -/

@[expose] public section

open Finset MvPolynomial TruthMines.Core.Algebra.PolynomialStrength.Quartic

namespace TruthMines.Results.BorderStrength

noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] [CharZero K]

theorem lower (w : I → J → K) (hw : Separates w)
    (hw' : ∀ j, ∑ i, w i j ≠ 0) (hn : 4 ≤ Fintype.card I)
    (hd : Fintype.card I + 4 * (Fintype.card I - 1) ≤ Fintype.card J + 3)
    {s : ℕ} (h : Splits (quartic w) s) : Fintype.card I ≤ s := by
  by_contra! hlt
  obtain ⟨A,B,hA,hB,L,F,hc,hs,he⟩ := representation h
  let l : (I → K) →ₗ[K] (I ⊕ J → K) := left J
  let r : (J → K) →ₗ[K] (I ⊕ J → K) := right I
  refine obstruction hw F hs l r (L.comp l) (L.comp r) ?_ hw' hn hd (by omega)
  intro x hx y hy
  have hh : L (l x + r y) = 0 := by
    rw [map_add,show L (l x) = 0 from hx,show L (r y) = 0 from hy,zero_add]
  exact (he _ hh).trans (congrArg (2 * ·) (value w x y))

theorem exact_strength (w : I → J → K) (hw : Separates w)
    (hw' : ∀ j, ∑ i, w i j ≠ 0) (hn : 4 ≤ Fintype.card I)
    (hd : Fintype.card I + 4 * (Fintype.card I - 1) ≤ Fintype.card J + 3) :
    strength (quartic w) = Fintype.card I := by
  let S := {r | Splits (quartic w) r}
  exact Nat.le_antisymm (Nat.sInf_le (s := S) (upper w))
    (lower w hw hw' hn hd (Nat.sInf_mem (s := S) ⟨_,upper w⟩))

end
end TruthMines.Results.BorderStrength
