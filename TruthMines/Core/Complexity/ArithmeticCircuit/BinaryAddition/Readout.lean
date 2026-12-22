module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BinaryAddition.Compile

/-!
# Reading the actual low bits on the final addition layer

The least significant bit reuses the XOR already computed in the first
layer. Each other output needs exactly one additional XOR with the
incoming carry. The final high carry is available before this layer.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.BinaryAddition
open Brent

variable {n m T : ℕ}

abbrev sumBit (i : Fin n) : Meaning n := fun x y => (x+y).getLsbD i.val
abbrev nextCarry (i : Fin n) : Meaning n := fun x y => BitVec.carry (i.val+1) x y false

structure Readout (D : ADag n m) (k T : ℕ) where
  ext : Expansion D (k-1) (T+1)
  sums : ∀ i : Fin n, i.val<k → Signal ext.dag (sumBit i) (T+1)

/-- Append a single physical layer. The low bit costs no *additional*
gate; even at width one there is a real separate final carry. -/
theorem readout (D : ADag n m) (hT : 1≤T)
    (raw : ∀ i : Fin n, Signal D (parity i) 1)
    (carry : ∀ i : Fin n, Signal D (nextCarry i) T) (k : ℕ) (hk : k≤n) :
    Nonempty (Readout D k T) := by
  induction k with
  | zero =>
    exact ⟨⟨(Expansion.ident D).relax le_rfl (Nat.zero_le _),fun i hi => False.elim (by omega)⟩⟩
  | succ k ih =>
    cases k with
    | zero =>
      let j : Fin n := ⟨0,by omega⟩
      let E := (Expansion.ident D).relax (w':=0) le_rfl (t':=T+1) (Nat.zero_le _)
      refine ⟨⟨E,?_⟩⟩
      intro i hi
      have ij : i=j := Fin.ext (by dsimp [j]; omega)
      subst i
      exact ((raw j).later (by omega : 1≤T+1)).relabel (by
        intro x y; simpa [parity,j] using native_sum x y j)
    | succ a =>
      obtain ⟨P⟩ := ih (by omega)
      let i : Fin n := ⟨a+1,by omega⟩
      let p : Fin n := ⟨a,by omega⟩
      obtain ⟨G,⟨v⟩⟩ := xorGate ((raw i).keep P.ext.toBuilder) ((carry p).keep P.ext.toBuilder)
      let E := (P.ext.follow G).relax (w':=a+2-1) (by omega) (t':=T+1) (by omega)
      refine ⟨⟨E,?_⟩⟩
      intro j hj
      by_cases h : j.val<a+1
      · exact (P.sums j h).keep G.toBuilder
      · have ji : j=i := Fin.ext (by dsimp [i]; omega)
        subst j
        exact (v.later (by omega : max 1 T+1≤T+1)).relabel (by
          intro x y; exact native_sum x y i)

end TruthMines.Core.Complexity.DivisionFree.BinaryAddition
