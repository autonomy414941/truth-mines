module

public import TruthMines.PairedTrees.FiniteTests
public import TruthMines.PairedTrees.Exceptional

/-! Exponential obstruction to characteristic-zero component cancellation.

See Mghirbi and Douglas, arXiv:2611.04599, Section 8, especially the
possibilities left after Corollary 8.2, and Lee and Miasnikov,
arXiv:2612.02155, Section 9 and Question 10.1.

The conclusion concerns the simultaneous-step mechanism. Additional
identifications in a group quotient are outside its scope. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.PairedTrees

open scoped ComplexOrder

variable {T A B : Type} {P S : T → Type} [Fintype T] [Fintype A] [Fintype B]
    {a : Model A P} {b : Model B S}

variable [∀ t, Fintype (P t)] [∀ t, Fintype (S t)]

/-- Fix finite matching types and port classes on each side. Suppose
that the sums of squared word probabilities are summable. There is a
constant K depending only on the two models with the following property.

If every type on both sides has at least a fraction ρ of its population
plus 2mK+1 further copies, the fraction of configurations admitting **any**
pair of nonzero complex type weightings balancing every simultaneous
component is at most `#Tests * (1 - (ρ²)^K)^m`. The matchings are uniform
and independent. This is a count inequality, so no probability on an
empty configuration space is needed.

For fixed positive type proportions one may take ρ below their minimum
and m linear in the smaller population. The exceptional fraction is then
exponentially small. -/
theorem rare_cancellation (ha : a.WordDecay) (hb : b.WordDecay) :
    ∃ K : ℕ, 0 < K ∧
      ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
        (d : Population a b X Y) (ρ : ℝ) (m : ℕ), 0 < ρ → ρ ≤ 1 →
        d.Enough ρ (m * K) →
        (d.exceptional.card : ℝ) ≤
          Fintype.card (Tests A B P S) * ((1 - (ρ ^ 2) ^ K) ^ m * Fintype.card d.Config) := by
  obtain ⟨W, hw, htest⟩ := finite_tests a b ha hb
  choose n hn using fun i => Population.can_detect (hw i)
  obtain ⟨N, hN⟩ := Finite.exists_le n
  let K := N + 1
  refine ⟨K, Nat.succ_pos _, ?_⟩
  intro X Y _ _ _ _ d ρ m hp h1 hd
  refine d.union_bound W htest fun i =>
    d.misses_bound (n := K) (m := m) (L := m * K) _
      (pow_le_one₀ hp.le h1) ?_ le_rfl
  intro l hl
  have hi : n i ≤ K := (hN i).trans (Nat.le_succ N)
  have ht := hn i d hd hp l (by omega)
  simpa only [Nat.sub_add_cancel hi] using ht.pad (K - n i)

end TruthMines.PairedTrees
