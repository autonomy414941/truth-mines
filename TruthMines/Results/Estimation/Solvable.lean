module

public import TruthMines.Results.Estimation.Affine
public import TruthMines.Results.Estimation.Differentiation
public import TruthMines.Results.Estimation.Radical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Multipliers in solvable ideals

The carré du champ sends a multiplier in any ideal I into [I,I],
since the diffusion preserves I by commutation. Descend the derived
series using the bounded-derivative criterion for affineness.
There is no bound on differential order in this step. -/

@[expose] public noncomputable section

open scoped Classical ContDiff RealInnerProductSpace
open Finset Module LieAlgebra
namespace TruthMines.Results.Estimation

attribute [local instance high] lieRingSelfModule

variable {V : Type*} [Fintype V]

variable [DecidableEq V] {E : Operators V} [FiniteDimensional ℝ E] {L : Op V}

theorem solvable_affine (hL : Euclidean L) (hl : L ∈ E)
    (I : LieIdeal ℝ E) [IsSolvable I] {f : Smooth V} (a : E) (ha : a ∈ I)
    (he : a.val = mult f) : IsAffine f := by
  obtain ⟨k, hk⟩ := IsSolvable.solvable ℝ I
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  suffices hh : ∀ n : ℕ, n ≤ k → ∀ (g : Smooth V) (b : E), b ∈ derivedSeriesOfIdeal ℝ E n I →
      b.val = mult g → IsAffine g by exact hh 0 (Nat.zero_le k) f a ha he
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self =>
    intro g b hb hbg
    rw [hk, LieSubmodule.mem_bot] at hb
    have hg : g = 0 := mult_injective (by rw [← hbg, hb, mult_zero]; rfl)
    exact ⟨0, 0, by simp [hg]⟩
  | of_succ n _ ih =>
    intro g b hb hbg
    have hgm : mult g ∈ E := hbg ▸ b.property
    refine affine_of_gradient g (hL.eventual_zero hl hgm) ?_
    let l : E := ⟨L, hl⟩
    let J := derivedSeriesOfIdeal ℝ E n I
    apply ih (gamma g g) ⁅⁅l, b⁆, b⁆
    · rw [derivedSeriesOfIdeal_succ]
      exact LieSubmodule.lie_mem_lie (J.lie_mem hb) hb
    · rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, hbg]
      exact hL g g

end TruthMines.Results.Estimation
