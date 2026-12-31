module

public import TruthMines.Results.StrictCircle.Barrier
public import TruthMines.Core.Combinatorics.GraphSpectrum.Catalyst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separation in the finite graph semiring, followed by compactness
to obtain a single witness. At stage j the numerator is a multiple
of every positive integer up to j. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.GraphSpectrum Filter Topology
namespace TruthMines.Results.StrictCircle

open TruthMines.Core.Combinatorics.GraphSpectrum.FiniteGraphs

theorem uniform :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p q : ℕ, 0 < p → 2*p < 5*q →
      ∃ f : Graph → ℝ, Spectral Graph.Small f ∧ f (fraction p q) + ε ≤ f (fraction 5 2) := by
  obtain ⟨d,hd,h⟩ := barrier
  have pd : (0:ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨1/d,by positivity,?_⟩
  intro p q hp hpq
  have g := small_fraction 5 2
  have t := small_fraction p q
  have nonempty : (Graph.clique 1).Maps (fraction p q) :=
    ⟨fun _ => (⟨0,hp⟩ : Fin p), fun x y e => (e.ne (Subsingleton.elim (α := Fin 1) x y)).elim⟩
  obtain ⟨f, hf, le⟩ := witness_scaled g t nonempty d (d+1) d (by omega) (h p q hpq)
  rw [Nat.cast_add, Nat.cast_one] at le
  have lb := hf.mono (Graph.small_clique 1) t nonempty
  rw [hf.norm,Nat.cast_one] at lb
  refine ⟨f,hf,?_⟩
  apply (mul_le_mul_iff_right₀ pd).mp
  rw [mul_add,mul_div_cancel₀ _ pd.ne']
  linarith

end TruthMines.Results.StrictCircle
