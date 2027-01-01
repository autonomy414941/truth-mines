module

public import TruthMines.Results.DigitIndependence.Band
public import TruthMines.Results.DigitIndependence.Fractions

/-!
# Sums on a single line of rates and their limits
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

variable [Sampling] {w : Place ℚ} {c : ℝ} {x : Limit}

def line (c a b : ℝ) := b = c*a

/-- Only shifts on the specified line may occur. -/
def sums (w : Place ℚ) (c : ℝ) : Subalgebra ℚ Limit where
  carrier := {x | InBand w (line c) x}
  zero_mem' := InBand.zero
  one_mem' := by simpa using InBand.rat (w := w) (P := line c) (by simp [line]) 1
  add_mem' hx hy := InBand.add hx hy
  mul_mem' hx hy := InBand.mul hx hy fun _ _ _ _ ha hb => by
    unfold line at *
    rw [ha,hb,mul_add]
  algebraMap_mem' a := by
    rw [eq_ratCast]
    exact InBand.rat (by simp [line]) _

theorem mem_sums : x ∈ sums w c ↔ InBand w (line c) x := Iff.rfl

/-- Closure for exponential precision. -/
def limits (R : Subalgebra ℚ Limit) : Subalgebra ℚ Limit where
  carrier := {x | ∃ u, (∀ i, u i ∈ R) ∧ Converges u x}
  zero_mem' := ⟨_,fun _ => R.zero_mem,.const _⟩
  one_mem' := ⟨_,fun _ => R.one_mem,.const _⟩
  add_mem' := by
    rintro x y ⟨u,hu,h⟩ ⟨v,hv,h'⟩
    exact ⟨_,fun i => R.add_mem (hu i) (hv i),h.add h'⟩
  mul_mem' := by
    rintro x y ⟨u,hu,h⟩ ⟨v,hv,h'⟩
    exact ⟨_,fun i => R.mul_mem (hu i) (hv i),h.mul h'⟩
  algebraMap_mem' a := ⟨_,fun _ => R.algebraMap_mem a,.const _⟩

theorem sums_le_limits (w : Place ℚ) (c : ℝ) : sums w c ≤ limits (sums w c) :=
  fun _ h => ⟨_,fun _ => h,.const _⟩

abbrev RationalField (w : Place ℚ) (c : ℝ) := fractions (sums w c)
abbrev LimitField (w : Place ℚ) (c : ℝ) := fractions (limits (sums w c))

theorem rational_le_limit (w : Place ℚ) (c : ℝ) : RationalField w c ≤ LimitField w c :=
  IntermediateField.adjoin_le_iff.mpr fun _ h => in_fractions (sums_le_limits w c h)

end TruthMines.DigitIndependence
