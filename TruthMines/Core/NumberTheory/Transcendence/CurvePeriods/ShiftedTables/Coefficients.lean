module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.ShiftSpace
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Coefficient spaces of shifted blocks

The coefficient module is the linear span of a multiplicative family of
shifts. Independence is measured after passing to sampling germs.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open Filter
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)
open scoped Classical

variable {K A : Type} [Field K] [NumberField K] [Sampling]

/-- Coefficients using a specified multiplicative family of shifts. -/
def coeffOn (S : Submonoid (ℕ → K)) : Submodule K (ℕ → K) :=
  Submodule.span K (S : Set (ℕ → K))

/-- Linear combinations of shifts form a ring. -/
def coeff (K : Type) [Field K] [NumberField K] : Submodule K (ℕ → K) :=
  coeffOn (shifts K)

theorem coeff_mem {u : ℕ → K} (hu : u ∈ shifts K) : u ∈ coeff K := Submodule.subset_span hu

omit [NumberField K] [Sampling] in
theorem coeffOn_mul {S : Submonoid (ℕ → K)} {u v : ℕ → K} (hu : u ∈ coeffOn S) (hv : v ∈ coeffOn S) :
    u * v ∈ coeffOn S := by
  have hS : (Algebra.adjoin K (S : Set (ℕ → K))).toSubmodule = coeffOn S := by
    simpa only [coeffOn, S.closure_eq] using (Algebra.adjoin_eq_span K (S : Set (ℕ → K)))
  rw [← hS] at hu hv ⊢
  exact (Algebra.adjoin K (S : Set (ℕ → K))).mul_mem hu hv

theorem coeff_mul {u v : ℕ → K} (hu : u ∈ coeff K) (hv : v ∈ coeff K) :
    u * v ∈ coeff K :=
  coeffOn_mul (S := shifts K) hu hv

theorem coeff_moderate {u : ℕ → K} (hu : u ∈ coeff K) : Moderate u := by
  unfold coeff coeffOn at hu
  induction hu using Submodule.span_induction with
  | zero => exact Moderate.const 0
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul c _ _ h => exact (Moderate.const c).mul h
  | mem _ h => exact h.1

omit [NumberField K] [Sampling] in
theorem mul_mem_shiftedBy {S : Submonoid (ℕ → K)} (x : A → ℕ → K) (a : A) {u : ℕ → K} (hu : u ∈ coeffOn S) :
    x a * u ∈ shiftedBy S x := by
  unfold coeffOn at hu
  induction hu using Submodule.span_induction with
  | zero => rw [mul_zero]; exact (shiftedBy S x).zero_mem
  | add _ _ _ _ ha hb => rw [mul_add]; exact (shiftedBy S x).add_mem ha hb
  | smul _ _ _ h => rw [mul_smul_comm]; exact (shiftedBy S x).smul_mem _ h
  | mem _ h => exact mem_shiftedBy x a h

theorem mul_mem_shifted (x : A → ℕ → K) (a : A) {u : ℕ → K} (hu : u ∈ coeff K) :
    x a * u ∈ shifted x :=
  mul_mem_shiftedBy (S := shifts K) x a hu

/-- Independence on germs over the span of a multiplicative family. -/
def FreeOn [Fintype A] (S : Submonoid (ℕ → K)) (x : A → ℕ → K) : Prop :=
  ∀ c : A → ℕ → K, (∀ a, c a ∈ coeffOn S) →
    atScale (∑ a, x a * c a) = 0 → ∀ a, atScale (c a) = 0

/-- No relation among the blocks with shift coefficients, even on germs. -/
def Free [Fintype A] (x : A → ℕ → K) : Prop :=
  FreeOn (shifts K) x

omit [NumberField K] in
theorem ne_along {x : ℕ → K} (hx : atScale x ≠ 0) : ∀ᶠ n in along, x n ≠ 0 :=
  Ultrafilter.eventually_not.mpr (fun h => hx (((atScale_eq (y := 0)).mpr h).trans (map_zero _)))

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
