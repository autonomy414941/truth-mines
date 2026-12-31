module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Coordinates
public import Mathlib.Algebra.Algebra.Operations

/-!
# A filtration with small parameters

The first set of generators consists of linear combinations over a specified field F of
a fixed finite list of rational sequences and the constant 1. Among them
we single out all parameters decaying at least as fast as `exp (-n)`. In
the filtration, small parameters cost no degree. At any fixed precision,
only finitely many powers of them can contribute.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open TruthMines.Core.Combinatorics.Words (Sampling)

open Core.NumberTheory.Transcendence

variable {F : IntermediateField ℚ ℂ}

variable {ι κ : Type} {x : ι → ℕ → ℚ} {y : κ → ℕ → ℚ}
  {k l : ℕ} {a b : ℝ}

/-- The F-linear span of the coordinates and the constants. -/
def generators (F : IntermediateField ℚ ℂ) (x : ι → ℕ → ℚ) : Submodule F (ℕ → ℂ) :=
  1 ⊔ Submodule.span F (Set.range (complexify ∘ x))

/-- The exponentially small elements of the generating space. -/
def parameters (F : IntermediateField ℚ ℂ) [Sampling] (x : ι → ℕ → ℚ) : Submodule F (ℕ → ℂ) :=
  generators F x ⊓ (growth (-1)).restrictScalars F

/-- Polynomials of degree at most `k` in the generators, with arbitrary
polynomial dependence on the small parameters. -/
def level (F : IntermediateField ℚ ℂ) [Sampling] (x : ι → ℕ → ℚ) (k : ℕ) : Submodule F (ℕ → ℂ) :=
  ⨆ j : ℕ, generators F x ^ k * parameters F x ^ j

theorem one_le_generators : 1 ≤ generators F x := le_sup_left

theorem mem_generators (x : ι → ℕ → ℚ) (i : ι) : complexify (x i) ∈ generators F x :=
  (show Submodule.span F (Set.range (complexify ∘ x)) ≤ generators F x from le_sup_right)
    (Submodule.subset_span (Set.mem_range_self i))

theorem generators_mono (h : Set.range x ⊆ Set.range y) : generators F x ≤ generators F y := by
  apply sup_le_sup_left
  apply Submodule.span_mono
  rw [Set.range_comp, Set.range_comp]
  exact Set.image_mono h

variable [Sampling]

theorem level_mono (h : k ≤ l) : level F x k ≤ level F x l :=
  iSup_mono fun _ => mul_le_mul' (pow_le_pow_right' one_le_generators h) le_rfl

theorem level_mono_coords (h : Set.range x ⊆ Set.range y) : level F x k ≤ level F y k :=
  iSup_mono fun _ => mul_le_mul' (pow_le_pow_left' (generators_mono h) _)
    (pow_le_pow_left' (inf_le_inf_right _ (generators_mono h)) _)

theorem pow_le_level : generators F x ^ k ≤ level F x k := by
  simpa only [level, pow_zero, mul_one] using
    le_iSup (fun j : ℕ => generators F x ^ k * parameters F x ^ j) 0

theorem level_mul : level F x k * level F x l ≤ level F x (k + l) := by
  unfold level
  rw [Submodule.iSup_mul]
  refine iSup_le fun i => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => le_iSup_of_le (i + j) ?_
  rw [pow_add, pow_add, mul_mul_mul_comm]

theorem growth_mul_le {M N : Submodule F (ℕ → ℂ)}
    (hm : M ≤ (growth a).restrictScalars F)
    (hn : N ≤ (growth b).restrictScalars F) :
    M * N ≤ (growth (a + b)).restrictScalars F :=
  Submodule.mul_le.mpr fun _ hu _ hv => growth.mul (hm hu) (hn hv)

theorem growth_pow_le {M : Submodule F (ℕ → ℂ)}
    (hm : M ≤ (growth a).restrictScalars F) (k : ℕ) :
    M ^ k ≤ (growth (k * a)).restrictScalars F := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, Submodule.one_le]; exact growth.one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact growth_mul_le ih hm

theorem level_term_growth {H : ℝ}
    (hx : generators F x ≤ (growth H).restrictScalars F) (k j : ℕ) :
    generators F x ^ k * parameters F x ^ j ≤ (growth (k * H - j)).restrictScalars F := by
  have ht : parameters F x ≤ (growth (-1)).restrictScalars F := inf_le_right
  simpa only [mul_neg, mul_one, sub_eq_add_neg] using
    growth_mul_le (growth_pow_le hx k) (growth_pow_le ht j)

theorem level_growth {H : ℝ} (hx : generators F x ≤ (growth H).restrictScalars F) (k : ℕ) :
    level F x k ≤ (growth (k * H)).restrictScalars F :=
  iSup_le fun j => (level_term_growth hx k j).trans fun _ hu =>
    growth.mono (sub_le_self _ (Nat.cast_nonneg j)) hu

/-- At precision `w`, the level is already represented by polynomials of
ordinary degree at most `k + J` once `J ≥ k H + w`. -/
theorem truncate_level {H w : ℝ} {J : ℕ} {R : Submodule F (ℕ → ℂ)}
    (hr : R ≤ (growth 0).restrictScalars F)
    (hx : generators F x ≤ (growth H).restrictScalars F) (hJ : k * H + w ≤ J) :
    (level F x k * R).map ((sample w).restrictScalars F) ≤
      (generators F x ^ (k + J) * R).map ((sample w).restrictScalars F) := by
  rw [Submodule.map_le_iff_le_comap, level, Submodule.iSup_mul]
  refine iSup_le fun j => ?_
  by_cases hj : j ≤ J
  · have ht : parameters F x ≤ generators F x := inf_le_left
    have h := mul_le_mul' (le_refl (generators F x ^ k))
      ((pow_le_pow_left' ht j).trans (pow_le_pow_right' one_le_generators hj))
    rw [← pow_add] at h
    exact (mul_le_mul' h le_rfl).trans (Submodule.le_comap_map _ _)
  · intro u hu
    have hsmall : u ∈ growth (-w) := by
      have hh : (J : ℝ) ≤ j := by exact_mod_cast le_of_not_ge hj
      exact growth.mono (by linarith : k * H - (j : ℝ) + 0 ≤ -w)
        (growth_mul_le (level_term_growth hx k j) hr hu)
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, sample_eq_zero.mpr hsmall]
    exact Submodule.zero_mem _

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
