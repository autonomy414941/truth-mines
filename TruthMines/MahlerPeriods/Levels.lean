module

public import TruthMines.MahlerPeriods.Coordinates
public import Mathlib.Algebra.Algebra.Operations

/-!
# A filtration with small parameters

The first set of generators consists of algebraic linear combinations of
a fixed finite list of rational sequences and the constant 1. Among them
we single out all parameters decaying at least as fast as `exp (-n)`. In
the filtration, small parameters cost no degree. At any fixed precision,
only finitely many powers of them can contribute.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence

variable {ι κ : Type} {x : ι → ℕ → ℚ} {y : κ → ℕ → ℚ}
  {k l : ℕ} {a b : ℝ}

/-- The algebraic linear span of the coordinates and the constants. -/
def generators (x : ι → ℕ → ℚ) : Submodule qbar (ℕ → ℂ) :=
  1 ⊔ Submodule.span qbar (Set.range (complexify ∘ x))

/-- The exponentially small elements of the generating space. -/
def parameters [Sampling] (x : ι → ℕ → ℚ) : Submodule qbar (ℕ → ℂ) :=
  generators x ⊓ (growth (-1)).restrictScalars qbar

/-- Polynomials of degree at most `k` in the generators, with arbitrary
polynomial dependence on the small parameters. -/
def level [Sampling] (x : ι → ℕ → ℚ) (k : ℕ) : Submodule qbar (ℕ → ℂ) :=
  ⨆ j : ℕ, generators x ^ k * parameters x ^ j

theorem one_le_generators : 1 ≤ generators x := le_sup_left

theorem mem_generators (x : ι → ℕ → ℚ) (i : ι) : complexify (x i) ∈ generators x :=
  (show Submodule.span qbar (Set.range (complexify ∘ x)) ≤ generators x from le_sup_right)
    (Submodule.subset_span (Set.mem_range_self i))

theorem generators_mono (h : Set.range x ⊆ Set.range y) : generators x ≤ generators y := by
  apply sup_le_sup_left
  apply Submodule.span_mono
  rw [Set.range_comp, Set.range_comp]
  exact Set.image_mono h

variable [Sampling]

theorem level_mono (h : k ≤ l) : level x k ≤ level x l :=
  iSup_mono fun _ => mul_le_mul' (pow_le_pow_right' one_le_generators h) le_rfl

theorem level_mono_coords (h : Set.range x ⊆ Set.range y) : level x k ≤ level y k :=
  iSup_mono fun _ => mul_le_mul' (pow_le_pow_left' (generators_mono h) _)
    (pow_le_pow_left' (inf_le_inf_right _ (generators_mono h)) _)

theorem pow_le_level : generators x ^ k ≤ level x k := by
  simpa only [level, pow_zero, mul_one] using
    le_iSup (fun j : ℕ => generators x ^ k * parameters x ^ j) 0

theorem level_mul : level x k * level x l ≤ level x (k + l) := by
  unfold level
  rw [Submodule.iSup_mul]
  refine iSup_le fun i => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => le_iSup_of_le (i + j) ?_
  rw [pow_add, pow_add, mul_mul_mul_comm]

theorem growth_mul_le {M N : Submodule qbar (ℕ → ℂ)}
    (hm : M ≤ (growth a).restrictScalars qbar)
    (hn : N ≤ (growth b).restrictScalars qbar) :
    M * N ≤ (growth (a + b)).restrictScalars qbar :=
  Submodule.mul_le.mpr fun _ hu _ hv => growth.mul (hm hu) (hn hv)

theorem growth_pow_le {M : Submodule qbar (ℕ → ℂ)}
    (hm : M ≤ (growth a).restrictScalars qbar) (k : ℕ) :
    M ^ k ≤ (growth (k * a)).restrictScalars qbar := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, Submodule.one_le]; exact growth.one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact growth_mul_le ih hm

theorem level_term_growth {H : ℝ}
    (hx : generators x ≤ (growth H).restrictScalars qbar) (k j : ℕ) :
    generators x ^ k * parameters x ^ j ≤ (growth (k * H - j)).restrictScalars qbar := by
  have ht : parameters x ≤ (growth (-1)).restrictScalars qbar := inf_le_right
  simpa only [mul_neg, mul_one, sub_eq_add_neg] using
    growth_mul_le (growth_pow_le hx k) (growth_pow_le ht j)

theorem level_growth {H : ℝ} (hx : generators x ≤ (growth H).restrictScalars qbar) (k : ℕ) :
    level x k ≤ (growth (k * H)).restrictScalars qbar :=
  iSup_le fun j => (level_term_growth hx k j).trans fun _ hu =>
    growth.mono (sub_le_self _ (Nat.cast_nonneg j)) hu

/-- At precision `w`, the level is already represented by polynomials of
ordinary degree at most `k + J` once `J ≥ k H + w`. -/
theorem truncate_level {H w : ℝ} {J : ℕ} {R : Submodule qbar (ℕ → ℂ)}
    (hr : R ≤ (growth 0).restrictScalars qbar)
    (hx : generators x ≤ (growth H).restrictScalars qbar) (hJ : k * H + w ≤ J) :
    (level x k * R).map ((sample w).restrictScalars qbar) ≤
      (generators x ^ (k + J) * R).map ((sample w).restrictScalars qbar) := by
  rw [Submodule.map_le_iff_le_comap, level, Submodule.iSup_mul]
  refine iSup_le fun j => ?_
  by_cases hj : j ≤ J
  · have ht : parameters x ≤ generators x := inf_le_left
    have h := mul_le_mul' (le_refl (generators x ^ k))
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

end TruthMines.MahlerPeriods
