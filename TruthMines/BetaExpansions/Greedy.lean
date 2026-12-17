module

public import TruthMines.BetaExpansions.Dynamics

/-!
# Greedy expansions in real algebraic bases

The initial state may equal one. The digits are numbered from zero,
so digit i has weight β^(-(i+1)). A terminating expansion is followed
by zeros.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaExpansions

open Core.NumberTheory.Transcendence.CurvePeriods Core.Combinatorics.Words Filter IntermediateField
open scoped Classical

variable {β x : ℝ}

/-- Iterates of the β-transformation, including its value at the right endpoint. -/
def state (β x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => Int.fract (β * state β x n)

/-- Greedy Rényi digits. -/
def greedy (β x : ℝ) (i : ℕ) := ⌊β * state β x i⌋

theorem state_mem (β : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    state β x n ∈ Set.Icc (0 : ℝ) 1 := by
  cases n with
  | zero => exact hx
  | succ n => exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

theorem greedy_finite (hβ : 1 < β) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (Set.range (greedy β x)).Finite := by
  have hp := zero_le_one.trans hβ.le
  apply (Set.finite_Icc (0 : ℤ) ⌊β⌋).subset
  rintro _ ⟨i,rfl⟩
  have hi := state_mem β hx i
  exact ⟨Int.floor_nonneg.mpr (mul_nonneg hp hi.1),
    Int.floor_mono (mul_le_of_le_one_right hp hi.2)⟩

theorem recursion (hβ : 1 < β) (x : ℝ) (i : ℕ) :
    (β : ℂ) * state β x i =
      (greedy β x i : ℂ) + (β : ℂ)⁻¹ * ((β : ℂ) * state β x (i+1)) := by
  have hne : (β : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hβ).ne'
  rw [inv_mul_cancel_left₀ hne, ← Complex.ofReal_mul, ← Complex.ofReal_intCast,
    ← Complex.ofReal_add]
  exact congrArg Complex.ofReal (Int.floor_add_fract _).symm

/-- Realize a contracting reciprocal in a number field with the
chosen embedding into ℂ. -/
theorem reciprocal_base (ha : IsAlgebraic ℚ β) (hβ : 1 < β) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (b : K),
      algebraMap K ℂ b = (β : ℂ) ∧ b ≠ 0 ∧ ‖algebraMap K ℂ (b⁻¹)‖ < 1 := by
  have hβ' : IsAlgebraic ℚ (β : ℂ) := ha.algebraMap
  let K := ℚ⟮(β : ℂ)⟯
  let _ : FiniteDimensional ℚ K := adjoin.finiteDimensional hβ'.isIntegral
  let _ : NumberField K := NumberField.mk
  let b : K := ⟨_,mem_adjoin_simple_self ℚ (β : ℂ)⟩
  have he : algebraMap K ℂ b = (β : ℂ) := rfl
  have hb : (β : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hβ).ne'
  have hn : ‖(β : ℂ)‖ = β := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hβ)]
  have hne : b ≠ 0 := fun h => hb (by rw [← he,h,map_zero])
  have hlt : ‖algebraMap K ℂ (b⁻¹)‖ < 1 := by
    rw [map_inv₀,he,norm_inv,hn]
    exact inv_lt_one_of_one_lt₀ hβ
  exact ⟨K,inferInstance,b,he,hne,hlt⟩

/-- Superlinear complexity in every real algebraic base greater than one,
including when the starting number belongs to ℚ(β). -/
theorem greedy_growth (ha : IsAlgebraic ℚ β) (hβ : 1 < β)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hz : IsAlgebraic PeriodComplex (x : ℂ))
    (hp : ¬ HasPeriodicTail (greedy β x)) :
    Tendsto (fun n : ℕ => (words (greedy β x) n : ℝ) / n) atTop atTop := by
  obtain ⟨K,hK,b,he,hne,hlt⟩ := reciprocal_base ha hβ
  have hβ' : IsAlgebraic ℚ (β : ℂ) := ha.algebraMap
  have hb : (β : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hβ).ne'
  have hn : ‖(β : ℂ)‖ = β := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hβ)]
  let y (i : ℕ) := (β : ℂ) * state β x i
  refine deterministic_growth (y := y) (f := fun z => (z : K)) (inv_ne_zero hne) hlt
    (greedy_finite hβ hx) ?_ ⟨β,?_⟩ ?_ ?_ hp
  · intro i
    rw [map_intCast,map_inv₀,he]
    exact recursion hβ x i
  · intro i
    have hi := state_mem β hx i
    unfold y
    rw [norm_mul,hn,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hi.1]
    exact mul_le_of_le_one_right (zero_le_one.trans hβ.le) hi.2
  · intro i j h
    have h' : state β x i = state β x j := Complex.ofReal_injective (mul_left_cancel₀ hb h)
    rw [greedy,greedy,h']
  · exact (hβ'.extendScalars (algebraMap ℚ PeriodComplex).injective).mul hz

end TruthMines.BetaExpansions
