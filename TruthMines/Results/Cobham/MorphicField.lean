module

public import TruthMines.Results.Cobham.Statement
public import TruthMines.Results.Cobham.Disjoint
public import TruthMines.Results.Cobham.Prefixes

/-!
# The field of morphic affine codings

Take all exponentially growing substitutions, arbitrary codings
and arbitrary nonzero affine contractions over K simultaneously.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Cobham

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open IntermediateField Morphism
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)
open Core.NumberTheory.Transcendence.CurvePeriods

variable (K : IntermediateField ℚ ℂ)

variable {K} {A B : Type} [Fintype A] {σ : A → List A} {a : A} {code : A → B} {d : ℕ → B}

theorem Morphism.Generates.mem (hg : Generates σ a code d) (he : Exponential σ a)
    (r t : B → K) (hn : ∀ b, r (code b) ≠ 0) (hr : ∀ b, ‖algebraMap K ℂ (r (code b))‖ < 1) :
    Affine.series (r ∘ d) (t ∘ d) ∈ morphicField K :=
  (show adjoin ℚ (morphicValues K) ≤ morphicField K from le_sup_right)
    (subset_adjoin ℚ (morphicValues K) ⟨A,B,inferInstance,σ,a,code,d,r,t,he,hg,hn,hr,rfl⟩)

variable (K) [NumberField K]

theorem morphicField_le [Sampling] : morphicField K ≤ blockField K := by
  refine sup_le (base_le K) (adjoin_le_iff.mpr ?_)
  rintro _ ⟨A,B,hA,σ,a,code,d,r,t,he,hg,hn,hr,rfl⟩
  exact approximable_mem_blockField (hg.approximable r t he hn hr)

/-- Extending scalars from K to all curve periods creates no new
linear relations in the joint field of morphic affine codings. -/
theorem morphicField_disjoint : LinearDisjointOver K (morphicField K) PeriodComplex := by
  let _ : Sampling := standardSampling
  exact ⟨le_sup_left,base_period K,
    (blockField_disjoint K).disjoint.of_le_left (show morphicField K ≤ blockField K
      from morphicField_le K)⟩

variable {K}

/-- The dichotomy holds for any rational function of the values. -/
theorem morphic_dichotomy {z : ℂ} (h : z ∈ morphicField K) :
    z ∈ K ∨ Transcendental PeriodComplex z := by
  let _ : Sampling := standardSampling
  exact dichotomy (morphicField_le K h)

end TruthMines.Cobham
