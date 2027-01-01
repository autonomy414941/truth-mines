module

public import TruthMines.Results.DigitIndependence.Directions
public import TruthMines.Results.DigitIndependence.Relations
public import TruthMines.Results.DigitIndependence.Products

/-!
# Exactness of repeated approximants to algebraic limits

The finite shift coefficients are allowed to depend on the target
precision. The gap bound is uniform in the degree of the binomial.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

open HahnSeries

variable [Sampling]

variable {w : Place ℚ} {c : ℝ} {x : Limit} {f : Expansion}

theorem sums_expansion (hx : x ∈ limits (sums w c)) : ∃ f, Expands x f := by
  obtain ⟨u,hu,h⟩ := hx
  refine exists_expansion fun r => ?_
  obtain ⟨j,hj⟩ := (h r).exists
  obtain ⟨g,hg,_⟩ := (mem_sums.mp (hu j)).pack
  exact ⟨_,_,hg,by simpa only [neg_sub] using hj.neg⟩

theorem Expands.algebraic (hf : Expands x f) (ha : IsAlgebraic (RationalField w c) x) :
    IsAlgebraic (Series.base Limit) f := by
  obtain ⟨n,u,hu,⟨j,hj⟩,he⟩ := clear_relation ha
  choose v hv _ using fun i => (mem_sums.mp (hu i)).pack
  refine algebraic_of_relation (u := v) (fun i =>
    in_fractions (R := Series.finiteSums Limit) (hv i).finite)
    ⟨j,mt (hv j).expands.zero_iff.mpr hj⟩ ?_
  exact (Expands.sum (s := Finset.univ) (fun i _ =>
    (hv i).expands.mul (hf.pow i.val))).zero_iff.mp he

/-- An algebraic limit built from one line of rates cannot have
arbitrarily long gaps after subtraction of a monomial translate.
The distance from the origin may grow much faster than the gap. -/
theorem exact_repetitions (hx : x ∈ limits (sums w c)) (ha : IsAlgebraic (RationalField w c) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℝ), 0 ≤ k →
      ∀ (u : ℕ → ℚ), u ∈ shifts ℚ → -rate realPlace u ≤ k →
      ∀ y, InBand w (fun a _ => -a ≤ k) y →
      Small (-(k+C)) ((1-value u)*x-y) → (1-value u)*x = y := by
  obtain ⟨f,hf⟩ := sums_expansion hx
  let : Algebra ℝ Limit := real.toAlgebra
  obtain ⟨C,hC,h⟩ := Series.gap (hf.algebraic ha)
  refine ⟨C,hC,fun k hk u hu hu' y hy he => ?_⟩
  have ht := Packed.atom (-rate realPlace u) (value u) ⟨u,Submodule.subset_span ⟨hu,rfl⟩,rfl⟩
  obtain ⟨P,hP,hp⟩ := hy.pack
  have hg := (Packed.one.sub ht).expands.mul hf
  apply (hg.eq_iff hP.expands).mpr
  apply h k _ hk hu'
  · intro t h'
    obtain ⟨b,hb⟩ := hp t h'
    rwa [neg_neg] at hb
  · have hs := (hg.sub hP.expands).small_iff.mp he
    rwa [neg_neg] at hs

end TruthMines.DigitIndependence
