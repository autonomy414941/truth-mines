/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Orthogonality
public import TruthMines.Results.TripleProductBasic.TermBound

/-!
# Cancellation of the quotient Jacobian within each label

The remaining weight is constant across the members. This is needed
for the orthogonality to be valid in the original Hilbert norm.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

variable {v} {f : Section v} {x : Base} {s : Label}

public lemma cost_identity (hi : x.integral) :
    -heightIndex (label x) + (-(size x.b : ℤ) + index x) = -cost x := by
  rw [height_formula hi,cost,Base.mass_eq,index]
  simp only [size,Fin.sum_univ_three,Nat.cast_add]
  ring

public lemma restrict_energy (hu : supported v f) (x : Base) :
    (∫⁻ c in rectangle v x.b, energyAt v f x c ∂freeMeasure v) =
      ∫⁻ c, energyAt v f x c ∂freeMeasure v := by
  rw [← lintegral_indicator (rectangle_measurable v _)]
  apply lintegral_congr
  intro c
  by_cases h : c ∈ rectangle v x.b
  · exact Set.indicator_of_mem h _
  · have he : f x 1 c.1 c.2 = 0 := by
      by_contra hn
      exact h (in_box x hu hn)
    rw [Set.indicator_of_notMem h,energyAt,he,energy_zero]

public lemma term_squared (hf : Admissible f) (hi : x.integral) :
    term v f x = Q v (-heightIndex (label x)) * ENNReal.ofReal (squared v f x) := by
  have he (c : Free v) :
      ENNReal.ofReal (‖density v f x c‖ ^ 2) = Q v (index x) * energyAt v f x c :=
    energy_scale v (index x) _
  rw [squared,ofReal_integral_eq_lintegral_ofReal (square_integrable x hf.regular)
    (Filter.Eventually.of_forall fun c => sq_nonneg _),law,lintegral_smul_measure,smul_eq_mul]
  simp only [he]
  rw [lintegral_const_mul _ (energyAt_measurable hf.regular x),restrict_energy hf.support,
    ← mul_assoc (Q v _),← Q_add,← mul_assoc,← Q_add,add_assoc,cost_identity hi,term]

public lemma term_sum (hf : Admissible f) (s : Label) :
    (∑ y ∈ members s, term v f y) =
    Q v (-heightIndex s) * ENNReal.ofReal (∑ y ∈ members s, squared v f y) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => squared_nonneg y _),mul_sum]
  apply sum_congr rfl
  intro y h
  rw [term_squared hf (mem_members.mp h).1,(mem_members.mp h).2]

public lemma by_label (hu : supported v f) :
    (∑' y, term v f y) = ∑' t, ∑ y ∈ members t, term v f y := by
  rw [← ENNReal.tsum_fiberwise _ label]
  apply tsum_congr
  intro t
  rw [_root_.tsum_subtype,tsum_eq_sum (s := members t)]
  · exact sum_congr rfl fun y hy =>
      Set.indicator_of_mem (show y ∈ label ⁻¹' {t} from (mem_members.mp hy).2) _
  · intro y hy
    by_cases he : label y = t
    · rw [Set.indicator_of_mem (show y ∈ label ⁻¹' {t} from he)]
      by_contra hn
      exact hy (mem_members.mpr ⟨cost_support hu hn,he⟩)
    · exact Set.indicator_of_notMem (show y ∉ label ⁻¹' {t} from he) _

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
