/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.NormWeights

/-!
# Exact Pythagoras on the full set of frames

The identity is valid for extended norms. The competing section need
not have finite norm. Equality at a finite minimum is pointwise.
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

variable {v} {f g : Section v}

public theorem pythagoras (C : StratumValues) (hf : Admissible f)
    (he : agreeAt (piece v f) (piece v (assemble v C))) :
    (∑' x, term v f x) =
      (∑' x, term v (assemble v C) x) + ∑' x, term v (f-assemble v C) x := by
  have hg := admissible_assemble v C
  have hd := difference hf hg
  rw [by_label hf.support,by_label hg.support,by_label hd.support,← ENNReal.tsum_add]
  apply tsum_congr
  intro s
  rw [term_sum hf,term_sum hg,term_sum hd,finite_pythagoras C hf he,ENNReal.ofReal_add
    (sum_nonneg fun _ _ => squared_nonneg _ _) (sum_nonneg fun _ _ => squared_nonneg _ _),
    mul_add]

public lemma term_faithful (hf : Admissible f) (x : Base) (ht : term v f x = 0) :
    ∀ w y d, f x w y d = 0 := by
  have hμ : (freeMeasure v).IsOpenPosMeasure := by
    unfold freeMeasure tensorHaar
    infer_instance
  rw [term,mul_eq_zero] at ht
  have ha := (lintegral_eq_zero_iff (energyAt_measurable hf.regular x)).mp
    (ht.resolve_left (Q_pos v _).ne')
  have he : (fun c : Free v => f x 1 c.1 c.2) =ᵐ[freeMeasure v] 0 := by
    filter_upwards [ha] with c hc
    change ENNReal.ofReal (‖f x 1 c.1 c.2‖ ^ 2) = 0 at hc
    have hn := le_antisymm (ENNReal.ofReal_eq_zero.mp hc) (sq_nonneg _)
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hn)
  have hz := Measure.eq_of_ae_eq he
    ((hf.regular x).continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
  intro w y d
  rw [← unit_section x 1 w hf.radial (y,d)]
  exact congrFun hz _

public theorem least_norm (C : StratumValues) (hf : Admissible f)
    (he : agreeAt (piece v f) (piece v (assemble v C)))
    (hfin : (∑' x, term v (assemble v C) x) ≠ ⊤) :
    (∑' x, term v (assemble v C) x) ≤ (∑' x, term v f x) ∧
    ((∑' x, term v f x) = (∑' x, term v (assemble v C) x) → f = assemble v C) := by
  rw [pythagoras C hf he]
  refine ⟨le_self_add,fun h => ?_⟩
  have hd := (ENNReal.add_right_inj hfin).mp (h.trans (add_zero _).symm)
  have hz := ENNReal.tsum_eq_zero.mp hd
  apply sub_eq_zero.mp
  funext x w y d
  exact term_faithful (difference hf (admissible_assemble v C)) x (hz x) w y d

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
