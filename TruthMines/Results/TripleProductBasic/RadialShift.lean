/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FlagMeasure

/-!
# The Jacobian of a diagonal translation on flag representatives

Reindex the Iwasawa series before evaluating any orbital integral.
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

variable {n : ℕ}

@[expose] public def Q (e : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((v.asIdeal.absNorm : ℝ) ^ e)

public lemma residue_gt : 1 < (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

public lemma residue_pos : 0 < (v.asIdeal.absNorm : ℝ) :=
  zero_lt_one.trans (residue_gt v)

public lemma Q_zero : Q v 0 = 1 := by rw [Q,zpow_zero,ENNReal.ofReal_one]

public lemma Q_pos (e : ℤ) : 0 < Q v e :=
  ENNReal.ofReal_pos.mpr (zpow_pos (residue_pos v) _)

public lemma Q_add (a b : ℤ) : Q v (a+b) = Q v a * Q v b := by
  rw [Q,Q,Q,zpow_add₀ (residue_pos v).ne',ENNReal.ofReal_mul (zpow_pos (residue_pos v) _).le]

public lemma Q_cancel (e : ℤ) (b : ℝ≥0∞) : Q v (-e) * (Q v e * b) = b := by
  rw [← mul_assoc,← Q_add,neg_add_cancel,Q_zero,one_mul]

public lemma Q_pow (a : ℤ) (m : ℕ) : Q v a ^ m = Q v (a*m) := by
  induction m with
  | zero => rw [pow_zero,Nat.cast_zero,mul_zero,Q_zero]
  | succ m ih => rw [pow_succ,ih,Nat.cast_succ,mul_add,mul_one,Q_add]

public lemma diagonal_add (a b : Fin n → ℤ) :
    iwasawaDiagonal v (a + b) = iwasawaDiagonal v a * iwasawaDiagonal v b := by
  unfold iwasawaDiagonal
  rw [← map_mul]
  congr 1
  funext i
  exact zpow_add _ _ _

private lemma order_add (a b : Fin n → ℤ) :
    positiveRootOrderSum (a+b) = positiveRootOrderSum a + positiveRootOrderSum b := by
  unfold positiveRootOrderSum
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; abel

public lemma radial_shift (a : Fin n → ℤ) :
    MeasurePreserving (fun g => iwasawaDiagonal v a * g) (radialMeasure v n)
      (Q v (positiveRootOrderSum a) • radialMeasure v n) := by
  let K₀ := (finitePlaceSphericalHaar n v).restrict (finitePlaceIntegralSubgroup n v)
  let A (m : Fin n → ℤ) := iwasawaDiagonal v m
  have hm (m) : Measurable (fun g => A m * g) := measurable_const_mul _
  have he {s : Set (FinitePlaceGL n v)} (hs : MeasurableSet s) :
      radialMeasure v n s =
        ∑' m : Fin n → ℤ, Q v (-positiveRootOrderSum m) * K₀ ((fun g => A m * g) ⁻¹' s) := by
    rw [radialMeasure,Measure.sum_apply _ hs]
    apply tsum_congr
    intro m
    rw [Measure.smul_apply,Measure.map_apply (hm m) hs]
    rfl
  refine ⟨hm a,?_⟩
  ext s hs
  rw [Measure.map_apply (hm a) hs,he (hm a hs),Measure.smul_apply,he hs,smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  refine Eq.trans ?_ ((Equiv.addLeft a).tsum_eq _)
  apply tsum_congr
  intro m
  have hw : -positiveRootOrderSum m =
      positiveRootOrderSum a + -positiveRootOrderSum (a+m) := by rw [order_add]; abel
  rw [hw,Q_add,mul_assoc]
  change _ = _ * (_ * K₀ ((fun g => A (a+m) * g) ⁻¹' s))
  have hc : (fun g => A (a+m) * g) = (fun g => A a * g) ∘ (fun g => A m * g) := by
    funext g
    rw [Function.comp_apply,show A (a+m) = A a * A m from diagonal_add v a m,mul_assoc]
  rw [hc]
  rfl

end Fourier

end TruthMines.Results.TripleProductBasic
