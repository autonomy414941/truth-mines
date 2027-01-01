/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.TwoCutScalarWeights
import Mathlib.Tactic.Ring

/-!
# Exact crossing minor phase before Gaussian integration

For the two actual cut supports, factor every preserved multi-flavor
minor tuple as its real signed scalar coefficient, one linear
crossing-field character, and the same pair of half minors. The
neutrality condition makes the real scalar nonnegative, without
combining different minor tuples.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unit phase at a real linear frequency. -/
def crossingCharacter (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*Complex.I)

theorem crossingCharacter_add (x y : ℝ) :
    crossingCharacter (x+y)=crossingCharacter x*crossingCharacter y := by
  unfold crossingCharacter
  push_cast
  rw [add_mul,Complex.exp_add]

theorem crossingCharacter_star (x : ℝ) :
    star (crossingCharacter x)=crossingCharacter (-x) := by
  change (starRingEnd ℂ) (Complex.exp ((x : ℂ)*Complex.I)) = _
  rw [← Complex.exp_conj]
  unfold crossingCharacter
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring_nf

omit [Fintype ι] [DecidableEq ι] in
theorem crossingCharacter_sum (s : Finset ι) (f : ι → ℝ) :
    crossingCharacter (∑ i ∈ s, f i) = ∏ i ∈ s, crossingCharacter (f i) := by
  unfold crossingCharacter
  push_cast
  rw [Finset.sum_mul,Complex.exp_sum]

/-- The complex coefficient equals the real signed scalar times
the genuine crossing phase. -/
def phasedCutCoefficient (r : ℝ) (cut enabled : ι → Bool) (freq : ι → ℝ) (i : ι) : ℂ :=
  (signedCrossingCoefficient r cut enabled i : ℂ)*crossingCharacter (freq i)

/-- The full real crossing frequency of the chosen pair of subsets
over all flavors, prior to integration of the crossing fields. -/
def aggregateCrossingFrequency (M : ℕ) (t : Fin M → CutMinorIndex ι) (freq : ι → ℝ) : ℝ :=
  ∑ a, ((∑ i ∈ (t a).leftRows, freq i)-(∑ i ∈ (t a).rightRows, freq i))

/-- The frequency is a real linear functional in the actual
crossing variables whenever the individual frequencies are. -/
def aggregateCrossingLinear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (t : Fin M → CutMinorIndex ι) (freq : ι → E →ₗ[ℝ] ℝ) :
    E →ₗ[ℝ] ℝ :=
  ∑ a : Fin M, ((∑ i ∈ (t a).leftRows, freq i)-(∑ i ∈ (t a).rightRows, freq i))

omit [DecidableEq ι] in
@[simp] theorem aggregateCrossingLinear_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (t : Fin M → CutMinorIndex ι) (freq : ι → E →ₗ[ℝ] ℝ) (v : E) :
    aggregateCrossingLinear M t freq v = aggregateCrossingFrequency M t (fun i ↦ freq i v) := by
  simp [aggregateCrossingLinear,aggregateCrossingFrequency]

omit [DecidableEq ι] in
/-- The phase convention for the real holonomy integration may
orient the first cut oppositely; neutrality is unchanged. -/
theorem aggregateCharge_neg_firstCut (M : ℕ) (cut : ι → Bool)
    (t : Fin M → CutMinorIndex ι) :
    aggregateCharge M (fun i ↦ -(firstCutFrequency cut i)) t=0 ↔
      aggregateCharge M (firstCutFrequency cut) t=0 := by
  have h : aggregateCharge M (fun i ↦ -(firstCutFrequency cut i)) t =
      -aggregateCharge M (firstCutFrequency cut) t := by
    unfold aggregateCharge CutMinorIndex.charge
    simp only [Finset.sum_neg_distrib]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h,neg_eq_zero]

omit [Fintype ι] [DecidableEq ι] in
private theorem prod_phasedCutCoefficient (s : Finset ι) (r : ℝ)
    (cut enabled : ι → Bool) (freq : ι → ℝ) :
    (∏ i ∈ s, phasedCutCoefficient r cut enabled freq i) =
      ((∏ i ∈ s, signedCrossingCoefficient r cut enabled i : ℝ) : ℂ) *
        crossingCharacter (∑ i ∈ s, freq i) := by
  simp only [phasedCutCoefficient,Finset.prod_mul_distrib,Complex.ofReal_prod,crossingCharacter_sum]

/-- Exact factorization on every retained minor tuple, including
zero scalar coefficients from the Wilson spin-projector masks. -/
theorem aggregateCutMinor_factorization (M : ℕ) (r : ℝ)
    (cut leftEnabled rightEnabled : ι → Bool) (freq : ι → ℝ)
    (t : Fin M → CutMinorIndex ι) (A B : Matrix ι ι ℂ) :
    (∏ a : Fin M, (t a).amplitude A B
      (phasedCutCoefficient r cut leftEnabled freq)
      (phasedCutCoefficient r cut rightEnabled freq)) =
      (aggregateCutScalar M r cut leftEnabled rightEnabled t : ℂ) *
      crossingCharacter (aggregateCrossingFrequency M t freq) *
      (∏ a : Fin M, (t a).halfMinor A) * star (∏ a : Fin M, (t a).halfMinor B) := by
  have h (a : Fin M) :
      (t a).amplitude A B (phasedCutCoefficient r cut leftEnabled freq)
          (phasedCutCoefficient r cut rightEnabled freq) =
        (((∏ i ∈ (t a).leftRows, signedCrossingCoefficient r cut leftEnabled i) *
          (∏ j ∈ (t a).rightRows, signedCrossingCoefficient r cut rightEnabled j) : ℝ) : ℂ) *
        crossingCharacter ((∑ i ∈ (t a).leftRows, freq i)-(∑ j ∈ (t a).rightRows, freq j)) *
        (t a).halfMinor A * star ((t a).halfMinor B) := by
    rw [CutMinorIndex.amplitude,prod_phasedCutCoefficient,prod_phasedCutCoefficient,star_mul,
      crossingCharacter_star,sub_eq_add_neg,crossingCharacter_add,Complex.ofReal_mul]
    have hstar (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
    rw [hstar]
    ring
  have hc : (∏ a : Fin M, (((∏ i ∈ (t a).leftRows, signedCrossingCoefficient r cut leftEnabled i) *
          (∏ j ∈ (t a).rightRows, signedCrossingCoefficient r cut rightEnabled j) : ℝ) : ℂ)) =
      (aggregateCutScalar M r cut leftEnabled rightEnabled t : ℂ) := by
    rw [aggregateCutScalar,Complex.ofReal_prod]
  simp_rw [h]
  simp only [Finset.prod_mul_distrib,← crossingCharacter_sum,← star_prod]
  rw [hc]
  rfl

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
