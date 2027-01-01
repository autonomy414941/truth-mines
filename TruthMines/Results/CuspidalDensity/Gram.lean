module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Results.CuspidalDensity.Detector
public import TruthMines.Results.HybridDensity.FirstMoment

/-! # A common Hilbert space for the detector and every pair -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (band band_nonneg band_le_one)

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {ι : Type} {B : Family ι} {T p e X Y δ H σ A : ℝ} {M k : ℕ}

/-- Put the full mass on the measure side. No inverse of a column
coefficient occurs, including at a ramified prime. -/
def bandMass (q : Scale) (X Y δ : ℝ) (k : ℕ) (b : Mode) : ℝ :=
  mass b / (q.size b : ℝ) ^ (1 + δ) * band k X Y (q.size b)

def sieveAtom (B : Family ι) (X : ℝ) (b : Mode) : ℂ :=
  (mask (cut B.q X) b : ℂ) * conj (monomial B.v b)

def gramRow (B : Family ι) (δ : ℝ) (z : ι × ℂ) (b : Mode) : ℂ :=
  monomial (B.u z.1) b * (B.q.size b : ℂ) ^ (↑(1 + δ : ℝ) - z.2)

def samplePair (z w : ι × ℂ) (δ : ℝ) : ℂ := z.2 + conj w.2 - ↑(1 + δ : ℝ)

def crossSum (B : Family ι) (X Y δ : ℝ) (k : ℕ) (z w : ι × ℂ) : ℂ :=
  mpoly B.q (coeff (B.u z.1) (B.u w.1) (fun _ => 1)) Y (band k X Y) (samplePair z w δ)

theorem bandMass_nonneg (q : Scale) (δ : ℝ) (k : ℕ) (b : Mode) (hX : 1 ≤ X) (hXY : X ≤ Y) :
    0 ≤ bandMass q X Y δ k b :=
  mul_nonneg (div_nonneg (mass_pos b).le (by positivity)) (band_nonneg _ (by linarith) hXY _)

theorem cast_bandMass (q : Scale) (X Y δ : ℝ) (k : ℕ) (b : Mode) :
    (bandMass q X Y δ k b : ℂ) = mass b * (q.size b : ℂ) ^ (-((1 + δ : ℝ) : ℂ)) *
      band k X Y (q.size b) := by
  rw [bandMass, ofReal_mul, ofReal_div, Complex.ofReal_cpow (q.size_cast b).le, ofReal_natCast,
    cpow_neg, div_eq_mul_inv]

theorem column_bound (h : B.Valid T p e δ H M) (hX : 1 ≤ X) (hXY : X ≤ Y) (k : ℕ) :
    ∑ b ∈ B.q.box Y, ‖sieveAtom B X b‖ ^ 2 * bandMass B.q X Y δ k b ≤ T ^ δ := by
  have hn (b : Mode) : 0 ≤ diagonalTerm B.q B.v δ b := by
    have := mass_pos b
    unfold diagonalTerm
    positivity
  refine le_trans (sum_le_sum fun b _ => ?_)
    ((h.column.1.sum_le_tsum _ fun b _ => hn b).trans h.column.2)
  have hm := mass_pos b
  have hb := abs_mask (abs_cut B.q X) b
  have h2 : |mask (cut B.q X) b| ^ 2 ≤ 4 ^ degree b := by
    have h' : |mask (cut B.q X) b| ^ 2 ≤ (2 ^ degree b : ℝ) ^ 2 := by gcongr
    rw [← pow_mul, mul_comm (degree b), pow_mul, show (2:ℝ)^2 = 4 by norm_num] at h'
    exact h'
  rw [sieveAtom, bandMass, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, mul_pow]
  calc
    _ ≤ 4 ^ degree b * ‖monomial B.v b‖ ^ 2 * (mass b / (B.q.size b : ℝ) ^ (1+δ) * 1) := by
      have hc := band_nonneg k (by linarith : 0 < X) hXY (B.q.size b)
      gcongr
      exact band_le_one k X (by linarith) _
    _ = _ := by unfold diagonalTerm; ring

theorem gram_detect (B : Family ι) (X Y δ : ℝ) (k : ℕ) (z : ι × ℂ) :
    ∑ b ∈ B.q.box Y, sieveAtom B X b * gramRow B δ z b * bandMass B.q X Y δ k b =
      B.detect X Y k z.1 z.2 := by
  refine sum_congr rfl fun b _ => ?_
  rw [sieveAtom, gramRow, cast_bandMass, coeff]
  have he : (B.q.size b : ℂ) ^ (↑(1 + δ : ℝ) - z.2) * (B.q.size b : ℂ) ^ (-((1 + δ : ℝ) : ℂ)) =
      (B.q.size b : ℂ) ^ (-z.2) := by
    rw [← cpow_add _ _ (B.q.ne b)]
    congr 1
    ring
  rw [← he]
  ring

theorem gram_cross (B : Family ι) (X Y δ : ℝ) (k : ℕ) (z w : ι × ℂ) :
    ∑ b ∈ B.q.box Y, gramRow B δ z b * conj (gramRow B δ w b) * bandMass B.q X Y δ k b =
      crossSum B X Y δ k z w := by
  refine sum_congr rfl fun b _ => ?_
  have hc (s : ℂ) : conj ((B.q.size b : ℂ) ^ s) = (B.q.size b : ℂ) ^ conj s := by
    rw [cpow_conj _ _ (by simp [Real.pi_ne_zero.symm]), map_natCast]
  rw [gramRow, gramRow, map_mul, hc, map_sub, conj_ofReal, cast_bandMass, coeff, ofReal_one]
  have he : (B.q.size b : ℂ) ^ (↑(1 + δ : ℝ) - z.2) *
      (B.q.size b : ℂ) ^ (↑(1 + δ : ℝ) - conj w.2) * (B.q.size b : ℂ) ^ (-((1 + δ : ℝ) : ℂ)) =
      (B.q.size b : ℂ) ^ (-samplePair z w δ) := by
    rw [← cpow_add _ _ (B.q.ne b), ← cpow_add _ _ (B.q.ne b)]
    congr 1
    unfold samplePair
    ring
  rw [← he]
  ring

end TruthMines.Results.CuspidalDensity
