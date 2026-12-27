/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SpectralWeights
public import TruthMines.Results.TripleProductBasic.Witness

/-!
# A circle in the absolute cone for each choice of inverse Satake roots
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

@[expose] public def along (D : Roots) (z : ℂ) : Parameters := ⟨z^2,fun _ => z,D⟩

public lemma along_Z (D : Roots) {z : ℂ} (hz : z ≠ 0) (i : B) :
    (along D z).Z (rootQ v) i = z / rootQ v := by
  simp only [Parameters.Z,along,prod_const,card_univ,show Fintype.card B = 3 from rfl]
  have hn := Complex.ofReal_ne_zero.mpr (root_pos v).ne'
  field_simp

public lemma along_monomial (D : Roots) {z : ℂ} (hz : z ≠ 0) (s : Label) (n : ℤ) :
    monomial (along D z) s n = z ^ charge s n := by
  simp only [monomial,along,Fin.prod_univ_three,← zpow_ofNat z 2,← zpow_mul,
    ← zpow_add₀ hz,charge,Fin.sum_univ_three]

public lemma circle_exists (D : Roots) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ z : ℂ, ‖z‖ = 1 → (along D (z*t)).integralCone (rootQ v) := by
  let R := ‖D‖ + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  have hR' : 0 < R := zero_lt_one.trans_le hR
  let u := 1 / (16 * R)
  have hu : 0 < u := by unfold u; positivity
  have hub : u * R = 1/16 := by unfold u; field_simp
  have hu' : u ≤ 1/16 := by rw [← hub]; exact le_mul_of_one_le_right hu.le hR
  let t := u^3 / R^3
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * R^3 = u^3 := div_mul_cancel₀ _ (pow_ne_zero _ hR'.ne')
  refine ⟨t,Complex.ofReal_ne_zero.mpr ht.ne',fun z hz => ?_⟩
  have hw : ‖z * (t : ℂ)‖ = t := by
    rw [norm_mul,hz,one_mul,Complex.norm_of_nonneg ht.le]
  have hn : z * (t : ℂ) ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne ht.ne')
  refine ⟨fun _ => hn,‖D‖,R^2,u,1/2,norm_nonneg _,?_,?_,hu,by norm_num,by norm_num,
    ?_,?_,?_,?_⟩
  · exact (show ‖D‖ < R from lt_add_one _).trans_le (by nlinarith)
  · exact fun i j => (norm_le_pi_norm (D i) j).trans (norm_le_pi_norm D i)
  · exact (pow_le_pow_left₀ hu.le hu' 6).trans (by norm_num)
  · simp only [along,norm_pow,hw]
    rw [show (R^2)^3 = (R^3)^2 by ring,← mul_pow,ht']
    ring
  · intro i
    simp only [along,hw]
    calc
      _ ≤ t * R^3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide)) ht.le
      _ = u^3 := ht'
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hu' (sq_nonneg u),sq_nonneg u]
  · intro i
    rw [along_Z v D hn,norm_div,hw,Complex.norm_of_nonneg (root_pos v).le,
      div_mul_cancel₀ _ (root_pos v).ne']
    calc
      _ = t * R^3 * R := by ring
      _ = u^2 * (u*R) := by rw [ht']; ring
      _ ≤ _ := by rw [hub]; nlinarith [mul_le_mul_of_nonneg_left hu' hu.le]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
