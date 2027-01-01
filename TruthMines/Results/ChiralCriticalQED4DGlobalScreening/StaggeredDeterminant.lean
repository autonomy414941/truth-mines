/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FermionMatrixAlgebra
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Positivity of the actual staggered determinant

On the even torus the hopping matrix is skew Hermitian and conjugation
by the parity sign negates it. The positive-mass interpolation from the
identity has no zero determinant; continuity includes zero mass.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology ComplexConjugate ComplexOrder
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
theorem staggeredEta_shift (μ : Fin 4) (x : Site4D L) :
    staggeredEta (shiftSite x μ) μ = staggeredEta x μ := by
  unfold staggeredEta
  congr 1
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hlt : ν < μ := (Finset.mem_filter.mp hν).2
  rw [show shiftSite x μ ν = x ν by simp [shiftSite, ne_of_lt hlt]]

/-- The genuine mass-zero staggered hopping matrix. -/
def staggeredHopping (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (e₀ : ℝ)
    (A : NoncompactGaugeConfig L) : Matrix (Site4D L) (Site4D L) ℂ :=
  staggeredDiracMatrix L 0 e₀ A

theorem staggered_mass_add (m₀ e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    staggeredDiracMatrix L m₀ e₀ A =
      (m₀ : ℂ) • (1 : Matrix (Site4D L) (Site4D L) ℂ) + staggeredHopping L e₀ A := by
  ext x y
  simp only [staggeredHopping, staggeredDiracMatrix, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, Complex.ofReal_zero, ite_self, zero_add]
  by_cases h : x = y <;> simp [h]

theorem staggeredHopping_skew (e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    (staggeredHopping L e₀ A)ᴴ = -staggeredHopping L e₀ A := by
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, staggeredHopping,
    staggeredDiracMatrix, Complex.ofReal_zero, ite_self, zero_add, star_mul, star_sum,
    Complex.star_def, Complex.conj_ofReal]
  rw [← neg_mul, mul_comm, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hforward : (starRingEnd ℂ)
      ((↑(staggeredEta y μ) : ℂ) *
        (if x = shiftSite y μ then antiperiodicSign y μ * linkU1 e₀ A y μ else 0)) =
      (↑(staggeredEta x μ) : ℂ) *
        (if x = shiftSite y μ then antiperiodicSign y μ * star (linkU1 e₀ A y μ) else 0) := by
    by_cases h : x = shiftSite y μ
    · simp only [h, ite_true, map_mul, Complex.conj_ofReal, ← Complex.star_def,
        antiperiodicSign_star, staggeredEta_shift]
    · simp [h]
  have hback : (starRingEnd ℂ)
      ((↑(staggeredEta y μ) : ℂ) *
        (if y = shiftSite x μ then antiperiodicSign x μ * star (linkU1 e₀ A x μ) else 0)) =
      (↑(staggeredEta x μ) : ℂ) *
        (if y = shiftSite x μ then antiperiodicSign x μ * linkU1 e₀ A x μ else 0) := by
    by_cases h : y = shiftSite x μ
    · simp only [h, ite_true, map_mul, Complex.conj_ofReal, ← Complex.star_def,
        antiperiodicSign_star, star_star, staggeredEta_shift]
    · simp [h]
  rw [map_mul, Complex.conj_ofReal] at hforward hback
  simp only [Complex.star_def] at hforward hback
  rw [map_sub, sub_mul]
  rw [mul_comm _ (↑(staggeredEta y μ) : ℂ),
    mul_comm ((starRingEnd ℂ) (if y = shiftSite x μ then _ else 0)) (↑(staggeredEta y μ) : ℂ),
    hforward, hback]
  ring

/-- Bipartite parity on the even periodic torus. -/
def staggeredParity (x : Site4D L) : ℂ := (-1 : ℂ) ^ (∑ μ : Fin 4, (x μ).val)

omit [∀ μ, NeZero (L μ)] in
theorem staggeredParity_star (x : Site4D L) : star (staggeredParity x) = staggeredParity x := by
  simp [staggeredParity]

omit [∀ μ, NeZero (L μ)] in
theorem staggeredParity_mul_self (x : Site4D L) :
    staggeredParity x * staggeredParity x = 1 := by
  rw [staggeredParity, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem staggeredParity_shift (hL : ∀ μ, 2 ∣ L μ) (μ : Fin 4) (x : Site4D L) :
    staggeredParity (shiftSite x μ) = -staggeredParity x := by
  have hn : 1 < L μ := by
    have hpos := NeZero.pos (L μ)
    obtain ⟨k, hk⟩ := hL μ
    omega
  let _ : Fact (1 < L μ) := ⟨hn⟩
  have hsum (y : Site4D L) :
      (∑ ν : Fin 4, (y ν).val) =
        (∑ ν ∈ Finset.univ.erase μ, (y ν).val) + (y μ).val :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ μ)).symm
  have heq : (∑ ν ∈ Finset.univ.erase μ, ((shiftSite x μ) ν).val) =
      ∑ ν ∈ Finset.univ.erase μ, (x ν).val := by
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    simp [shiftSite, (Finset.mem_erase.mp hν).1]
  have hval : (shiftSite x μ μ).val = ((x μ).val + 1) % L μ := by
    simp [shiftSite, ZMod.val_add, ZMod.val_one]
  have hp : (-1 : ℂ) ^ (((x μ).val + 1) % L μ) = -(-1 : ℂ) ^ (x μ).val := by
    rw [neg_one_pow_eq_pow_mod_two (((x μ).val + 1) % L μ), Nat.mod_mod_of_dvd _ (hL μ),
      ← neg_one_pow_eq_pow_mod_two, pow_succ]
    ring
  unfold staggeredParity
  rw [hsum, hsum, heq, hval, pow_add, hp, pow_add]
  ring

/-- The parity sign conjugates the mass-zero staggered matrix to its
negative, using the actual nearest-neighbour support. -/
theorem staggeredHopping_parity (hL : ∀ μ, 2 ∣ L μ) (e₀ : ℝ)
    (A : NoncompactGaugeConfig L) :
    Matrix.diagonal staggeredParity * staggeredHopping L e₀ A *
      Matrix.diagonal staggeredParity = -staggeredHopping L e₀ A := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
  simp only [staggeredHopping, staggeredDiracMatrix, Complex.ofReal_zero, ite_self, zero_add]
  have hterm (μ : Fin 4) :
      staggeredParity x * ((↑(staggeredEta x μ) : ℂ) *
        ((if y = shiftSite x μ then antiperiodicSign x μ * linkU1 e₀ A x μ else 0) -
         (if x = shiftSite y μ then antiperiodicSign y μ * star (linkU1 e₀ A y μ) else 0))) *
      staggeredParity y =
      -((↑(staggeredEta x μ) : ℂ) *
        ((if y = shiftSite x μ then antiperiodicSign x μ * linkU1 e₀ A x μ else 0) -
         (if x = shiftSite y μ then antiperiodicSign y μ * star (linkU1 e₀ A y μ) else 0))) := by
    have hpos : staggeredParity x *
        (if y = shiftSite x μ then antiperiodicSign x μ * linkU1 e₀ A x μ else 0) *
        staggeredParity y =
        -(if y = shiftSite x μ then antiperiodicSign x μ * linkU1 e₀ A x μ else 0) := by
      by_cases h : y = shiftSite x μ
      · rw [ite_eq_left h, h, staggeredParity_shift hL]
        calc
          _ = -(staggeredParity x * staggeredParity x) *
              (antiperiodicSign x μ * linkU1 e₀ A x μ) := by ring
          _ = _ := by rw [staggeredParity_mul_self]; ring
      · simp [h]
    have hneg : staggeredParity x *
        (if x = shiftSite y μ then antiperiodicSign y μ * star (linkU1 e₀ A y μ) else 0) *
        staggeredParity y =
        -(if x = shiftSite y μ then antiperiodicSign y μ * star (linkU1 e₀ A y μ) else 0) := by
      by_cases h : x = shiftSite y μ
      · rw [ite_eq_left h, h, staggeredParity_shift hL]
        calc
          _ = -(staggeredParity y * staggeredParity y) *
              (antiperiodicSign y μ * star (linkU1 e₀ A y μ)) := by ring
          _ = _ := by rw [staggeredParity_mul_self]; ring
      · simp [h]
    calc
      _ = (↑(staggeredEta x μ) : ℂ) *
        ((staggeredParity x * (if y = shiftSite x μ then antiperiodicSign x μ *
                linkU1 e₀ A x μ else 0) * staggeredParity y) -
         (staggeredParity x * (if x = shiftSite y μ then antiperiodicSign y μ *
                star (linkU1 e₀ A y μ) else 0) * staggeredParity y)) := by ring
      _ = _ := by rw [hpos, hneg]; ring
  -- Move the scalar half outside the finite sum.
  rw [show staggeredParity x * (((1 / 2 : ℝ) : ℂ) * (∑ μ : Fin 4, _)) *
      staggeredParity y = ((1 / 2 : ℝ) : ℂ) *
      (staggeredParity x * (∑ μ : Fin 4, _) * staggeredParity y) by ring,
    Finset.mul_sum, Finset.sum_mul]
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib]
  ring

private def scaledStaggered (m t e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    Matrix (Site4D L) (Site4D L) ℂ :=
  (m : ℂ) • 1 + (t : ℂ) • staggeredHopping L e₀ A

private theorem scaledStaggered_star_det (hL : ∀ μ, 2 ∣ L μ)
    (m t e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    star (scaledStaggered m t e₀ A).det = (scaledStaggered m t e₀ A).det := by
  let P := Matrix.diagonal (staggeredParity : Site4D L → ℂ)
  have hP : P * P = 1 := by
    ext x y
    simp only [P, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
      staggeredParity_mul_self]
  have hpar := staggeredHopping_parity hL e₀ A
  change P * staggeredHopping L e₀ A * P = -staggeredHopping L e₀ A at hpar
  have hD : (scaledStaggered m t e₀ A)ᴴ = P * scaledStaggered m t e₀ A * P := by
    unfold scaledStaggered
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, staggeredHopping_skew]
    simp only [show star (m : ℂ) = m from Complex.conj_ofReal m,
      show star (t : ℂ) = t from Complex.conj_ofReal t]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, hP, hpar]
  rw [← Matrix.det_conjTranspose, hD, Matrix.det_mul, Matrix.det_mul]
  have hdet : P.det * P.det = 1 := by rw [← Matrix.det_mul, hP, Matrix.det_one]
  calc
    _ = (scaledStaggered m t e₀ A).det * (P.det * P.det) := by ring
    _ = _ := by rw [hdet, mul_one]

private theorem scaledStaggered_det_ne_zero (m t e₀ : ℝ) (hm : 0 < m)
    (A : NoncompactGaugeConfig L) : (scaledStaggered m t e₀ A).det ≠ 0 := by
  let T := (t : ℂ) • staggeredHopping L e₀ A
  let D := scaledStaggered m t e₀ A
  have hT : Tᴴ = -T := by
    rw [show T = (t : ℂ) • staggeredHopping L e₀ A from rfl, Matrix.conjTranspose_smul,
      staggeredHopping_skew, show star (t : ℂ) = t from Complex.conj_ofReal t, smul_neg]
  have hD : D = (m : ℂ) • 1 + T := rfl
  have hgram : Dᴴ * D = ((m ^ 2 : ℝ) : ℂ) • 1 + Tᴴ * T := by
    rw [hD, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      show star (m : ℂ) = m from Complex.conj_ofReal m]
    rw [hT]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      mul_one, one_mul, smul_add, smul_smul, smul_neg, ← pow_two, Complex.ofReal_pow]
    abel
  have hpos : (Dᴴ * D).PosDef := by
    rw [hgram]
    exact (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (sq_pos_of_pos hm))).add_posSemidef
      (Matrix.posSemidef_conjTranspose_mul_self T)
  have hdet : (Dᴴ * D).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit |>.ne_zero
  intro hd
  exact hdet (by rw [Matrix.det_mul, show D.det = 0 from hd, mul_zero])

private theorem scaledStaggered_re_ne_zero (hL : ∀ μ, 2 ∣ L μ) (m t e₀ : ℝ)
    (hm : 0 < m) (A : NoncompactGaugeConfig L) :
    (scaledStaggered m t e₀ A).det.re ≠ 0 := by
  intro hz
  have hr := Complex.conj_eq_iff_re.mp (scaledStaggered_star_det hL m t e₀ A)
  rw [hz, Complex.ofReal_zero] at hr
  exact scaledStaggered_det_ne_zero m t e₀ hm A hr.symm

theorem staggeredDet_pos (hL : ∀ μ, 2 ∣ L μ) (m e₀ : ℝ) (hm : 0 < m)
    (A : NoncompactGaugeConfig L) : 0 < (staggeredDiracMatrix L m e₀ A).det.re := by
  let f (t : ℝ) := (scaledStaggered m t e₀ A).det.re
  have hf : Continuous f := by unfold f scaledStaggered; fun_prop
  have h0 : 0 < f 0 := by
    simp only [f, scaledStaggered, Complex.ofReal_zero, zero_smul, add_zero,
      Matrix.det_smul, Matrix.det_one, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact pow_pos hm _
  have h1 : f 1 = (staggeredDiracMatrix L m e₀ A).det.re := by
    rw [staggered_mass_add]
    simp [f, scaledStaggered]
  rw [← h1]
  by_contra! hn
  have hz : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hn, h0.le⟩
  obtain ⟨t, _ht, hft⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hf.continuousOn hz
  exact scaledStaggered_re_ne_zero hL m t e₀ hm A hft

theorem staggeredDet_real (hL : ∀ μ, 2 ∣ L μ) (m e₀ : ℝ)
    (A : NoncompactGaugeConfig L) :
    ((staggeredDiracMatrix L m e₀ A).det.re : ℂ) = (staggeredDiracMatrix L m e₀ A).det := by
  have h := Complex.conj_eq_iff_re.mp (scaledStaggered_star_det hL m 1 e₀ A)
  rw [staggered_mass_add]
  simpa [scaledStaggered] using h

theorem staggeredDet_nonneg (hL : ∀ μ, 2 ∣ L μ) (m e₀ : ℝ) (hm : 0 ≤ m)
    (A : NoncompactGaugeConfig L) : 0 ≤ (staggeredDiracMatrix L m e₀ A).det.re := by
  let f (r : ℝ) := (staggeredDiracMatrix L r e₀ A).det.re
  have hf : Continuous f := by
    have h : f = fun (r : ℝ) ↦ ((r : ℂ) • (1 : Matrix (Site4D L) (Site4D L) ℂ) +
        staggeredHopping L e₀ A).det.re := by
      funext r
      dsimp [f]
      rw [staggered_mass_add]
      congr 2
    rw [h]; fun_prop
  have hc : IsClosed {r | 0 ≤ f r} := isClosed_le continuous_const hf
  have hs : Set.Ioi (0 : ℝ) ⊆ {r | 0 ≤ f r} := fun r hr ↦
    (staggeredDet_pos hL r e₀ hr A).le
  have hx : m ∈ closure (Set.Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact hm
  exact (closure_minimal hs hc) hx

theorem staggered_det_pow_nonneg (hL : ∀ μ, 2 ∣ L μ) (Nf : ℕ) (m e₀ : ℝ)
    (hm : 0 ≤ m) (A : NoncompactGaugeConfig L) :
    0 ≤ ((staggeredDiracMatrix L m e₀ A).det ^ Nf).re := by
  rw [← staggeredDet_real hL m e₀ A, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact pow_nonneg (staggeredDet_nonneg hL m e₀ hm A) _

theorem staggeredBoltzmannWeight_nonneg (hL : ∀ μ, 2 ∣ L μ)
    (Nf : ℕ) (m e₀ ξ₀ : ℝ) (hm : 0 ≤ m) (A : NoncompactGaugeConfig L) :
    0 ≤ staggeredBoltzmannWeight L Nf m e₀ ξ₀ A :=
  mul_nonneg (Real.exp_pos _).le (staggered_det_pow_nonneg hL Nf m e₀ hm A)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
