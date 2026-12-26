module

public import TruthMines.Results.PositiveTwists.GammaBranch

/-! # Logarithms and exact derivatives of the parity and conductor factors -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Infinity

open scoped Classical

variable {q : ℕ} {s : ℂ}

/-- The parity shift for a real place. -/
def parity (χ : DirichletCharacter ℂ q) : ℝ := if χ.Even then 0 else 1

def argument (χ : DirichletCharacter ℂ q) (s : ℂ) := (s + parity χ) / 2

def factor (χ : DirichletCharacter ℂ q) (s : ℂ) :=
  gammaLog (argument χ s) - Real.log Real.pi * argument χ s

def psi (χ : DirichletCharacter ℂ q) (s : ℂ) :=
  (digamma (argument χ s) - Real.log Real.pi) / 2

def conductor (q : ℕ) (s : ℂ) := Real.log q * (s/2)

theorem parity_bounds (χ : DirichletCharacter ℂ q) : 0 ≤ parity χ ∧ parity χ ≤ 1 := by
  unfold parity
  split <;> norm_num

theorem parity_inv (χ : DirichletCharacter ℂ q) : parity χ⁻¹ = parity χ := by
  have he : χ⁻¹.Even ↔ χ.Even := by
    unfold DirichletCharacter.Even
    rw [MulChar.inv_apply_eq_inv', inv_eq_one]
  simp [parity, he]

theorem arg_re (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (argument χ s).re = (s.re + parity χ)/2 := by
  rw [argument,div_ofNat_re,add_re,ofReal_re]

theorem arg_im (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (argument χ s).im = s.im/2 := by
  rw [argument,div_ofNat_im,add_im,ofReal_im,add_zero]

theorem arg_pos (χ : DirichletCharacter ℂ q) (hs : 0 < s.re) : 0 < (argument χ s).re := by
  rw [arg_re]
  linarith [(parity_bounds χ).1]

theorem factor_exp (χ : DirichletCharacter ℂ q) (hs : 0 < s.re) :
    exp (factor χ s) = χ.gammaFactor s := by
  have he : χ.gammaFactor s = Gammaℝ (s + parity χ) := by
    simp [gammaFactor, parity]
    split <;> simp_all
  rw [factor, sub_eq_add_neg, add_comm, exp_add, (gammaLog_spec (arg_pos χ hs)).2.1, he,
    Gammaℝ_def, cpow_def, ite_eq_right (by exact_mod_cast Real.pi_ne_zero : (Real.pi:ℂ) ≠ 0),
    ofReal_log Real.pi_pos.le, argument]
  congr 2
  ring

theorem factor_deriv (χ : DirichletCharacter ℂ q) (hs : 0 < s.re) :
    HasDerivAt (factor χ) (psi χ s) s := by
  have ha : HasDerivAt (argument χ) (1/2) s := ((hasDerivAt_id s).add_const _).div_const _
  have hg := (gammaLog_spec (arg_pos χ hs)).1.comp s ha
  have hd := hg.sub (ha.const_mul (Real.log Real.pi : ℂ))
  rw [show digamma (argument χ s)*(1/2) - (Real.log Real.pi:ℂ)*(1/2) = psi χ s by
    unfold psi; ring] at hd
  exact hd

theorem factor_conj (χ : DirichletCharacter ℂ q) (hs : 0 < s.re) :
    factor χ⁻¹ (conj s) = conj (factor χ s) := by
  have he : argument χ⁻¹ (conj s) = conj (argument χ s) := by
    simp only [argument, parity_inv, map_div₀, map_ofNat, map_add, conj_ofReal]
  rw [factor, factor, he, (gammaLog_spec (arg_pos χ hs)).2.2, map_sub, map_mul, conj_ofReal]

theorem conductor_exp (q : ℕ) [NeZero q] (s : ℂ) :
    exp (conductor q s) = (q:ℂ)^(s/2) := by
  rw [conductor, ofReal_log (Nat.cast_nonneg _), ofReal_natCast, cpow_def,
    ite_eq_right (by exact_mod_cast NeZero.ne q : (q:ℂ) ≠ 0)]

theorem conductor_deriv (q : ℕ) (s : ℂ) : HasDerivAt (conductor q) ((Real.log q:ℂ)/2) s := by
  simpa only [conductor, mul_one_div, id_eq] using! ((hasDerivAt_id s).div_const 2).const_mul (Real.log q:ℂ)

theorem conductor_conj (q : ℕ) (s : ℂ) : conductor q (conj s) = conj (conductor q s) := by
  simp only [conductor, map_mul, map_div₀, map_ofNat, conj_ofReal]

end Infinity

end TruthMines.Results.PositiveTwists
