module

public import TruthMines.AdderCube.Cube
public import TruthMines.AdderCube.Phases
public import TruthMines.AdderCube.Tensor
public import TruthMines.ManyAdder.Theorem

/-!
# Gu's conjecture above order one for three copies of a binary vector
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderCube

open Finset Function Real
open scoped Classical

open ManyAdder TruthMines.Core.InformationTheory

private theorem fair_factor (a : ℝ) :
    binPowers 3 a (1/2) = 2*(1/8:ℝ)^a + 2*(3/8:ℝ)^a := by
  norm_num [binPowers, Fin.sum_univ_succ, bin, ways, term, Nat.choose]
  ring

theorem Index.factor (v : Index) : v.bound⁻¹^v.a = binPowers 3 v.a (1/2) := by
  have hz := v.Z_pos
  have hm := v.m_pos
  have h : v.q⁻¹*v.a = v.b := by
    have := v.pos
    unfold AdderSquare.Param.q AdderSquare.Param.a
    field_simp
  have ht : (3:ℝ)^v.a = 3*v.tau := by
    rw [AdderSquare.Param.a, rpow_add (by norm_num), rpow_one, tau]
  have hs : v.Z^v.a = v.Z*v.Z^v.b := by
    rw [AdderSquare.Param.a, rpow_add hz, rpow_one]
  rw [inv_rpow v.bound_pos.le, bound, mul_rpow hm.le (by positivity), ← rpow_mul hz.le, h,
    m, div_rpow (by norm_num) hz.le, hs, fair_factor, div_rpow (by norm_num) (by norm_num),
    div_rpow (by norm_num) (by norm_num), one_rpow, ht]
  have he : v.Z = 2+6*v.tau := rfl
  have hp := rpow_pos_of_pos hz v.b
  field_simp
  linarith

variable {n : ℕ} {a : ℝ}

private theorem lower (v : Index) (p : Word n → ℝ) (hp : ∑ x, p x = 1) :
    v.bound⁻¹^n ≤ v.size (mass (h := 3) (fun _ ↦ p)) := by
  obtain ⟨s,h⟩ := v.exists_sample
  have hh := (s.lower p hp).trans (s.upper h _)
  have := v.bound_pos
  rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
  exact le_of_sq_le_sq (by simpa only [one_pow] using hh)
    (mul_nonneg (pow_nonneg v.bound_pos.le _) (v.size_nonneg _))

def copies (p : Law (Word n)) : Laws 3 n := fun _ ↦ p

/-- The fair binomial power sum is a sharp lower bound for triple convolution. -/
theorem power_sum_lower (p : Law (Word n)) (ha : 1 < a) (hu : a ≤ 2) :
    binPowers 3 a (1/2)^n ≤ ∑ s, mass (weights (copies p)) s ^ a := by
  let v : Index := ⟨a-1, by linarith, by linarith⟩
  have he : v.a = a := by unfold AdderSquare.Param.a; dsimp [v]; ring
  have hd := inv_pos.mpr v.bound_pos
  have hh := rpow_le_rpow (pow_pos hd n).le (lower v p.w p.total) v.a_pos.le
  rw [← rpow_natCast_mul hd.le, mul_comm, rpow_mul_natCast hd.le, v.factor, v.size_power] at hh
  change binPowers 3 v.a (1/2)^n ≤ ∑ s, |mass (weights (copies p)) s| ^ v.a at hh
  simpa only [abs_of_nonneg (mass_nonneg (weights_valid (copies p)) _), he] using hh

/-- Gu, Conjecture 5.4, three independent draws from an arbitrary common law
on binary words. Every coordinate of the output is an ordinary integer sum. -/
theorem uniform_maximizes (p : Law (Word n)) (ha : 1 < a) (hu : a ≤ 2) :
    sumEntropy a (copies p) ≤ sumEntropy a (fair 3 n) := by
  have h0 : a ≠ 0 := by linarith
  have hp := binPowers_pos 3 a (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp only [sumEntropy, h0, ite_false, fair_power_sum]
  exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr ha.le)
    (log_le_log (pow_pos hp _) (power_sum_lower p ha hu))

end TruthMines.AdderCube
