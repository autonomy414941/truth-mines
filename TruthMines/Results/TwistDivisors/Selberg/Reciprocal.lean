module

public import TruthMines.Results.TwistDivisors.Selberg.Multiplication
public import TruthMines.Results.TwistDivisors.Arch.Digamma

/-! # A global finite-order bound for the reciprocal gamma function -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic Finset

lemma one_plus_bound (w : ℂ) :
    ‖1+w‖ ≤ Real.exp (w.re + ‖w‖^2) := by
  have he : ‖1+w‖ ^ 2 = 1 + 2*w.re + ‖w‖^2 := by
    simp only [Complex.sq_norm,normSq_apply, add_re,one_re,add_im,one_im];ring
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le, he, sq (Real.exp _),← Real.exp_add]
  exact le_trans (by linarith [sq_nonneg ‖w‖]) (Real.add_one_le_exp _)

lemma gamma_seq (z : ℂ) (n : ℕ) :
    (GammaSeq z n)⁻¹ = z * (∏ j ∈ range n, (1+z/((j:ℂ)+1))) / (n:ℂ)^z := by
  have he : (∏ j ∈ range (n+1), (z+(j:ℂ))) / (n.factorial:ℂ) =
      z * (∏ j ∈ range n, (1+z/((j:ℂ)+1))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, Nat.factorial_succ,Nat.cast_mul,mul_comm (_:ℂ) (n.factorial:ℂ),
        mul_div_mul_comm, ih,prod_range_succ,← mul_assoc]
      push_cast
      have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
      field_simp
      ring
  rw [GammaSeq,inv_div, mul_comm ((n:ℂ)^z),← he, div_div]

def squareMass := ∑' j : ℕ, 1/((j:ℝ)+1)^2
lemma squareMass_pos : 0 ≤ squareMass := tsum_nonneg fun _ => by positivity

lemma partial_bound (z : ℂ) (n : ℕ) :
    ‖∏ j ∈ range n, (1+z/((j:ℂ)+1))‖ ≤
      Real.exp (z.re * harmonic n + ‖z‖^2 * squareMass) := by
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => one_plus_bound _)).trans ?_
  rw [← Real.exp_sum, sum_add_distrib, Real.exp_le_exp]
  have hr (j : ℕ) : (z / ((j:ℂ)+1)).re = z.re * ((j:ℝ)+1)⁻¹ := by
    rw [show (j:ℂ)+1 = (↑((j:ℝ)+1) : ℂ) by simp, div_ofReal_re, div_eq_mul_inv]
  have hn (j : ℕ) : ‖z / ((j:ℂ)+1)‖ ^ 2 = ‖z‖^2 * (1/((j:ℝ)+1)^2) := by
    rw [norm_div,show (j:ℂ)+1 = (↑((j:ℝ)+1) : ℂ) by simp,Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_pow,mul_one_div]
  simp only [hr,hn,← Finset.mul_sum,harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  simp only [Nat.cast_add,Nat.cast_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (summable_one_div_natCast_add_one_sq.sum_le_tsum (range n) (fun _ _ => by positivity))
    (sq_nonneg _))

lemma seq_bound (z : ℂ) (n : ℕ) (hn : n ≠ 0) :
    ‖(GammaSeq z n)⁻¹‖ ≤ Real.exp (2 * ‖z‖ + ‖z‖^2 * squareMass) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have ha : Real.log n ≤ (harmonic n:ℝ) :=
    (Real.log_le_log hn' (by push_cast;linarith : (n:ℝ) ≤ ↑(n+1))).trans (log_add_one_le_harmonic n)
  have hb : z.re * ((harmonic n:ℝ) - Real.log n) ≤ ‖z‖ :=
    (mul_le_mul_of_nonneg_right (re_le_norm z) (sub_nonneg.mpr ha)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by linarith [harmonic_le_one_add_log n]))
  rw [gamma_seq,norm_div,norm_mul,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hn',
    Real.rpow_def_of_pos hn', div_le_iff₀ (Real.exp_pos _)]
  have he : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
  refine (mul_le_mul he (partial_bound z n) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

lemma inv_gamma (z : ℂ) :
    ‖(Gamma z)⁻¹‖ ≤ Real.exp ((2 + squareMass) * (1+‖z‖)^2) := by
  by_cases hz : Gamma z = 0
  · rw [hz,inv_zero,norm_zero]; positivity
  have hh := (GammaSeq_tendsto_Gamma z).inv₀ hz
  have he : ‖(Gamma z)⁻¹‖ ≤ Real.exp (2 * ‖z‖ + ‖z‖^2 * squareMass) :=
    le_of_tendsto hh.norm ((eventually_ne_atTop 0).mono fun n hn => seq_bound z n hn)
  exact he.trans (Real.exp_le_exp.mpr (by
    nlinarith [squareMass_pos,norm_nonneg z, mul_nonneg squareMass_pos (norm_nonneg z)]))

end TruthMines.Results.TwistDivisors.Selberg
