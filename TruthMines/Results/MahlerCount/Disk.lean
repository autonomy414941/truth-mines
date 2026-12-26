module

public import TruthMines.Core.NumberTheory.MahlerMeasure.RootFilter
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Values of the contractive filters in the open disk
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


def value (u : Series) (x : ℂ) : ℂ := ∑' k : ℕ, coeff k u * x^k

theorem Contractive.hasSum {u : Series} (h : Contractive u) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ => coeff k u * x^k) (value u x) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg x) hx) (fun n => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (h.coeff_le n)

theorem Contractive.tail {u : Series} (h : Contractive u) (M : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    ‖value u x - ∑ k ∈ range M, coeff k u * x^k‖ ≤ (1-‖x‖)⁻¹ * ‖x‖^M := by
  refine ((hasSum_nat_add_iff' M).mpr (Contractive.hasSum h hx)).norm_le_of_bounded
    ((hasSum_geometric_of_lt_one (norm_nonneg x) hx).mul_right (‖x‖ ^ M)) (fun k => ?_)
  rw [norm_mul, norm_pow, pow_add]
  exact mul_le_of_le_one_left (by positivity) (h.coeff_le _)

private theorem linear_sum {u : Series} (h : Contractive u) {x : ℂ} (hx : ‖x‖ < 1)
    (a b : ℂ) :
    HasSum (fun k : ℕ => coeff k ((C a - C b * X)*u) * x^k)
      ((a-b*x) * value u x) := by
  have hs : HasSum (fun k : ℕ => coeff k (X*u) * x^k) (x*value u x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [coeff_succ_X_mul, sum_range_one, coeff_zero_X_mul, zero_mul, sub_zero]
    exact ((Contractive.hasSum h hx).mul_left x).congr_fun (fun i => by rw [pow_succ]; ring)
  rw [sub_mul (a := a), mul_assoc b x]
  refine (((Contractive.hasSum h hx).mul_left a).sub (hs.mul_left b)).congr_fun (fun i => ?_)
  rw [sub_mul, mul_assoc, map_sub, coeff_C_mul, coeff_C_mul]
  ring

private theorem factor_value {u : Series} (h : Contractive u) {x b : ℂ}
    (hx : ‖x‖ < 1) (hb : ‖b‖ ≤ 1) :
    (1-conj b*x) * value (discFactor b*u) x = (b-x) * value u x := by
  have h1 := linear_sum ((contractive_discFactor hb).mul h) hx 1 (conj b)
  have h2 := linear_sum h hx b 1
  have hh : (C 1 - C (conj b)*X)*(discFactor b*u) = (C b - C 1*X)*u := by
    rw [map_one, one_mul, ← mul_assoc, mul_comm _ (discFactor b)]
    rw [show (1 - C (conj b) * X : Series) = ray (conj b) by rfl, discFactor_ray]
  rw [hh] at h1
  rw [one_mul] at h2
  exact h1.unique h2

private theorem factor_ne {x b : ℂ} (hx : ‖x‖ < 1) (hb : ‖b‖ ≤ 1) :
    1-conj b*x ≠ 0 := by
  apply sub_ne_zero.mpr
  intro hh
  have h : ‖conj b*x‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt hx
  simp [← hh] at h

private theorem factor_le {x b : ℂ} (hx : ‖x‖ < 1) (hb : ‖b‖ ≤ 1) :
    ‖b-x‖ ≤ ‖1-conj b*x‖ := by
  have he : ‖1-conj b*x‖^2 - ‖b-x‖^2 = (1-‖b‖^2)*(1-‖x‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (by nlinarith [norm_nonneg b]) (by nlinarith [norm_nonneg x])

def top {ι : Type*} (s : Finset ι) (b : ι → ℂ) : Polynomial ℂ :=
  ∏ i ∈ s, (Polynomial.C (b i) - Polynomial.X)

def bot {ι : Type*} (s : Finset ι) (b : ι → ℂ) : Polynomial ℂ :=
  ∏ i ∈ s, (1 - Polynomial.C (conj (b i)) * Polynomial.X)

theorem deg_top {ι : Type*} (s : Finset ι) (b : ι → ℂ) : (top s b).natDegree ≤ s.card := by
  refine (Polynomial.natDegree_prod_le s _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s, (1:ℕ) := sum_le_sum fun i _ =>
      (Polynomial.natDegree_sub_le ..).trans (by simp)
    _ = _ := sum_const_nat (fun _ _ => rfl) |>.trans (Nat.mul_one _)

theorem deg_bot {ι : Type*} (s : Finset ι) (b : ι → ℂ) : (bot s b).natDegree ≤ s.card := by
  refine (Polynomial.natDegree_prod_le s _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s, (1:ℕ) := sum_le_sum fun i _ =>
      (Polynomial.natDegree_sub_le ..).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le ..).trans (by simp)))
    _ = _ := sum_const_nat (fun _ _ => rfl) |>.trans (Nat.mul_one _)

theorem disk_value {ι : Type*} (s : Finset ι) (b : ι → ℂ)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) {x : ℂ} (hx : ‖x‖ < 1) :
    let a := value (∏ i ∈ s, discFactor (b i)) x
    (bot s b).eval x ≠ 0 ∧ (bot s b).eval x * a = (top s b).eval x ∧ ‖a‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty =>
    have hv : value 1 x = 1 := by
      unfold value
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        simp [coeff_one, hn]
    simp [bot, top, hv]
  | @insert i s hi ih =>
    have hbi := hb i (mem_insert_self ..)
    have hbs := fun j hj => hb j (mem_insert_of_mem hj)
    obtain ⟨hne, he, hu⟩ := ih hbs
    have hh := factor_value (Contractive.prod s (fun j => discFactor (b j))
      (fun j hj => contractive_discFactor (hbs j hj))) hx hbi
    have hp := factor_ne hx hbi
    simp only [top, bot, prod_insert hi, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at *
    refine ⟨mul_ne_zero hp hne, ?_, ?_⟩
    · rw [mul_comm (1 - _), mul_assoc, hh, ← he]
      ring
    · apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hp)
      rw [← norm_mul, hh, norm_mul, mul_one]
      exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans (factor_le hx hbi)

end TruthMines.Results.MahlerCount
