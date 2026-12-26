module

public import TruthMines.Results.TwistDivisors.Selberg.Multiplication
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # A bounded completely multiplicative function and its Euler logarithm -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open ArithmeticFunction

/-- The coefficient sequence for a system of linear Euler factors. -/
structure Linear (f : Coeff) : Prop where
  one : f 1 = 1
  mul : ∀ m n, f (m*n) = f m * f n
  bound : ∀ n, ‖f n‖ ≤ 1

namespace Linear
variable {f : Coeff} (h : Linear f)
include h

lemma twist_linear (i : Twist) : Linear (twist f i) where
  one := by simp [h.one]
  mul m n := by simp only [twist_value,h.mul,Nat.cast_mul,map_mul]; ring
  bound n := by
    rw [twist_value,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.bound n)).trans (i.χ.norm_le_one _)

lemma ramanujan : Ramanujan f := by
  intro ε hε
  refine ⟨1,one_pos,fun n hn => ?_⟩
  rw [one_mul]
  exact (h.bound n).trans (Real.one_le_rpow (by exact_mod_cast hn) hε.le)

lemma converges : Converges f :=
  fun _ hs => LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => h.bound n) hs

def term (h : Linear f) (s : ℂ) : ℕ →*₀ ℂ where
  toFun := LSeries.term f s
  map_zero' := rfl
  map_one' := by rw [LSeries.term_def₀ (by simp),h.one, Nat.cast_one, one_cpow,one_mul]
  map_mul' m n := by
    simp_rw [LSeries.term_def₀ (by simp : f 0 = 0),h.mul,Nat.cast_mul,natCast_mul_natCast_cpow]
    ring

lemma euler_prod (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - f p * (p:ℂ)^(-s))⁻¹) (LSeries f s) := by
  have he := EulerProduct.eulerProduct_completely_multiplicative_hasProd
    (f := h.term s) (Summable.norm (h.converges _ hs))
  refine he.congr_fun fun p => ?_
  change _ = (1 - LSeries.term f s p)⁻¹
  rw [LSeries.term_def₀ (by simp)]

omit h in
def logarithm (f : Coeff) : Coeff :=
  ⟨fun n => f n * ((vonMangoldt n / Real.log n : ℝ) : ℂ), by simp⟩

omit h in
lemma support {n : ℕ} (hn : logarithm f n ≠ 0) : IsPrimePow n := by
  by_contra he
  have h₀ : vonMangoldt n = 0 := vonMangoldt_eq_zero_iff.mpr he
  exact hn (by simp [logarithm,h₀])

lemma log_bound (n : ℕ) (hn : n ≠ 0) : ‖logarithm f n‖ ≤ 1 := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  change ‖f n * ((vonMangoldt n / Real.log n : ℝ) : ℂ)‖ ≤ 1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg vonMangoldt_nonneg hl)]
  refine (mul_le_of_le_one_left (div_nonneg vonMangoldt_nonneg hl) (h.bound n)).trans ?_
  rcases hl.eq_or_lt with he | he
  · simp [← he]
  · exact (div_le_one he).mpr vonMangoldt_le_log

lemma log_term (s : ℂ) (p : Nat.Primes) (k : ℕ) :
    LSeries.term (logarithm f) s (p.val ^ (k+1)) =
      (h.term s p) ^ (k+1) / ((k:ℂ)+1) := by
  rw [← map_pow]
  change _ = LSeries.term f s (p.val ^ (k+1)) / _
  rw [LSeries.term_def₀ (by simp),LSeries.term_def₀ (by simp)]
  have hl : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
  have he : vonMangoldt (p.val ^ (k+1)) / Real.log (↑(p.val^(k+1)) : ℝ) =
      1 / ((k:ℝ)+1) := by
    rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime p.2, Nat.cast_pow,
      Real.log_pow,Nat.cast_add,Nat.cast_one]
    field_simp
  simp only [logarithm, coe_mk]
  rw [he,ofReal_div,ofReal_add,ofReal_natCast,ofReal_one]
  ring

lemma euler : Euler f := by
  refine ⟨h.one,logarithm f,0,1,by norm_num,one_pos,fun _ hn => support hn,fun n hn => ?_,?_⟩
  · simpa using h.log_bound n hn.ne'
  intro s hs
  have ht := LSeriesSummable_of_bounded_of_one_lt_re h.log_bound hs
  have h₁ : Summable (fun x => ‖h.term s x‖) := Summable.norm (h.converges _ hs)
  refine ⟨ht, (EulerProduct.exp_tsum_primes_log_eq_tsum (f := h.term s) h₁).symm.trans ?_⟩
  have h₂ : Function.support (LSeries.term (logarithm f) s) ⊆ {n | IsPrimePow n} := by
    intro n hn
    apply support (f := f)
    intro h₀
    exact hn (by rw [LSeries.term_def₀ (by simp),h₀,zero_mul])
  rw [LSeries,tsum_eq_tsum_primes_of_support_subset_prime_powers ht h₂]
  congr 1
  refine tsum_congr fun p => ?_
  have hp : ‖h.term s p‖ < 1 :=
    h₁.of_norm.norm_lt_one (f := (h.term s).toMonoidHom) p.2.one_lt
  simp_rw [h.log_term]
  exact (hasSum_taylorSeries_neg_log' hp).tsum_eq.symm

end Linear

end TruthMines.Results.TwistDivisors.Selberg
