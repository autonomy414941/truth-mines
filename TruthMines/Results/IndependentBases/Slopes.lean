module

public import TruthMines.Results.IndependentBases.Statement
public import TruthMines.Results.IndependentBases.Approximation
public import TruthMines.Results.PadicDynamics.Branches
public import TruthMines.Results.BetaExpansions.Powers

/-!
# Prime factors and multiplicative independence

One prime dividing the first base suffices to distinguish the two
directions of growth, even if the prime also divides the second.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open BetaExpansions

variable {a b p : ℕ}

theorem Independent.symm (h : Independent a b) : Independent b a :=
  fun i j hi hj => (h j i hj hi).symm

theorem real_abv (x : ℚ) : realPlace.abv x = ‖algebraMap ℚ ℝ x‖ := by
  change ‖algebraMap ℚ ℂ x‖ = _
  rw [eq_ratCast,eq_ratCast,Complex.norm_ratCast,Real.norm_eq_abs]

theorem real_nat (a : ℕ) : realPlace.abv a = a := by
  rw [real_abv,map_natCast,Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem log_base (ha : 1 < a) : 0 < Real.log a :=
  log_pos (by exact_mod_cast ha)

variable [hp : Fact p.Prime]

theorem prime_log (ha : a ≠ 0) :
    log ((primePlace p).abv a) = -(padicValNat p a : ℝ) * log p := by
  rw [at_prime,Rat.cast_natCast,Padic.norm_eq_zpow_neg_valuation
    (by exact_mod_cast ha), Padic.valuation_natCast,log_zpow]
  rw [Int.cast_neg, Int.cast_natCast]

theorem prime_contracts (ha : a ≠ 0) (hpa : p ∣ a) :
    log ((primePlace p).abv a) < 0 := by
  rw [prime_log ha]
  have h : 0 < padicValNat p a := one_le_padicValNat_of_dvd ha hpa
  exact mul_neg_of_neg_of_pos (by have := (Nat.cast_pos (α := ℝ)).mpr h; linarith)
    (log_base hp.out.one_lt)

/-- Growth at the prime per unit of growth at infinity. -/
def direction (p : ℕ) [Fact p.Prime] (a : ℕ) :=
  log ((primePlace p).abv a) / log a

theorem distinct (ha : 1 < a) (hb : 1 < b) (hi : Independent a b) (hp' : p ∣ a) :
    direction p a ≠ direction p b := by
  have ha' := (zero_lt_one.trans ha).ne'
  have hb' := (zero_lt_one.trans hb).ne'
  intro h
  rw [direction,direction,prime_log ha',prime_log hb',
    div_eq_div_iff (log_base ha).ne' (log_base hb).ne'] at h
  have he : (padicValNat p b : ℝ) * log a = (padicValNat p a : ℝ) * log b := by
    apply mul_right_cancel₀ (log_base hp.out.one_lt).ne'
    linarith only [h]
  have hpow : a ^ padicValNat p b = b ^ padicValNat p a := by
    have := Real.log_injOn_pos (x₁ := (a : ℝ) ^ padicValNat p b)
      (x₂ := (b : ℝ) ^ padicValNat p a) (by change 0 < _; positivity)
        (by change 0 < _; positivity) (by rwa [log_pow,log_pow])
    exact_mod_cast this
  have h₁ : 0 < padicValNat p a := one_le_padicValNat_of_dvd ha' hp'
  have h₂ : 0 < padicValNat p b := by
    by_contra! h₂
    rw [Nat.eq_zero_of_le_zero h₂, pow_zero] at hpow
    exact (one_lt_pow₀ hb h₁.ne').ne hpow
  exact hi _ _ h₂ h₁ hpow

variable [Sampling] {K : Type} [Field K] [NumberField K]
  {v w : Place K} {c : ℝ} {α : K} {t : ℕ → K}

theorem power_rate (hc : log (w.abv α) = c * log (v.abv α)) (ht : t ∈ powers α) :
    rate w t = c * rate v t := by
  apply Tendsto.limUnder_eq
  refine ((rate_limit v ht.1.1).const_mul c).congr' (.of_forall fun n => ?_)
  obtain ⟨k,hk⟩ := ht.2 n
  change c * (log (v.abv (t n)) / n) = log (w.abv (t n)) / n
  rw [hk,map_pow,map_pow,log_pow,log_pow,hc]
  ring

theorem inv_power_rate (ha : 1 < a) {f : ℕ → ℚ} (hf : f ∈ powers (a : ℚ)⁻¹) :
    rate (primePlace p) f = direction p a * rate realPlace f := by
  refine power_rate ?_ hf
  rw [map_inv₀,map_inv₀,log_inv,log_inv,real_nat,direction,mul_neg,
    div_mul_cancel₀ _ (log_base ha).ne']

end TruthMines.IndependentBases
