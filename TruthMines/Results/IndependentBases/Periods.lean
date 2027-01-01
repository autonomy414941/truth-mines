module

public import TruthMines.Results.IndependentBases.MarkedRates

/-!
# Periods and preperiods in two bases

A first return in base a gives the divisibility Q ∣ a^i (a^t − 1).
Its finite-place rates are exactly those of a^i. With two independent
bases the product formula and the distinct directions force all these
rates to vanish.
-/

@[expose] public section
noncomputable section

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open Core.Combinatorics.Words TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

def steps (a : ℕ) (k : ℕ → ℕ) (n : ℕ) := (a : ℚ)^k n

variable [Sampling] {a b p : ℕ} {x : ℝ} {y : ℕ → ℚ} {i j t u : ℕ → ℕ}

structure Cycle (a : ℕ) (x : ℝ) (y : ℕ → ℚ) (i t : ℕ → ℕ) : Prop where
  base : 1 < a
  size : ∃ B : ℕ, ∀ᶠ n in along, i n + t n ≤ B*n
  returns : ∀ᶠ n in along, Returns a x (y n) (i n) (t n)

theorem steps_rate [Fact p.Prime] (ha : 1 < a) {f : ℕ → ℚ} (hf : f ∈ powers (a : ℚ)) :
    rate (primePlace p) f = direction p a * rate realPlace f := by
  refine power_rate ?_ hf
  rw [real_nat,direction,div_mul_cancel₀ _ (log_base ha).ne']

namespace Cycle

theorem pre (h : Cycle a x y i t) : steps a i ∈ powers (a : ℚ) := by
  obtain ⟨B,hB⟩ := h.size
  exact mem_powers (by have := h.base; positivity) (B := B) (hB.mono fun _ hn => by omega)

theorem period (h : Cycle a x y i t) : steps a t ∈ powers (a : ℚ) := by
  obtain ⟨B,hB⟩ := h.size
  exact mem_powers (by have := h.base; positivity) (B := B) (hB.mono fun _ hn => by omega)

theorem gap (h : Cycle a x y i t) : atScale (steps a t - 1) ≠ 0 := by
  apply germ_ne
  filter_upwards [h.returns] with n hn
  exact sub_ne_zero.mpr (one_lt_pow₀ (by exact_mod_cast h.base : (1:ℚ) < a) hn.1.ne').ne'

theorem divides (h : Cycle a x y i t) :
    ∀ᶠ n in along, ∃ d : ℤ, steps a i n * (steps a t n - 1) = den y n * d := by
  filter_upwards [h.returns] with n hn
  obtain ⟨d,hd⟩ := hn.dvd h.base
  refine ⟨d,?_⟩
  simpa only [steps,den,Int.cast_mul,Int.cast_pow,Int.cast_one,Int.cast_sub,Int.cast_natCast]
    using congrArg (Int.cast (R := ℚ)) hd

theorem prime (h : Cycle a x y i t) {B : ℕ} (hw : ∀ᶠ n in along, complexity a x (4*n) ≤ B*n)
    (hy : Moderate (den y)) (p : ℕ) [Fact p.Prime] :
    rate (primePlace p) (den y) = rate (primePlace p) (steps a i) := by
  have hp := h.pre.1
  have ht := h.period.1
  have hm := difference_moderate ht.1
  apply le_antisymm
  · by_cases hd : p ∣ a
    · by_contra! hlt
      apply no_excess h.base hd hw h.returns
      intro m
      have hpos : 0 < (primePlace p).abv a := AbsoluteValue.pos _ (by have := h.base; positivity)
      simpa only [steps,den,map_pow] using rate_strict hp.1 hy hlt (den_ne y) (pow_pos hpos m)
    · rw [steps_rate h.base h.pre,direction,prime_log (by have := h.base; omega),
        padicValNat.eq_zero_of_not_dvd hd,Nat.cast_zero,neg_zero,zero_mul,zero_div,zero_mul]
      exact prime_rate_le hy (.of_forall fun _ => prime_nat _ _)
  · have hn : atScale (steps a i * (steps a t-1)) ≠ 0 := by
      apply germ_ne
      filter_upwards [ne_along h.gap] with n hn
      exact mul_ne_zero (hp.2.1 n) hn
    have hh := prime_rate_dvd p hy (hp.1.mul hm) hn h.divides
    rw [rate_mul _ hp.1 hm hn,prime_difference p ht h.gap
      (.of_forall fun n => ⟨a^t n,by simp [steps]⟩),add_zero] at hh
    exact hh

theorem real (h : Cycle a x y i t) (hy : Moderate (den y)) :
    rate realPlace (den y) ≤ rate realPlace (steps a i) + rate realPlace (steps a t) := by
  rw [← shift_rate_mul _ h.pre.1 h.period.1]
  by_contra! hlt
  obtain ⟨n,h₁,h₂⟩ := ((rate_strict (h.pre.1.1.mul h.period.1.1) hy hlt
    (den_ne y) one_pos).and h.returns).exists
  have hd := h₂.dvd h.base
  have hp : (1:ℤ) < (a:ℤ)^t n := one_lt_pow₀ (by exact_mod_cast h.base) h₂.1.ne'
  have ha := h.base
  have hh := Int.le_of_dvd (mul_pos (by positivity) (sub_pos.mpr hp)) hd
  have hh' : ((y n).den : ℤ) ≤ (a:ℤ)^i n * (a:ℤ)^t n :=
    hh.trans (mul_le_mul_of_nonneg_left (sub_le_self _ one_pos.le) (by positivity))
  rw [Pi.mul_apply,steps,steps,den,map_mul,map_pow,map_pow,real_nat,real_nat,one_mul] at h₁
  exact h₁.not_ge (by exact_mod_cast hh')

theorem small_preperiod (h : Cycle a x y i t) (h' : Cycle b x y j u)
    (hi : Independent a b) {B C : ℕ}
    (hw : ∀ᶠ n in along, complexity a x (4*n) ≤ B*n)
    (hw' : ∀ᶠ n in along, complexity b x (4*n) ≤ C*n)
    (hy : Moderate (den y)) :
    rate realPlace (steps a i) = 0 ∧ rate realPlace (steps b j) = 0 ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], rate (primePlace p) (den y) = 0 := by
  have he (p : ℕ) [Fact p.Prime] :
      rate (primePlace p) (steps a i) = rate (primePlace p) (steps b j) :=
    (h.prime hw hy p).symm.trans (h'.prime hw' hy p)
  have he' := same_real h.pre.1 h'.pre.1 he
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd h.base.ne'
  let : Fact p.Prime := ⟨hp⟩
  have hs := he p
  rw [steps_rate h.base h.pre,steps_rate h'.base h'.pre,← he'] at hs
  have hz : rate realPlace (steps a i) = 0 := by
    by_contra hn
    exact distinct h.base h'.base hi hpa (mul_right_cancel₀ hn hs)
  refine ⟨hz,he'.symm.trans hz,fun q _ => ?_⟩
  rw [h.prime hw hy q,steps_rate h.base h.pre,hz,mul_zero]

end Cycle

end TruthMines.IndependentBases
