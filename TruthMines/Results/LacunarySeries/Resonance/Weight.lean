module

public import TruthMines.Results.LacunarySeries.Statement
public import TruthMines.Results.LacunarySeries.Resonance.Comparison

/-!
# Polynomial weights at a moving scale

Normalize by the power of the scale matching the degree. Only the leading
coefficient survives. To remove it in a block at offsets `d`, translate
by `d`, remove the leading term and translate back.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real Polynomial
open scoped Classical Topology

variable {s : Scale} {e : ℕ → ℕ} {r : ℝ}

/-- Weight at a natural number, as a complex factor. -/
def factor (q : Weight) (m : ℕ) : ℂ := algebraMap PeriodComplex ℂ (q.eval (m : PeriodComplex))

theorem factor_sum (q : Weight) (m : ℕ) :
    factor q m = ∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i : ℂ) * (m : ℂ) ^ i := by
  change algebraMap PeriodComplex ℂ (q.eval (m : PeriodComplex)) = _
  rw [eval_eq_sum_range, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_mul,map_pow,map_natCast]; rfl

theorem slow_factor (q : Weight) (he : Slow s (fun n => (e n : ℂ))) :
    Slow s (fun n => factor q (e n)) := by
  have heq : (fun n => factor q (e n)) =
      ∑ i ∈ Finset.range (q.natDegree+1), (fun _ => (q.coeff i : ℂ)) *
        (fun n => (e n : ℂ)) ^ i := by
    funext n
    simp only [factor_sum,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
  rw [heq]
  exact s.slowAlgebra.sum_mem fun i _ => (slow_const _ _).mul (he.pow i)

private theorem monomial_limit (he : Tendsto (fun n => (e n : ℝ) / s.t n) s.along (𝓝 r))
    {i k : ℕ} (hi : i < k) :
    Tendsto (fun n => (e n : ℂ) ^ i / (s.t n : ℂ) ^ k) s.along (𝓝 0) := by
  have ht := (he.pow i).div_atTop ((tendsto_pow_atTop (Nat.sub_pos_of_lt hi).ne').comp s.grows)
  have hc := (Complex.continuous_ofReal.tendsto _).comp ht
  simp only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, div_pow] at hc
  refine hc.congr fun n => ?_
  simp only [div_div, ← pow_add, Nat.add_sub_of_le hi.le]

theorem factor_limit (q : Weight) (he : Tendsto (fun n => (e n : ℝ) / s.t n) s.along (𝓝 r)) :
    Tendsto (fun n => factor q (e n) / (s.t n : ℂ) ^ q.natDegree) s.along
      (𝓝 ((q.leadingCoeff : ℂ) * (r : ℂ) ^ q.natDegree)) := by
  let k := q.natDegree
  have hl (i : ℕ) (hi : i ∈ Finset.range k) :
      Tendsto (fun n => (q.coeff i : ℂ) * (e n : ℂ) ^ i / (s.t n : ℂ) ^ k) s.along (𝓝 0) := by
    simpa only [← mul_div_assoc,mul_zero] using
      (monomial_limit he (Finset.mem_range.mp hi)).const_mul (q.coeff i : ℂ)
  have hh := tendsto_finsetSum (Finset.range k) hl
  have hc := (((Complex.continuous_ofReal.tendsto _).comp he).pow k).const_mul (q.leadingCoeff : ℂ)
  have ht := hh.add hc
  simp only [Finset.sum_const_zero,zero_add] at ht
  refine ht.congr fun n => ?_
  simp only [factor_sum,Finset.sum_range_succ,add_div,coeff_natDegree,Finset.sum_div,
    Function.comp_def,Complex.ofReal_div,Complex.ofReal_natCast,div_pow,mul_div_assoc,k]

/-- Number of available degrees, counting the constant term. -/
def length (q : Weight) : ℕ := if q = 0 then 0 else q.natDegree + 1

/-- Subtract the leading term in the coordinate `X-d`. -/
def trim (d : ℕ) (q : Weight) : Weight :=
  taylor (-(d : PeriodComplex)) (taylor (d : PeriodComplex) q).eraseLead

theorem trim_lt (d : ℕ) {q : Weight} (hq : q ≠ 0) : length (trim d q) < length q := by
  have ht : taylor (d : PeriodComplex) q ≠ 0 := by
    intro he
    have := congrArg (taylor (-(d : PeriodComplex))) he
    rw [taylor_taylor, neg_add_cancel, taylor_zero, map_zero] at this
    exact hq this
  have hd : (trim d q).degree < q.degree := by
    simpa only [trim, degree_taylor] using degree_eraseLead_lt ht
  rw [length,length,ite_eq_right hq]
  split
  · omega
  · rename_i hn
    rw [degree_eq_natDegree hn,degree_eq_natDegree hq] at hd
    exact Nat.succ_lt_succ (WithBot.coe_lt_coe.mp hd)

theorem trim_degree_le (d : ℕ) (q : Weight) : (trim d q).natDegree ≤ q.natDegree := by
  rw [trim,natDegree_taylor]
  by_cases h : taylor (d : PeriodComplex) q = 0
  · simp [h]
  exact (natDegree_le_natDegree (degree_eraseLead_lt h).le).trans (natDegree_taylor q _).le

theorem trim_split (d m : ℕ) (q : Weight) :
    taylor ((m+d : ℕ) : PeriodComplex) q =
      taylor ((m+d : ℕ) : PeriodComplex) (trim d q) +
        C q.leadingCoeff * (X + C (m : PeriodComplex)) ^ q.natDegree := by
  have he := congrArg (taylor (m : PeriodComplex))
    (eraseLead_add_C_mul_X_pow (taylor (d : PeriodComplex) q))
  rw [map_add,taylor_mul,taylor_C,taylor_pow,taylor_X,leadingCoeff_taylor,
    natDegree_taylor,taylor_taylor] at he
  rw [trim,Nat.cast_add,taylor_taylor,add_neg_cancel_right,he]

end TruthMines.LacunarySeries.Resonance
