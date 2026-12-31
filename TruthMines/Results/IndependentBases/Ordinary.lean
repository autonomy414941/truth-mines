module

public import TruthMines.Results.IndependentBases.Slopes
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion.Prefixes

/-!
# Simultaneously simple expansions give exceptional rational approximations

We only require a linear bound for the sum of the two complexities
along one common subsequence of scales. This part allows gaps of
arbitrary size between consecutive good scales.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open Core.Combinatorics.Words TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

variable {a b p B : ℕ} {x : ℝ}

def fractional (a : ℕ) (x : ℝ) (i : ℕ) :=
  chunk (a : ℚ)⁻¹ (fun d => (d : ℚ) / a) (digit a x) 0 i

theorem partial_sum (ha : 1 < a) (x : ℝ) (i : ℕ) :
    (pref a x 0 : ℝ) + (fractional a x i : ℝ) =
      x - ((a : ℝ)^i)⁻¹ * tail a x i := by
  have ha' : (a : ℝ) ≠ 0 := by positivity
  induction i with
  | zero => simp [fractional,tail_eq]
  | succ i ih =>
    have h : fractional a x (i+1) =
        fractional a x i + (a : ℚ)⁻¹ ^ i * ((digit a x i : ℚ) / a) := by
      unfold fractional
      rw [chunk_add]
      simp [chunk]
    rw [h,Rat.cast_add,← add_assoc,ih]
    simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_inv,Rat.cast_natCast,Rat.cast_div,
      Rat.cast_intCast,digit,code_eq,inv_pow,pow_succ]
    field_simp
    ring

theorem fractional_error (ha : 1 < a) (x : ℝ) {j n i : ℕ} (hi : j*n ≤ i) :
    ‖(pref a x 0 : ℝ) + (fractional a x i : ℝ) - x‖ ≤ scale (-(j*log a)) n := by
  rw [partial_sum ha,sub_right_comm,sub_self,zero_sub,norm_neg,Real.norm_of_nonneg
    (mul_nonneg (by positivity) (tail_bounds a x i).1)]
  refine (mul_le_of_le_one_right (by positivity) (tail_bounds a x i).2.le).trans ?_
  rw [scale,neg_mul,exp_neg,mul_right_comm,← Nat.cast_mul,exp_nat_mul,exp_log (by positivity)]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast ha.le : (1:ℝ) ≤ a) hi)

variable [Sampling]

private theorem ordinary_table (ha : 1 < a)
    (h : ∀ᶠ n in along, complexity a x (4*n) ≤ B*n) :
    ∃ (I : Type) (_ : Fintype I) (y : I → ℕ → ℚ) (u : ℕ → ℕ → ℚ), (∀ i, Moderate (y i)) ∧
      (∀ j, u j ∈ shiftedBy (powers (a : ℚ)⁻¹) y) ∧ approximates (algebraMap ℚ ℝ) x u := by
  have ha' : (1 : ℚ) < a := by exact_mod_cast ha
  have hz : (a : ℚ)⁻¹ ≠ 0 := by positivity
  have hpow (k : ℕ) (hk : 0 < k) : (a : ℚ)⁻¹ ^ k ≠ 1 :=
    (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ ha') hk.ne').ne
  obtain ⟨I,hI,y,hy,⟨i,hi⟩,hp⟩ := prefixes hz hpow
    (fun d => (d : ℚ) / a) (finite_digits ha x) h
  choose t ht m hm using hp
  let S := shiftedBy (powers (a : ℚ)⁻¹) y
  have hone : 1 ∈ S := by simpa [hi] using mem_shiftedBy y i (powers (a : ℚ)⁻¹).one_mem
  refine ⟨I,hI,y,fun j => (pref a x 0 : ℚ) • (1 : ℕ → ℚ) + t j,hy,
    fun j => S.add_mem (S.smul_mem _ hone) (ht j), approximates_of_bound (log_base ha) ?_⟩
  intro j
  filter_upwards [hm j] with n hn
  have he : t j n = fractional a x (m j n) := hn.2.2
  simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,he,
    map_add,map_intCast,eq_ratCast]
  exact fractional_error ha x hn.1

private theorem ordered (ha : 1 < a) (hb : 1 < b) [Fact p.Prime]
    (hd : direction p a < direction p b)
    (h : ∀ᶠ n in along, complexity a x (4*n) ≤ B*n)
    (h' : ∀ᶠ n in along, complexity b x (4*n) ≤ B*n) :
    ∃ z, allOrders (algebraMap ℚ ℝ) x z := by
  obtain ⟨I,hI,y,u,hy,hu,h₁⟩ := ordinary_table ha h
  obtain ⟨J,hJ,z,t,hz,ht,h₂⟩ := ordinary_table hb h'
  refine common_point (w := primePlace p) real_abv (transverse_of_lt hd) hy hz
    (uses_of_shifted powers_le ?_ hu) (uses_of_shifted powers_le ?_ ht) h₁ h₂
  · intro f hf
    simp only [region,inv_power_rate (p := p) ha hf]
    linarith
  · intro f hf
    simp only [region,inv_power_rate (p := p) hb hf]
    linarith

theorem simultaneous (ha : 1 < a) (hb : 1 < b) (hi : Independent a b)
    (h : ∀ᶠ n in along, complexity a x (4*n) ≤ B*n)
    (h' : ∀ᶠ n in along, complexity b x (4*n) ≤ B*n) :
    ∃ z, allOrders (algebraMap ℚ ℝ) x z := by
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd ha.ne'
  let : Fact p.Prime := ⟨hp⟩
  rcases (distinct ha hb hi hpa).lt_or_gt with hd|hd
  · exact ordered ha hb hd h h'
  · exact ordered hb ha hd h' h

end TruthMines.IndependentBases
