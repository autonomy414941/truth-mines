module

public import TruthMines.Results.HybridDensity.LogMass
public import TruthMines.Results.HybridDensity.FiniteEuler
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.Chebyshev

/-!
# Local cancellation in the shifted inverse

The order-zero term disappears by Dirichlet inversion, leaving a fixed
number of terms on each prime power. Their phase differences pay for
division by the matched weight.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open HybridDensity Finset ArithmeticFunction

variable {d : ℕ} {F : Family d} {A v h : ℝ}

def modulate (b : ArithmeticFunction ℂ) (v : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => b n * phase v n, by simp⟩

def shifted (F : Family d) (v : ℝ) := modulate F.b v * F.a

theorem shifted_mult (hf : F.Admissible) (v : ℝ) : (shifted F v).IsMultiplicative := by
  apply IsMultiplicative.mul _ hf.mult
  rw [IsMultiplicative.iff_ne_zero]
  constructor
  · simp [modulate, hf.invMult.1]
  intro m n hm hn hc
  simp only [modulate, coe_mk, hf.invMult.2 hc, phase_mul _ hm hn]
  ring

def localTerm (F : Family d) (v : ℝ) (p k r : ℕ) : ℂ :=
  if r ≤ k then F.b (p ^ r) * F.a (p ^ (k-r)) * (phase v (p ^ r) - 1) else 0

theorem shifted_prime_pow (hf : F.Admissible) (v : ℝ) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    shifted F v (p ^ k) = ∑ r ∈ Ioc 0 d, localTerm F v p k r := by
  have hinv : (F.b * F.a) (p ^ k) = 0 := by
    rw [mul_comm, hf.inverse, one_apply_ne (one_lt_pow₀ hp.one_lt (by omega)).ne']
  let g := localTerm F v p k
  have hn (r : ℕ) (hs : r ∉ Ioc 0 d) : g r = 0 := by
    rw [mem_Ioc] at hs
    by_cases hz : r = 0
    · simp [g, localTerm,hz]
    simp [g, localTerm, hf.localDegree p hp r (by omega)]
  have he : (∑ r ∈ range (k + 1), g r) = ∑ r ∈ Ioc 0 d, g r := by
    calc
      _ = ∑ r ∈ range (k+1) ∪ Ioc 0 d, g r := by
        apply sum_subset subset_union_left
        intro r _ hs
        simp [g, localTerm, show ¬ r ≤ k by rw [mem_range] at hs; omega]
      _ = _ := (sum_subset subset_union_right fun i _ hi => hn i hi).symm
  change _ = ∑ r ∈ Ioc 0 d, g r
  rw [← he, ← sub_zero (shifted F v (p^k)), ← hinv, shifted, mul_apply, mul_apply,
    Nat.sum_divisorsAntidiagonal (fun m n => modulate F.b v m * F.a n),
    Nat.sum_divisorsAntidiagonal (fun m n => F.b m * F.a n),
    Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp, ← sum_sub_distrib]
  refine sum_congr rfl fun r hr => ?_
  have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [Nat.pow_div hr' hp.pos]
  simp only [g, localTerm, ite_eq_left hr', modulate, coe_mk]
  ring

def cost (F : Family d) (h : ℝ) (r : ℕ) (i : ℕ × ℕ) : ℝ :=
  weightedMass F h i +
    if r < i.2 then weightedMass F h (i.1,i.2-r) else 0

theorem cost_nonneg (F : Family d) (hh : 0 < h) (r : ℕ) {p k : ℕ} (hp : p.Prime) :
    0 ≤ cost F h r (p,k) := by
  apply add_nonneg (weightedMass_nonneg F hh hp k)
  split
  · exact weightedMass_nonneg F hh hp _
  · exact le_rfl

private theorem local_coeff (hf : F.Admissible) (hF : PrimeBound F A) (hA : 1 ≤ A)
    (hh : 0 < h) {p k r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hrk : r ≤ k) :
    (‖F.b (p^r)‖ ^ 2 * ‖F.a (p^(k-r))‖ ^ 2 / (p:ℝ)^k) * localWeight h p ≤
      A * cost F h r (p,k) := by
  have hw := (localWeight_pos hh hp).le
  have hb : ‖F.b (p^r)‖ ^ 2 / (p:ℝ)^r ≤ mass F p r :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rcases hrk.eq_or_lt with rfl | hlt
  · rw [Nat.sub_self, pow_zero, hf.mult.1, norm_one, one_pow, mul_one]
    simp only [cost, lt_self_iff_false, ite_false, add_zero, weightedMass]
    exact (mul_le_mul_of_nonneg_right hb hw).trans
      (le_mul_of_one_le_left (mul_nonneg (mass_nonneg _ _ _) hw) hA)
  have ha : ‖F.a (p^(k-r))‖ ^ 2 / (p:ℝ)^(k-r) ≤ mass F p (k-r) :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  rw [show (p:ℝ)^k = (p:ℝ)^r * (p:ℝ)^(k-r) by
    rw [← pow_add, Nat.add_sub_of_le hrk], ← div_mul_div_comm]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (hb.trans (PrimeBound.single hF hp hr)) ha (by positivity) (by linarith)) hw).trans ?_
  rw [mul_assoc]
  simp only [cost, ite_eq_left hlt, weightedMass]
  gcongr
  exact le_add_of_nonneg_left (mul_nonneg (mass_nonneg _ _ _) hw)

def localEnergy (F : Family d) (h v : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => ‖shifted F v n‖ ^ 2 / ((n:ℝ) * weight h n), by simp⟩

theorem localEnergy_nonneg (F : Family d) (hh : 0 < h) (v : ℝ) (n : ℕ) :
    0 ≤ localEnergy F h v n :=
  div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (weight_pos hh n).le)

theorem localEnergy_mult (hf : F.Admissible) (h v : ℝ) :
    (localEnergy F h v).IsMultiplicative := by
  refine ⟨?_, fun {m n} hc => ?_⟩
  · simp [localEnergy,(shifted_mult hf v).1]
  simp only [localEnergy, coe_mk, (shifted_mult hf v).2 hc, norm_mul, Nat.cast_mul, weight_mul _ hc]
  ring

private theorem local_term_bound (hf : F.Admissible) (hF : PrimeBound F A) (hA : 1 ≤ A)
    (hh : 0 < h) (hv : |v| ≤ h) {p k r : ℕ} (hp : p.Prime)
    (hr : r ∈ Ioc 0 d) :
    ‖localTerm F v p k r‖ ^ 2 / ((p:ℝ)^k * localWeight h p) ≤
      ((3 * d : ℝ) ^ 2 * A) * cost F h r (p,k) := by
  obtain ⟨hr,hd⟩ := mem_Ioc.mp hr
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hw := localWeight_pos hh hp
  have hdif := phase_diff_bound hh hv hp (show 1 ≤ d by omega) hd
  unfold localTerm
  split
  next hrk =>
    rw [norm_mul,norm_mul,mul_pow,mul_pow]
    calc
      _ ≤ ‖F.b (p^r)‖ ^ 2 * ‖F.a (p^(k-r))‖ ^ 2 *
          ((3 * d : ℝ) * localWeight h p)^2 / ((p:ℝ)^k * localWeight h p) := by gcongr
      _ = (3 * d : ℝ)^2 * ((‖F.b (p^r)‖ ^ 2 * ‖F.a (p^(k-r))‖ ^ 2 /
          (p:ℝ)^k) * localWeight h p) := by field_simp
      _ ≤ _ := by
        rw [mul_assoc ((3 * d : ℝ)^2) A]
        exact mul_le_mul_of_nonneg_left (local_coeff hf hF hA hh hp hr hrk) (sq_nonneg _)
  next =>
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (cost_nonneg _ hh _ hp)

theorem localEnergy_le (hf : F.Admissible) (hF : PrimeBound F A) (hA : 1 ≤ A)
    (hh : 0 < h) (hv : |v| ≤ h) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    localEnergy F h v (p^k) ≤ (d * ((3*d : ℝ)^2 * A)) *
      ∑ r ∈ Ioc 0 d, cost F h r (p,k) := by
  have hw := localWeight_pos hh hp
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  simp only [localEnergy, coe_mk, Nat.cast_pow, weight_prime_pow h hp (show k ≠ 0 by omega),
    shifted_prime_pow hf v hp hk]
  have hsum : ‖∑ r ∈ Ioc 0 d, localTerm F v p k r‖ ^ 2 ≤
      (d : ℝ) * ∑ r ∈ Ioc 0 d, ‖localTerm F v p k r‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Ioc 0 d) (localTerm F v p k)) 2
    refine h1.trans ?_
    have h2 : (∑ r ∈ Ioc 0 d, ‖localTerm F v p k r‖)^2 ≤
        ((Ioc 0 d).card : ℝ) * ∑ r ∈ Ioc 0 d, ‖localTerm F v p k r‖^2 :=
      sq_sum_le_card_mul_sum_sq
    simpa only [Nat.card_Ioc, Nat.sub_zero] using h2
  refine (div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ (p:ℝ)^k * localWeight h p)).trans ?_
  rw [mul_div_assoc, mul_assoc (d : ℝ), sum_div]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  exact sum_le_sum fun r hr => local_term_bound hf hF hA hh hv hp hr

end TruthMines.Results.HybridDensity.LogFree
