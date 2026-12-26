module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Sine


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

open Complex (I)

/-- Centered representatives, with the negative endpoint included for even sizes. -/
def band (n : ℕ) : Finset ℤ :=
  Finset.Icc (-((n / 2 : ℕ) : ℤ)) (((n - 1) / 2 : ℕ) : ℤ)

lemma band_card {n : ℕ} (hn : 2 ≤ n) : (band n).card = n := by
  rw [band, Int.card_Icc]
  omega

lemma band_zero (n : ℕ) : 0 ∈ band n := by
  rw [band, Finset.mem_Icc]
  omega

lemma band_sum {E : Type*} [AddCommMonoid E] {n : ℕ} (hn : 2 ≤ n) (f : ℤ → E) :
    ∑ j ∈ band n, f j = ∑ j ∈ Finset.range n, f (j-(n/2 : ℕ) : ℤ) := by
  symm
  refine Finset.sum_bij' (fun j _ => (j-(n/2 : ℕ) : ℤ))
    (fun j _ => (j+(n/2 : ℕ)).toNat) ?_ ?_ ?_ ?_ (by intros; rfl)
  all_goals simp only [band, Finset.mem_range, Finset.mem_Icc]; intros; omega

lemma phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simp [phase, -Complex.ofReal_sin, -Complex.ofReal_cos]

lemma phase_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

lemma phase_nat (x : ℝ) (j : ℕ) : phase (j*x) = phase x ^ j := by
  induction j with
  | zero => simp [phase_zero]
  | succ j ih =>
    push_cast
    rw [add_mul, one_mul, phase_add, ih, pow_succ]

lemma phase_two_pi (j : ℤ) : phase (2*π*j) = 1 := by
  have he : ∀ t : ℝ, phase t = Complex.exp (t * I) := by
    intro t
    rw [Complex.exp_mul_I, phase, Complex.ofReal_sin, Complex.ofReal_cos, mul_comm I]
  rw [he]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I j using 2
  ring

lemma phase_ne {x : ℝ} (hx : x ≠ 0) (h : |x| < 2*π) : phase x ≠ 1 := by
  have hh : 0 < Real.sinc (x/2) := Real.sinc_pos (by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith)
  intro e
  have h₁ := phase_norm_sq x
  rw [e, sub_self, norm_zero, two_sin_half] at h₁
  exact (pow_ne_zero 2 (mul_ne_zero hx hh.ne')) (by simpa using h₁.symm)

def sample (n : ℕ) (x : ℝ) (j : ℤ) : ℝ := (x + 2 * π * j) / n

lemma phase_orth {n : ℕ} (hn : 2 ≤ n) (x : ℝ)
    {a b : ℕ} (ha : a < n) (hb : b < n) :
    ∑ j ∈ band n, phase (a * sample n x j) * conj (phase (b * sample n x j)) =
      if a = b then (n : ℂ) else 0 := by
  simp_rw [← phase_sub, ← sub_mul]
  split_ifs with h
  · subst b
    simp [phase_zero, band_card hn]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let t := 2*π*((a:ℝ)-b)/n
  have ht : phase t ≠ 1 := by
    apply phase_ne
    · have hh : (a : ℝ)-b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
      unfold t
      exact div_ne_zero (mul_ne_zero (by positivity) hh) hn'.ne'
    · have hlt : |(a:ℝ)-b| < n := by
        rw [abs_lt]
        constructor <;> linarith [show (a:ℝ) < n by exact_mod_cast ha,
          show (b:ℝ) < n by exact_mod_cast hb, Nat.cast_nonneg (α:=ℝ) a,
          Nat.cast_nonneg (α:=ℝ) b]
      rw [abs_div, abs_of_pos hn', div_lt_iff₀ hn', abs_mul,
        abs_of_pos (by positivity : 0 < 2*π)]
      gcongr
  have hp : phase t ^ n = 1 := by
    rw [← phase_nat]
    convert phase_two_pi ((a:ℤ)-b) using 2
    push_cast
    unfold t
    field_simp
  rw [band_sum hn]
  have he (j : ℕ) : phase (((a:ℝ)-b) * sample n x (j-(n/2:ℕ) : ℤ)) =
      phase (((a:ℝ)-b) * sample n x (-(n/2:ℕ) : ℤ)) * phase t ^ j := by
    rw [← phase_nat, ← phase_add]
    congr 1
    simp only [sample, t]
    push_cast
    ring
  simp_rw [he, ← Finset.mul_sum, geom_sum_eq ht, hp, sub_self, zero_div, mul_zero]
end

end TruthMines.Results.WilsonThinSlope
