module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Oscillation of Ewens invariant-set probabilities

We work in the limiting Poisson model of Burnette (arXiv:2611.41875, §6).
The parameter is θ = exp s. The normalization is the reciprocal of the
order in Proposition 4.17, with log k in place of 1 + log k.
-/

@[expose] public section

noncomputable section
namespace EwensOscillation

open Filter Set
open scoped Topology

/-- Weight of an ordered sample of cycle lengths from 1 through k. -/
def weight {k m : ℕ} (x : Fin m → Fin k) : ℝ :=
  ∏ i, ((x i).val + 1 : ℝ)⁻¹

/-- Conditional probability of hitting k given m cycles. Each length j
has probability proportional to 1 / j. Occurrences are distinguished. -/
def conditionalHit (k m : ℕ) : ℝ :=
  (∑ x : Fin m → Fin k, if ∃ S : Finset (Fin m), ∑ i ∈ S, ((x i).val + 1) = k
    then weight x else 0) / ∑ x : Fin m → Fin k, weight x

/-- Mix over the Poisson total with mean θ times the kth harmonic number. -/
def hit (θ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(θ * harmonic k)) *
    ∑' m : ℕ, conditionalHit k m * ((θ * (harmonic k : ℝ)) ^ m / m.factorial)

/-- The exponent D(θ) + 1 - θ at θ = exp s. -/
def delta (s : ℝ) : ℝ :=
  Real.exp s - (1 + Real.log (Real.log 2) + s) / Real.log 2

def scaled (s : ℝ) (k : ℕ) : ℝ :=
  Real.log k ^ (3 / 2 : ℝ) * (k : ℝ) ^ delta s * hit (Real.exp s) k

/-- The log parameters with a finite strictly positive leading constant. -/
def exceptional : Set ℝ :=
  {s | ∃ q : ℝ, 0 < q ∧ Tendsto (scaled s) atTop (𝓝 q)}

theorem conditionalHit_mem (k m : ℕ) : conditionalHit k m ∈ Icc (0 : ℝ) 1 := by
  classical
  have hw (x : Fin m → Fin k) : 0 ≤ weight x := by
    unfold weight
    exact Finset.prod_nonneg fun i _ ↦ by positivity
  unfold conditionalHit
  have hs : 0 ≤ ∑ x : Fin m → Fin k, weight x := Finset.sum_nonneg fun x _ ↦ hw x
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun x _ ↦ by split <;> simp [hw]) hs
  · by_cases h : (∑ x : Fin m → Fin k, weight x) = 0
    · simp [h]
    rw [div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm h)), one_mul]
    exact Finset.sum_le_sum fun x _ ↦ by split <;> simp [hw]

def level (k : ℕ) : ℝ := Real.log k / Real.log 2

def prefactor (k : ℕ) : ℝ :=
  Real.log k ^ (3 / 2 : ℝ) * Real.exp (-(level k * (1 + Real.log (Real.log 2))))

def coeff (k m : ℕ) : ℝ :=
  prefactor k * (conditionalHit k m * ((harmonic k : ℝ) ^ m / m.factorial))

def term (k m : ℕ) (s : ℝ) : ℝ :=
  coeff k m * Real.exp ((m - level k) * s)

/-- The normalized hitting probability after removing the harmonic correction. -/
def transform (k : ℕ) (s : ℝ) : ℝ := ∑' m, term k m s

theorem harmonic_nn (k : ℕ) : 0 ≤ (harmonic k : ℝ) := by
  have : 0 ≤ harmonic k := by
    unfold harmonic
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  exact_mod_cast this

theorem coeff_nn (k m : ℕ) : 0 ≤ coeff k m := by
  have h : 0 ≤ Real.log k := by
    by_cases hk : k = 0
    · simp [hk]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero hk))
  have hh := harmonic_nn k
  have hc := (conditionalHit_mem k m).1
  unfold coeff prefactor
  positivity

theorem term_nn (k m : ℕ) (s : ℝ) : 0 ≤ term k m s :=
  mul_nonneg (coeff_nn k m) (Real.exp_pos _).le

theorem term_eq (k m : ℕ) (s : ℝ) :
    term k m s = prefactor k * Real.exp (-(level k * s)) *
      (conditionalHit k m * ((Real.exp s * (harmonic k : ℝ)) ^ m / m.factorial)) := by
  unfold term coeff
  rw [sub_mul, sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, mul_pow]
  ring

theorem term_summable (k : ℕ) (s : ℝ) : Summable (fun m ↦ term k m s) := by
  have hj (m : ℕ) : 0 ≤ (Real.exp s * (harmonic k : ℝ)) ^ m / m.factorial := by
    have := harmonic_nn k
    positivity
  simp_rw [term_eq]
  apply Summable.mul_left
  exact Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (conditionalHit_mem k m).1 (hj m))
    (fun m ↦ mul_le_of_le_one_left (hj m) (conditionalHit_mem k m).2)
    (Real.summable_pow_div_factorial _)

def correction (s : ℝ) (k : ℕ) : ℝ :=
  Real.exp (Real.exp s * ((harmonic k : ℝ) - Real.log k))

theorem correction_tendsto (s : ℝ) : Tendsto (correction s) atTop
    (𝓝 (Real.exp (Real.exp s * Real.eulerMascheroniConstant))) :=
  (tendsto_const_nhds.mul Real.tendsto_harmonic_sub_log).rexp

theorem transform_eq (s : ℝ) (k : ℕ) :
    transform k s = correction s k * scaled s k := by
  unfold transform
  simp_rw [term_eq]
  rw [tsum_mul_left]
  by_cases hk : k = 0
  · subst k
    norm_num [prefactor, scaled, Real.zero_rpow]
  unfold prefactor correction scaled hit
  rw [Real.rpow_def_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hk : (0 : ℝ) < k)]
  let A := Real.log k ^ (3 / 2 : ℝ)
  let B := ∑' m : ℕ, conditionalHit k m * ((Real.exp s * (harmonic k : ℝ)) ^ m / m.factorial)
  calc
    _ = A * B * (Real.exp (-(level k * (1 + Real.log (Real.log 2)))) *
          Real.exp (-(level k * s))) := by unfold A B; ring
    _ = A * B * (Real.exp (Real.exp s * ((harmonic k : ℝ) - Real.log k)) *
          Real.exp (Real.log k * delta s) * Real.exp (-(Real.exp s * harmonic k))) := by
        simp only [← Real.exp_add]
        unfold delta level
        congr 2
        ring
    _ = _ := by unfold A B; ring

theorem transform_bounded {s : ℝ} (h : BddAbove (range (scaled s))) :
    BddAbove (range fun k ↦ transform k s) := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := (correction_tendsto s).bddAbove_range
  refine ⟨B * max 0 A, ?_⟩
  rintro _ ⟨k, rfl⟩
  change transform k s ≤ B * max 0 A
  rw [transform_eq]
  exact (mul_le_mul_of_nonneg_left ((hA (mem_range_self k)).trans (le_max_right 0 A))
    (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right (hB (mem_range_self k))
      (le_max_left 0 A))

end EwensOscillation
