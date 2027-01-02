module

public import TruthMines.Probability.EwensInvariantSets.Statement
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Transform identity, summability, and holomorphic extension of the Ewens Poisson model

The frequencies in the holomorphic extension all belong to a single
translate of the integers. Translation by 2πi detects the translate.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Probability.EwensInvariantSets

open Filter Set
open scoped Topology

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



open Set
open scoped Topology

def strip (a b : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b}

theorem strip_open (a b : ℝ) : IsOpen (strip a b) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem strip_connected (a b : ℝ) : IsPreconnected (strip a b) := by
  have hr : IsLinearMap ℝ Complex.re :=
    ⟨fun x y ↦ by simp, fun t x ↦ by simp⟩
  exact ((convex_halfSpace_gt hr a).inter (convex_halfSpace_lt hr b)).isPreconnected

def wave (k m : ℕ) (z : ℂ) : ℂ :=
  coeff k m * Complex.exp (((m : ℝ) - level k : ℝ) * z)

def extension (k : ℕ) (z : ℂ) : ℂ := ∑' m, wave k m z

theorem extension_real (k : ℕ) (s : ℝ) : extension k s = transform k s := by
  unfold extension transform
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun m ↦ by simp [term, wave, Complex.ofReal_exp]

theorem wave_le (k m : ℕ) {a b : ℝ} {z : ℂ} (hz : z ∈ strip a b) :
    ‖wave k m z‖ ≤ term k m a + term k m b := by
  unfold wave
  rw [norm_mul, Complex.norm_of_nonneg (coeff_nn k m), Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rcases le_total (m : ℝ) (level k) with h | h
  · apply le_add_of_le_of_nonneg _ (term_nn k m b)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hz.1.le (sub_nonpos.mpr h))) (coeff_nn k m)
  · apply le_add_of_nonneg_of_le (term_nn k m a)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hz.2.le (sub_nonneg.mpr h))) (coeff_nn k m)

theorem extension_diff (k : ℕ) (a b : ℝ) :
    DifferentiableOn ℂ (extension k) (strip a b) :=
  Complex.differentiableOn_tsum_of_summable_norm (F := wave k)
    ((term_summable k a).add (term_summable k b))
    (fun m ↦ by unfold wave; fun_prop) (strip_open a b) (fun m _ ↦ wave_le k m)

theorem extension_bound (k : ℕ) {a b : ℝ} {z : ℂ} (hz : z ∈ strip a b) :
    ‖extension k z‖ ≤ transform k a + transform k b := by
  have hs := (term_summable k a).add (term_summable k b)
  have hn := Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) (fun m ↦ wave_le k m hz) hs
  unfold transform
  rw [← (term_summable k a).tsum_add (term_summable k b)]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun m ↦ wave_le k m hz) hs)

def shift : ℂ := 2 * Real.pi * Complex.I

theorem shift_mem {a b : ℝ} {z : ℂ} (hz : z ∈ strip a b) : z + shift ∈ strip a b := by
  simpa [shift, strip] using hz

def phase (k : ℕ) : ℂ := Complex.exp (-(level k : ℂ) * shift)

theorem extension_shift (k : ℕ) (z : ℂ) :
    extension k (z + shift) = phase k * extension k z := by
  unfold extension
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  unfold wave phase
  rw [Complex.ofReal_sub, Complex.ofReal_natCast,
    show ((m : ℂ) - level k) * (z + shift) =
      -(level k : ℂ) * shift + m * shift + (m - (level k : ℂ)) * z by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, show Complex.exp shift = 1 from
      Complex.exp_two_pi_mul_I, one_pow, mul_one]
  ring

theorem phase_pow (n : ℕ) : phase (2 ^ n) = 1 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : level (2 ^ n) = n := by
    simp [level, Real.log_pow, h2.ne']
  rw [phase, h, neg_mul, Complex.exp_neg, Complex.ofReal_natCast, Complex.exp_nat_mul,
    show Complex.exp shift = 1 from Complex.exp_two_pi_mul_I, one_pow, inv_one]

theorem phase_triple (n : ℕ) : phase (3 * 2 ^ n) = phase 3 := by
  have h : level (3 * 2 ^ n) = level 3 + level (2 ^ n) := by
    unfold level
    rw [Nat.cast_mul, Real.log_mul (by norm_num) (by positivity), add_div]
  rw [phase, h, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add]
  change phase 3 * phase (2 ^ n) = phase 3
  rw [phase_pow, mul_one]

theorem phase_three_ne : phase 3 ≠ 1 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 1 < level 3 := by
    rw [level, lt_div_iff₀ h2, one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hu : level 3 < 2 := by
    rw [level, div_lt_iff₀ h2]
    have hm := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 2 ^ 2)
    rw [Real.log_pow] at hm
    norm_num at hm ⊢
    exact hm
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hshift : shift ≠ 0 := by
    unfold shift
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hn' : -(level 3 : ℂ) = n := mul_right_cancel₀ hshift hn
  have hreal : -level 3 = (n : ℝ) := by exact_mod_cast hn'
  have : -2 < n := by exact_mod_cast (show (-2 : ℝ) < n by linarith)
  have : n < -1 := by exact_mod_cast (show (n : ℝ) < -1 by linarith)
  omega


end TruthMines.Probability.EwensInvariantSets
