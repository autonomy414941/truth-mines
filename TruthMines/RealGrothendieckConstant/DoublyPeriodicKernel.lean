import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TruthMines.RealGrothendieckConstant.SmoothedMixedEnergyBounds

/-!
# Doubly-Periodic Five-Variable Rounding Kernel, Rational Enclosures, and Preprocessors

This module defines the strictly doubly-periodic five-variable Gaussian sign-rounding shift
`doublyPeriodicShift : (Fin 4 → ℝ) → ℝ`:

* `ramp8Pi`: the `8π`-periodic odd Hermite-Bernstein trigonometric ramp
  `g(s) = (1225/256) sin(s/4) - (245/768) sin(3s/4) + (49/1280) sin(5s/4) - (5/1792) sin(7s/4)`,
  whose derivative `g'(s) = P₄(cos(s/4))` satisfies `|g'(s)| ≤ 1` algebraically via
  `1 ∓ P₄(c) = (1 ∓ c)⁴ (5(1 ± c)³ + 5(1 ± c)² + 4(1 ± c) + 2) / 16 ≥ 0` on `c ∈ [-1, 1]`,
* `outerPeriodicShift`: `U_per(s) = ramp8Pi s + ∑_{k=1}^4 a_k sin(2 k s)` (`8π`-periodic),
* `innerPeriodicWave`: `B_16π(x) = 2 ℓ ramp8Pi(x / 2) + ∑_{i=1}^6 b_i sin(3 i x / 4)` (`16π`-periodic),
* `doublyPeriodicShift`: `Φ(x) = outerPeriodicShift (∑_{i=0}^3 innerPeriodicWave (x i))`,
* explicit derivative chains `outerPeriodicShiftDeriv` and `innerPeriodicWaveDeriv` through order `5`
  with uniform `L^∞(ℝ)` bounds,
* the three odd polynomial preprocessors `pengPreprocessorPoly` (degree `81`),
  `cubicHighCompPoly` (`(92/100) X - (8/100) X³`), and `cubicLowCompPoly` (`(88/100) X - (12/100) X³`)
  together with their `polyL1Norm ≤ 1` and Euler derivative bounds.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology BigOperators ENNReal NNReal

noncomputable section

/-! ## Exact Rational Parameters of the Doubly-Periodic Rounding Kernel -/

/-- Linear slope parameter `ℓ` of the local auxiliary wave. -/
def pengLinearCoeff : ℝ := 17234670337576735171 / 20000000000000000000

/-- Six local sine amplitudes `b₁, …, b₆` at frequencies `3k / 4` (`1 ≤ k ≤ 6`). -/
def pengInnerAmp : ℕ → ℝ
  | 0 => -91762684324025364521 / 50000000000000000000
  | 1 => 2630271982013917217 / 6250000000000000000
  | 2 => -7544371695907842207 / 50000000000000000000
  | 3 => 1412826035912896311 / 25000000000000000000
  | 4 => -1900116405707627717 / 100000000000000000000
  | 5 => 106820616638860551 / 25000000000000000000
  | _ => 0

/-- Four outer sine amplitudes `a₁, …, a₄` at frequencies `2k` (`1 ≤ k ≤ 4`). -/
def pengOuterAmp : ℕ → ℝ
  | 0 => -683664790512221 / 5000000000000000
  | 1 => 210251029030421 / 2500000000000000
  | 2 => -2136926142618817 / 50000000000000000
  | 3 => 3815733882548219 / 250000000000000000
  | _ => 0

/-- Exact rational coefficients of the `8π`-periodic ramp `ramp8Pi`. -/
def ramp8PiCoeff : ℕ → ℝ
  | 0 => 1225 / 256
  | 1 => -245 / 768
  | 2 => 49 / 1280
  | 3 => -5 / 1792
  | _ => 0

/-- The `8π`-periodic odd trigonometric ramp `g_{4,4}(s) = ∑_{k=0}^3 c_k sin((2k+1)s/4)`. -/
def ramp8Pi (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 4, ramp8PiCoeff k * Real.sin ((((2 * k + 1 : ℕ) : ℝ) / 4) * s)

/-- Derivative `g'_{4,4}(s) = ∑_{k=0}^3 c_k ((2k+1)/4) cos((2k+1)s/4)`. -/
def ramp8PiDeriv (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 4,
    (ramp8PiCoeff k * (((2 * k + 1 : ℕ) : ℝ) / 4)) *
      Real.cos ((((2 * k + 1 : ℕ) : ℝ) / 4) * s)

lemma ramp8Pi_neg (s : ℝ) : ramp8Pi (-s) = -ramp8Pi s := by
  unfold ramp8Pi
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have harg : (((2 * k + 1 : ℕ) : ℝ) / 4) * (-s) = -((((2 * k + 1 : ℕ) : ℝ) / 4) * s) := by
    ring
  rw [harg, Real.sin_neg]
  ring

lemma hasDerivAt_ramp8Pi (s : ℝ) : HasDerivAt ramp8Pi (ramp8PiDeriv s) s := by
  unfold ramp8Pi ramp8PiDeriv
  refine HasDerivAt.fun_sum fun k _ => ?_
  let ω : ℝ := ((2 * k + 1 : ℕ) : ℝ) / 4
  have hlin : HasDerivAt (fun t : ℝ => ω * t) ω s := by
    simpa using (hasDerivAt_id s).const_mul ω
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (ω * t)) (Real.cos (ω * s) * ω) s :=
    (Real.hasDerivAt_sin (ω * s)).comp s hlin
  convert hsin.const_mul (ramp8PiCoeff k) using 1
  dsimp [ω]; ring

/-- Exact polynomial identity `ramp8PiDeriv s = (35/16)c - (35/16)c³ + (21/16)c⁵ - (5/16)c⁷`
where `c = cos(s / 4)`. -/
lemma ramp8PiDeriv_eq_poly_cos (s : ℝ) :
    ramp8PiDeriv s =
      let c := Real.cos (s / 4)
      (35 / 16 : ℝ) * c - (35 / 16 : ℝ) * c ^ 3 + (21 / 16 : ℝ) * c ^ 5 - (5 / 16 : ℝ) * c ^ 7 := by
  unfold ramp8PiDeriv
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  let t : ℝ := s / 4
  have ha0 : (((2 * 0 + 1 : ℕ) : ℝ) / 4) * s = t := by dsimp [t]; ring
  have ha1 : (((2 * 1 + 1 : ℕ) : ℝ) / 4) * s = 3 * t := by dsimp [t]; norm_num; ring
  have ha2 : (((2 * 2 + 1 : ℕ) : ℝ) / 4) * s = 5 * t := by dsimp [t]; norm_num; ring
  have ha3 : (((2 * 3 + 1 : ℕ) : ℝ) / 4) * s = 7 * t := by dsimp [t]; norm_num; ring
  rw [ha0, ha1, ha2, ha3]
  have hc2 : Real.cos (2 * t) = 2 * (Real.cos t) ^ 2 - 1 := Real.cos_two_mul t
  have hs2 : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
  have hsc : (Real.sin t) ^ 2 = 1 - (Real.cos t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq t]
  have hc3 : Real.cos (3 * t) = 4 * (Real.cos t) ^ 3 - 3 * Real.cos t := Real.cos_three_mul t
  have hs3 : Real.sin (3 * t) = 3 * Real.sin t - 4 * (Real.sin t) ^ 3 := Real.sin_three_mul t
  have hc4 : Real.cos (4 * t) = 8 * (Real.cos t) ^ 4 - 8 * (Real.cos t) ^ 2 + 1 := by
    have : 4 * t = 2 * (2 * t) := by ring
    rw [this, Real.cos_two_mul, hc2]; ring
  have hs4 : Real.sin (4 * t) = Real.sin t * (8 * (Real.cos t) ^ 3 - 4 * Real.cos t) := by
    have : 4 * t = 2 * (2 * t) := by ring
    rw [this, Real.sin_two_mul, hs2, hc2]; ring
  have hc5 : Real.cos (5 * t) = 16 * (Real.cos t) ^ 5 - 20 * (Real.cos t) ^ 3 + 5 * Real.cos t := by
    have : 5 * t = 4 * t + t := by ring
    rw [this, Real.cos_add, hc4, hs4]
    calc
      (8 * Real.cos t ^ 4 - 8 * Real.cos t ^ 2 + 1) * Real.cos t -
          Real.sin t * (8 * Real.cos t ^ 3 - 4 * Real.cos t) * Real.sin t
          = (8 * Real.cos t ^ 4 - 8 * Real.cos t ^ 2 + 1) * Real.cos t -
              (Real.sin t) ^ 2 * (8 * Real.cos t ^ 3 - 4 * Real.cos t) := by ring
      _ = 16 * Real.cos t ^ 5 - 20 * Real.cos t ^ 3 + 5 * Real.cos t := by rw [hsc]; ring
  have hc7 : Real.cos (7 * t) =
      64 * (Real.cos t) ^ 7 - 112 * (Real.cos t) ^ 5 + 56 * (Real.cos t) ^ 3 - 7 * Real.cos t := by
    have : 7 * t = 4 * t + 3 * t := by ring
    rw [this, Real.cos_add, hc4, hc3, hs4, hs3]
    calc
      (8 * Real.cos t ^ 4 - 8 * Real.cos t ^ 2 + 1) * (4 * Real.cos t ^ 3 - 3 * Real.cos t) -
          Real.sin t * (8 * Real.cos t ^ 3 - 4 * Real.cos t) *
            (3 * Real.sin t - 4 * Real.sin t ^ 3)
          = (8 * Real.cos t ^ 4 - 8 * Real.cos t ^ 2 + 1) * (4 * Real.cos t ^ 3 - 3 * Real.cos t) -
              (Real.sin t) ^ 2 * (8 * Real.cos t ^ 3 - 4 * Real.cos t) *
                (3 - 4 * (Real.sin t) ^ 2) := by ring
      _ = 64 * Real.cos t ^ 7 - 112 * Real.cos t ^ 5 + 56 * Real.cos t ^ 3 - 7 * Real.cos t := by
            rw [hsc]; ring
  rw [hc3, hc5, hc7]
  dsimp [ramp8PiCoeff, t]
  norm_num
  ring

/-- Uniform algebraic slope bound `|ramp8PiDeriv s| ≤ 1` for all `s ∈ ℝ`. -/
theorem abs_ramp8PiDeriv_le_one (s : ℝ) : |ramp8PiDeriv s| ≤ 1 := by
  rw [ramp8PiDeriv_eq_poly_cos s]
  set c : ℝ := Real.cos (s / 4)
  have hc_le : c ≤ 1 := Real.cos_le_one (s / 4)
  have hc_ge : -1 ≤ c := Real.neg_one_le_cos (s / 4)
  have h1mc : 0 ≤ 1 - c := by linarith
  have h1pc : 0 ≤ 1 + c := by linarith
  rw [abs_le]
  constructor
  · have hfac :
        (35 / 16 : ℝ) * c - (35 / 16 : ℝ) * c ^ 3 + (21 / 16 : ℝ) * c ^ 5 -
            (5 / 16 : ℝ) * c ^ 7 - (-1) =
          (1 + c) ^ 4 * (5 * (1 - c) ^ 3 + 5 * (1 - c) ^ 2 + 4 * (1 - c) + 2) / 16 := by
      ring
    have hnn : 0 ≤ (1 + c) ^ 4 * (5 * (1 - c) ^ 3 + 5 * (1 - c) ^ 2 + 4 * (1 - c) + 2) / 16 := by
      positivity
    linarith
  · have hfac :
        1 - ((35 / 16 : ℝ) * c - (35 / 16 : ℝ) * c ^ 3 + (21 / 16 : ℝ) * c ^ 5 -
            (5 / 16 : ℝ) * c ^ 7) =
          (1 - c) ^ 4 * (5 * (1 + c) ^ 3 + 5 * (1 + c) ^ 2 + 4 * (1 + c) + 2) / 16 := by
      ring
    have hnn : 0 ≤ (1 - c) ^ 4 * (5 * (1 + c) ^ 3 + 5 * (1 + c) ^ 2 + 4 * (1 + c) + 2) / 16 := by
      positivity
    linarith

/-! ## `8π`-Periodic Outer Shift `outerPeriodicShift` and `16π`-Periodic Inner Wave `innerPeriodicWave` -/

def outerHarmonicAmp : ℕ → ℝ
  | 0 => ramp8PiCoeff 0
  | 1 => ramp8PiCoeff 1
  | 2 => ramp8PiCoeff 2
  | 3 => ramp8PiCoeff 3
  | 4 => pengOuterAmp 0
  | 5 => pengOuterAmp 1
  | 6 => pengOuterAmp 2
  | 7 => pengOuterAmp 3
  | _ => 0

def outerHarmonicFreq : ℕ → ℝ
  | 0 => 1 / 4
  | 1 => 3 / 4
  | 2 => 5 / 4
  | 3 => 7 / 4
  | 4 => 2
  | 5 => 4
  | 6 => 6
  | 7 => 8
  | _ => 0

def innerHarmonicAmp : ℕ → ℝ
  | 0 => 2 * pengLinearCoeff * ramp8PiCoeff 0
  | 1 => 2 * pengLinearCoeff * ramp8PiCoeff 1
  | 2 => 2 * pengLinearCoeff * ramp8PiCoeff 2
  | 3 => 2 * pengLinearCoeff * ramp8PiCoeff 3
  | 4 => pengInnerAmp 0
  | 5 => pengInnerAmp 1
  | 6 => pengInnerAmp 2
  | 7 => pengInnerAmp 3
  | 8 => pengInnerAmp 4
  | 9 => pengInnerAmp 5
  | _ => 0

def innerHarmonicFreq : ℕ → ℝ
  | 0 => 1 / 8
  | 1 => 3 / 8
  | 2 => 5 / 8
  | 3 => 7 / 8
  | 4 => 6 / 8
  | 5 => 12 / 8
  | 6 => 18 / 8
  | 7 => 24 / 8
  | 8 => 30 / 8
  | 9 => 36 / 8
  | _ => 0

/-- Four-cycle trigonometric phase `sin, cos, -sin, -cos` indexed by `m % 4`. -/
def trigPhase : ℕ → ℝ → ℝ
  | 0 => Real.sin
  | 1 => Real.cos
  | 2 => fun θ => -Real.sin θ
  | _ + 3 => fun θ => -Real.cos θ

lemma abs_trigPhase_le_one (q : ℕ) (θ : ℝ) : |trigPhase (q % 4) θ| ≤ 1 := by
  rcases Nat.mod_lt q (by decide : 0 < 4) with hlt
  interval_cases hm : q % 4 <;> simp only [trigPhase, abs_neg]
  · exact Real.abs_sin_le_one θ
  · exact Real.abs_cos_le_one θ
  · exact Real.abs_sin_le_one θ
  · exact Real.abs_cos_le_one θ

lemma trigPhase_add_nat_mul_two_pi (q k : ℕ) (θ : ℝ) :
    trigPhase (q % 4) (θ + (k : ℕ) * (2 * π)) = trigPhase (q % 4) θ := by
  rcases Nat.mod_lt q (by decide : 0 < 4) with hlt
  interval_cases hm : q % 4 <;>
    simp [trigPhase, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

lemma trigPhase_neg (q : ℕ) (θ : ℝ) :
    trigPhase (q % 4) (-θ) = (if Even q then (-1 : ℝ) else 1) * trigPhase (q % 4) θ := by
  rcases Nat.mod_lt q (by decide : 0 < 4) with hlt
  interval_cases hm : q % 4
  · have hev : Even q := Nat.even_iff.mpr (by omega)
    rw [ite_eq_left hev]; simp [trigPhase]
  · have hnev : ¬Even q := by rw [Nat.even_iff]; omega
    rw [ite_eq_right hnev]; simp [trigPhase]
  · have hev : Even q := Nat.even_iff.mpr (by omega)
    rw [ite_eq_left hev]; simp [trigPhase]
  · have hnev : ¬Even q := by rw [Nat.even_iff]; omega
    rw [ite_eq_right hnev]; simp [trigPhase]

lemma hasDerivAt_trigPhase (m : ℕ) (ω t : ℝ) :
    HasDerivAt (fun u : ℝ => trigPhase (m % 4) (ω * u))
      (ω * trigPhase ((m + 1) % 4) (ω * t)) t := by
  have hlin : HasDerivAt (fun u : ℝ => ω * u) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hmod_succ : (m + 1) % 4 = ((m % 4) + 1) % 4 := Nat.add_mod m 1 4 |>.trans (by norm_num)
  rcases Nat.mod_lt m (by decide : 0 < 4) with hlt
  interval_cases hm : m % 4 <;> rw [hmod_succ] <;> norm_num <;> simp only [trigPhase]
  · convert (Real.hasDerivAt_sin (ω * t)).comp t hlin using 1
    · rfl
    · ring
  · convert (Real.hasDerivAt_cos (ω * t)).comp t hlin using 1
    · rfl
    · ring
  · convert ((Real.hasDerivAt_sin (ω * t)).comp t hlin).neg using 1
    · rfl
    · ring
  · convert ((Real.hasDerivAt_cos (ω * t)).comp t hlin).neg using 1
    · rfl
    · ring

/-- General `m`-th derivative of a finite sine polynomial `∑_{i < n} A_i sin(ω_i t)`. -/
def sinePolyDeriv (n : ℕ) (A ω : ℕ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, A i * (ω i) ^ m * trigPhase (m % 4) (ω i * t)

lemma continuous_sinePolyDeriv (n : ℕ) (A ω : ℕ → ℝ) (m : ℕ) :
    Continuous (sinePolyDeriv n A ω m) := by
  unfold sinePolyDeriv
  refine continuous_finsetSum _ fun i _ => ?_
  refine continuous_const.mul ?_
  rcases Nat.mod_lt m (by decide : 0 < 4) with hlt
  interval_cases hmod : m % 4 <;> simp only [trigPhase] <;> fun_prop

lemma hasDerivAt_sinePolyDeriv (n : ℕ) (A ω : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (sinePolyDeriv n A ω m) (sinePolyDeriv n A ω (m + 1) t) t := by
  unfold sinePolyDeriv
  refine HasDerivAt.fun_sum fun i _ => ?_
  convert (hasDerivAt_trigPhase m (ω i) t).const_mul (A i * (ω i) ^ m) using 1
  rw [pow_succ]; ring

lemma abs_sinePolyDeriv_le (n : ℕ) (A ω : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    |sinePolyDeriv n A ω m t| ≤ ∑ i ∈ Finset.range n, |A i * (ω i) ^ m| := by
  unfold sinePolyDeriv
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_trigPhase_le_one m (ω i * t))

/-- Mean-Value-Theorem increment bound for `sinePolyDeriv`. -/
lemma abs_sinePolyDeriv_sub_le (n : ℕ) (A ω : ℕ → ℝ) (m : ℕ) {B : ℝ}
    (hB : ∀ u : ℝ, |sinePolyDeriv n A ω (m + 1) u| ≤ B) (t t₀ : ℝ) :
    |sinePolyDeriv n A ω m t - sinePolyDeriv n A ω m t₀| ≤ B * |t - t₀| := by
  have hdiff : Differentiable ℝ (sinePolyDeriv n A ω m) :=
    fun u => (hasDerivAt_sinePolyDeriv n A ω m u).differentiableAt
  have hderiv_eq : ∀ u : ℝ, deriv (sinePolyDeriv n A ω m) u = sinePolyDeriv n A ω (m + 1) u :=
    fun u => (hasDerivAt_sinePolyDeriv n A ω m u).deriv
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (fun u _ => hdiff u)
    (fun u _ => by rw [hderiv_eq u, Real.norm_eq_abs]; exact hB u)
    convex_univ (Set.mem_univ t₀) (Set.mem_univ t)
  simpa [Real.norm_eq_abs] using hlip

/-- The `8π`-periodic outer shift `U_per(s) = ramp8Pi s + ∑_{k=1}^4 a_k sin(2 k s)`. -/
def outerPeriodicShift (s : ℝ) : ℝ :=
  sinePolyDeriv 8 outerHarmonicAmp outerHarmonicFreq 0 s

/-- `m`-th derivative of `outerPeriodicShift`. -/
def outerPeriodicShiftDeriv (m : ℕ) (s : ℝ) : ℝ :=
  sinePolyDeriv 8 outerHarmonicAmp outerHarmonicFreq m s

/-- The `16π`-periodic inner auxiliary wave `B_16π(x) = 2 ℓ ramp8Pi(x/2) + ∑_{i=1}^6 b_i sin(3ix/4)`. -/
def innerPeriodicWave (x : ℝ) : ℝ :=
  sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq 0 x

/-- `m`-th derivative of `innerPeriodicWave`. -/
def innerPeriodicWaveDeriv (m : ℕ) (x : ℝ) : ℝ :=
  sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq m x

/-- The doubly-periodic 4-coordinate Gaussian rounding shift
`Φ(x) = outerPeriodicShift (∑_{i=0}^3 innerPeriodicWave (x i))`. -/
def doublyPeriodicShift (x : Fin 4 → ℝ) : ℝ :=
  outerPeriodicShift (∑ i : Fin 4, innerPeriodicWave (x i))

lemma outerPeriodicShift_eq_ramp_add (s : ℝ) :
    outerPeriodicShift s =
      ramp8Pi s + ∑ k ∈ Finset.range 4, pengOuterAmp k * Real.sin (((2 * (k + 1) : ℕ) : ℝ) * s) := by
  unfold outerPeriodicShift sinePolyDeriv ramp8Pi
  simp only [pow_zero, mul_one, trigPhase, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  dsimp [outerHarmonicAmp, outerHarmonicFreq]
  norm_num
  ring

lemma outerPeriodicShift_neg (s : ℝ) : outerPeriodicShift (-s) = -outerPeriodicShift s := by
  unfold outerPeriodicShift sinePolyDeriv
  simp only [pow_zero, mul_one, trigPhase]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : outerHarmonicFreq i * (-s) = -(outerHarmonicFreq i * s) := by ring
  rw [this, Real.sin_neg]; ring

lemma outerPeriodicShiftDeriv_periodic (m : ℕ) (s : ℝ) :
    outerPeriodicShiftDeriv m (s + 8 * π) = outerPeriodicShiftDeriv m s := by
  unfold outerPeriodicShiftDeriv sinePolyDeriv
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hmul : ∃ k : ℕ, outerHarmonicFreq i * (s + 8 * π) =
      outerHarmonicFreq i * s + (k : ℕ) * (2 * π) := by
    interval_cases i <;> dsimp [outerHarmonicFreq]
    · exact ⟨1, by push_cast; ring⟩
    · exact ⟨3, by push_cast; ring⟩
    · exact ⟨5, by push_cast; ring⟩
    · exact ⟨7, by push_cast; ring⟩
    · exact ⟨8, by push_cast; ring⟩
    · exact ⟨16, by push_cast; ring⟩
    · exact ⟨24, by push_cast; ring⟩
    · exact ⟨32, by push_cast; ring⟩
  rcases hmul with ⟨k, hk⟩
  rw [hk, trigPhase_add_nat_mul_two_pi]

lemma outerPeriodicShift_periodic (s : ℝ) :
    outerPeriodicShift (s + 8 * π) = outerPeriodicShift s :=
  outerPeriodicShiftDeriv_periodic 0 s

lemma outerPeriodicShiftDeriv_antiperiodic (m : ℕ) (s : ℝ) :
    outerPeriodicShiftDeriv m (8 * π - s) =
      (if Even m then (-1 : ℝ) else 1) * outerPeriodicShiftDeriv m s := by
  have hneg : ∀ u : ℝ,
      outerPeriodicShiftDeriv m (-u) =
        (if Even m then (-1 : ℝ) else 1) * outerPeriodicShiftDeriv m u := by
    intro u
    unfold outerPeriodicShiftDeriv sinePolyDeriv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have harg : outerHarmonicFreq i * (-u) = -(outerHarmonicFreq i * u) := by ring
    rw [harg, trigPhase_neg]
    ring
  have hshift : 8 * π - s = (-s) + 8 * π := by ring
  rw [hshift, outerPeriodicShiftDeriv_periodic m (-s), hneg s]

lemma innerPeriodicWave_neg (x : ℝ) : innerPeriodicWave (-x) = -innerPeriodicWave x := by
  unfold innerPeriodicWave sinePolyDeriv
  simp only [pow_zero, mul_one, trigPhase]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : innerHarmonicFreq i * (-x) = -(innerHarmonicFreq i * x) := by ring
  rw [this, Real.sin_neg]; ring

lemma doublyPeriodicShift_neg (x : Fin 4 → ℝ) :
    doublyPeriodicShift (-x) = -doublyPeriodicShift x := by
  unfold doublyPeriodicShift
  have hsum : (∑ i : Fin 4, innerPeriodicWave ((-x) i)) =
      -(∑ i : Fin 4, innerPeriodicWave (x i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => innerPeriodicWave_neg (x i)
  rw [hsum, outerPeriodicShift_neg]

lemma continuous_doublyPeriodicShift : Continuous doublyPeriodicShift := by
  unfold doublyPeriodicShift outerPeriodicShift innerPeriodicWave
  exact (continuous_sinePolyDeriv _ _ _ 0).comp
    (continuous_finsetSum _ fun i _ => (continuous_sinePolyDeriv _ _ _ 0).comp (continuous_apply i))

lemma measurable_doublyPeriodicShift : Measurable doublyPeriodicShift :=
  continuous_doublyPeriodicShift.measurable

/-! ## Explicit Rational Derivative Bounds for `outerPeriodicShift` and `innerPeriodicWave` -/

def outerDerivBound : ℕ → ℝ
  | 0 => 544 / 100
  | 1 => 1988403 / 1000000
  | 2 => 4954829 / 1000000
  | 3 => 2382151 / 100000
  | 4 => 1418629 / 10000
  | 5 => 923208 / 1000
  | m + 6 => ∑ i ∈ Finset.range 8, |outerHarmonicAmp i * (outerHarmonicFreq i) ^ (m + 6)|

theorem abs_outerPeriodicShiftDeriv_le (m : ℕ) (s : ℝ) :
    |outerPeriodicShiftDeriv m s| ≤ outerDerivBound m := by
  match m with
  | 0 =>
      refine (abs_sinePolyDeriv_le _ _ _ 0 s).trans ?_
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [outerHarmonicAmp, outerHarmonicFreq, ramp8PiCoeff, pengOuterAmp, outerDerivBound]
      norm_num
  | 1 =>
      have heq : outerPeriodicShiftDeriv 1 s =
          ramp8PiDeriv s +
            ∑ k ∈ Finset.range 4, (pengOuterAmp k * ((2 * (k + 1) : ℕ) : ℝ)) *
              Real.cos (((2 * (k + 1) : ℕ) : ℝ) * s) := by
        unfold outerPeriodicShiftDeriv sinePolyDeriv ramp8PiDeriv
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, trigPhase]
        dsimp [outerHarmonicAmp, outerHarmonicFreq]
        norm_num
        ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      have htail :
          |∑ k ∈ Finset.range 4, (pengOuterAmp k * ((2 * (k + 1) : ℕ) : ℝ)) *
              Real.cos (((2 * (k + 1) : ℕ) : ℝ) * s)| ≤
            ∑ k ∈ Finset.range 4, |pengOuterAmp k * ((2 * (k + 1) : ℕ) : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have hnum : (1 : ℝ) + (∑ k ∈ Finset.range 4, |pengOuterAmp k * ((2 * (k + 1) : ℕ) : ℝ)|) ≤
          outerDerivBound 1 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        dsimp [pengOuterAmp, outerDerivBound]
        norm_num
      linarith [abs_ramp8PiDeriv_le_one s, htail]
  | 2 =>
      refine (abs_sinePolyDeriv_le _ _ _ 2 s).trans ?_
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [outerHarmonicAmp, outerHarmonicFreq, ramp8PiCoeff, pengOuterAmp, outerDerivBound]
      norm_num
  | 3 =>
      refine (abs_sinePolyDeriv_le _ _ _ 3 s).trans ?_
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [outerHarmonicAmp, outerHarmonicFreq, ramp8PiCoeff, pengOuterAmp, outerDerivBound]
      norm_num
  | 4 =>
      refine (abs_sinePolyDeriv_le _ _ _ 4 s).trans ?_
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [outerHarmonicAmp, outerHarmonicFreq, ramp8PiCoeff, pengOuterAmp, outerDerivBound]
      norm_num
  | 5 =>
      refine (abs_sinePolyDeriv_le _ _ _ 5 s).trans ?_
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [outerHarmonicAmp, outerHarmonicFreq, ramp8PiCoeff, pengOuterAmp, outerDerivBound]
      norm_num
  | k + 6 =>
      exact abs_sinePolyDeriv_le _ _ _ (k + 6) s

def innerDerivBound : ℕ → ℝ
  | 0 => 1136 / 100
  | 1 => 38898 / 10000
  | 2 => 38412 / 10000
  | 3 => 68951 / 10000
  | 4 => 166914 / 10000
  | 5 => 480535 / 10000
  | m + 6 => ∑ i ∈ Finset.range 10, |innerHarmonicAmp i * (innerHarmonicFreq i) ^ (m + 6)|

theorem abs_innerPeriodicWaveDeriv_le (m : ℕ) (x : ℝ) :
    |innerPeriodicWaveDeriv m x| ≤ innerDerivBound m := by
  match m with
  | 0 =>
      refine (abs_sinePolyDeriv_le _ _ _ 0 x).trans ?_
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [innerHarmonicAmp, innerHarmonicFreq, pengLinearCoeff, ramp8PiCoeff,
        pengInnerAmp, innerDerivBound]; norm_num
  | 1 =>
      refine (abs_sinePolyDeriv_le _ _ _ 1 x).trans ?_
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [innerHarmonicAmp, innerHarmonicFreq, pengLinearCoeff, ramp8PiCoeff,
        pengInnerAmp, innerDerivBound]; norm_num
  | 2 =>
      refine (abs_sinePolyDeriv_le _ _ _ 2 x).trans ?_
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [innerHarmonicAmp, innerHarmonicFreq, pengLinearCoeff, ramp8PiCoeff,
        pengInnerAmp, innerDerivBound]; norm_num
  | 3 =>
      refine (abs_sinePolyDeriv_le _ _ _ 3 x).trans ?_
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [innerHarmonicAmp, innerHarmonicFreq, pengLinearCoeff, ramp8PiCoeff,
        pengInnerAmp, innerDerivBound]; norm_num
  | 4 =>
      refine (abs_sinePolyDeriv_le _ _ _ 4 x).trans ?_
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [innerHarmonicAmp, innerHarmonicFreq, pengLinearCoeff, ramp8PiCoeff,
        pengInnerAmp, innerDerivBound]; norm_num
  | 5 =>
      refine (abs_sinePolyDeriv_le _ _ _ 5 x).trans ?_
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [innerHarmonicAmp, innerHarmonicFreq, pengLinearCoeff, ramp8PiCoeff,
        pengInnerAmp, innerDerivBound]; norm_num
  | k + 6 =>
      exact abs_sinePolyDeriv_le _ _ _ (k + 6) x

/-! ## Preprocessor Polynomials (`pengPreprocessorPoly`, `cubicHighCompPoly`, `cubicLowCompPoly`) -/

def pengPolyDenomNat : ℕ := 54945054945054952265606000000000000

def pengPolyDenom : ℝ := (pengPolyDenomNat : ℝ)

lemma pengPolyDenomNat_pos : 0 < pengPolyDenomNat := by decide

lemma pengPolyDenom_pos : (0 : ℝ) < pengPolyDenom :=
  Nat.cast_pos.mpr pengPolyDenomNat_pos

def pengPolyNumerNat : ℕ → ℤ
  | 0 => 49757548951830099593905263000000000
  | 1 => -5181796689779939082431094000000000
  | 2 => -3586456256823087170116799700
  | 3 => 432337220020275080362396875
  | 4 => -77515986037541231266709634
  | 5 => 1813839253266558688219259100000
  | 6 => -2111137078429535566218271650000
  | 7 => 109421788407171787002801510000
  | 8 => 258852989211570707450348610000
  | 9 => -334257009058224671562370012500
  | 10 => -86572484132477861581801501500
  | 11 => 186959578861277397563995678500
  | 12 => 42848401208951085664725072000
  | 13 => -119641424015011875059501352000
  | 14 => -54637263332040708890514058500
  | 15 => 69975395035262508121448184000
  | 16 => 72127361578106268242817426000
  | 17 => -14519991251763254734022947500
  | 18 => -63589301067645564545086137000
  | 19 => -31015074144899721189591333000
  | 20 => 26944867422365961725984200500
  | 21 => 44887219130162882011639023000
  | 22 => 15303791586330027527094973350
  | 23 => -22361224278899710204292506500
  | 24 => -31678667932439222430968628000
  | 25 => -10432152218171595320309290500
  | 26 => 16903692015101239165127739000
  | 27 => 26362279527849819039153442500
  | 28 => 13492892529412034579998047000
  | 29 => -7886781300143445086831716800
  | 30 => -20247479541207911861118112500
  | 31 => -15907167543831625799489119500
  | 32 => -373012574341125503909174985
  | 33 => 14098934856120450515693316000
  | 34 => 17969703421186799527348026000
  | 35 => 10073117824180530178879106100
  | 36 => -3174665796161867092445593200
  | 37 => -13041517002967832109370645500
  | 38 => -14082134383563552481001037750
  | 39 => -6747313828606468620237320850
  | 40 => 3844072792111654278856236150
  | _ => 0

def pengPolyNumer (d : Fin 41) : ℤ := pengPolyNumerNat d.1

def pengPolyDeg (d : Fin 41) : ℕ := 2 * d.1 + 1

def pengPolyCoeff (d : Fin 41) : ℝ := (pengPolyNumer d : ℝ) / pengPolyDenom

/-- Peng's 41-term odd degree-81 preprocessing polynomial (`∑ |p_k| = 999999999999 / 10¹² < 1`). -/
def pengPreprocessorPoly : Polynomial ℝ :=
  ∑ d : Fin 41, Polynomial.monomial (pengPolyDeg d) (pengPolyCoeff d)

/-- First cubic LP companion preprocessor `(92/100) X - (8/100) X³`. -/
def cubicHighCompPoly : Polynomial ℝ :=
  Polynomial.monomial 1 (92 / 100 : ℝ) + Polynomial.monomial 3 (-8 / 100 : ℝ)

/-- Second cubic LP companion preprocessor `(88/100) X - (12/100) X³`. -/
def cubicLowCompPoly : Polynomial ℝ :=
  Polynomial.monomial 1 (88 / 100 : ℝ) + Polynomial.monomial 3 (-12 / 100 : ℝ)

lemma odd_pengPolyDeg (d : Fin 41) : Odd (pengPolyDeg d) := ⟨d.1, rfl⟩

lemma sum_abs_pengPolyCoeff_le_one :
    (∑ d : Fin 41, |pengPolyCoeff d|) ≤ 1 := by
  have hden : (0 : ℝ) < pengPolyDenom := pengPolyDenom_pos
  have hsum :
      (∑ d : Fin 41, |pengPolyCoeff d|) =
        ((∑ d : Fin 41, (pengPolyNumer d).natAbs : ℕ) : ℝ) / pengPolyDenom := by
    unfold pengPolyCoeff
    have hpt : ∀ d : Fin 41,
        |(pengPolyNumer d : ℝ) / pengPolyDenom| =
          (((pengPolyNumer d).natAbs : ℕ) : ℝ) / pengPolyDenom := by
      intro d
      rw [abs_div, abs_of_pos hden, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    simp_rw [hpt, ← Finset.sum_div, Nat.cast_sum]
  rw [hsum, div_le_one hden]
  have hnat : (∑ d : Fin 41, (pengPolyNumer d).natAbs) ≤ pengPolyDenomNat := by
    decide +kernel
  exact Nat.cast_le.mpr hnat

lemma polyL1Norm_pengPreprocessorPoly_le_one :
    polyL1Norm pengPreprocessorPoly ≤ 1 := by
  unfold pengPreprocessorPoly
  exact (polyL1Norm_sum_monomial_le pengPolyDeg pengPolyCoeff).trans sum_abs_pengPolyCoeff_le_one

lemma pengPreprocessorPoly_coeff_zero : pengPreprocessorPoly.coeff 0 = 0 := by
  unfold pengPreprocessorPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [Polynomial.coeff_monomial]
  have hne : pengPolyDeg d ≠ 0 := by unfold pengPolyDeg; omega
  exact ite_eq_right hne

lemma cubicHighCompPoly_coeff_zero : cubicHighCompPoly.coeff 0 = 0 := by
  unfold cubicHighCompPoly
  simp [Polynomial.coeff_monomial]

lemma cubicLowCompPoly_coeff_zero : cubicLowCompPoly.coeff 0 = 0 := by
  unfold cubicLowCompPoly
  simp [Polynomial.coeff_monomial]

lemma polyL1Norm_cubicHighCompPoly_le_one : polyL1Norm cubicHighCompPoly ≤ 1 := by
  have heq : cubicHighCompPoly =
      ∑ d : Fin 2,
        Polynomial.monomial (![1, 3] d) (![(92 / 100 : ℝ), (-8 / 100 : ℝ)] d) := by
    rw [Fin.sum_univ_two]; rfl
  rw [heq]
  refine (polyL1Norm_sum_monomial_le _ _).trans ?_
  rw [Fin.sum_univ_two]; norm_num

lemma polyL1Norm_cubicLowCompPoly_le_one : polyL1Norm cubicLowCompPoly ≤ 1 := by
  have heq : cubicLowCompPoly =
      ∑ d : Fin 2,
        Polynomial.monomial (![1, 3] d) (![(88 / 100 : ℝ), (-12 / 100 : ℝ)] d) := by
    rw [Fin.sum_univ_two]; rfl
  rw [heq]
  refine (polyL1Norm_sum_monomial_le _ _).trans ?_
  rw [Fin.sum_univ_two]; norm_num

/-- General Euler derivative bound `eulerPolyDerivBound (∑_d c_d X^{deg d}) k ≤ ∑_d |c_d| * (deg d)^k`. -/
lemma eulerPolyDerivBound_sum_monomial_le {D : ℕ} (deg : Fin D → ℕ) (c : Fin D → ℝ) (k : ℕ) :
    eulerPolyDerivBound (∑ d : Fin D, Polynomial.monomial (deg d) (c d)) k ≤
      ∑ d : Fin D, |c d| * ((deg d : ℝ) ^ k) := by
  unfold eulerPolyDerivBound
  let P := ∑ d : Fin D, Polynomial.monomial (deg d) (c d)
  change (∑ m ∈ Finset.range (P.natDegree + 1), (m : ℝ) ^ k * |P.coeff m|) ≤ _
  have hterm : ∀ m : ℕ, (m : ℝ) ^ k * |P.coeff m| ≤
      ∑ d : Fin D, if deg d = m then |c d| * ((deg d : ℝ) ^ k) else 0 := by
    intro m
    dsimp [P]
    rw [Polynomial.finsetSum_coeff]
    calc
      (m : ℝ) ^ k * |∑ d : Fin D, (Polynomial.monomial (deg d) (c d)).coeff m|
          ≤ (m : ℝ) ^ k * (∑ d : Fin D, |(Polynomial.monomial (deg d) (c d)).coeff m|) :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ d : Fin D, (m : ℝ) ^ k * |(Polynomial.monomial (deg d) (c d)).coeff m| :=
            Finset.mul_sum _ _ _
      _ = ∑ d : Fin D, if deg d = m then |c d| * ((deg d : ℝ) ^ k) else 0 := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Polynomial.coeff_monomial]
            split_ifs with h
            · subst h; ring
            · simp
  calc
    (∑ m ∈ Finset.range (P.natDegree + 1), (m : ℝ) ^ k * |P.coeff m|)
        ≤ ∑ m ∈ Finset.range (P.natDegree + 1),
            ∑ d : Fin D, if deg d = m then |c d| * ((deg d : ℝ) ^ k) else 0 :=
          Finset.sum_le_sum fun m _ => hterm m
    _ = ∑ d : Fin D,
          ∑ m ∈ Finset.range (P.natDegree + 1),
            if deg d = m then |c d| * ((deg d : ℝ) ^ k) else 0 := Finset.sum_comm
    _ ≤ ∑ d : Fin D, |c d| * ((deg d : ℝ) ^ k) := by
          refine Finset.sum_le_sum fun d _ => ?_
          by_cases hmem : deg d ∈ Finset.range (P.natDegree + 1)
          · rw [Finset.sum_ite_eq, ite_eq_left hmem]
          · rw [Finset.sum_ite_eq, ite_eq_right hmem]
            positivity

lemma eulerPolyDerivBound_peng_le :
    eulerPolyDerivBound pengPreprocessorPoly 1 ≤ 11904 / 10000 ∧
    eulerPolyDerivBound pengPreprocessorPoly 2 ≤ 17996 / 10000 ∧
    eulerPolyDerivBound pengPreprocessorPoly 3 ≤ 51813 / 10000 ∧
    eulerPolyDerivBound pengPreprocessorPoly 4 ≤ 974872 / 10000 := by
  have hden : (0 : ℝ) < pengPolyDenom := pengPolyDenom_pos
  have hgen : ∀ (k : ℕ) (num_hi den_hi : ℕ),
      0 < den_hi →
      (∑ d : Fin 41, (pengPolyNumer d).natAbs * (pengPolyDeg d) ^ k) * den_hi ≤
        num_hi * pengPolyDenomNat →
      eulerPolyDerivBound pengPreprocessorPoly k ≤ (num_hi : ℝ) / (den_hi : ℝ) := by
    intro k num_hi den_hi hden_hi hnat
    have h1 := eulerPolyDerivBound_sum_monomial_le pengPolyDeg pengPolyCoeff k
    have hsum :
        (∑ d : Fin 41, |pengPolyCoeff d| * ((pengPolyDeg d : ℝ) ^ k)) =
          ((∑ d : Fin 41, (pengPolyNumer d).natAbs * (pengPolyDeg d) ^ k : ℕ) : ℝ) /
            pengPolyDenom := by
      unfold pengPolyCoeff
      have hpt : ∀ d : Fin 41,
          |(pengPolyNumer d : ℝ) / pengPolyDenom| * ((pengPolyDeg d : ℝ) ^ k) =
            (((pengPolyNumer d).natAbs * (pengPolyDeg d) ^ k : ℕ) : ℝ) / pengPolyDenom := by
        intro d
        rw [abs_div, abs_of_pos hden, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
          Nat.cast_mul, Nat.cast_pow]
        ring
      simp_rw [hpt, ← Finset.sum_div, Nat.cast_sum]
    change eulerPolyDerivBound (∑ d : Fin 41, Polynomial.monomial (pengPolyDeg d) (pengPolyCoeff d)) k ≤ _
    refine h1.trans ?_
    rw [hsum, div_le_div_iff₀ hden (Nat.cast_pos.mpr hden_hi)]
    have hcast :
        (((∑ d : Fin 41, (pengPolyNumer d).natAbs * (pengPolyDeg d) ^ k) * den_hi : ℕ) : ℝ) ≤
          ((num_hi * pengPolyDenomNat : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    rw [Nat.cast_mul, Nat.cast_mul] at hcast
    exact hcast
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hgen 1 11904 10000 (by decide) (by decide +kernel)
  · exact hgen 2 17996 10000 (by decide) (by decide +kernel)
  · exact hgen 3 51813 10000 (by decide) (by decide +kernel)
  · exact hgen 4 974872 10000 (by decide) (by decide +kernel)

lemma eulerPolyDerivBound_cubicHigh_le :
    eulerPolyDerivBound cubicHighCompPoly 1 ≤ 116 / 100 ∧
    eulerPolyDerivBound cubicHighCompPoly 2 ≤ 164 / 100 ∧
    eulerPolyDerivBound cubicHighCompPoly 3 ≤ 308 / 100 ∧
    eulerPolyDerivBound cubicHighCompPoly 4 ≤ 740 / 100 := by
  have heq : cubicHighCompPoly =
      ∑ d : Fin 2,
        Polynomial.monomial (![1, 3] d) (![(92 / 100 : ℝ), (-8 / 100 : ℝ)] d) := by
    rw [Fin.sum_univ_two]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> {
    rw [heq]
    refine (eulerPolyDerivBound_sum_monomial_le _ _ _).trans ?_
    rw [Fin.sum_univ_two]; norm_num
  }

lemma eulerPolyDerivBound_cubicLow_le :
    eulerPolyDerivBound cubicLowCompPoly 1 ≤ 124 / 100 ∧
    eulerPolyDerivBound cubicLowCompPoly 2 ≤ 196 / 100 ∧
    eulerPolyDerivBound cubicLowCompPoly 3 ≤ 412 / 100 ∧
    eulerPolyDerivBound cubicLowCompPoly 4 ≤ 1060 / 100 := by
  have heq : cubicLowCompPoly =
      ∑ d : Fin 2,
        Polynomial.monomial (![1, 3] d) (![(88 / 100 : ℝ), (-12 / 100 : ℝ)] d) := by
    rw [Fin.sum_univ_two]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> {
    rw [heq]
    refine (eulerPolyDerivBound_sum_monomial_le _ _ _).trans ?_
    rw [Fin.sum_univ_two]; norm_num
  }

end

end TruthMines.RealGrothendieckConstant
