import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TruthMines.UnitDistanceDensity4D.BesselKernels

/-!
# Small-Argument Taylor Series, Pohlke Energy Bounds, and Hankel WKB Enclosures for 4D Bessel Kernels

Establishes three self-contained analytic pillars for pure-kernel verification of 4D dual radial
spectral profiles on `[0, ∞)`:

1. **Universal 1D Lagrange Taylor Remainder & Trigonometric Polynomials**:
   `abs_taylorRem_le`, `sinSeq`, `sin_add_nat_mul_pi_div_two`, `cosPoly10`, `sinPoly11`, and
   `abs_cos_sub_cosTaylor_le` for all `M : ℕ` and `x : ℝ`.
2. **Wallis Integrals & Exact Alternating Bessel Series Enclosures on `ℝ`**:
   `abs_besselJ_zero_sub_series_le`, `abs_omega4_sub_series_le`, and `abs_besselJ_two_sub_series_le`
   obtained by integrating the alternating cosine Taylor expansion term-by-term against the Wallis
   moments `∫₀^π sin^{2m} θ dθ` and `∫₀^π cos^{2m} θ sin² θ dθ`.
3. **Pohlke Energy Monotonicity on `[4, ∞)` and Hankel `M = 3` WKB Lyapunov Bounds on `[16, ∞)`**:
   - `|besselJ n x| ≤ 1 / √x` (`n ∈ {1, 2, 3}`), `|omega4 x| ≤ 2 / (x √x)`, and decaying
     second-derivative bounds `|omega4Deriv2 x| ≤ (2 + 6 / x) / (x √x)` and
     `|besselJ2Deriv2 x| ≤ (1 + 1 / x) / √x` for all `x ≥ 4`;
   - rational-amplitude (`A₀ = 158805249889499 / 2^48`) degree-5 Hankel `M = 3` approximations
     `hankelH1` and `hankelH2` satisfying `|√x J₁(x) - hankelH1 x| ≤ 3 / 20000000` and
     `|√x J₂(x) - hankelH2 x| ≤ 1 / 5000000` for all `x ≥ 16`, proved via an inhomogeneous Hill
     regularized Lyapunov functional `G_n'(x) ≤ 0` matched at `x = 16`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology

namespace TruthMines.UnitDistanceDensity4D

/-! ## Section 1: Universal 1D Lagrange Taylor Remainder and Trigonometric Polynomials -/

/-- Remainder of the degree-`< n` Taylor polynomial of `f 0` around `x₀` at offset `v`. -/
def taylorRem (f : ℕ → ℝ → ℝ) (n : ℕ) (x₀ v : ℝ) : ℝ :=
  f 0 (x₀ + v) - ∑ m ∈ Finset.range n, f m x₀ * v ^ m / (m.factorial : ℝ)

private theorem hasDerivAt_taylorPolyAux (g : ℕ → ℝ) :
    ∀ (n : ℕ) (v : ℝ),
      HasDerivAt
        (fun y : ℝ => ∑ m ∈ Finset.range n, g m * y ^ (m + 1) / ((m + 1).factorial : ℝ))
        (∑ m ∈ Finset.range n, g m * v ^ m / (m.factorial : ℝ)) v
  | 0, v => by
    have h0 :
        (fun y : ℝ => ∑ m ∈ Finset.range 0, g m * y ^ (m + 1) / ((m + 1).factorial : ℝ)) =
        (fun _ : ℝ => (0 : ℝ)) := by ext y; simp
    rw [h0, Finset.sum_range_zero]
    exact hasDerivAt_const v (0 : ℝ)
  | n + 1, v => by
    have ih := hasDerivAt_taylorPolyAux g n v
    have hpow := hasDerivAt_pow (n + 1) v
    rw [Nat.add_sub_cancel] at hpow
    have hterm_raw :
        HasDerivAt (fun y : ℝ => (g n * y ^ (n + 1)) / ((n + 1).factorial : ℝ))
          ((g n * (((n + 1 : ℕ) : ℝ) * v ^ n)) / ((n + 1).factorial : ℝ)) v :=
      (hpow.const_mul (g n)).div_const ((n + 1).factorial : ℝ)
    have hderiv_eq :
        (g n * (((n + 1 : ℕ) : ℝ) * v ^ n)) / ((n + 1).factorial : ℝ) =
          g n * v ^ n / (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn1, hnf]
    rw [hderiv_eq] at hterm_raw
    have hsum := ih.add hterm_raw
    have hfun_eq :
        ((fun y : ℝ => ∑ m ∈ Finset.range n, g m * y ^ (m + 1) / ((m + 1).factorial : ℝ)) +
         (fun y : ℝ => g n * y ^ (n + 1) / ((n + 1).factorial : ℝ))) =
        (fun y : ℝ => ∑ m ∈ Finset.range (n + 1), g m * y ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      ext y; simp only [Pi.add_apply]; exact (Finset.sum_range_succ _ n).symm
    rw [hfun_eq, ← Finset.sum_range_succ (fun m => g m * v ^ m / (m.factorial : ℝ)) n] at hsum
    exact hsum

theorem hasDerivAt_taylorRem {f : ℕ → ℝ → ℝ}
    (hf : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x) (n : ℕ) (x₀ v : ℝ) :
    HasDerivAt (taylorRem f (n + 1) x₀) (taylorRem (fun k => f (k + 1)) n x₀ v) v := by
  have hf0 : HasDerivAt (fun y : ℝ => f 0 (x₀ + y)) (f 1 (x₀ + v)) v := by
    have hshift := (hasDerivAt_const v x₀).add (hasDerivAt_id v)
    have hs_fn : ((fun _ : ℝ => x₀) + id) = (fun y : ℝ => x₀ + y) := rfl
    rw [hs_fn, zero_add] at hshift
    have hcomp := (hf 0 (x₀ + v)).comp v hshift
    have hc_fn : (f 0 ∘ fun y : ℝ => x₀ + y) = (fun y : ℝ => f 0 (x₀ + y)) := rfl
    rw [hc_fn, mul_one] at hcomp
    exact hcomp
  have hpoly :
      HasDerivAt
        (fun y : ℝ => ∑ m ∈ Finset.range (n + 1), f m x₀ * y ^ m / (m.factorial : ℝ))
        (∑ m ∈ Finset.range n, f (m + 1) x₀ * v ^ m / (m.factorial : ℝ)) v := by
    have h1 := (hasDerivAt_taylorPolyAux (fun m => f (m + 1) x₀) n v).add
      (hasDerivAt_const v (f 0 x₀))
    have hfun :
        ((fun y : ℝ => ∑ m ∈ Finset.range n, f (m + 1) x₀ * y ^ (m + 1) / ((m + 1).factorial : ℝ)) +
         (fun _ : ℝ => f 0 x₀)) =
        (fun y : ℝ => ∑ m ∈ Finset.range (n + 1), f m x₀ * y ^ m / (m.factorial : ℝ)) := by
      ext y; simp only [Pi.add_apply]
      rw [Finset.sum_range_succ' (fun m => f m x₀ * y ^ m / (m.factorial : ℝ)) n]
      simp
    rw [hfun, add_zero] at h1
    exact h1
  have hsub := hf0.sub hpoly
  have htr_fn :
      ((fun y : ℝ => f 0 (x₀ + y)) -
       (fun y : ℝ => ∑ m ∈ Finset.range (n + 1), f m x₀ * y ^ m / (m.factorial : ℝ))) =
      taylorRem f (n + 1) x₀ := rfl
  rw [htr_fn] at hsub
  exact hsub

theorem taylorRem_zero (f : ℕ → ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    taylorRem f (n + 1) x₀ 0 = 0 := by
  unfold taylorRem
  rw [add_zero, Finset.sum_range_succ' _ n]
  simp

private theorem abs_taylorRem_le_nonneg :
    ∀ (n : ℕ) {f : ℕ → ℝ → ℝ},
      (∀ k x, HasDerivAt (f k) (f (k + 1) x) x) →
      ∀ {x₀ v M : ℝ}, 0 ≤ v → 0 ≤ M →
      (∀ u ∈ Set.Icc (0 : ℝ) v, |f n (x₀ + u)| ≤ M) →
      |taylorRem f n x₀ v| ≤ M * v ^ n / (n.factorial : ℝ)
  | 0, f, _, x₀, v, M, hv, _, hM => by
    simpa [taylorRem] using hM v ⟨hv, le_rfl⟩
  | n + 1, f, hf, x₀, v, M, hv, hM_nn, hM => by
    let f' : ℕ → ℝ → ℝ := fun k => f (k + 1)
    have hf' : ∀ k x, HasDerivAt (f' k) (f' (k + 1) x) x := fun k x => hf (k + 1) x
    have hIH : ∀ u ∈ Set.Icc (0 : ℝ) v,
        |taylorRem f' n x₀ u| ≤ M * u ^ n / (n.factorial : ℝ) := fun u hu =>
      abs_taylorRem_le_nonneg n hf' hu.1 hM_nn fun w hw => hM w ⟨hw.1, hw.2.trans hu.2⟩
    let B : ℝ → ℝ := fun y => M * y ^ (n + 1) / ((n + 1).factorial : ℝ)
    have hB_deriv : ∀ y : ℝ, HasDerivAt B (M * y ^ n / (n.factorial : ℝ)) y := by
      intro y
      have hpow := hasDerivAt_pow (n + 1) y
      rw [Nat.add_sub_cancel] at hpow
      have hraw := (hpow.const_mul M).div_const ((n + 1).factorial : ℝ)
      have heq : (M * (((n + 1 : ℕ) : ℝ) * y ^ n)) / ((n + 1).factorial : ℝ) =
          M * y ^ n / (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hn1, hnf]
      rwa [heq] at hraw
    have hUpper_deriv : ∀ y : ℝ,
        HasDerivAt (fun z => B z - taylorRem f (n + 1) x₀ z)
          (M * y ^ n / (n.factorial : ℝ) - taylorRem f' n x₀ y) y := by
      intro y
      have h := (hB_deriv y).sub (hasDerivAt_taylorRem hf n x₀ y)
      have hfn : (B - taylorRem f (n + 1) x₀) = (fun z => B z - taylorRem f (n + 1) x₀ z) := rfl
      rwa [hfn] at h
    have hLower_deriv : ∀ y : ℝ,
        HasDerivAt (fun z => B z + taylorRem f (n + 1) x₀ z)
          (M * y ^ n / (n.factorial : ℝ) + taylorRem f' n x₀ y) y := by
      intro y
      have h := (hB_deriv y).add (hasDerivAt_taylorRem hf n x₀ y)
      have hfn : (B + taylorRem f (n + 1) x₀) = (fun z => B z + taylorRem f (n + 1) x₀ z) := rfl
      rwa [hfn] at h
    have hUpper_diff : Differentiable ℝ (fun z => B z - taylorRem f (n + 1) x₀ z) :=
      fun y => (hUpper_deriv y).differentiableAt
    have hLower_diff : Differentiable ℝ (fun z => B z + taylorRem f (n + 1) x₀ z) :=
      fun y => (hLower_deriv y).differentiableAt
    have hUpper_mono : MonotoneOn (fun z => B z - taylorRem f (n + 1) x₀ z) (Set.Icc 0 v) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
        hUpper_diff.continuous.continuousOn hUpper_diff.differentiableOn ?_
      intro y hy
      rw [(hUpper_deriv y).deriv]
      linarith only [(abs_le.mp (hIH y (interior_subset hy))).2]
    have hLower_mono : MonotoneOn (fun z => B z + taylorRem f (n + 1) x₀ z) (Set.Icc 0 v) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
        hLower_diff.continuous.continuousOn hLower_diff.differentiableOn ?_
      intro y hy
      rw [(hLower_deriv y).deriv]
      linarith only [(abs_le.mp (hIH y (interior_subset hy))).1]
    have hU := hUpper_mono ⟨le_rfl, hv⟩ ⟨hv, le_rfl⟩ hv
    have hL := hLower_mono ⟨le_rfl, hv⟩ ⟨hv, le_rfl⟩ hv
    dsimp only at hU hL
    have hB0 : B 0 = 0 := by simp [B]
    rw [hB0, taylorRem_zero] at hU hL
    rw [abs_le]
    exact ⟨by linarith only [hL], by linarith only [hU]⟩

/-- Universal 1D Lagrange Taylor remainder bound on `[min x₀ (x₀ + v), max x₀ (x₀ + v)]`. -/
theorem abs_taylorRem_le (n : ℕ) {f : ℕ → ℝ → ℝ}
    (hf : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x)
    {x₀ v M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ x ∈ Set.Icc (min x₀ (x₀ + v)) (max x₀ (x₀ + v)), |f n x| ≤ M) :
    |taylorRem f n x₀ v| ≤ M * |v| ^ n / (n.factorial : ℝ) := by
  rcases le_or_gt 0 v with hv | hv
  · rw [abs_of_nonneg hv]
    refine abs_taylorRem_le_nonneg n hf hv hM_nn fun u hu => ?_
    refine hM (x₀ + u) ⟨?_, ?_⟩
    · exact (min_le_left _ _).trans (by linarith only [hu.1])
    · exact (by linarith only [hu.2] : x₀ + u ≤ x₀ + v).trans (le_max_right _ _)
  · let fNeg : ℕ → ℝ → ℝ := fun k y => (-1 : ℝ) ^ k * f k (-y)
    have hfNeg : ∀ k y, HasDerivAt (fNeg k) (fNeg (k + 1) y) y := by
      intro k y
      have hcomp := (hf k (-y)).comp y (hasDerivAt_neg y)
      have hc_fn : (f k ∘ Neg.neg) = (fun z : ℝ => f k (-z)) := rfl
      rw [hc_fn] at hcomp
      have hmul := hcomp.const_mul ((-1 : ℝ) ^ k)
      have hval : (-1 : ℝ) ^ k * (f (k + 1) (-y) * (-1)) = fNeg (k + 1) y := by
        dsimp [fNeg]; rw [pow_succ]; ring
      rwa [hval] at hmul
    have hw : 0 ≤ -v := by linarith only [hv]
    have hbound := abs_taylorRem_le_nonneg n hfNeg (x₀ := -x₀) (v := -v) (M := M) hw hM_nn
      (fun u hu => by
        dsimp [fNeg]
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, neg_add_eq_sub, ← neg_sub,
          neg_neg]
        refine hM (x₀ - u) ⟨?_, ?_⟩
        · exact (min_le_right _ _).trans (by linarith only [hu.2])
        · exact (by linarith only [hu.1] : x₀ - u ≤ x₀).trans (le_max_left _ _))
    have hrem_eq : taylorRem fNeg n (-x₀) (-v) = taylorRem f n x₀ v := by
      unfold taylorRem
      dsimp [fNeg]
      have h0 : (1 : ℝ) * f 0 (-(-x₀ + -v)) = f 0 (x₀ + v) := by ring_nf
      have hsum :
          (∑ m ∈ Finset.range n, ((-1 : ℝ) ^ m * f m (- -x₀)) * (-v) ^ m / (m.factorial : ℝ)) =
          (∑ m ∈ Finset.range n, f m x₀ * v ^ m / (m.factorial : ℝ)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hterm : ((-1 : ℝ) ^ m * f m (- -x₀)) * (-v) ^ m = f m x₀ * v ^ m := by
          rw [neg_neg]
          calc ((-1 : ℝ) ^ m * f m x₀) * (-v) ^ m
            _ = f m x₀ * ((-1 : ℝ) ^ m * (-v) ^ m) := by ring
            _ = f m x₀ * ((-1 : ℝ) * (-v)) ^ m := by rw [← mul_pow]
            _ = f m x₀ * v ^ m := by
                have : (-1 : ℝ) * (-v) = v := by ring
                rw [this]
        rw [hterm]
      rw [pow_zero] at *
      linarith only [h0, hsum]
    rw [hrem_eq, ← abs_of_pos (neg_pos.mpr hv)] at hbound
    simpa [abs_neg] using hbound

/-- Periodic derivative sequence `(sin, cos, -sin, -cos, ...)` of `Real.sin`. -/
def sinSeq (k : ℕ) (x : ℝ) : ℝ :=
  match k % 4 with
  | 0 => Real.sin x
  | 1 => Real.cos x
  | 2 => -Real.sin x
  | _ => -Real.cos x

theorem sinSeq_mod_four (k : ℕ) (x : ℝ) : sinSeq (k % 4) x = sinSeq k x := by
  unfold sinSeq; rw [Nat.mod_mod]

theorem sinSeq_mod_four_succ (k : ℕ) (x : ℝ) : sinSeq (k % 4 + 1) x = sinSeq (k + 1) x := by
  unfold sinSeq
  have hmod : (k % 4 + 1) % 4 = (k + 1) % 4 := by omega
  rw [hmod]

theorem hasDerivAt_sinSeq (k : ℕ) (x : ℝ) :
    HasDerivAt (sinSeq k) (sinSeq (k + 1) x) x := by
  have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  rcases h : k % 4 with _ | _ | _ | _ | m
  · have h1 : (k + 1) % 4 = 1 := by omega
    have hfn : sinSeq k = Real.sin := by ext y; unfold sinSeq; simp [h]
    have hval : sinSeq (k + 1) x = Real.cos x := by unfold sinSeq; simp [h1]
    rw [hfn, hval]; exact Real.hasDerivAt_sin x
  · have h1 : (k + 1) % 4 = 2 := by omega
    have hfn : sinSeq k = Real.cos := by ext y; unfold sinSeq; simp [h]
    have hval : sinSeq (k + 1) x = -Real.sin x := by unfold sinSeq; simp [h1]
    rw [hfn, hval]; exact Real.hasDerivAt_cos x
  · have h1 : (k + 1) % 4 = 3 := by omega
    have hfn : sinSeq k = -Real.sin := by ext y; unfold sinSeq; simp [h]
    have hval : sinSeq (k + 1) x = -Real.cos x := by unfold sinSeq; simp [h1]
    rw [hfn, hval]; exact (Real.hasDerivAt_sin x).neg
  · have h1 : (k + 1) % 4 = 0 := by omega
    have hfn : sinSeq k = -Real.cos := by ext y; unfold sinSeq; simp [h]
    have hval : sinSeq (k + 1) x = Real.sin x := by unfold sinSeq; simp [h1]
    rw [hfn, hval]
    have hneg := (Real.hasDerivAt_cos x).neg
    rw [neg_neg] at hneg; exact hneg
  · omega

theorem abs_sinSeq_le_one (k : ℕ) (x : ℝ) : |sinSeq k x| ≤ 1 := by
  have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  unfold sinSeq
  rcases h : k % 4 with _ | _ | _ | _ | m
  · exact Real.abs_sin_le_one x
  · exact Real.abs_cos_le_one x
  · simpa using Real.abs_sin_le_one x
  · simpa using Real.abs_cos_le_one x
  · omega

theorem sin_add_nat_mul_pi_div_two :
    ∀ (q : ℕ) (y : ℝ),
      Real.sin (y + (q : ℝ) * (Real.pi / 2)) = sinSeq q y ∧
      Real.cos (y + (q : ℝ) * (Real.pi / 2)) = sinSeq (q + 1) y
  | 0, y => by simp [sinSeq]
  | q + 1, y => by
    rcases sin_add_nat_mul_pi_div_two q y with ⟨hsin, hcos⟩
    let w : ℝ := y + (q : ℝ) * (Real.pi / 2)
    have harg : y + ((q + 1 : ℕ) : ℝ) * (Real.pi / 2) = w + Real.pi / 2 := by
      dsimp [w]; push_cast; ring
    have hs_step : Real.sin (w + Real.pi / 2) = Real.cos w := by
      rw [Real.sin_add w (Real.pi / 2), Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    have hc_step : Real.cos (w + Real.pi / 2) = -Real.sin w := by
      rw [Real.cos_add w (Real.pi / 2), Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    rw [harg, hs_step, hc_step]
    refine ⟨hcos, ?_⟩
    change -Real.sin (y + (q : ℝ) * (Real.pi / 2)) = sinSeq (q + 1 + 1) y
    rw [hsin]
    have hlt : q % 4 < 4 := Nat.mod_lt q (by norm_num)
    unfold sinSeq
    rcases h : q % 4 with _ | _ | _ | _ | m
    · have h2 : (q + 1 + 1) % 4 = 2 := by omega
      simp [h2]
    · have h2 : (q + 1 + 1) % 4 = 3 := by omega
      simp [h2]
    · have h2 : (q + 1 + 1) % 4 = 0 := by omega
      simp [h2]
    · have h2 : (q + 1 + 1) % 4 = 1 := by omega
      simp [h2]
    · omega

/-- Degree-10 cosine polynomial `1 - z²/2 + z⁴/24 - z⁶/720 + z⁸/40320 - z¹⁰/3628800`. -/
def cosPoly10 (z : ℝ) : ℝ :=
  1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 - z ^ 10 / 3628800

/-- Degree-11 sine polynomial `z * (1 - z²/6 + z⁴/120 - z⁶/5040 + z⁸/362880 - z¹⁰/39916800)`. -/
def sinPoly11 (z : ℝ) : ℝ :=
  z * (1 - z ^ 2 / 6 + z ^ 4 / 120 - z ^ 6 / 5040 + z ^ 8 / 362880 - z ^ 10 / 39916800)

theorem abs_cos_sub_cosPoly10_le {z : ℝ} (hz0 : 0 ≤ z) :
    |Real.cos z - cosPoly10 z| ≤ z ^ 12 / 479001600 := by
  have h := abs_taylorRem_le 12 (f := fun k => sinSeq (k + 1))
    (fun k x => hasDerivAt_sinSeq (k + 1) x) (x₀ := 0) (v := z) (M := 1)
    zero_le_one (fun x _ => abs_sinSeq_le_one 13 x)
  rw [abs_of_nonneg hz0, one_mul] at h
  dsimp only [taylorRem] at h
  have hpoly : (∑ m ∈ Finset.range 12, sinSeq (m + 1) 0 * z ^ m / (m.factorial : ℝ)) =
      cosPoly10 z := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, sinSeq,
      Real.sin_zero, Real.cos_zero, Nat.factorial]
    unfold cosPoly10; norm_num; ring
  have hf0 : sinSeq 1 (0 + z) = Real.cos z := by simp [sinSeq]
  have hfac : (Nat.factorial 12 : ℝ) = 479001600 := by norm_num [Nat.factorial]
  rwa [hf0, hpoly, hfac] at h

theorem abs_sin_sub_sinPoly11_le {z : ℝ} (hz0 : 0 ≤ z) :
    |Real.sin z - sinPoly11 z| ≤ z ^ 13 / 6227020800 := by
  have h := abs_taylorRem_le 13 hasDerivAt_sinSeq (x₀ := 0) (v := z) (M := 1)
    zero_le_one (fun x _ => abs_sinSeq_le_one 13 x)
  rw [abs_of_nonneg hz0, one_mul] at h
  dsimp only [taylorRem] at h
  have hpoly : (∑ m ∈ Finset.range 13, sinSeq m 0 * z ^ m / (m.factorial : ℝ)) =
      sinPoly11 z := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, sinSeq,
      Real.sin_zero, Real.cos_zero, Nat.factorial]
    unfold sinPoly11; norm_num; ring
  have hf0 : sinSeq 0 (0 + z) = Real.sin z := by simp [sinSeq]
  have hfac : (Nat.factorial 13 : ℝ) = 6227020800 := by norm_num [Nat.factorial]
  rwa [hf0, hpoly, hfac] at h

/-- `M`-term even cosine Taylor polynomial `∑_{m < M} (-1)^m x^{2m} / (2m)!`. -/
def cosTaylor (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)

private lemma sinSeq_two_mul_add_one_zero (m : ℕ) :
    sinSeq (2 * m + 1) 0 = (-1 : ℝ) ^ m := by
  induction m with
  | zero => simp [sinSeq]
  | succ k ih =>
    rw [pow_succ, ← ih]
    have hlt : (2 * k + 1) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    unfold sinSeq
    rcases h : (2 * k + 1) % 4 with _ | _ | _ | _ | r
    · omega
    · have h2 : (2 * (k + 1) + 1) % 4 = 3 := by omega
      simp [h2]
    · omega
    · have h2 : (2 * (k + 1) + 1) % 4 = 1 := by omega
      simp [h2]
    · omega

private lemma sinSeq_two_mul_add_two_zero (m : ℕ) :
    sinSeq (2 * m + 2) 0 = 0 := by
  have hlt : (2 * m + 2) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold sinSeq
  rcases h : (2 * m + 2) % 4 with _ | _ | _ | _ | r
  · simp
  · omega
  · simp
  · omega
  · omega

theorem abs_cos_sub_cosTaylor_le (M : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor M x| ≤ x ^ (2 * M) / ((2 * M).factorial : ℝ) := by
  have h := abs_taylorRem_le (2 * M) (f := fun k => sinSeq (k + 1))
    (fun k y => hasDerivAt_sinSeq (k + 1) y) (x₀ := 0) (v := x) (M := 1)
    zero_le_one (fun y _ => abs_sinSeq_le_one (2 * M + 1) y)
  have habs_pow : |x| ^ (2 * M) = x ^ (2 * M) := by
    rw [pow_mul, sq_abs, ← pow_mul]
  rw [one_mul, habs_pow] at h
  dsimp only [taylorRem] at h
  have hf0 : sinSeq 1 (0 + x) = Real.cos x := by simp [sinSeq]
  have hpoly : (∑ k ∈ Finset.range (2 * M), sinSeq (k + 1) 0 * x ^ k / (k.factorial : ℝ)) =
      cosTaylor M x := by
    clear h habs_pow hf0
    unfold cosTaylor
    induction M with
    | zero => simp
    | succ m ih =>
      have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        sinSeq_two_mul_add_one_zero m, show 2 * m + 1 + 1 = 2 * m + 2 from rfl,
        sinSeq_two_mul_add_two_zero m, zero_mul, zero_div, add_zero, Finset.sum_range_succ]
  rwa [hf0, hpoly] at h

/-! ## Section 2: Wallis Integrals and Alternating Bessel Series Bounds on `ℝ` -/

theorem integral_sin_pow_two_mul :
    ∀ m : ℕ,
      (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * m)) =
        Real.pi * ((2 * m).factorial : ℝ) / (4 ^ m * ((m.factorial : ℝ) ^ 2))
  | 0 => by simp
  | m + 1 => by
    have ih := integral_sin_pow_two_mul m
    let F : ℝ → ℝ := fun θ => -((Real.sin θ) ^ (2 * m + 1) * Real.cos θ)
    let F' : ℝ → ℝ := fun θ =>
      ((2 * m + 2 : ℕ) : ℝ) * (Real.sin θ) ^ (2 * (m + 1)) -
        ((2 * m + 1 : ℕ) : ℝ) * (Real.sin θ) ^ (2 * m)
    have hderiv : ∀ θ : ℝ, HasDerivAt F (F' θ) θ := by
      intro θ
      have h1 : HasDerivAt (fun t => (Real.sin t) ^ (2 * m + 1))
          (((2 * m + 1 : ℕ) : ℝ) * (Real.sin θ) ^ (2 * m) * Real.cos θ) θ := by
        simpa using (Real.hasDerivAt_sin θ).fun_pow (2 * m + 1)
      have h2 := (h1.mul (Real.hasDerivAt_cos θ)).neg
      convert h2 using 1
      dsimp only [F']
      have hcs : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      have hpow2 : (Real.sin θ) ^ (2 * (m + 1)) = (Real.sin θ) ^ (2 * m) * (Real.sin θ) ^ 2 := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      have hpow1 : (Real.sin θ) ^ (2 * m + 1) * (-Real.sin θ) =
          -(Real.sin θ) ^ (2 * m) * (Real.sin θ) ^ 2 := by
        rw [pow_succ]; ring
      rw [hpow2]
      push_cast
      calc (((2 : ℝ) * (m : ℝ) + 2) * ((Real.sin θ) ^ (2 * m) * (Real.sin θ) ^ 2) -
            ((2 : ℝ) * (m : ℝ) + 1) * (Real.sin θ) ^ (2 * m))
        _ = -(((2 : ℝ) * (m : ℝ) + 1) * (Real.sin θ) ^ (2 * m) * (1 - (Real.sin θ) ^ 2) -
              (Real.sin θ) ^ (2 * m) * (Real.sin θ) ^ 2) := by ring
        _ = -(((2 : ℝ) * (m : ℝ) + 1) * (Real.sin θ) ^ (2 * m) * (Real.cos θ) ^ 2 +
              (Real.sin θ) ^ (2 * m + 1) * (-Real.sin θ)) := by
            rw [← hcs, hpow1]; ring
        _ = -(((2 : ℝ) * (m : ℝ) + 1) * (Real.sin θ) ^ (2 * m) * Real.cos θ * Real.cos θ +
              (Real.sin θ) ^ (2 * m + 1) * -Real.sin θ) := by ring
    have hint_F' : IntervalIntegrable F' volume 0 Real.pi :=
      ((Real.continuous_sin.pow _).const_mul _ |>.sub
        ((Real.continuous_sin.pow _).const_mul _)).intervalIntegrable 0 Real.pi
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hderiv θ) hint_F'
    have hF0 : F 0 = 0 := by simp [F]
    have hFpi : F Real.pi = 0 := by simp [F]
    rw [hFpi, hF0, sub_self] at hftc
    have hint1 : IntervalIntegrable
        (fun θ => ((2 * m + 2 : ℕ) : ℝ) * (Real.sin θ) ^ (2 * (m + 1))) volume 0 Real.pi :=
      ((Real.continuous_sin.pow _).const_mul _).intervalIntegrable 0 Real.pi
    have hint0 : IntervalIntegrable
        (fun θ => ((2 * m + 1 : ℕ) : ℝ) * (Real.sin θ) ^ (2 * m)) volume 0 Real.pi :=
      ((Real.continuous_sin.pow _).const_mul _).intervalIntegrable 0 Real.pi
    change (∫ θ in (0 : ℝ)..Real.pi,
      (((2 * m + 2 : ℕ) : ℝ) * (Real.sin θ) ^ (2 * (m + 1)) -
       ((2 * m + 1 : ℕ) : ℝ) * (Real.sin θ) ^ (2 * m))) = 0 at hftc
    rw [intervalIntegral.integral_sub hint1 hint0,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have hden_pos : (0 : ℝ) < ((2 * m + 2 : ℕ) : ℝ) := by positivity
    have hrel : (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * (m + 1))) =
        (((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ)) *
          (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * m)) := by
      rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
      linarith
    rw [hrel, ih]
    have h2m2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2m2, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ m]
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
    rw [pow_succ (4 : ℝ) m]
    push_cast
    field_simp [hmf, hm1, h4m, hden_pos.ne']
    ring

theorem integral_cos_pow_two_mul :
    ∀ m : ℕ,
      (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m)) =
        Real.pi * ((2 * m).factorial : ℝ) / (4 ^ m * ((m.factorial : ℝ) ^ 2))
  | 0 => by simp
  | m + 1 => by
    have ih := integral_cos_pow_two_mul m
    let G : ℝ → ℝ := fun θ => (Real.cos θ) ^ (2 * m + 1) * Real.sin θ
    let G' : ℝ → ℝ := fun θ =>
      ((2 * m + 2 : ℕ) : ℝ) * (Real.cos θ) ^ (2 * (m + 1)) -
        ((2 * m + 1 : ℕ) : ℝ) * (Real.cos θ) ^ (2 * m)
    have hderiv : ∀ θ : ℝ, HasDerivAt G (G' θ) θ := by
      intro θ
      have h1 : HasDerivAt (fun t => (Real.cos t) ^ (2 * m + 1))
          (((2 * m + 1 : ℕ) : ℝ) * (Real.cos θ) ^ (2 * m) * (-Real.sin θ)) θ := by
        simpa using (Real.hasDerivAt_cos θ).fun_pow (2 * m + 1)
      have h2 := h1.mul (Real.hasDerivAt_sin θ)
      convert h2 using 1
      dsimp only [G']
      have hsc : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      have hpow2 : (Real.cos θ) ^ (2 * (m + 1)) = (Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ 2 := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      have hpow1 : (Real.cos θ) ^ (2 * m + 1) * Real.cos θ =
          (Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ 2 := by
        rw [pow_succ]; ring
      rw [hpow2, hpow1]
      push_cast
      calc ((2 : ℝ) * (m : ℝ) + 2) * ((Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ 2) -
            ((2 : ℝ) * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m)
        _ = ((2 : ℝ) * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m) * (-1 + (Real.cos θ) ^ 2) +
              (Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ 2 := by ring
        _ = ((2 : ℝ) * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m) * (-(Real.sin θ) ^ 2) +
              (Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ 2 := by
            have : -1 + (Real.cos θ) ^ 2 = -(Real.sin θ) ^ 2 := by linarith [hsc]
            rw [this]
        _ = ((2 : ℝ) * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m) * (-Real.sin θ) * Real.sin θ +
              (Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ 2 := by ring
    have hint_G' : IntervalIntegrable G' volume 0 Real.pi :=
      ((Real.continuous_cos.pow _).const_mul _ |>.sub
        ((Real.continuous_cos.pow _).const_mul _)).intervalIntegrable 0 Real.pi
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hderiv θ) hint_G'
    have hG0 : G 0 = 0 := by simp [G]
    have hGpi : G Real.pi = 0 := by simp [G]
    rw [hGpi, hG0, sub_self] at hftc
    have hint1 : IntervalIntegrable
        (fun θ => ((2 * m + 2 : ℕ) : ℝ) * (Real.cos θ) ^ (2 * (m + 1))) volume 0 Real.pi :=
      ((Real.continuous_cos.pow _).const_mul _).intervalIntegrable 0 Real.pi
    have hint0 : IntervalIntegrable
        (fun θ => ((2 * m + 1 : ℕ) : ℝ) * (Real.cos θ) ^ (2 * m)) volume 0 Real.pi :=
      ((Real.continuous_cos.pow _).const_mul _).intervalIntegrable 0 Real.pi
    change (∫ θ in (0 : ℝ)..Real.pi,
      (((2 * m + 2 : ℕ) : ℝ) * (Real.cos θ) ^ (2 * (m + 1)) -
       ((2 * m + 1 : ℕ) : ℝ) * (Real.cos θ) ^ (2 * m))) = 0 at hftc
    rw [intervalIntegral.integral_sub hint1 hint0,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have hden_pos : (0 : ℝ) < ((2 * m + 2 : ℕ) : ℝ) := by positivity
    have hrel : (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * (m + 1))) =
        (((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ)) *
          (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m)) := by
      rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
      linarith
    rw [hrel, ih]
    have h2m2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2m2, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ m]
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
    rw [pow_succ (4 : ℝ) m]
    push_cast
    field_simp [hmf, hm1, h4m, hden_pos.ne']
    ring

theorem integral_cos_pow_two_mul_mul_sin_sq (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 2) =
      (Real.pi / 2) * ((2 * m).factorial : ℝ) /
        (4 ^ m * ((m.factorial : ℝ) * ((m + 1).factorial : ℝ))) := by
  have hfn : (fun θ : ℝ => (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 2) =
      fun θ => (Real.cos θ) ^ (2 * m) - (Real.cos θ) ^ (2 * (m + 1)) := by
    ext θ
    have hsc : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hpow : (Real.cos θ) ^ (2 * (m + 1)) = (Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    rw [hsc, hpow]; ring
  have hc1 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * m)) := Real.continuous_cos.pow _
  have hc2 : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * (m + 1))) := Real.continuous_cos.pow _
  rw [hfn, intervalIntegral.integral_sub
    (hc1.intervalIntegrable 0 Real.pi) (hc2.intervalIntegrable 0 Real.pi),
    integral_cos_pow_two_mul m, integral_cos_pow_two_mul (m + 1)]
  have h2m2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
  rw [h2m2, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
      Nat.factorial_succ m, pow_succ (4 : ℝ) m]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
  push_cast
  field_simp [hmf, hm1, h4m]
  ring

/-- `M`-term alternating Taylor polynomial of `J₀(x)`: `∑_{m < M} (-1)^m (x² / 4)^m / (m!)²`. -/
def besselJ0Series (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * (x ^ 2 / 4) ^ m / ((m.factorial : ℝ) ^ 2)

/-- `M`-term alternating Taylor polynomial of `Ω₄(x)`:
`∑_{m < M} (-1)^m (x² / 4)^m / (m! (m + 1)!)`. -/
def omega4Series (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * (x ^ 2 / 4) ^ m /
    ((m.factorial : ℝ) * ((m + 1).factorial : ℝ))

/-- `M`-term alternating Taylor polynomial of `J₂(x) = Ω₄(x) - J₀(x)`. -/
def besselJ2Series (M : ℕ) (x : ℝ) : ℝ :=
  omega4Series M x - besselJ0Series M x

theorem abs_besselJ_zero_sub_series_le (M : ℕ) (x : ℝ) :
    |besselJ 0 x - besselJ0Series M x| ≤
      (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint_cos : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul Real.continuous_sin)).intervalIntegrable
      0 Real.pi
  have hint_term : ∀ m ∈ Finset.range M, IntervalIntegrable
      (fun θ => (-1 : ℝ) ^ m * (x * Real.sin θ) ^ (2 * m) / ((2 * m).factorial : ℝ))
      volume 0 Real.pi := fun m _ =>
    ((((continuous_const.mul Real.continuous_sin).pow (2 * m)).const_mul _).div_const
      _).intervalIntegrable 0 Real.pi
  have hcont_poly : Continuous (fun θ => cosTaylor M (x * Real.sin θ)) := by
    unfold cosTaylor
    exact continuous_finsetSum _ fun m _ =>
      ((((continuous_const.mul Real.continuous_sin).pow (2 * m)).const_mul _).div_const _)
  have hint_poly : IntervalIntegrable
      (fun θ => cosTaylor M (x * Real.sin θ)) volume 0 Real.pi :=
    hcont_poly.intervalIntegrable 0 Real.pi
  have hser_eq : besselJ0Series M x =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, cosTaylor M (x * Real.sin θ) := by
    unfold cosTaylor
    rw [intervalIntegral.integral_finsetSum hint_term, Finset.mul_sum]
    unfold besselJ0Series
    refine Finset.sum_congr rfl fun m _ => ?_
    have hrew : (fun θ : ℝ =>
        (-1 : ℝ) ^ m * (x * Real.sin θ) ^ (2 * m) / ((2 * m).factorial : ℝ)) =
      fun θ => ((-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        (Real.sin θ) ^ (2 * m) := by
      ext θ; rw [mul_pow]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_sin_pow_two_mul m]
    have h2mf : ((2 * m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hpow : x ^ (2 * m) = (x ^ 2) ^ m := pow_mul x 2 m
    rw [hpow, div_pow]
    field_simp [hpi.ne', h2mf, hmf, h4m]
  have hb0_eq : besselJ 0 x =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) := by
    unfold besselJ; simp
  rw [hb0_eq, hser_eq, ← mul_sub, ← intervalIntegral.integral_sub hint_cos hint_poly,
      abs_mul, abs_of_pos (one_div_pos.mpr hpi)]
  have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun θ => Real.cos (x * Real.sin θ) - cosTaylor M (x * Real.sin θ)) hpi.le
  have hint_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.sin θ) - cosTaylor M (x * Real.sin θ)|)
      volume 0 Real.pi :=
    ((Real.continuous_cos.comp (continuous_const.mul Real.continuous_sin)).sub
      hcont_poly).abs.intervalIntegrable 0 Real.pi
  have hint_dom : IntervalIntegrable
      (fun θ => (x ^ (2 * M) / ((2 * M).factorial : ℝ)) * (Real.sin θ) ^ (2 * M))
      volume 0 Real.pi :=
    ((Real.continuous_sin.pow _).const_mul _).intervalIntegrable 0 Real.pi
  have hmono := intervalIntegral.integral_mono_on hpi.le hint_abs hint_dom fun θ _ => by
    have hb := abs_cos_sub_cosTaylor_le M (x * Real.sin θ)
    rwa [mul_pow, mul_div_right_comm] at hb
  rw [intervalIntegral.integral_const_mul, integral_sin_pow_two_mul M] at hmono
  calc (1 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos (x * Real.sin θ) - cosTaylor M (x * Real.sin θ))|
    _ ≤ (1 / Real.pi) * ((x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
          (Real.pi * ((2 * M).factorial : ℝ) / (4 ^ M * ((M.factorial : ℝ) ^ 2)))) :=
        mul_le_mul_of_nonneg_left (habs_int.trans hmono) (one_div_pos.mpr hpi).le
    _ = (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) ^ 2) := by
        have h2mf : ((2 * M).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmf : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h4m : (4 : ℝ) ^ M ≠ 0 := by positivity
        rw [pow_mul x 2 M, div_pow]
        field_simp [hpi.ne', h2mf, hmf, h4m]

theorem abs_omega4_sub_series_le (M : ℕ) (x : ℝ) :
    |omega4 x - omega4Series M x| ≤
      (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 1).factorial : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : 0 < 2 / Real.pi := div_pos zero_lt_two hpi
  have hint_om : IntervalIntegrable
      (fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2) volume 0 Real.pi :=
    ((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  have hint_term : ∀ m ∈ Finset.range M, IntervalIntegrable
      (fun θ => ((-1 : ℝ) ^ m * (x * Real.cos θ) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        (Real.sin θ) ^ 2) volume 0 Real.pi := fun m _ =>
    (((((continuous_const.mul Real.continuous_cos).pow (2 * m)).const_mul _).div_const _).mul
      (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  have hint_poly : IntervalIntegrable
      (fun θ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 2) volume 0 Real.pi := by
    have hcont : Continuous (fun θ => cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 2) :=
      (continuous_finsetSum _ fun m _ =>
        (((continuous_const.mul Real.continuous_cos).pow _).const_mul _).div_const _).mul
        (Real.continuous_sin.pow 2)
    exact hcont.intervalIntegrable 0 Real.pi
  have hser_eq : omega4Series M x =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 2 := by
    unfold cosTaylor
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum hint_term, Finset.mul_sum]
    unfold omega4Series
    refine Finset.sum_congr rfl fun m _ => ?_
    have hrew : (fun θ : ℝ =>
        ((-1 : ℝ) ^ m * (x * Real.cos θ) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          (Real.sin θ) ^ 2) =
      fun θ => ((-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        ((Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 2) := by
      ext θ; rw [mul_pow]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_cos_pow_two_mul_mul_sin_sq m]
    have h2mf : ((2 * m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm1f : ((m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
    rw [pow_mul x 2 m, div_pow]
    field_simp [hpi.ne', h2mf, hmf, hm1f, h4m]
  unfold omega4
  rw [hser_eq, ← mul_sub, ← intervalIntegral.integral_sub hint_om hint_poly,
      abs_mul, abs_of_pos h2pi_pos]
  have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun θ => Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2 -
      cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 2) hpi.le
  have hint_abs : IntervalIntegrable
      (fun θ => |Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2 -
        cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 2|) volume 0 Real.pi :=
    (((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 2)).sub
      ((continuous_finsetSum _ fun m _ =>
        (((continuous_const.mul Real.continuous_cos).pow _).const_mul _).div_const _).mul
        (Real.continuous_sin.pow 2))).abs.intervalIntegrable 0 Real.pi
  have hint_dom : IntervalIntegrable
      (fun θ => (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
        ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 2)) volume 0 Real.pi :=
    (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow 2)).const_mul _).intervalIntegrable
      0 Real.pi
  have hmono := intervalIntegral.integral_mono_on hpi.le hint_abs hint_dom fun θ _ => by
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin θ))]
    have hb := abs_cos_sub_cosTaylor_le M (x * Real.cos θ)
    rw [mul_pow] at hb
    calc |Real.cos (x * Real.cos θ) - cosTaylor M (x * Real.cos θ)| * (Real.sin θ) ^ 2
      _ ≤ (x ^ (2 * M) * (Real.cos θ) ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            (Real.sin θ) ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
      _ = (x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            ((Real.cos θ) ^ (2 * M) * (Real.sin θ) ^ 2) := by ring
  rw [intervalIntegral.integral_const_mul, integral_cos_pow_two_mul_mul_sin_sq M] at hmono
  calc (2 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2 -
          cosTaylor M (x * Real.cos θ) * (Real.sin θ) ^ 2)|
    _ ≤ (2 / Real.pi) * ((x ^ (2 * M) / ((2 * M).factorial : ℝ)) *
          ((Real.pi / 2) * ((2 * M).factorial : ℝ) /
            (4 ^ M * ((M.factorial : ℝ) * ((M + 1).factorial : ℝ))))) :=
        mul_le_mul_of_nonneg_left (habs_int.trans hmono) h2pi_pos.le
    _ = (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 1).factorial : ℝ)) := by
        have h2mf : ((2 * M).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmf : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm1f : ((M + 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h4m : (4 : ℝ) ^ M ≠ 0 := by positivity
        rw [pow_mul x 2 M, div_pow]
        field_simp [hpi.ne', h2mf, hmf, hm1f, h4m]

theorem abs_besselJ_two_sub_series_le (M : ℕ) (x : ℝ) :
    |besselJ 2 x - besselJ2Series M x| ≤
      (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 1).factorial : ℝ)) +
        (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) ^ 2) := by
  have hj2 : besselJ 2 x = omega4 x - besselJ 0 x := by
    linarith [omega4_eq_besselJ_zero_add_two x]
  unfold besselJ2Series
  rw [hj2]
  have hsplit : (omega4 x - besselJ 0 x) - (omega4Series M x - besselJ0Series M x) =
      (omega4 x - omega4Series M x) - (besselJ 0 x - besselJ0Series M x) := by ring
  rw [hsplit]
  exact (abs_sub _ _).trans
    (add_le_add (abs_omega4_sub_series_le M x) (abs_besselJ_zero_sub_series_le M x))

/-! ### Exact Rational Series Helpers for Kernel `decide` Evaluation -/

/-- Exact rational `M`-term `J₀` series in `z = x² / 4`. -/
def ratJ0Series : ℕ → ℚ → ℚ
  | 0, _ => 0
  | m + 1, z => ratJ0Series m z + (-1 : ℚ) ^ m * z ^ m / ((m.factorial : ℚ) ^ 2)

/-- Exact rational `M`-term `Ω₄` series in `z = x² / 4`. -/
def ratOmega4Series : ℕ → ℚ → ℚ
  | 0, _ => 0
  | m + 1, z =>
    ratOmega4Series m z +
      (-1 : ℚ) ^ m * z ^ m / ((m.factorial : ℚ) * ((m + 1).factorial : ℚ))

theorem ratJ0Series_cast (M : ℕ) (z : ℚ) {x : ℝ} (hz : (z : ℝ) = x ^ 2 / 4) :
    ((ratJ0Series M z : ℚ) : ℝ) = besselJ0Series M x := by
  unfold besselJ0Series
  induction M with
  | zero => simp [ratJ0Series]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, ratJ0Series]
    push_cast
    rw [hz]

theorem ratOmega4Series_cast (M : ℕ) (z : ℚ) {x : ℝ} (hz : (z : ℝ) = x ^ 2 / 4) :
    ((ratOmega4Series M z : ℚ) : ℝ) = omega4Series M x := by
  unfold omega4Series
  induction M with
  | zero => simp [ratOmega4Series]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, ratOmega4Series]
    push_cast
    rw [hz]

/-! ## Section 3: Pohlke Energy Monotonicity and `[4, ∞)` Tail & Curvature Bounds -/

/-- Pohlke energy functional for `J_{m+1}` (`n = m + 1 ≥ 1`):
`E_{m+1}(x) = x J_{m+1}(x)² + x (x J_{m+1}'(x) + J_{m+1}(x) / 2)² / (x² - ((m+1)² - 1/4))`. -/
def pohlkeEnergy (m : ℕ) (x : ℝ) : ℝ :=
  let mu : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 - 1 / 4
  let w : ℝ := x * besselJDeriv (m + 1) x + besselJ (m + 1) x / 2
  x * (besselJ (m + 1) x) ^ 2 + x * w ^ 2 / (x ^ 2 - mu)

private theorem hasDerivAt_pohlkeEnergy (m : ℕ) {x : ℝ}
    (_hx_pos : 0 < x) (hx_mu : ((m + 1 : ℕ) : ℝ) ^ 2 - 1 / 4 < x ^ 2) :
    let mu : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 - 1 / 4
    let w : ℝ := x * besselJDeriv (m + 1) x + besselJ (m + 1) x / 2
    HasDerivAt (pohlkeEnergy m) (-2 * mu * w ^ 2 / (x ^ 2 - mu) ^ 2) x := by
  intro mu w
  have hden_pos : 0 < x ^ 2 - mu := sub_pos.mpr hx_mu
  have hy := hasDerivAt_besselJ (m + 1) x
  have hyp := hasDerivAt_besselJDeriv_succ m x
  have hw : HasDerivAt (fun t => t * besselJDeriv (m + 1) t + besselJ (m + 1) t / 2)
      (1 * besselJDeriv (m + 1) x + x * besselJSuccDeriv2 m x + besselJDeriv (m + 1) x / 2) x :=
    ((hasDerivAt_id x).mul hyp).add (hy.div_const 2)
  have hterm1 : HasDerivAt (fun t => t * (besselJ (m + 1) t) ^ 2)
      (1 * (besselJ (m + 1) x) ^ 2 + x * (2 * besselJ (m + 1) x * besselJDeriv (m + 1) x)) x := by
    have hsq : HasDerivAt (fun t => (besselJ (m + 1) t) ^ 2)
        (2 * besselJ (m + 1) x * besselJDeriv (m + 1) x) x := by
      simpa using hy.fun_pow 2
    exact (hasDerivAt_id x).mul hsq
  have hnum : HasDerivAt
      (fun t => t * (t * besselJDeriv (m + 1) t + besselJ (m + 1) t / 2) ^ 2)
      (1 * w ^ 2 + x * (2 * w *
        (1 * besselJDeriv (m + 1) x + x * besselJSuccDeriv2 m x +
          besselJDeriv (m + 1) x / 2))) x := by
    have hw2 : HasDerivAt
        (fun t => (t * besselJDeriv (m + 1) t + besselJ (m + 1) t / 2) ^ 2)
        (2 * w * (1 * besselJDeriv (m + 1) x + x * besselJSuccDeriv2 m x +
          besselJDeriv (m + 1) x / 2)) x := by
      simpa [w] using hw.fun_pow 2
    exact (hasDerivAt_id x).mul hw2
  have hden : HasDerivAt (fun t => t ^ 2 - mu) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).sub_const mu
  have hterm2 := hnum.div hden hden_pos.ne'
  have hsum := hterm1.add hterm2
  have hfn_p : ((fun t => t * (besselJ (m + 1) t) ^ 2) +
      ((fun t => t * (t * besselJDeriv (m + 1) t + besselJ (m + 1) t / 2) ^ 2) /
        (fun t => t ^ 2 - mu))) = pohlkeEnergy m := by ext t; rfl
  rw [hfn_p] at hsum
  convert hsum using 1
  have hode := bessel_ode_succ m x
  have hx_mul : x * (2 * w * (1 * besselJDeriv (m + 1) x + x * besselJSuccDeriv2 m x +
      besselJDeriv (m + 1) x / 2)) =
      2 * w * (x * besselJDeriv (m + 1) x / 2 -
        (x ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2) * besselJ (m + 1) x) := by
    have hode2 : x ^ 2 * besselJSuccDeriv2 m x =
        -x * besselJDeriv (m + 1) x - (x ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2) * besselJ (m + 1) x := by
      linarith [hode]
    calc x * (2 * w * (1 * besselJDeriv (m + 1) x + x * besselJSuccDeriv2 m x +
            besselJDeriv (m + 1) x / 2))
      _ = 2 * w * ((3 / 2) * (x * besselJDeriv (m + 1) x) + x ^ 2 * besselJSuccDeriv2 m x) := by
          ring
      _ = 2 * w * (x * besselJDeriv (m + 1) x / 2 -
            (x ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2) * besselJ (m + 1) x) := by
          rw [hode2]; ring
  rw [hx_mul]
  have hden2 : (x ^ 2 - mu) ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
  apply mul_right_cancel₀ hden2
  rw [div_mul_cancel₀ _ hden2, add_mul, div_mul_cancel₀ _ hden2]
  dsimp only [mu, w]
  ring

private theorem pohlkeEnergy_antitone_on_four (m : ℕ) (hm : m ≤ 2) :
    AntitoneOn (pohlkeEnergy m) (Set.Ici (4 : ℝ)) := by
  have hmu_lt : ∀ x ∈ Set.Ici (4 : ℝ), ((m + 1 : ℕ) : ℝ) ^ 2 - 1 / 4 < x ^ 2 := by
    intro x hx
    have hmR : ((m + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.succ_le_succ hm
    have hm0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [Set.mem_Ici.mp hx]
  have hcont : ContinuousOn (pohlkeEnergy m) (Set.Ici 4) := by
    intro x hx
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
    exact (hasDerivAt_pohlkeEnergy m hx_pos (hmu_lt x hx)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (pohlkeEnergy m) (interior (Set.Ici 4)) := by
    intro x hx
    have hx4 : (4 : ℝ) ≤ x := (interior_subset hx)
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx4
    exact (hasDerivAt_pohlkeEnergy m hx_pos (hmu_lt x hx4)).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 4) hcont hdiff ?_
  intro x hx
  have hx4 : (4 : ℝ) ≤ x := interior_subset hx
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx4
  have hd := hasDerivAt_pohlkeEnergy m hx_pos (hmu_lt x hx4)
  rw [hd.deriv]
  have hmu_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 - 1 / 4 := by
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    nlinarith
  have hnum_np : -2 * (((m + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) *
      (x * besselJDeriv (m + 1) x + besselJ (m + 1) x / 2) ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (x * besselJDeriv (m + 1) x + besselJ (m + 1) x / 2)]
  exact div_nonpos_of_nonpos_of_nonneg hnum_np (sq_nonneg _)

private lemma ratJ0_at_four_lo : (-396544 / 1000000 : ℚ) ≤ ratJ0Series 7 4 := by decide +kernel
private lemma ratJ0_at_four_hi : ratJ0Series 7 4 ≤ (-396542 / 1000000 : ℚ) := by decide +kernel
private lemma ratOmega4_at_four_lo : (-32946 / 1000000 : ℚ) ≤ ratOmega4Series 7 4 := by decide +kernel
private lemma ratOmega4_at_four_hi : ratOmega4Series 7 4 ≤ (-32944 / 1000000 : ℚ) := by decide +kernel

private lemma bessel_values_at_four :
    |besselJ 0 4 - (-396543 / 1000000)| ≤ 650 / 1000000 ∧
    |omega4 4 - (-32945 / 1000000)| ≤ 85 / 1000000 := by
  have hz4 : ((4 : ℚ) : ℝ) = (4 : ℝ) ^ 2 / 4 := by norm_num
  have hj0_rat : |besselJ0Series 7 4 - (-396543 / 1000000)| ≤ 1 / 1000000 := by
    rw [← ratJ0Series_cast 7 4 hz4, abs_le]
    have h1 : ((-396544 / 1000000 : ℚ) : ℝ) ≤ ((ratJ0Series 7 4 : ℚ) : ℝ) := by
      exact_mod_cast ratJ0_at_four_lo
    have h2 : ((ratJ0Series 7 4 : ℚ) : ℝ) ≤ ((-396542 / 1000000 : ℚ) : ℝ) := by
      exact_mod_cast ratJ0_at_four_hi
    push_cast at h1 h2; constructor <;> linarith
  have hom_rat : |omega4Series 7 4 - (-32945 / 1000000)| ≤ 1 / 1000000 := by
    rw [← ratOmega4Series_cast 7 4 hz4, abs_le]
    have h1 : ((-32946 / 1000000 : ℚ) : ℝ) ≤ ((ratOmega4Series 7 4 : ℚ) : ℝ) := by
      exact_mod_cast ratOmega4_at_four_lo
    have h2 : ((ratOmega4Series 7 4 : ℚ) : ℝ) ≤ ((-32944 / 1000000 : ℚ) : ℝ) := by
      exact_mod_cast ratOmega4_at_four_hi
    push_cast at h1 h2; constructor <;> linarith
  have hj0_rem := abs_besselJ_zero_sub_series_le 7 4
  have hom_rem := abs_omega4_sub_series_le 7 4
  have hj0_rem_num : ((4 : ℝ) ^ 2 / 4) ^ 7 / ((Nat.factorial 7 : ℝ) ^ 2) ≤ 649 / 1000000 := by
    norm_num [Nat.factorial]
  have hom_rem_num :
      ((4 : ℝ) ^ 2 / 4) ^ 7 / ((Nat.factorial 7 : ℝ) * (Nat.factorial 8 : ℝ)) ≤
        84 / 1000000 := by
    norm_num [Nat.factorial]
  constructor
  · calc |besselJ 0 4 - (-396543 / 1000000)|
      _ = |(besselJ 0 4 - besselJ0Series 7 4) + (besselJ0Series 7 4 - (-396543 / 1000000))| := by
          ring_nf
      _ ≤ |besselJ 0 4 - besselJ0Series 7 4| + |besselJ0Series 7 4 - (-396543 / 1000000)| :=
          abs_add_le _ _
      _ ≤ 649 / 1000000 + 1 / 1000000 := add_le_add (hj0_rem.trans hj0_rem_num) hj0_rat
      _ = 650 / 1000000 := by norm_num
  · calc |omega4 4 - (-32945 / 1000000)|
      _ = |(omega4 4 - omega4Series 7 4) + (omega4Series 7 4 - (-32945 / 1000000))| := by
          ring_nf
      _ ≤ |omega4 4 - omega4Series 7 4| + |omega4Series 7 4 - (-32945 / 1000000)| :=
          abs_add_le _ _
      _ ≤ 84 / 1000000 + 1 / 1000000 := add_le_add (hom_rem.trans hom_rem_num) hom_rat
      _ = 85 / 1000000 := by norm_num

private lemma pohlkeEnergy_at_four_le_one (m : ℕ) (hm : m ≤ 2) :
    pohlkeEnergy m 4 ≤ 1 := by
  obtain ⟨hj0, hom⟩ := bessel_values_at_four
  rw [abs_le] at hj0 hom
  have hj1_eq : besselJ 1 4 = 2 * omega4 4 := by
    have := mul_omega4_eq_two_besselJ_one 4; linarith
  have hj2_eq : besselJ 2 4 = omega4 4 - besselJ 0 4 := by
    linarith [omega4_eq_besselJ_zero_add_two 4]
  have hj3_eq : besselJ 3 4 = besselJ 2 4 - besselJ 1 4 := by
    have hrec1 := mul_besselJ_add_eq 1 4
    push_cast at hrec1; linarith
  have hj4_eq : besselJ 4 4 = (3 / 2) * besselJ 3 4 - besselJ 2 4 := by
    have hrec2 := mul_besselJ_add_eq 2 4
    push_cast at hrec2; linarith
  have sq_of_abs : ∀ {u b : ℝ}, 0 ≤ b → -b ≤ u → u ≤ b → u ^ 2 ≤ b ^ 2 := by
    intro u b _ h1 h2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg u) (abs_le.mpr ⟨h1, h2⟩) 2
  interval_cases m
  · unfold pohlkeEnergy besselJDeriv
    dsimp only; push_cast; rw [hj2_eq, hj1_eq]
    have hA : (2 * omega4 4) ^ 2 ≤ (7 / 100 : ℝ) ^ 2 :=
      sq_of_abs (by norm_num) (by linarith) (by linarith)
    have hB : (4 * ((besselJ 0 4 - (omega4 4 - besselJ 0 4)) / 2) + 2 * omega4 4 / 2) ^ 2 ≤
        (16 / 10 : ℝ) ^ 2 :=
      sq_of_abs (by norm_num) (by linarith) (by linarith)
    rw [show (4 : ℝ) ^ 2 - (1 ^ 2 - 1 / 4) = 61 / 4 by norm_num]
    norm_num at hA hB
    linarith
  · unfold pohlkeEnergy besselJDeriv
    dsimp only; push_cast; rw [hj3_eq, hj2_eq, hj1_eq]
    have hA : (omega4 4 - besselJ 0 4) ^ 2 ≤ (37 / 100 : ℝ) ^ 2 :=
      sq_of_abs (by norm_num) (by linarith) (by linarith)
    have hB : (4 * ((2 * omega4 4 - (omega4 4 - besselJ 0 4 - 2 * omega4 4)) / 2) +
        (omega4 4 - besselJ 0 4) / 2) ^ 2 ≤ (11 / 10 : ℝ) ^ 2 :=
      sq_of_abs (by norm_num) (by linarith) (by linarith)
    rw [show (4 : ℝ) ^ 2 - (2 ^ 2 - 1 / 4) = 49 / 4 by norm_num]
    norm_num at hA hB
    linarith
  · unfold pohlkeEnergy besselJDeriv
    dsimp only; push_cast; rw [hj4_eq, hj3_eq, hj2_eq, hj1_eq]
    have hA : (omega4 4 - besselJ 0 4 - 2 * omega4 4) ^ 2 ≤ (44 / 100 : ℝ) ^ 2 :=
      sq_of_abs (by norm_num) (by linarith) (by linarith)
    have hB : (4 * ((omega4 4 - besselJ 0 4 -
        (3 / 2 * (omega4 4 - besselJ 0 4 - 2 * omega4 4) - (omega4 4 - besselJ 0 4))) / 2) +
        (omega4 4 - besselJ 0 4 - 2 * omega4 4) / 2) ^ 2 ≤ (6 / 10 : ℝ) ^ 2 :=
      sq_of_abs (by norm_num) (by linarith) (by linarith)
    rw [show (4 : ℝ) ^ 2 - (3 ^ 2 - 1 / 4) = 29 / 4 by norm_num]
    norm_num at hA hB
    linarith

private lemma abs_besselJ_succ_le_inv_sqrt (m : ℕ) (hm : m ≤ 2) {x : ℝ} (hx : 4 ≤ x) :
    |besselJ (m + 1) x| ≤ 1 / Real.sqrt x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hE_le : pohlkeEnergy m x ≤ 1 :=
    (pohlkeEnergy_antitone_on_four m hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx).trans
      (pohlkeEnergy_at_four_le_one m hm)
  have hmu_lt : ((m + 1 : ℕ) : ℝ) ^ 2 - 1 / 4 < x ^ 2 := by
    have hmR : ((m + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.succ_le_succ hm
    have hm0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hterm2_nn : 0 ≤ x * (x * besselJDeriv (m + 1) x + besselJ (m + 1) x / 2) ^ 2 /
      (x ^ 2 - (((m + 1 : ℕ) : ℝ) ^ 2 - 1 / 4)) :=
    div_nonneg (mul_nonneg hx_pos.le (sq_nonneg _)) (sub_pos.mpr hmu_lt).le
  have hxJ2 : x * (besselJ (m + 1) x) ^ 2 ≤ 1 := by
    unfold pohlkeEnergy at hE_le
    linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  rw [le_div_iff₀ hsqrt_pos]
  have hsq : (|besselJ (m + 1) x| * Real.sqrt x) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hx_pos.le]
    linarith
  nlinarith [abs_nonneg (besselJ (m + 1) x), hsqrt_pos]

theorem abs_besselJ_one_le_inv_sqrt {x : ℝ} (hx : 4 ≤ x) :
    |besselJ 1 x| ≤ 1 / Real.sqrt x :=
  abs_besselJ_succ_le_inv_sqrt 0 (by decide) hx

theorem abs_besselJ_two_le_inv_sqrt {x : ℝ} (hx : 4 ≤ x) :
    |besselJ 2 x| ≤ 1 / Real.sqrt x :=
  abs_besselJ_succ_le_inv_sqrt 1 (by decide) hx

theorem abs_besselJ_three_le_inv_sqrt {x : ℝ} (hx : 4 ≤ x) :
    |besselJ 3 x| ≤ 1 / Real.sqrt x :=
  abs_besselJ_succ_le_inv_sqrt 2 (by decide) hx

theorem abs_omega4_le_two_div_x_sqrt {x : ℝ} (hx : 4 ≤ x) :
    |omega4 x| ≤ 2 / (x * Real.sqrt x) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  rw [omega4_eq_two_besselJ_one_div hx_pos.ne', abs_div, abs_mul,
    abs_of_pos zero_lt_two, abs_of_pos hx_pos]
  calc 2 * |besselJ 1 x| / x
    _ ≤ 2 * (1 / Real.sqrt x) / x :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_besselJ_one_le_inv_sqrt hx) zero_le_two) hx_pos.le
    _ = 2 / (x * Real.sqrt x) := by
        have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
        field_simp [hx_pos.ne', hsq]

theorem abs_omega4Deriv2_le_decay {x : ℝ} (hx : 4 ≤ x) :
    |omega4Deriv2 x| ≤ (2 + 6 / x) / (x * Real.sqrt x) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  rw [omega4Deriv2_eq_large hx_pos.ne']
  calc |-2 * besselJ 1 x / x + 6 * besselJ 2 x / x ^ 2|
    _ ≤ |-2 * besselJ 1 x / x| + |6 * besselJ 2 x / x ^ 2| := abs_add_le _ _
    _ = 2 * |besselJ 1 x| / x + 6 * |besselJ 2 x| / x ^ 2 := by
        rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hx_pos,
          abs_of_pos (pow_pos hx_pos 2)]
        norm_num
    _ ≤ 2 * (1 / Real.sqrt x) / x + 6 * (1 / Real.sqrt x) / x ^ 2 := by
        refine add_le_add
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_besselJ_one_le_inv_sqrt hx) zero_le_two) hx_pos.le)
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_besselJ_two_le_inv_sqrt hx) (by norm_num))
            (sq_nonneg x))
    _ = (2 + 6 / x) / (x * Real.sqrt x) := by
        field_simp [hx_pos.ne', hsq.ne']

theorem abs_besselJ2Deriv2_le_decay {x : ℝ} (hx : 4 ≤ x) :
    |besselJ2Deriv2 x| ≤ (1 + 1 / x) / Real.sqrt x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  rw [besselJ2Deriv2_eq_large hx_pos.ne']
  have h1_4 : 0 ≤ 1 - 4 / x ^ 2 ∧ 1 - 4 / x ^ 2 ≤ 1 := by
    have h4x2 : 0 < 4 / x ^ 2 := div_pos (by norm_num) (pow_pos hx_pos 2)
    have hle1 : 4 / x ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hx_pos 2)]; nlinarith
    exact ⟨by linarith, by linarith⟩
  calc |-(besselJ 1 x - besselJ 3 x) / (2 * x) - (1 - 4 / x ^ 2) * besselJ 2 x|
    _ ≤ |-(besselJ 1 x - besselJ 3 x) / (2 * x)| + |(1 - 4 / x ^ 2) * besselJ 2 x| :=
        abs_sub _ _
    _ = |besselJ 1 x - besselJ 3 x| / (2 * x) + (1 - 4 / x ^ 2) * |besselJ 2 x| := by
        rw [abs_div, abs_neg, abs_of_pos (mul_pos zero_lt_two hx_pos), abs_mul,
          abs_of_nonneg h1_4.1]
    _ ≤ (|besselJ 1 x| + |besselJ 3 x|) / (2 * x) + 1 * |besselJ 2 x| := by
        refine add_le_add
          (div_le_div_of_nonneg_right (abs_sub _ _) (mul_pos zero_lt_two hx_pos).le)
          (mul_le_mul_of_nonneg_right h1_4.2 (abs_nonneg _))
    _ ≤ (1 / Real.sqrt x + 1 / Real.sqrt x) / (2 * x) + 1 * (1 / Real.sqrt x) := by
        refine add_le_add
          (div_le_div_of_nonneg_right
            (add_le_add (abs_besselJ_one_le_inv_sqrt hx) (abs_besselJ_three_le_inv_sqrt hx))
            (mul_pos zero_lt_two hx_pos).le)
          (mul_le_mul_of_nonneg_left (abs_besselJ_two_le_inv_sqrt hx) zero_le_one)
    _ = (1 + 1 / x) / Real.sqrt x := by
        field_simp [hx_pos.ne', hsq.ne']; ring

/-! ## Section 4: Hankel `M = 3` WKB Asymptotic Enclosure on `[16, ∞)` -/

/-- Dyadic rational amplitude `A₀ = 158805249889499 / 2^48 ≈ π^{-1/2}`. -/
def hankelAmp : ℝ := 158805249889499 / 281474976710656

/-- `P₁(x) = 1 + 15 / (128 x²) - 4725 / (32768 x⁴)`. -/
def hankelP1 (x : ℝ) : ℝ := 1 + 15 / (128 * x ^ 2) - 4725 / (32768 * x ^ 4)

/-- `Q₁(x) = 3 / (8 x) - 105 / (1024 x³) + 72765 / (262144 x⁵)`. -/
def hankelQ1 (x : ℝ) : ℝ := 3 / (8 * x) - 105 / (1024 * x ^ 3) + 72765 / (262144 * x ^ 5)

/-- Hankel `M = 3` approximation to `√x J₁(x)` for `x ≥ 16`. -/
def hankelH1 (x : ℝ) : ℝ :=
  hankelAmp * ((-hankelP1 x + hankelQ1 x) * Real.cos x + (hankelP1 x + hankelQ1 x) * Real.sin x)

/-- `P₂(x) = 1 - 105 / (128 x²) + 10395 / (32768 x⁴)`. -/
def hankelP2 (x : ℝ) : ℝ := 1 - 105 / (128 * x ^ 2) + 10395 / (32768 * x ^ 4)

/-- `Q₂(x) = 15 / (8 x) + 315 / (1024 x³) - 135135 / (262144 x⁵)`. -/
def hankelQ2 (x : ℝ) : ℝ := 15 / (8 * x) + 315 / (1024 * x ^ 3) - 135135 / (262144 * x ^ 5)

/-- Hankel `M = 3` approximation to `√x J₂(x)` for `x ≥ 16`. -/
def hankelH2 (x : ℝ) : ℝ :=
  hankelAmp * ((-hankelP2 x - hankelQ2 x) * Real.cos x + (-hankelP2 x + hankelQ2 x) * Real.sin x)

/-! ### Normal-Form Hill Equation of `√x J_{m+1}(x)` and Regularized Lyapunov Bound -/

private def sqrtMulBesselJ (m : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt x * besselJ (m + 1) x

private def sqrtMulBesselJDeriv (m : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt x * besselJDeriv (m + 1) x + besselJ (m + 1) x / (2 * Real.sqrt x)

private theorem hasDerivAt_sqrtMulBesselJ (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (sqrtMulBesselJ m) (sqrtMulBesselJDeriv m x) x := by
  unfold sqrtMulBesselJ sqrtMulBesselJDeriv
  have h1 := (Real.hasDerivAt_sqrt hx.ne').mul (hasDerivAt_besselJ (m + 1) x)
  convert h1 using 1
  ring

private theorem hasDerivAt_sqrtMulBesselJDeriv (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (sqrtMulBesselJDeriv m)
      (-(1 - (((m + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) / x ^ 2) * sqrtMulBesselJ m x) x := by
  unfold sqrtMulBesselJDeriv sqrtMulBesselJ
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := (Real.hasDerivAt_sqrt hx.ne').mul (hasDerivAt_besselJDeriv_succ m x)
  have h2_den : HasDerivAt (fun t => 2 * Real.sqrt t) (2 * (1 / (2 * Real.sqrt x))) x :=
    (Real.hasDerivAt_sqrt hx.ne').const_mul 2
  have h2 := (hasDerivAt_besselJ (m + 1) x).div h2_den (mul_pos zero_lt_two hsq_pos).ne'
  have hsum := h1.add h2
  change HasDerivAt (fun t => Real.sqrt t * besselJDeriv (m + 1) t +
      besselJ (m + 1) t / (2 * Real.sqrt t)) _ x at hsum
  convert hsum using 1
  have hode := bessel_ode_succ m x
  have hode_x2 : besselJSuccDeriv2 m x =
      (-x * besselJDeriv (m + 1) x - (x ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2) * besselJ (m + 1) x) /
        x ^ 2 := by
    rw [eq_div_iff (pow_pos hx 2).ne']
    linarith [hode]
  rw [hode_x2]
  have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h4x : (2 * Real.sqrt x) ^ 2 = 4 * x := by
    rw [mul_pow, hsq2]; ring
  rw [h4x]
  field_simp [hx.ne', hsq_pos.ne']
  rw [hsq2]
  ring

/-- General regularized Lyapunov energy monotonicity for the inhomogeneous Hill equation
`δ''(x) + (1 - μ / x²) δ(x) = -R(x)` on `[16, ∞)` when `0 ≤ μ ≤ 4` and `|R(x)| ≤ R_max / x⁷`. -/
private theorem inhomogeneous_hill_lyapunov_bound
    {δ δ' R : ℝ → ℝ} {mu R_max C eps : ℝ}
    (hmu0 : 0 ≤ mu) (hmu4 : mu ≤ 4)
    (hR_nn : 0 ≤ R_max) (hC_cond : (32 / 31 : ℝ) * R_max ≤ 6 * C)
    (heps : 0 < eps)
    (hd1 : ∀ x : ℝ, 16 ≤ x → HasDerivAt δ (δ' x) x)
    (hd2 : ∀ x : ℝ, 16 ≤ x → HasDerivAt δ' (-(1 - mu / x ^ 2) * δ x - R x) x)
    (hRbnd : ∀ x : ℝ, 16 ≤ x → |R x| ≤ R_max / x ^ 7) :
    ∀ x : ℝ, 16 ≤ x →
      |δ x| ≤
        Real.sqrt ((δ 16) ^ 2 + (δ' 16) ^ 2 / (1 - mu / 256) + eps ^ 2) +
          C / (16 : ℝ) ^ 6 := by
  let q : ℝ → ℝ := fun t => 1 - mu / t ^ 2
  let S : ℝ → ℝ := fun t => (δ t) ^ 2 + (δ' t) ^ 2 / q t + eps ^ 2
  let G : ℝ → ℝ := fun t => Real.sqrt (S t) + C / t ^ 6
  have hq_lb : ∀ t : ℝ, 16 ≤ t → (31 / 32 : ℝ) ^ 2 ≤ q t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht
    have hmu_div : mu / t ^ 2 ≤ 4 / 256 := by
      have ht2 : (256 : ℝ) ≤ t ^ 2 := by nlinarith
      calc mu / t ^ 2 ≤ 4 / t ^ 2 := div_le_div_of_nonneg_right hmu4 (sq_nonneg t)
        _ ≤ 4 / 256 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht2
    dsimp only [q]
    linarith [show (31 / 32 : ℝ) ^ 2 = 961 / 1024 by norm_num]
  have hS_pos : ∀ t : ℝ, 16 ≤ t → 0 < S t := by
    intro t ht
    have hq_pos : 0 < q t := lt_of_lt_of_le (by norm_num) (hq_lb t ht)
    dsimp only [S]
    positivity
  have hG_deriv : ∀ t : ℝ, 16 ≤ t →
      ∃ g' : ℝ, HasDerivAt G g' t ∧ g' ≤ 0 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht
    have hq_pos : 0 < q t := lt_of_lt_of_le (by norm_num) (hq_lb t ht)
    have hSt_pos : 0 < S t := hS_pos t ht
    have hq_deriv : HasDerivAt q (2 * mu / t ^ 3) t := by
      have h1 := (hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_const t mu).div (hasDerivAt_pow 2 t) (pow_pos ht_pos 2).ne')
      have hfn_q : ((fun _ : ℝ => (1 : ℝ)) - ((fun _ : ℝ => mu) / fun z : ℝ => z ^ 2)) = q := by
        ext z; rfl
      rw [hfn_q] at h1
      convert h1 using 1
      push_cast; field_simp [ht_pos.ne']; ring
    have hd_sq : HasDerivAt (fun z => (δ z) ^ 2) (2 * δ t * δ' t) t := by
      simpa using (hd1 t ht).fun_pow 2
    have hdp_sq : HasDerivAt (fun z => (δ' z) ^ 2)
        (2 * δ' t * (-q t * δ t - R t)) t := by
      simpa [q] using (hd2 t ht).fun_pow 2
    have hquot := hdp_sq.div hq_deriv hq_pos.ne'
    have hS_d : HasDerivAt S
        (2 * δ t * δ' t +
          (2 * δ' t * (-q t * δ t - R t) * q t - (δ' t) ^ 2 * (2 * mu / t ^ 3)) / (q t) ^ 2) t := by
      simpa [S] using (hd_sq.add hquot).add_const (eps ^ 2)
    have hsqrt_S := (Real.hasDerivAt_sqrt hSt_pos.ne').comp t hS_d
    have htail_d : HasDerivAt (fun z : ℝ => C / z ^ 6) (-6 * C / t ^ 7) t := by
      have hraw := (hasDerivAt_const t C).div (hasDerivAt_pow 6 t) (pow_pos ht_pos 6).ne'
      have hfn_c : ((fun _ : ℝ => C) / fun z : ℝ => z ^ 6) = (fun z : ℝ => C / z ^ 6) := by
        ext z; rfl
      rw [hfn_c] at hraw
      convert hraw using 1
      push_cast; field_simp [ht_pos.ne']; ring
    have hG_d : HasDerivAt G
        ((1 / (2 * Real.sqrt (S t))) *
          (2 * δ t * δ' t +
            (2 * δ' t * (-q t * δ t - R t) * q t - (δ' t) ^ 2 * (2 * mu / t ^ 3)) / (q t) ^ 2) +
          (-6 * C / t ^ 7)) t := hsqrt_S.add htail_d
    refine ⟨_, hG_d, ?_⟩
    have hsimp_S' :
        2 * δ t * δ' t +
          (2 * δ' t * (-q t * δ t - R t) * q t - (δ' t) ^ 2 * (2 * mu / t ^ 3)) / (q t) ^ 2 =
        -2 * δ' t * R t / q t - (2 * mu / t ^ 3) * (δ' t) ^ 2 / (q t) ^ 2 := by
      field_simp [hq_pos.ne']; ring
    rw [hsimp_S']
    have hquad_nn : 0 ≤ (2 * mu / t ^ 3) * (δ' t) ^ 2 / (q t) ^ 2 := by positivity
    have hnum_ub : -2 * δ' t * R t / q t - (2 * mu / t ^ 3) * (δ' t) ^ 2 / (q t) ^ 2 ≤
        2 * |δ' t| * |R t| / q t := by
      have habs_prod : -2 * δ' t * R t ≤ 2 * |δ' t| * |R t| := by
        have h1 : -(δ' t * R t) ≤ |δ' t * R t| := neg_le_abs _
        rw [abs_mul] at h1; linarith
      have hdiv_le : -2 * δ' t * R t / q t ≤ 2 * |δ' t| * |R t| / q t :=
        div_le_div_of_nonneg_right habs_prod hq_pos.le
      linarith
    have hdp_le : |δ' t| ≤ Real.sqrt (q t) * Real.sqrt (S t) := by
      have hsq_le : (δ' t) ^ 2 / q t ≤ S t := by
        dsimp only [S]; linarith [sq_nonneg (δ t), sq_nonneg eps]
      have h1 : |δ' t| ^ 2 ≤ (Real.sqrt (q t) * Real.sqrt (S t)) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt hq_pos.le, Real.sq_sqrt hSt_pos.le, mul_comm (q t)]
        exact (div_le_iff₀ hq_pos).mp hsq_le
      have hprod_nn : 0 ≤ Real.sqrt (q t) * Real.sqrt (S t) := by positivity
      nlinarith [sq_nonneg (Real.sqrt (q t) * Real.sqrt (S t) - |δ' t|), hprod_nn, abs_nonneg (δ' t)]
    have hsqrt_q_lb : (31 / 32 : ℝ) ≤ Real.sqrt (q t) := by
      have := Real.sqrt_le_sqrt (hq_lb t ht)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hstep1 : (1 / (2 * Real.sqrt (S t))) *
        (-2 * δ' t * R t / q t - (2 * mu / t ^ 3) * (δ' t) ^ 2 / (q t) ^ 2) ≤
        |R t| / Real.sqrt (q t) := by
      calc (1 / (2 * Real.sqrt (S t))) *
            (-2 * δ' t * R t / q t - (2 * mu / t ^ 3) * (δ' t) ^ 2 / (q t) ^ 2)
        _ ≤ (1 / (2 * Real.sqrt (S t))) * (2 * |δ' t| * |R t| / q t) :=
            mul_le_mul_of_nonneg_left hnum_ub (by positivity)
        _ ≤ (1 / (2 * Real.sqrt (S t))) *
              (2 * (Real.sqrt (q t) * Real.sqrt (S t)) * |R t| / q t) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine div_le_div_of_nonneg_right ?_ hq_pos.le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdp_le zero_le_two) (abs_nonneg _)
        _ = |R t| / Real.sqrt (q t) := by
            have hsqS : Real.sqrt (S t) ≠ 0 := (Real.sqrt_pos.mpr hSt_pos).ne'
            have hsqQ : Real.sqrt (q t) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
            field_simp [hsqS, hsqQ, hq_pos.ne']
            rw [Real.sq_sqrt hq_pos.le]; ring
    have hstep2 : |R t| / Real.sqrt (q t) ≤ 6 * C / t ^ 7 := by
      calc |R t| / Real.sqrt (q t)
        _ ≤ |R t| / (31 / 32 : ℝ) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hsqrt_q_lb
        _ = (32 / 31 : ℝ) * |R t| := by ring
        _ ≤ (32 / 31 : ℝ) * (R_max / t ^ 7) :=
            mul_le_mul_of_nonneg_left (hRbnd t ht) (by norm_num)
        _ = ((32 / 31 : ℝ) * R_max) / t ^ 7 := by ring
        _ ≤ 6 * C / t ^ 7 := div_le_div_of_nonneg_right hC_cond (pow_pos ht_pos 7).le
    have hneg6 : -6 * C / t ^ 7 = -(6 * C / t ^ 7) := by ring
    linarith
  have hcont : ContinuousOn G (Set.Ici 16) := fun t ht => by
    obtain ⟨_, hd, _⟩ := hG_deriv t ht
    exact hd.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ G (interior (Set.Ici 16)) := fun t ht => by
    obtain ⟨_, hd, _⟩ := hG_deriv t (interior_subset ht)
    exact hd.differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn G (Set.Ici 16) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 16) hcont hdiff ?_
    intro t ht
    obtain ⟨g', hd, hg'⟩ := hG_deriv t (interior_subset ht)
    rwa [hd.deriv]
  intro x hx
  have hGx_le : G x ≤ G 16 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hC_nn : 0 ≤ C := by linarith [mul_nonneg (show (0 : ℝ) ≤ 32 / 31 by norm_num) hR_nn]
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hhq_pos : 0 < q x := lt_of_lt_of_le (by norm_num) (hq_lb x hx)
  have habs_le_G : |δ x| ≤ G x := by
    have h1 : |δ x| ≤ Real.sqrt (S x) := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [S]
      have : 0 ≤ (δ' x) ^ 2 / q x + eps ^ 2 := by positivity
      linarith
    have h2 : 0 ≤ C / x ^ 6 := div_nonneg hC_nn (pow_pos hx_pos 6).le
    dsimp only [G]; linarith
  have hG16_eq : G 16 =
      Real.sqrt ((δ 16) ^ 2 + (δ' 16) ^ 2 / (1 - mu / 256) + eps ^ 2) +
        C / (16 : ℝ) ^ 6 := by
    dsimp only [G, S, q]; norm_num
  exact habs_le_G.trans (hGx_le.trans_eq hG16_eq)

/-! ### Derivatives and Exact ODE Residuals of `hankelH1` and `hankelH2` -/

private def hankelP1Deriv (x : ℝ) : ℝ :=
  -15 / (64 * x ^ 3) + 4725 / (8192 * x ^ 5)

private def hankelQ1Deriv (x : ℝ) : ℝ :=
  -3 / (8 * x ^ 2) + 315 / (1024 * x ^ 4) - 363825 / (262144 * x ^ 6)

private def hankelH1Deriv (x : ℝ) : ℝ :=
  hankelAmp *
    (((-hankelP1Deriv x + hankelQ1Deriv x + hankelP1 x + hankelQ1 x) * Real.cos x) +
     ((hankelP1Deriv x + hankelQ1Deriv x + hankelP1 x - hankelQ1 x) * Real.sin x))

private def hankelR1 (x : ℝ) : ℝ :=
  hankelAmp * (8513505 / 1048576) * (Real.cos x + Real.sin x) / x ^ 7

private lemma hasDerivAt_const_div_const_mul_pow (c a : ℝ) (k : ℕ) {x : ℝ} (ha : a ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => c / (a * t ^ k)) (-(c * (k : ℝ)) / (a * x ^ (k + 1))) x := by
  have hden : HasDerivAt (fun t : ℝ => a * t ^ k) (a * ((k : ℝ) * x ^ (k - 1))) x := by
    have r := (hasDerivAt_pow k x).const_mul a
    have hfn : (fun y => a * (fun t : ℝ => t ^ k) y) = (fun t : ℝ => a * t ^ k) := rfl
    rwa [hfn] at r
  have hraw := (hasDerivAt_const x c).div hden (mul_ne_zero ha (pow_ne_zero k hx))
  have hfn : ((fun _ : ℝ => c) / fun t : ℝ => a * t ^ k) = (fun t : ℝ => c / (a * t ^ k)) := by
    ext t; rfl
  rw [hfn] at hraw
  convert hraw using 1
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [pow_succ x (m + 1), pow_succ x m]
    push_cast; field_simp [ha, hx]; ring

private theorem hasDerivAt_hankelP1 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt hankelP1 (hankelP1Deriv x) x := by
  have h2 := hasDerivAt_const_div_const_mul_pow 15 128 2 (by norm_num) hx
  have h4 := hasDerivAt_const_div_const_mul_pow 4725 32768 4 (by norm_num) hx
  have h := ((hasDerivAt_const x (1 : ℝ)).add h2).sub h4
  have hfn : (((fun _ : ℝ => (1 : ℝ)) + fun t => 15 / (128 * t ^ 2)) -
      fun t => 4725 / (32768 * t ^ 4)) = hankelP1 := by ext t; rfl
  rw [hfn] at h
  convert h using 1
  unfold hankelP1Deriv; push_cast; field_simp [hx]; ring

private theorem hasDerivAt_hankelQ1 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt hankelQ1 (hankelQ1Deriv x) x := by
  have h1 := hasDerivAt_const_div_const_mul_pow 3 8 1 (by norm_num) hx
  have h3 := hasDerivAt_const_div_const_mul_pow 105 1024 3 (by norm_num) hx
  have h5 := hasDerivAt_const_div_const_mul_pow 72765 262144 5 (by norm_num) hx
  have h := (h1.sub h3).add h5
  have hfn : (((fun t : ℝ => 3 / (8 * t ^ 1)) - fun t => 105 / (1024 * t ^ 3)) +
      fun t => 72765 / (262144 * t ^ 5)) = hankelQ1 := by
    ext t; simp [hankelQ1]
  rw [hfn] at h
  convert h using 1
  unfold hankelQ1Deriv; push_cast; field_simp [hx]; ring

private theorem hasDerivAt_hankelH1 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt hankelH1 (hankelH1Deriv x) x := by
  have hp := hasDerivAt_hankelP1 hx
  have hq := hasDerivAt_hankelQ1 hx
  have hu := (hp.neg.add hq).mul (Real.hasDerivAt_cos x)
  have hv := (hp.add hq).mul (Real.hasDerivAt_sin x)
  have h := (hu.add hv).const_mul hankelAmp
  have hfn : (fun y => hankelAmp * (((-hankelP1 + hankelQ1) * Real.cos +
      (hankelP1 + hankelQ1) * Real.sin) y)) = hankelH1 := by
    ext t; simp [hankelH1]
  rw [hfn] at h
  convert h using 1
  unfold hankelH1Deriv
  simp only [Pi.add_apply, Pi.neg_apply]
  ring

private theorem hasDerivAt_hankelH1Deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt hankelH1Deriv (-(1 - (3 / 4 : ℝ) / x ^ 2) * hankelH1 x + hankelR1 x) x := by
  have hp := hasDerivAt_hankelP1 hx
  have hq := hasDerivAt_hankelQ1 hx
  have d1_3 := hasDerivAt_const_div_const_mul_pow (-15) 64 3 (by norm_num) hx
  have d1_5 := hasDerivAt_const_div_const_mul_pow 4725 8192 5 (by norm_num) hx
  have hpd := d1_3.add d1_5
  have hpd_fn : ((fun t : ℝ => -15 / (64 * t ^ 3)) + fun t => 4725 / (8192 * t ^ 5)) =
      hankelP1Deriv := by ext t; rfl
  rw [hpd_fn] at hpd
  have q1_2 := hasDerivAt_const_div_const_mul_pow (-3) 8 2 (by norm_num) hx
  have q1_4 := hasDerivAt_const_div_const_mul_pow 315 1024 4 (by norm_num) hx
  have q1_6 := hasDerivAt_const_div_const_mul_pow 363825 262144 6 (by norm_num) hx
  have hqd := (q1_2.add q1_4).sub q1_6
  have hqd_fn : (((fun t : ℝ => -3 / (8 * t ^ 2)) + fun t => 315 / (1024 * t ^ 4)) -
      fun t => 363825 / (262144 * t ^ 6)) = hankelQ1Deriv := by ext t; rfl
  rw [hqd_fn] at hqd
  have hc_coeff := ((hpd.neg.add hqd).add hp).add hq
  have hs_coeff := ((hpd.add hqd).add hp).sub hq
  have hfull := ((hc_coeff.mul (Real.hasDerivAt_cos x)).add
    (hs_coeff.mul (Real.hasDerivAt_sin x))).const_mul hankelAmp
  have hfn : (fun y => hankelAmp *
      ((((-hankelP1Deriv + hankelQ1Deriv + hankelP1 + hankelQ1) * Real.cos) +
        ((hankelP1Deriv + hankelQ1Deriv + hankelP1 - hankelQ1) * Real.sin)) y)) =
      hankelH1Deriv := by
    ext t; simp [hankelH1Deriv]
  rw [hfn] at hfull
  convert hfull using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  unfold hankelH1 hankelR1 hankelP1 hankelQ1 hankelP1Deriv hankelQ1Deriv
  push_cast; field_simp [hx]; ring

private def hankelP2Deriv (x : ℝ) : ℝ :=
  105 / (64 * x ^ 3) - 10395 / (8192 * x ^ 5)

private def hankelQ2Deriv (x : ℝ) : ℝ :=
  -15 / (8 * x ^ 2) - 945 / (1024 * x ^ 4) + 675675 / (262144 * x ^ 6)

private def hankelH2Deriv (x : ℝ) : ℝ :=
  hankelAmp *
    (((-hankelP2Deriv x - hankelQ2Deriv x - hankelP2 x + hankelQ2 x) * Real.cos x) +
     ((-hankelP2Deriv x + hankelQ2Deriv x + hankelP2 x + hankelQ2 x) * Real.sin x))

private def hankelR2 (x : ℝ) : ℝ :=
  hankelAmp * (14189175 / 1048576) * (Real.cos x - Real.sin x) / x ^ 7

private theorem hasDerivAt_hankelP2 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt hankelP2 (hankelP2Deriv x) x := by
  have h2 := hasDerivAt_const_div_const_mul_pow 105 128 2 (by norm_num) hx
  have h4 := hasDerivAt_const_div_const_mul_pow 10395 32768 4 (by norm_num) hx
  have h := ((hasDerivAt_const x (1 : ℝ)).sub h2).add h4
  have hfn : (((fun _ : ℝ => (1 : ℝ)) - fun t => 105 / (128 * t ^ 2)) +
      fun t => 10395 / (32768 * t ^ 4)) = hankelP2 := by ext t; rfl
  rw [hfn] at h
  convert h using 1
  unfold hankelP2Deriv; push_cast; field_simp [hx]; ring

private theorem hasDerivAt_hankelQ2 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt hankelQ2 (hankelQ2Deriv x) x := by
  have h1 := hasDerivAt_const_div_const_mul_pow 15 8 1 (by norm_num) hx
  have h3 := hasDerivAt_const_div_const_mul_pow 315 1024 3 (by norm_num) hx
  have h5 := hasDerivAt_const_div_const_mul_pow 135135 262144 5 (by norm_num) hx
  have h := (h1.add h3).sub h5
  have hfn : (((fun t : ℝ => 15 / (8 * t ^ 1)) + fun t => 315 / (1024 * t ^ 3)) -
      fun t => 135135 / (262144 * t ^ 5)) = hankelQ2 := by
    ext t; simp [hankelQ2]
  rw [hfn] at h
  convert h using 1
  unfold hankelQ2Deriv; push_cast; field_simp [hx]; ring

private theorem hasDerivAt_hankelH2 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt hankelH2 (hankelH2Deriv x) x := by
  have hp := hasDerivAt_hankelP2 hx
  have hq := hasDerivAt_hankelQ2 hx
  have hu := (hp.neg.sub hq).mul (Real.hasDerivAt_cos x)
  have hv := (hp.neg.add hq).mul (Real.hasDerivAt_sin x)
  have h := (hu.add hv).const_mul hankelAmp
  have hfn : (fun y => hankelAmp * (((-hankelP2 - hankelQ2) * Real.cos +
      (-hankelP2 + hankelQ2) * Real.sin) y)) = hankelH2 := by
    ext t; simp [hankelH2]
  rw [hfn] at h
  convert h using 1
  unfold hankelH2Deriv
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

private theorem hasDerivAt_hankelH2Deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt hankelH2Deriv (-(1 - (15 / 4 : ℝ) / x ^ 2) * hankelH2 x + hankelR2 x) x := by
  have hp := hasDerivAt_hankelP2 hx
  have hq := hasDerivAt_hankelQ2 hx
  have d2_3 := hasDerivAt_const_div_const_mul_pow 105 64 3 (by norm_num) hx
  have d2_5 := hasDerivAt_const_div_const_mul_pow 10395 8192 5 (by norm_num) hx
  have hpd := d2_3.sub d2_5
  have hpd_fn : ((fun t : ℝ => 105 / (64 * t ^ 3)) - fun t => 10395 / (8192 * t ^ 5)) =
      hankelP2Deriv := by ext t; rfl
  rw [hpd_fn] at hpd
  have q2_2 := hasDerivAt_const_div_const_mul_pow (-15) 8 2 (by norm_num) hx
  have q2_4 := hasDerivAt_const_div_const_mul_pow 945 1024 4 (by norm_num) hx
  have q2_6 := hasDerivAt_const_div_const_mul_pow 675675 262144 6 (by norm_num) hx
  have hqd := (q2_2.sub q2_4).add q2_6
  have hqd_fn : (((fun t : ℝ => -15 / (8 * t ^ 2)) - fun t => 945 / (1024 * t ^ 4)) +
      fun t => 675675 / (262144 * t ^ 6)) = hankelQ2Deriv := by ext t; rfl
  rw [hqd_fn] at hqd
  have hc_coeff := ((hpd.neg.sub hqd).sub hp).add hq
  have hs_coeff := ((hpd.neg.add hqd).add hp).add hq
  have hfull := ((hc_coeff.mul (Real.hasDerivAt_cos x)).add
    (hs_coeff.mul (Real.hasDerivAt_sin x))).const_mul hankelAmp
  have hfn : (fun y => hankelAmp *
      ((((-hankelP2Deriv - hankelQ2Deriv - hankelP2 + hankelQ2) * Real.cos) +
        ((-hankelP2Deriv + hankelQ2Deriv + hankelP2 + hankelQ2) * Real.sin)) y)) =
      hankelH2Deriv := by
    ext t; simp [hankelH2Deriv]
  rw [hfn] at hfull
  convert hfull using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  unfold hankelH2 hankelR2 hankelP2 hankelQ2 hankelP2Deriv hankelQ2Deriv
  push_cast; field_simp [hx]; ring

private lemma abs_cos_add_sin_le (x : ℝ) : |Real.cos x + Real.sin x| ≤ 3 / 2 := by
  have hsq : (Real.cos x + Real.sin x) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq x
    have h2 : 0 ≤ (Real.cos x - Real.sin x) ^ 2 := sq_nonneg _
    nlinarith
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (Real.cos x + Real.sin x)]

private lemma abs_cos_sub_sin_le (x : ℝ) : |Real.cos x - Real.sin x| ≤ 3 / 2 := by
  have hsq : (Real.cos x - Real.sin x) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq x
    have h2 : 0 ≤ (Real.cos x + Real.sin x) ^ 2 := sq_nonneg _
    nlinarith
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (Real.cos x - Real.sin x)]

private lemma abs_hankelR1_le {x : ℝ} (hx : 0 < x) : |hankelR1 x| ≤ 7 / x ^ 7 := by
  unfold hankelR1 hankelAmp
  rw [abs_div, abs_mul, abs_of_pos (pow_pos hx 7)]
  have h1 : |(158805249889499 / 281474976710656 : ℝ) * (8513505 / 1048576)| *
      |Real.cos x + Real.sin x| ≤ 7 := by
    have hcs := abs_cos_add_sin_le x
    rw [abs_of_nonneg (by norm_num)]
    linarith
  exact div_le_div_of_nonneg_right h1 (pow_pos hx 7).le

private lemma abs_hankelR2_le {x : ℝ} (hx : 0 < x) : |hankelR2 x| ≤ 12 / x ^ 7 := by
  unfold hankelR2 hankelAmp
  rw [abs_div, abs_mul, abs_of_pos (pow_pos hx 7)]
  have h1 : |(158805249889499 / 281474976710656 : ℝ) * (14189175 / 1048576)| *
      |Real.cos x - Real.sin x| ≤ 12 := by
    have hcs := abs_cos_sub_sin_le x
    rw [abs_of_nonneg (by norm_num)]
    linarith
  exact div_le_div_of_nonneg_right h1 (pow_pos hx 7).le

/-! ### Certified Matching of `J₀(16)`, `Ω₄(16)`, `cos 16`, `sin 16` at `x = 16` -/

private lemma ratJ0_at_16_lo : (-174899073699 / 1000000000000 : ℚ) ≤ ratJ0Series 29 64 := by
  decide +kernel
private lemma ratJ0_at_16_hi : ratJ0Series 29 64 ≤ (-174899073697 / 1000000000000 : ℚ) := by
  decide +kernel
private lemma ratOmega4_at_16_lo : (11299646966 / 1000000000000 : ℚ) ≤ ratOmega4Series 29 64 := by
  decide +kernel
private lemma ratOmega4_at_16_hi : ratOmega4Series 29 64 ≤ (11299646968 / 1000000000000 : ℚ) := by
  decide +kernel
private lemma ratJ0_rem29_nat :
    1000000000000 * 64 ^ 29 ≤ 307 * (Nat.factorial 29) ^ 2 := by
  decide +kernel
private lemma ratOmega4_rem29_nat :
    1000000000000 * 64 ^ 29 ≤ 11 * (Nat.factorial 29 * Nat.factorial 30) := by
  decide +kernel

private lemma bessel_values_at_16 :
    |besselJ 0 16 - (-174899073698 / 1000000000000)| ≤ 308 / 1000000000000 ∧
    |omega4 16 - (11299646967 / 1000000000000)| ≤ 12 / 1000000000000 := by
  have hz16 : ((64 : ℚ) : ℝ) = (16 : ℝ) ^ 2 / 4 := by norm_num
  have hj0_rat : |besselJ0Series 29 16 - (-174899073698 / 1000000000000)| ≤
      1 / 1000000000000 := by
    rw [← ratJ0Series_cast 29 64 hz16, abs_le]
    have h1 : ((-174899073699 / 1000000000000 : ℚ) : ℝ) ≤ ((ratJ0Series 29 64 : ℚ) : ℝ) := by
      exact_mod_cast ratJ0_at_16_lo
    have h2 : ((ratJ0Series 29 64 : ℚ) : ℝ) ≤ ((-174899073697 / 1000000000000 : ℚ) : ℝ) := by
      exact_mod_cast ratJ0_at_16_hi
    push_cast at h1 h2; constructor <;> linarith
  have hom_rat : |omega4Series 29 16 - (11299646967 / 1000000000000)| ≤
      1 / 1000000000000 := by
    rw [← ratOmega4Series_cast 29 64 hz16, abs_le]
    have h1 : ((11299646966 / 1000000000000 : ℚ) : ℝ) ≤ ((ratOmega4Series 29 64 : ℚ) : ℝ) := by
      exact_mod_cast ratOmega4_at_16_lo
    have h2 : ((ratOmega4Series 29 64 : ℚ) : ℝ) ≤ ((11299646968 / 1000000000000 : ℚ) : ℝ) := by
      exact_mod_cast ratOmega4_at_16_hi
    push_cast at h1 h2; constructor <;> linarith
  have hj0_rem : |besselJ 0 16 - besselJ0Series 29 16| ≤ 307 / 1000000000000 := by
    refine (abs_besselJ_zero_sub_series_le 29 16).trans ?_
    have hpos : (0 : ℝ) < (Nat.factorial 29 : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num), show (16 : ℝ) ^ 2 / 4 = 64 by norm_num]
    have hn : ((1000000000000 * 64 ^ 29 : ℕ) : ℝ) ≤ ((307 * (Nat.factorial 29) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast ratJ0_rem29_nat
    push_cast at hn; linarith
  have hom_rem : |omega4 16 - omega4Series 29 16| ≤ 11 / 1000000000000 := by
    refine (abs_omega4_sub_series_le 29 16).trans ?_
    have hpos : (0 : ℝ) < (Nat.factorial 29 : ℝ) * (Nat.factorial 30 : ℝ) := by positivity
    rw [show (29 + 1 : ℕ) = 30 from rfl, div_le_div_iff₀ hpos (by norm_num),
        show (16 : ℝ) ^ 2 / 4 = 64 by norm_num]
    have hn : ((1000000000000 * 64 ^ 29 : ℕ) : ℝ) ≤
        ((11 * (Nat.factorial 29 * Nat.factorial 30) : ℕ) : ℝ) := by
      exact_mod_cast ratOmega4_rem29_nat
    push_cast at hn; linarith
  constructor
  · calc |besselJ 0 16 - (-174899073698 / 1000000000000)|
      _ = |(besselJ 0 16 - besselJ0Series 29 16) +
            (besselJ0Series 29 16 - (-174899073698 / 1000000000000))| := by ring_nf
      _ ≤ |besselJ 0 16 - besselJ0Series 29 16| +
            |besselJ0Series 29 16 - (-174899073698 / 1000000000000)| := abs_add_le _ _
      _ ≤ 307 / 1000000000000 + 1 / 1000000000000 := add_le_add hj0_rem hj0_rat
      _ = 308 / 1000000000000 := by norm_num
  · calc |omega4 16 - (11299646967 / 1000000000000)|
      _ = |(omega4 16 - omega4Series 29 16) +
            (omega4Series 29 16 - (11299646967 / 1000000000000))| := by ring_nf
      _ ≤ |omega4 16 - omega4Series 29 16| +
            |omega4Series 29 16 - (11299646967 / 1000000000000)| := abs_add_le _ _
      _ ≤ 11 / 1000000000000 + 1 / 1000000000000 := add_le_add hom_rem hom_rat
      _ = 12 / 1000000000000 := by norm_num

private lemma cos_sin_values_at_16 :
    |Real.cos 16 - (-957659480323 / 1000000000000)| ≤ 5 / 1000000000000 ∧
    |Real.sin 16 - (-287903316665 / 1000000000000)| ≤ 5 / 1000000000000 := by
  let u : ℝ := 16 - 5 * Real.pi
  let u0 : ℝ := 292036732051034 / 1000000000000000
  have h16_eq : (16 : ℝ) = u + ((10 : ℕ) : ℝ) * (Real.pi / 2) := by
    dsimp [u]; ring
  obtain ⟨hsin_shift, hcos_shift⟩ := sin_add_nat_mul_pi_div_two 10 u
  have hsin16 : Real.sin 16 = -Real.sin u := by
    rw [h16_eq, hsin_shift]; simp [sinSeq]
  have hcos16 : Real.cos 16 = -Real.cos u := by
    rw [h16_eq, hcos_shift]; simp [sinSeq]
  have hu_diff : |u - u0| ≤ 1 / 1000000000000000 := by
    have hgt := Real.pi_gt_d20
    have hlt := Real.pi_lt_d20
    rw [abs_le]
    dsimp [u, u0]
    constructor <;> linarith
  have hu0_nn : 0 ≤ u0 := by dsimp [u0]; norm_num
  have hcos_lip : |Real.cos u - Real.cos u0| ≤ 1 / 1000000000000000 := by
    have h := abs_taylorRem_le 1 (f := fun k => sinSeq (k + 1))
      (fun k y => hasDerivAt_sinSeq (k + 1) y) (x₀ := u0) (v := u - u0) (M := 1)
      zero_le_one (fun y _ => abs_sinSeq_le_one 2 y)
    have h1 : |Real.cos u - Real.cos u0| ≤ |u - u0| := by simpa [taylorRem, sinSeq] using h
    exact h1.trans hu_diff
  have hsin_lip : |Real.sin u - Real.sin u0| ≤ 1 / 1000000000000000 := by
    have h := abs_taylorRem_le 1 hasDerivAt_sinSeq
      (x₀ := u0) (v := u - u0) (M := 1)
      zero_le_one (fun y _ => abs_sinSeq_le_one 1 y)
    have h1 : |Real.sin u - Real.sin u0| ≤ |u - u0| := by simpa [taylorRem, sinSeq] using h
    exact h1.trans hu_diff
  have hcos_p : |Real.cos u0 - cosPoly10 u0| ≤ 1 / 100000000000000 :=
    (abs_cos_sub_cosPoly10_le hu0_nn).trans (by dsimp [u0]; norm_num)
  have hsin_p : |Real.sin u0 - sinPoly11 u0| ≤ 1 / 100000000000000 :=
    (abs_sin_sub_sinPoly11_le hu0_nn).trans (by dsimp [u0]; norm_num)
  have hcos_num : |-cosPoly10 u0 - (-957659480323 / 1000000000000)| ≤
      1 / 1000000000000 := by
    dsimp [cosPoly10, u0]; norm_num
  have hsin_num : |-sinPoly11 u0 - (-287903316665 / 1000000000000)| ≤
      1 / 1000000000000 := by
    dsimp [sinPoly11, u0]; norm_num
  constructor
  · rw [hcos16]
    have hrew : -Real.cos u - (-957659480323 / 1000000000000) =
        -(Real.cos u - Real.cos u0) - (Real.cos u0 - cosPoly10 u0) +
          (-cosPoly10 u0 - (-957659480323 / 1000000000000)) := by ring
    rw [hrew]
    calc |-(Real.cos u - Real.cos u0) - (Real.cos u0 - cosPoly10 u0) +
            (-cosPoly10 u0 - (-957659480323 / 1000000000000))|
      _ ≤ |-(Real.cos u - Real.cos u0) - (Real.cos u0 - cosPoly10 u0)| +
            |-cosPoly10 u0 - (-957659480323 / 1000000000000)| := abs_add_le _ _
      _ ≤ |Real.cos u - Real.cos u0| + |Real.cos u0 - cosPoly10 u0| +
            |-cosPoly10 u0 - (-957659480323 / 1000000000000)| := by
          refine add_le_add ?_ le_rfl
          calc |-(Real.cos u - Real.cos u0) - (Real.cos u0 - cosPoly10 u0)|
            _ ≤ |-(Real.cos u - Real.cos u0)| + |Real.cos u0 - cosPoly10 u0| := abs_sub _ _
            _ = |Real.cos u - Real.cos u0| + |Real.cos u0 - cosPoly10 u0| := by rw [abs_neg]
      _ ≤ 5 / 1000000000000 := by linarith [hcos_lip, hcos_p, hcos_num]
  · rw [hsin16]
    have hrew : -Real.sin u - (-287903316665 / 1000000000000) =
        -(Real.sin u - Real.sin u0) - (Real.sin u0 - sinPoly11 u0) +
          (-sinPoly11 u0 - (-287903316665 / 1000000000000)) := by ring
    rw [hrew]
    calc |-(Real.sin u - Real.sin u0) - (Real.sin u0 - sinPoly11 u0) +
            (-sinPoly11 u0 - (-287903316665 / 1000000000000))|
      _ ≤ |-(Real.sin u - Real.sin u0) - (Real.sin u0 - sinPoly11 u0)| +
            |-sinPoly11 u0 - (-287903316665 / 1000000000000)| := abs_add_le _ _
      _ ≤ |Real.sin u - Real.sin u0| + |Real.sin u0 - sinPoly11 u0| +
            |-sinPoly11 u0 - (-287903316665 / 1000000000000)| := by
          refine add_le_add ?_ le_rfl
          calc |-(Real.sin u - Real.sin u0) - (Real.sin u0 - sinPoly11 u0)|
            _ ≤ |-(Real.sin u - Real.sin u0)| + |Real.sin u0 - sinPoly11 u0| := abs_sub _ _
            _ = |Real.sin u - Real.sin u0| + |Real.sin u0 - sinPoly11 u0| := by rw [abs_neg]
      _ ≤ 5 / 1000000000000 := by linarith [hsin_lip, hsin_p, hsin_num]

/-- **Hankel `M = 3` WKB Bound for `J₁` on `[16, ∞)`**:
`|√x J₁(x) - hankelH1 x| ≤ 3 / 20000000` (`1.5 × 10⁻⁷`). -/
theorem abs_sqrt_mul_besselJ_one_sub_hankelH1_le {x : ℝ} (hx : 16 ≤ x) :
    |Real.sqrt x * besselJ 1 x - hankelH1 x| ≤ 3 / 20000000 := by
  let δ : ℝ → ℝ := fun t => sqrtMulBesselJ 0 t - hankelH1 t
  let δ' : ℝ → ℝ := fun t => sqrtMulBesselJDeriv 0 t - hankelH1Deriv t
  have hlyap := inhomogeneous_hill_lyapunov_bound
    (δ := δ) (δ' := δ') (R := hankelR1)
    (mu := 3 / 4) (R_max := 7) (C := 3 / 2) (eps := 1 / 100000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => (hasDerivAt_sqrtMulBesselJ 0 (lt_of_lt_of_le (by norm_num) ht)).sub
      (hasDerivAt_hankelH1 (lt_of_lt_of_le (by norm_num) ht).ne'))
    (fun t ht => by
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht
      have h1 := (hasDerivAt_sqrtMulBesselJDeriv 0 ht_pos).sub
        (hasDerivAt_hankelH1Deriv ht_pos.ne')
      convert h1 using 1; dsimp [δ]; ring)
    (fun t ht => abs_hankelR1_le (lt_of_lt_of_le (by norm_num) ht))
    x hx
  refine hlyap.trans ?_
  obtain ⟨hj0, hom⟩ := bessel_values_at_16
  obtain ⟨hcos, hsin⟩ := cos_sin_values_at_16
  rw [abs_le] at hj0 hom hcos hsin
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hj1 : besselJ 1 16 = 8 * omega4 16 := by
    have := mul_omega4_eq_two_besselJ_one 16; linarith
  have hj2 : besselJ 2 16 = omega4 16 - besselJ 0 16 := by
    linarith [omega4_eq_besselJ_zero_add_two 16]
  have hd_abs : |δ 16| ≤ 25 / 1000000000 := by
    dsimp only [δ, sqrtMulBesselJ]
    unfold hankelH1 hankelP1 hankelQ1 hankelAmp
    rw [hsqrt16, hj1, abs_le]
    constructor <;> linarith [hom.1, hom.2, hcos.1, hcos.2, hsin.1, hsin.2]
  have hdp_abs : |δ' 16| ≤ 35 / 1000000000 := by
    dsimp only [δ', sqrtMulBesselJDeriv, besselJDeriv]
    unfold hankelH1Deriv hankelP1 hankelQ1 hankelP1Deriv hankelQ1Deriv hankelAmp
    rw [hsqrt16, hj1, hj2, abs_le]
    constructor <;> linarith [hj0.1, hj0.2, hom.1, hom.2, hcos.1, hcos.2, hsin.1, hsin.2]
  have hd_sq : (δ 16) ^ 2 ≤ (25 / 1000000000 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd_abs 2
  have hdp_sq : (δ' 16) ^ 2 ≤ (35 / 1000000000 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdp_abs 2
  have hrad : (δ 16) ^ 2 + (δ' 16) ^ 2 / (1 - (3 / 4 : ℝ) / 256) +
      (1 / 100000000 : ℝ) ^ 2 ≤ (50 / 1000000000 : ℝ) ^ 2 := by
    have hdiv : (δ' 16) ^ 2 / (1 - (3 / 4 : ℝ) / 256) ≤
        (35 / 1000000000 : ℝ) ^ 2 / (1 - (3 / 4 : ℝ) / 256) :=
      div_le_div_of_nonneg_right hdp_sq (by norm_num)
    linarith
  have hsqrt_le : Real.sqrt ((δ 16) ^ 2 + (δ' 16) ^ 2 / (1 - (3 / 4 : ℝ) / 256) +
      (1 / 100000000 : ℝ) ^ 2) ≤ 50 / 1000000000 := by
    calc Real.sqrt _ ≤ Real.sqrt ((50 / 1000000000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hrad
      _ = 50 / 1000000000 := Real.sqrt_sq (by norm_num)
  linarith [show (50 / 1000000000 : ℝ) + (3 / 2 : ℝ) / (16 : ℝ) ^ 6 ≤ 3 / 20000000 by norm_num]

/-- **Hankel `M = 3` WKB Bound for `Ω₄` on `[16, ∞)`**:
`|Ω₄(x) - 2 * hankelH1 x / (x √x)| ≤ 3 / (10000000 * x * √x)`. -/
theorem abs_omega4_sub_two_hankelH1_div_le {x : ℝ} (hx : 16 ≤ x) :
    |omega4 x - 2 * hankelH1 x / (x * Real.sqrt x)| ≤
      3 / (10000000 * x * Real.sqrt x) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hrew : omega4 x - 2 * hankelH1 x / (x * Real.sqrt x) =
      2 * (Real.sqrt x * besselJ 1 x - hankelH1 x) / (x * Real.sqrt x) := by
    rw [omega4_eq_two_besselJ_one_div hx_pos.ne']
    field_simp [hx_pos.ne', hsq_pos.ne']
  rw [hrew, abs_div, abs_mul, abs_of_pos zero_lt_two,
      abs_of_pos (mul_pos hx_pos hsq_pos)]
  calc 2 * |Real.sqrt x * besselJ 1 x - hankelH1 x| / (x * Real.sqrt x)
    _ ≤ 2 * (3 / 20000000) / (x * Real.sqrt x) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_sqrt_mul_besselJ_one_sub_hankelH1_le hx) zero_le_two)
          (mul_pos hx_pos hsq_pos).le
    _ = 3 / (10000000 * x * Real.sqrt x) := by
        field_simp [hx_pos.ne', hsq_pos.ne']; ring

/-- **Hankel `M = 3` WKB Bound for `J₂` on `[16, ∞)`**:
`|√x J₂(x) - hankelH2 x| ≤ 1 / 5000000` (`2.0 × 10⁻⁷`). -/
theorem abs_sqrt_mul_besselJ_two_sub_hankelH2_le {x : ℝ} (hx : 16 ≤ x) :
    |Real.sqrt x * besselJ 2 x - hankelH2 x| ≤ 1 / 5000000 := by
  let δ : ℝ → ℝ := fun t => sqrtMulBesselJ 1 t - hankelH2 t
  let δ' : ℝ → ℝ := fun t => sqrtMulBesselJDeriv 1 t - hankelH2Deriv t
  have hlyap := inhomogeneous_hill_lyapunov_bound
    (δ := δ) (δ' := δ') (R := hankelR2)
    (mu := 15 / 4) (R_max := 12) (C := 9 / 4) (eps := 1 / 100000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => (hasDerivAt_sqrtMulBesselJ 1 (lt_of_lt_of_le (by norm_num) ht)).sub
      (hasDerivAt_hankelH2 (lt_of_lt_of_le (by norm_num) ht).ne'))
    (fun t ht => by
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht
      have h1 := (hasDerivAt_sqrtMulBesselJDeriv 1 ht_pos).sub
        (hasDerivAt_hankelH2Deriv ht_pos.ne')
      convert h1 using 1; dsimp [δ]; ring)
    (fun t ht => abs_hankelR2_le (lt_of_lt_of_le (by norm_num) ht))
    x hx
  refine hlyap.trans ?_
  obtain ⟨hj0, hom⟩ := bessel_values_at_16
  obtain ⟨hcos, hsin⟩ := cos_sin_values_at_16
  rw [abs_le] at hj0 hom hcos hsin
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hj1 : besselJ 1 16 = 8 * omega4 16 := by
    have := mul_omega4_eq_two_besselJ_one 16; linarith
  have hj2 : besselJ 2 16 = omega4 16 - besselJ 0 16 := by
    linarith [omega4_eq_besselJ_zero_add_two 16]
  have hj3 : besselJ 3 16 = (1 / 4) * besselJ 2 16 - besselJ 1 16 := by
    have hrec1 := mul_besselJ_add_eq 1 16
    push_cast at hrec1; linarith
  have hd_abs : |δ 16| ≤ 45 / 1000000000 := by
    dsimp only [δ, sqrtMulBesselJ]
    unfold hankelH2 hankelP2 hankelQ2 hankelAmp
    rw [hsqrt16, hj2, abs_le]
    constructor <;> linarith [hj0.1, hj0.2, hom.1, hom.2, hcos.1, hcos.2, hsin.1, hsin.2]
  have hdp_abs : |δ' 16| ≤ 20 / 1000000000 := by
    dsimp only [δ', sqrtMulBesselJDeriv, besselJDeriv]
    unfold hankelH2Deriv hankelP2 hankelQ2 hankelP2Deriv hankelQ2Deriv hankelAmp
    rw [hsqrt16, hj3, hj2, hj1, abs_le]
    constructor <;> linarith [hj0.1, hj0.2, hom.1, hom.2, hcos.1, hcos.2, hsin.1, hsin.2]
  have hd_sq : (δ 16) ^ 2 ≤ (45 / 1000000000 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd_abs 2
  have hdp_sq : (δ' 16) ^ 2 ≤ (20 / 1000000000 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdp_abs 2
  have hrad : (δ 16) ^ 2 + (δ' 16) ^ 2 / (1 - (15 / 4 : ℝ) / 256) +
      (1 / 100000000 : ℝ) ^ 2 ≤ (55 / 1000000000 : ℝ) ^ 2 := by
    have hdiv : (δ' 16) ^ 2 / (1 - (15 / 4 : ℝ) / 256) ≤
        (20 / 1000000000 : ℝ) ^ 2 / (1 - (15 / 4 : ℝ) / 256) :=
      div_le_div_of_nonneg_right hdp_sq (by norm_num)
    linarith
  have hsqrt_le : Real.sqrt ((δ 16) ^ 2 + (δ' 16) ^ 2 / (1 - (15 / 4 : ℝ) / 256) +
      (1 / 100000000 : ℝ) ^ 2) ≤ 55 / 1000000000 := by
    calc Real.sqrt _ ≤ Real.sqrt ((55 / 1000000000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hrad
      _ = 55 / 1000000000 := Real.sqrt_sq (by norm_num)
  linarith [show (55 / 1000000000 : ℝ) + (9 / 4 : ℝ) / (16 : ℝ) ^ 6 ≤ 1 / 5000000 by norm_num]

/-- **Hankel `M = 3` WKB Bound for `J₂(x)` on `[16, ∞)`**:
`|J₂(x) - hankelH2 x / √x| ≤ 1 / (5000000 * √x)`. -/
theorem abs_besselJ_two_sub_hankelH2_div_le {x : ℝ} (hx : 16 ≤ x) :
    |besselJ 2 x - hankelH2 x / Real.sqrt x| ≤ 1 / (5000000 * Real.sqrt x) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hrew : besselJ 2 x - hankelH2 x / Real.sqrt x =
      (Real.sqrt x * besselJ 2 x - hankelH2 x) / Real.sqrt x := by
    field_simp [hsq_pos.ne']
  rw [hrew, abs_div, abs_of_pos hsq_pos]
  calc |Real.sqrt x * besselJ 2 x - hankelH2 x| / Real.sqrt x
    _ ≤ (1 / 5000000) / Real.sqrt x :=
        div_le_div_of_nonneg_right (abs_sqrt_mul_besselJ_two_sub_hankelH2_le hx) hsq_pos.le
    _ = 1 / (5000000 * Real.sqrt x) := by
        field_simp [hsq_pos.ne']

end TruthMines.UnitDistanceDensity4D

end
