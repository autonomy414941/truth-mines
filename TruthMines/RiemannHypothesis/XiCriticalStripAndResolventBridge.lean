import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Completed Riemann Xi Strip Localization, Shifted Half-Plane Thresholds, and Pole-Resolvent Bridges

Connects Mathlib's `RiemannHypothesis` (`Mathlib.NumberTheory.LSeries.RiemannZeta`) directly to
the entire completed xi function `riemannXi`, its critical-line rotation `criticalXi`, the
vertically shifted entire family `shiftedRiemannXi`, and the renormalized pole-sector Laplace
resolvent emerging from the November–December 2026 Weil-form and screw-function programs
(`arXiv:2611.13129v1` Andrews–Connes–La Gatta; `arXiv:2606.09096v4` Suzuki).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.RiemannHypothesis

open Complex Filter Topology

/-- The entire completed Riemann xi function
`ξ(s) = (s * (s - 1) * Λ₀(s) + 1) / 2 = s * (s - 1) * Λ(s) / 2`. -/
noncomputable def riemannXi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

/-- The critical-line rotated Riemann xi function `Ξ(z) = ξ(1 / 2 - i z)`. -/
noncomputable def criticalXi (z : ℂ) : ℂ :=
  riemannXi (1 / 2 - I * z)

/-- The vertically shifted entire family `E_δ(z) = ξ(1 / 2 + δ - i z)`. -/
noncomputable def shiftedRiemannXi (δ : ℝ) (z : ℂ) : ℂ :=
  riemannXi (1 / 2 + (δ : ℂ) - I * z)

theorem differentiable_riemannXi : Differentiable ℂ riemannXi := by
  unfold riemannXi
  have hmul : Differentiable ℂ (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s) :=
    (differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
      differentiable_completedZeta₀
  exact (hmul.add (differentiable_const 1)).div_const 2

theorem differentiable_criticalXi : Differentiable ℂ criticalXi := by
  unfold criticalXi
  exact differentiable_riemannXi.comp
    ((differentiable_const (1 / 2 : ℂ)).sub ((differentiable_const I).mul differentiable_id))

theorem differentiable_shiftedRiemannXi (δ : ℝ) : Differentiable ℂ (shiftedRiemannXi δ) := by
  unfold shiftedRiemannXi
  exact differentiable_riemannXi.comp
    ((differentiable_const (1 / 2 + (δ : ℂ))).sub ((differentiable_const I).mul differentiable_id))

@[simp]
theorem riemannXi_zero_val : riemannXi 0 = 1 / 2 := by
  simp [riemannXi]

@[simp]
theorem riemannXi_one_val : riemannXi 1 = 1 / 2 := by
  simp [riemannXi]

theorem riemannXi_zero_ne_zero : riemannXi 0 ≠ 0 := by
  rw [riemannXi_zero_val]
  norm_num

theorem riemannXi_one_ne_zero : riemannXi 1 ≠ 0 := by
  rw [riemannXi_one_val]
  norm_num

/-- Functional equation `ξ(1 - s) = ξ(s)` for the entire completed xi function. -/
theorem riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  unfold riemannXi
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- Evenness `Ξ(-z) = Ξ(z)` of the critical-line xi function. -/
theorem criticalXi_neg (z : ℂ) : criticalXi (-z) = criticalXi z := by
  unfold criticalXi
  have h : (1 / 2 - I * (-z) : ℂ) = 1 - (1 / 2 - I * z) := by ring
  rw [h, riemannXi_one_sub]

/-- Away from `s = 0` and `s = 1`, `riemannXi s` agrees with `s * (s - 1) / 2 * completedRiemannZeta s`. -/
theorem riemannXi_eq_mul_completedRiemannZeta {s : ℂ} (hs : s ≠ 0) (hs' : s ≠ 1) :
    riemannXi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  unfold riemannXi
  rw [completedRiemannZeta_eq]
  have hsub : 1 - s ≠ 0 := sub_ne_zero.mpr hs'.symm
  field_simp [hs, hs', hsub]
  ring

/-- `Gamma (s / 2)` is nonzero whenever `s ≠ 0` and `s` is not a negative even integer `-2(n + 1)`. -/
theorem gamma_half_ne_zero_of_not_trivial {s : ℂ} (hs : s ≠ 0)
    (htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) : Gamma (s / 2) ≠ 0 := by
  intro hG
  obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff (s / 2)).mp hG
  rcases m with _ | n
  · apply hs
    have hmul : 2 * (s / 2) = 2 * (-(0 : ℕ) : ℂ) := congrArg (fun w : ℂ => 2 * w) hm
    ring_nf at hmul
    simpa using hmul
  · apply htriv
    refine ⟨n, ?_⟩
    have hmul : 2 * (s / 2) = 2 * (-((n.succ : ℕ) : ℂ)) := congrArg (fun w : ℂ => 2 * w) hm
    push_cast at hmul
    linear_combination hmul

/-- Explicit factorization of `riemannXi s` through `riemannZeta s` when `s ≠ 0`, `s ≠ 1`,
and `Gamma (s / 2) ≠ 0`. -/
theorem riemannXi_eq_mul_riemannZeta {s : ℂ} (hs : s ≠ 0) (hs' : s ≠ 1)
    (hG : Gamma (s / 2) ≠ 0) :
    riemannXi s =
      s * (s - 1) / 2 * ((Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2)) * riemannZeta s := by
  rw [riemannZeta_eq_completedRiemannZeta₀ hs]
  have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    intro h
    exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h.1)
  have hdenom : (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) ≠ 0 := mul_ne_zero hpi hG
  have hsub : 1 - s ≠ 0 := sub_ne_zero.mpr hs'.symm
  unfold riemannXi
  field_simp [hs, hs', hsub, hdenom]
  ring

/-- Exact closed-form evaluation `ξ(2) = π / 6`. -/
theorem riemannXi_two_eq_pi_div_six : riemannXi 2 = (Real.pi : ℂ) / 6 := by
  have hs0 : (2 : ℂ) ≠ 0 := by norm_num
  have hs1 : (2 : ℂ) ≠ 1 := by norm_num
  have hhalf : ((2 : ℂ) / 2) = 1 := by norm_num
  have hG : Gamma ((2 : ℂ) / 2) ≠ 0 := by
    rw [hhalf, Complex.Gamma_one]
    exact one_ne_zero
  rw [riemannXi_eq_mul_riemannZeta hs0 hs1 hG, hhalf, Complex.Gamma_one, riemannZeta_two]
  have hpow : (Real.pi : ℂ) ^ (-(2 : ℂ) / 2) = (Real.pi : ℂ)⁻¹ := by
    have he : (-(2 : ℂ) / 2) = -(1 : ℂ) := by norm_num
    rw [he, Complex.cpow_neg, Complex.cpow_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hpow]
  field_simp [hpi]
  ring

/-- Non-constancy witness `ξ(2) ≠ ξ(1)` (`π / 6 ≠ 1 / 2` from `3 < π`). -/
theorem riemannXi_two_ne_riemannXi_one : riemannXi 2 ≠ riemannXi 1 := by
  rw [riemannXi_two_eq_pi_div_six, riemannXi_one_val]
  intro h
  have hre : ((Real.pi : ℂ) / 6).re = ((1 : ℂ) / 2).re := congrArg Complex.re h
  simp only [div_ofNat_re, ofReal_re, one_re] at hre
  linarith [Real.pi_gt_three]

/-- Unconditional Hadamard–de la Vallée Poussin nonvanishing of `riemannXi` on `1 ≤ s.re`. -/
theorem riemannXi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : riemannXi s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1
    exact riemannXi_one_ne_zero
  · have hs0 : s ≠ 0 := by
      intro h0
      subst h0
      norm_num at hs
    have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hG : Gamma (s / 2) ≠ 0 := gamma_half_ne_zero_of_not_trivial hs0 htriv
    have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      intro h
      exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h.1)
    rw [riemannXi_eq_mul_riemannZeta hs0 hs1 hG]
    refine mul_ne_zero ?_ (riemannZeta_ne_zero_of_one_le_re hs)
    refine mul_ne_zero ?_ (mul_ne_zero hpi hG)
    exact div_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) two_ne_zero

/-- Unconditional nonvanishing of `riemannXi` on `s.re ≤ 0` by functional symmetry. -/
theorem riemannXi_ne_zero_of_re_le_zero {s : ℂ} (hs : s.re ≤ 0) : riemannXi s ≠ 0 := by
  rw [← riemannXi_one_sub s]
  apply riemannXi_ne_zero_of_one_le_re
  simp only [sub_re, one_re]
  linarith

/-- Unconditional critical-strip localization: every zero of `riemannXi` lies strictly inside
the open strip `0 < s.re ∧ s.re < 1`. -/
theorem riemannXi_zero_re_mem_unit_strip {s : ℂ} (hz : riemannXi s = 0) :
    0 < s.re ∧ s.re < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact riemannXi_ne_zero_of_re_le_zero (le_of_not_gt hle) hz
  · by_contra hge
    exact riemannXi_ne_zero_of_one_le_re (le_of_not_gt hge) hz

/-- Exact non-weakening equivalence between Mathlib's `RiemannHypothesis` and critical-line
localization of all zeros of the entire function `riemannXi`. -/
theorem riemannHypothesis_iff_riemannXi_zeros :
    RiemannHypothesis ↔ ∀ s : ℂ, riemannXi s = 0 → s.re = 1 / 2 := by
  constructor
  · intro hRH s hxi
    have hstrip := riemannXi_zero_re_mem_unit_strip hxi
    have hs0 : s ≠ 0 := by
      intro h0
      subst h0
      exact lt_irrefl (0 : ℝ) hstrip.1
    have hs1 : s ≠ 1 := by
      intro h1
      subst h1
      norm_num at hstrip
    have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      linarith [Nat.cast_nonneg (α := ℝ) n, hstrip.1]
    have hG : Gamma (s / 2) ≠ 0 := gamma_half_ne_zero_of_not_trivial hs0 htriv
    have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      intro h
      exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h.1)
    rw [riemannXi_eq_mul_riemannZeta hs0 hs1 hG] at hxi
    have hprefix : s * (s - 1) / 2 * ((Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2)) ≠ 0 :=
      mul_ne_zero (div_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) two_ne_zero)
        (mul_ne_zero hpi hG)
    have hzeta : riemannZeta s = 0 := (mul_eq_zero.mp hxi).resolve_left hprefix
    exact hRH s hzeta htriv hs1
  · intro hxi s hzeta htriv hs1
    have hs0 : s ≠ 0 := by
      intro h0
      subst h0
      rw [riemannZeta_zero] at hzeta
      norm_num at hzeta
    have hG : Gamma (s / 2) ≠ 0 := gamma_half_ne_zero_of_not_trivial hs0 htriv
    apply hxi s
    rw [riemannXi_eq_mul_riemannZeta hs0 hs1 hG, hzeta, mul_zero]

/-- Exact equivalence between `RiemannHypothesis` and reality of all zeros of `criticalXi`. -/
theorem riemannHypothesis_iff_criticalXi_real_zeros :
    RiemannHypothesis ↔ ∀ z : ℂ, criticalXi z = 0 → z.im = 0 := by
  rw [riemannHypothesis_iff_riemannXi_zeros]
  constructor
  · intro h z hz
    have hre := h (1 / 2 - I * z) hz
    have hcalc : (1 / 2 - I * z).re = 1 / 2 + z.im := by
      simp [sub_re, mul_re]
    linarith
  · intro h s hs
    let z : ℂ := I * (s - 1 / 2)
    have hsz : 1 / 2 - I * z = s := by
      dsimp [z]
      rw [← mul_assoc, I_mul_I]
      ring
    have hz : criticalXi z = 0 := by
      unfold criticalXi
      rwa [hsz]
    have him : z.im = 0 := h z hz
    have hcalc : z.im = s.re - 1 / 2 := by
      dsimp [z]
      simp [mul_im, sub_re]
    linarith

/-- Unconditional upper-half-plane zero-freeness of `shiftedRiemannXi δ` for all `1 / 2 ≤ δ`. -/
theorem shiftedRiemannXi_ne_zero_of_half_le {δ : ℝ} (hδ : 1 / 2 ≤ δ) {z : ℂ} (hz : 0 ≤ z.im) :
    shiftedRiemannXi δ z ≠ 0 := by
  unfold shiftedRiemannXi
  apply riemannXi_ne_zero_of_one_le_re
  have hre : (1 / 2 + (δ : ℂ) - I * z).re = 1 / 2 + δ + z.im := by
    simp [add_re, sub_re, mul_re]
  linarith

/-- Threshold equivalence: `RiemannHypothesis` holds if and only if `shiftedRiemannXi δ` remains
zero-free on the open upper half-plane `0 < z.im` for every positive shift `0 < δ`. -/
theorem riemannHypothesis_iff_shiftedRiemannXi_zeroFree_pos :
    RiemannHypothesis ↔
      ∀ δ : ℝ, 0 < δ → ∀ z : ℂ, 0 < z.im → shiftedRiemannXi δ z ≠ 0 := by
  rw [riemannHypothesis_iff_riemannXi_zeros]
  constructor
  · intro hRH δ hδ z hz hzero
    have hre := hRH (1 / 2 + (δ : ℂ) - I * z) hzero
    have hcalc : (1 / 2 + (δ : ℂ) - I * z).re = 1 / 2 + δ + z.im := by
      simp [add_re, sub_re, mul_re]
    linarith
  · intro hshift s hs
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs' : riemannXi (1 - s) = 0 := by rwa [riemannXi_one_sub]
      have hgt' : 1 / 2 < (1 - s).re := by
        simp only [sub_re, one_re]
        linarith
      let δ : ℝ := ((1 - s).re - 1 / 2) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      let z : ℂ := -((1 - s).im : ℂ) + I * (δ : ℂ)
      have hz : 0 < z.im := by
        dsimp [z]
        simpa using hδ
      have hmatch : 1 / 2 + (δ : ℂ) - I * z = 1 - s := by
        apply Complex.ext
        · dsimp [z, δ]
          simp [add_re, sub_re, mul_re]
          ring
        · dsimp [z, δ]
          simp [add_im, sub_im, mul_im]
      exact hshift δ hδ z hz (by unfold shiftedRiemannXi; rwa [hmatch])
    · let δ : ℝ := (s.re - 1 / 2) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      let z : ℂ := -(s.im : ℂ) + I * (δ : ℂ)
      have hz : 0 < z.im := by
        dsimp [z]
        simpa using hδ
      have hmatch : 1 / 2 + (δ : ℂ) - I * z = s := by
        apply Complex.ext
        · dsimp [z, δ]
          simp [add_re, sub_re, mul_re]
          ring
        · dsimp [z, δ]
          simp [add_im, sub_im, mul_im]
      exact hshift δ hδ z hz (by unfold shiftedRiemannXi; rwa [hmatch])

/-- First derivative symmetry `ξ'(1 - s) = -ξ'(s)` deduced from `riemannXi_one_sub`. -/
theorem deriv_riemannXi_one_sub (s : ℂ) :
    deriv riemannXi (1 - s) = -deriv riemannXi s := by
  have hsub_deriv : HasDerivAt (fun w : ℂ => 1 - w) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℂ)
  have hcomp : HasDerivAt (fun w : ℂ => riemannXi (1 - w))
      (deriv riemannXi (1 - s) * (-1)) s :=
    (differentiable_riemannXi (1 - s)).hasDerivAt.comp s hsub_deriv
  have heq : (fun w : ℂ => riemannXi (1 - w)) = riemannXi := funext riemannXi_one_sub
  rw [heq] at hcomp
  have h : deriv riemannXi s = deriv riemannXi (1 - s) * (-1) := hcomp.deriv
  linear_combination h

/-- Exact antisymmetry `ξ'(0) = -ξ'(1)` at the two zeta poles. -/
theorem deriv_riemannXi_zero_eq_neg_one :
    deriv riemannXi 0 = -deriv riemannXi 1 := by
  have h := deriv_riemannXi_one_sub 1
  norm_num at h
  exact h

/-- Vanishing first derivative `ξ'(1 / 2) = 0` at the center of the critical strip. -/
theorem deriv_riemannXi_half_eq_zero :
    deriv riemannXi (1 / 2) = 0 := by
  have h := deriv_riemannXi_one_sub (1 / 2)
  norm_num at h
  linear_combination h / 2

/-- Holomorphic numerator of the renormalized pole-sector Laplace resolvent
`Φ_pole(p) = 16 / (p^2 - 1) * (ξ'((p + 1)/2) / ξ((p + 1)/2) - p * ξ'(1) / ξ(1))`,
cleared of `ξ((p + 1)/2)` so its vanishing at `p = ±1` witnesses simultaneous residue cancellation. -/
noncomputable def poleResolventNumerator (p : ℂ) : ℂ :=
  deriv riemannXi ((p + 1) / 2) -
    p * (deriv riemannXi 1 / riemannXi 1) * riemannXi ((p + 1) / 2)

/-- Exact pole-residue cancellation at `p = 1` (`s = 1`). -/
theorem poleResolventNumerator_one : poleResolventNumerator 1 = 0 := by
  unfold poleResolventNumerator
  have h1 : ((1 + 1 : ℂ) / 2) = 1 := by norm_num
  rw [h1, riemannXi_one_val]
  norm_num

/-- Simultaneous exact pole-residue cancellation at `p = -1` (`s = 0`). -/
theorem poleResolventNumerator_neg_one : poleResolventNumerator (-1) = 0 := by
  unfold poleResolventNumerator
  have h0 : ((-1 + 1 : ℂ) / 2) = 0 := by norm_num
  rw [h0, deriv_riemannXi_zero_eq_neg_one, riemannXi_zero_val, riemannXi_one_val]
  ring

/-- In the Laplace variable `p = 2s - 1`, `RiemannHypothesis` is equivalent to nonvanishing
of the pole-resolvent denominator `riemannXi ((p + 1) / 2)` across the open right half-plane
`0 < p.re`. -/
theorem riemannHypothesis_iff_poleResolvent_rightHalfPlane :
    RiemannHypothesis ↔ ∀ p : ℂ, 0 < p.re → riemannXi ((p + 1) / 2) ≠ 0 := by
  rw [riemannHypothesis_iff_riemannXi_zeros]
  constructor
  · intro hRH p hp hzero
    have hre := hRH ((p + 1) / 2) hzero
    have hcalc : (((p + 1) / 2 : ℂ)).re = (p.re + 1) / 2 := by
      simp [add_re, div_ofNat_re]
    linarith
  · intro hpole s hs
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs' : riemannXi (1 - s) = 0 := by rwa [riemannXi_one_sub]
      let p : ℂ := 2 * (1 - s) - 1
      have hp : 0 < p.re := by
        simp [p, mul_re]
        linarith
      have hmatch : (p + 1) / 2 = 1 - s := by dsimp [p]; ring
      exact hpole p hp (by rwa [hmatch])
    · let p : ℂ := 2 * s - 1
      have hp : 0 < p.re := by
        simp [p, mul_re]
        linarith
      have hmatch : (p + 1) / 2 = s := by dsimp [p]; ring
      exact hpole p hp (by rwa [hmatch])

end TruthMines.RiemannHypothesis
