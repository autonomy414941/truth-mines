/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Convex.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth Hadamard Division Lemma

This module formalizes the one-dimensional, iterated vanishing-order, and
multivariate smooth Hadamard lemmas (J. Hadamard; J. M. Lee, *Introduction
to Smooth Manifolds*, Lemma 2.22; L. Hörmander, *The Analysis of Linear
Partial Differential Operators I*, §1.1):

* `hadamardQuotient` and `existsUnique_contDiff_eq_sub_mul`: if `f : ℝ → ℝ`
  is `C^∞` and `f a = 0`, then there is a unique `C^∞` function `g : ℝ → ℝ`
  such that `f x = (x - a) * g x`, given explicitly by
  `g x = ∫ t in (0 : ℝ)..1, deriv f (a + t * (x - a))`.
* `existsUnique_contDiff_eq_sub_pow_mul`: if `f : ℝ → ℝ` is `C^∞` and
  `iteratedDeriv k f a = 0` for all `k < m`, then there is a unique `C^∞`
  function `g : ℝ → ℝ` such that `f x = (x - a) ^ m * g x`.
* `exists_contDiffOn_hadamard_starConvex` and `exists_contDiffOn_hadamard_convex`:
  on an open star-convex (or convex) subset `U ⊆ (Fin d → ℝ)` centered at `a`,
  any `C^∞` function `f` on `U` admits `C^∞` functions `g i` on `U` with
  `g i a = fderiv ℝ f a (Pi.single i 1)` and
  `f x = f a + ∑ i, (x i - a i) * g i x` for all `x ∈ U`.

Smoothness under the parameter-dependent interval integral is obtained
directly from `TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim`.
-/

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory intervalIntegral
open scoped ContDiff Topology

namespace TruthMines.Core.Analysis.SmoothDivision

/-! ### One-dimensional smooth Hadamard division -/

/-- The explicit Hadamard integral quotient
`x ↦ ∫ t in (0 : ℝ)..1, deriv f (a + t * (x - a))`. -/
def hadamardQuotient (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv f (a + t * (x - a))

/-- At the base point `a`, the Hadamard quotient evaluates to `deriv f a`. -/
theorem hadamardQuotient_self (f : ℝ → ℝ) (a : ℝ) :
    hadamardQuotient f a a = deriv f a := by
  simp [hadamardQuotient]

/-- The Hadamard integral quotient of a `C^∞` real function is `C^∞`. -/
theorem contDiff_hadamardQuotient {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (hadamardQuotient f a) := by
  have hderiv : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => deriv f (a + p.2 * (p.1 - a)))
      (Set.univ ×ˢ Ioo ((0 : ℝ) - 1) (1 + 1)) := by
    have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => a + p.2 * (p.1 - a)) :=
      contDiff_const.add (contDiff_snd.mul (contDiff_fst.sub contDiff_const))
    exact (hderiv.comp hmap).contDiffOn
  exact contDiffOn_univ.mp
    (TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim
      isOpen_univ (by norm_num : (0 : ℝ) ≤ 1) zero_lt_one hF)

/-- Fundamental Hadamard identity: `f x = f a + (x - a) * hadamardQuotient f a x`. -/
theorem hadamardQuotient_spec {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a x : ℝ) :
    f x = f a + (x - a) * hadamardQuotient f a x := by
  have hdiff : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => f (a + s * (x - a))) (deriv f (a + t * (x - a)) * (x - a)) t := by
    intro t _
    have hinner : HasDerivAt (fun s : ℝ => a + s * (x - a)) (x - a) t := by
      convert ((hasDerivAt_id' t).mul_const (x - a)).const_add a using 1
      ring
    have hf_at : HasDerivAt f (deriv f (a + t * (x - a))) (a + t * (x - a)) :=
      (hf.differentiable (by simp) _).hasDerivAt
    exact hf_at.comp t hinner
  have hint : IntervalIntegrable (fun t : ℝ => deriv f (a + t * (x - a)) * (x - a)) volume 0 1 := by
    have hcont : Continuous (fun t : ℝ => deriv f (a + t * (x - a)) * (x - a)) :=
      (((contDiff_infty_iff_deriv.mp hf).2.continuous).comp
        (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
    exact hcont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint
  rw [intervalIntegral.integral_mul_const] at hftc
  have h1 : a + (1 : ℝ) * (x - a) = x := by ring
  have h0 : a + (0 : ℝ) * (x - a) = a := by ring
  rw [h1, h0] at hftc
  unfold hadamardQuotient
  linarith

/-- Uniqueness of a continuous quotient after dividing by `(x - a) ^ m`. -/
theorem eq_of_sub_pow_mul_eq {a : ℝ} {m : ℕ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousAt g₁ a) (hg₂ : ContinuousAt g₂ a)
    (h : ∀ x : ℝ, (x - a) ^ m * g₁ x = (x - a) ^ m * g₂ x) :
    g₁ = g₂ := by
  have hne : ∀ x : ℝ, x ≠ a → g₁ x = g₂ x := by
    intro x hx
    exact mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr hx)) (h x)
  ext x
  by_cases hx : x = a
  · subst hx
    have hev : g₁ =ᶠ[𝓝[≠] x] g₂ := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hne y hy
    exact tendsto_nhds_unique
      (hg₁.continuousWithinAt.tendsto.congr' hev)
      hg₂.continuousWithinAt.tendsto
  · exact hne x hx

/-- Uniqueness of a continuous quotient after dividing by `x - a`. -/
theorem eq_of_sub_mul_eq {a : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousAt g₁ a) (hg₂ : ContinuousAt g₂ a)
    (h : ∀ x : ℝ, (x - a) * g₁ x = (x - a) * g₂ x) :
    g₁ = g₂ :=
  eq_of_sub_pow_mul_eq (m := 1) hg₁ hg₂ (by simpa using h)

/-- One-dimensional smooth Hadamard division: a `C^∞` function vanishing at `a`
factors as `(x - a) * g x` for a `C^∞` function `g`. -/
theorem exists_contDiff_eq_sub_mul {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {a : ℝ} (ha : f a = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x : ℝ, f x = (x - a) * g x := by
  refine ⟨hadamardQuotient f a, contDiff_hadamardQuotient hf a, fun x => ?_⟩
  have h := hadamardQuotient_spec hf a x
  rw [ha, zero_add] at h
  exact h

/-- Existence and uniqueness for one-dimensional smooth Hadamard division. -/
theorem existsUnique_contDiff_eq_sub_mul {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {a : ℝ} (ha : f a = 0) :
    ∃! g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x : ℝ, f x = (x - a) * g x := by
  obtain ⟨g, hg, hspec⟩ := exists_contDiff_eq_sub_mul hf ha
  refine ⟨g, ⟨hg, hspec⟩, ?_⟩
  rintro g' ⟨hg', hspec'⟩
  exact eq_of_sub_mul_eq hg'.continuous.continuousAt hg.continuous.continuousAt fun x => by
    rw [← hspec' x, ← hspec x]

/-! ### Iterated vanishing-order smooth Hadamard division -/

private theorem iteratedDeriv_sub_const_mul_at {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (a : ℝ) (k : ℕ) :
    iteratedDeriv (k + 1) (fun x : ℝ => (x - a) * g x) a =
      ((k + 1 : ℕ) : ℝ) * iteratedDeriv k g a := by
  have hlin : ContDiffAt ℝ (k + 1) (fun x : ℝ => x - a) a :=
    (contDiff_id.sub contDiff_const).contDiffAt
  have hg_at : ContDiffAt ℝ (k + 1) g a :=
    (hg.of_le (by simp)).contDiffAt
  have hleib := iteratedDeriv_fun_mul (n := k + 1) hlin hg_at
  rw [hleib, Finset.sum_range_succ']
  have h0 : iteratedDeriv 0 (fun x : ℝ => x - a) a = 0 := by simp
  rw [h0, mul_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ']
  have h1 : iteratedDeriv 1 (fun x : ℝ => x - a) a = 1 := by
    rw [iteratedDeriv_one]
    exact ((hasDerivAt_id a).sub_const a).deriv
  have hrest : ∑ j ∈ Finset.range k,
      (((k + 1).choose (j + 1 + 1) : ℕ) : ℝ) *
        iteratedDeriv (j + 1 + 1) (fun x : ℝ => x - a) a *
        iteratedDeriv (k + 1 - (j + 1 + 1)) g a = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hd2 : iteratedDeriv (j + 1 + 1) (fun x : ℝ => x - a) a = 0 := by
      rw [iteratedDeriv_succ']
      have hderiv_eq : deriv (fun x : ℝ => x - a) = fun _ => (1 : ℝ) := by
        ext x
        exact ((hasDerivAt_id x).sub_const a).deriv
      rw [hderiv_eq, iteratedDeriv_const]
      simp
    rw [hd2, mul_zero, zero_mul]
  rw [hrest, zero_add, h1, Nat.choose_one_right, mul_one]
  simp

/-- Iterated vanishing-order smooth Hadamard division: if `f : ℝ → ℝ` is `C^∞`
and `iteratedDeriv k f a = 0` for all `k < m`, then `f x = (x - a) ^ m * g x`
for a `C^∞` function `g`. -/
theorem exists_contDiff_eq_sub_pow_mul {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {a : ℝ} {m : ℕ} (hzero : ∀ k < m, iteratedDeriv k f a = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x : ℝ, f x = (x - a) ^ m * g x := by
  induction m generalizing f with
  | zero =>
    exact ⟨f, hf, fun x => by simp⟩
  | succ m ih =>
    have ha : f a = 0 := by
      simpa [iteratedDeriv_zero] using hzero 0 (Nat.succ_pos m)
    obtain ⟨g₁, hg₁, hspec₁⟩ := exists_contDiff_eq_sub_mul hf ha
    have hzero₁ : ∀ k < m, iteratedDeriv k g₁ a = 0 := by
      intro k hk
      have hfk : iteratedDeriv (k + 1) f a = 0 := hzero (k + 1) (Nat.succ_lt_succ hk)
      have heq : f = fun x => (x - a) * g₁ x := funext hspec₁
      rw [heq, iteratedDeriv_sub_const_mul_at hg₁ a k] at hfk
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hfk).resolve_left hne
    obtain ⟨g, hg, hspec⟩ := ih hg₁ hzero₁
    refine ⟨g, hg, fun x => ?_⟩
    rw [hspec₁ x, hspec x]
    ring

/-- Existence and uniqueness for iterated vanishing-order smooth Hadamard division. -/
theorem existsUnique_contDiff_eq_sub_pow_mul {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {a : ℝ} {m : ℕ} (hzero : ∀ k < m, iteratedDeriv k f a = 0) :
    ∃! g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x : ℝ, f x = (x - a) ^ m * g x := by
  obtain ⟨g, hg, hspec⟩ := exists_contDiff_eq_sub_pow_mul hf hzero
  refine ⟨g, ⟨hg, hspec⟩, ?_⟩
  rintro g' ⟨hg', hspec'⟩
  exact eq_of_sub_pow_mul_eq hg'.continuous.continuousAt hg.continuous.continuousAt fun x => by
    rw [← hspec' x, ← hspec x]

/-! ### Multivariate smooth Hadamard lemma on star-convex and convex open sets -/

/-- The `i`-th coordinate Hadamard integral quotient
`x ↦ ∫ t in (0 : ℝ)..1, fderiv ℝ f (a + t • (x - a)) (Pi.single i 1)`. -/
def hadamardCoordQuotient {d : ℕ} (f : (Fin d → ℝ) → ℝ) (a : Fin d → ℝ)
    (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ f (a + t • (x - a)) (Pi.single i 1)

/-- At the base point `a`, the `i`-th coordinate Hadamard quotient evaluates
to the `i`-th partial derivative `fderiv ℝ f a (Pi.single i 1)`. -/
theorem hadamardCoordQuotient_self {d : ℕ} (f : (Fin d → ℝ) → ℝ) (a : Fin d → ℝ) (i : Fin d) :
    hadamardCoordQuotient f a i a = fderiv ℝ f a (Pi.single i 1) := by
  simp [hadamardCoordQuotient]

private lemma starConvex_segment_mem {d : ℕ} {U : Set (Fin d → ℝ)} {a x : Fin d → ℝ}
    (hStar : StarConvex ℝ a U) (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a + t • (x - a) ∈ U := by
  have hcomb : (1 - t) • a + t • x ∈ U :=
    hStar hx (by linarith [ht.2]) ht.1 (by ring)
  convert hcomb using 1
  ext i
  simp
  ring

/-- Smoothness of each coordinate Hadamard quotient on an open star-convex set `U`. -/
theorem contDiffOn_hadamardCoordQuotient {d : ℕ} {U : Set (Fin d → ℝ)} (hOpen : IsOpen U)
    {a : Fin d → ℝ} (hStar : StarConvex ℝ a U) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (i : Fin d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (hadamardCoordQuotient f a i) U := by
  intro x₀ hx₀
  let Φ : (Fin d → ℝ) × ℝ → (Fin d → ℝ) := fun p => a + p.2 • (p.1 - a)
  have hΦ_contDiff : ContDiff ℝ (⊤ : ℕ∞) Φ :=
    contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
  have hPreOpen : IsOpen (Φ ⁻¹' U) := hOpen.preimage hΦ_contDiff.continuous
  have hTubeSub : ({x₀} : Set (Fin d → ℝ)) ×ˢ Icc (0 : ℝ) 1 ⊆ Φ ⁻¹' U := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact starConvex_segment_mem hStar hx₀ ht
  obtain ⟨V, W, hV_open, hW_open, hx₀V, hIccW, hVW_sub⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := x₀)) isCompact_Icc hPreOpen hTubeSub
  have h0W : (0 : ℝ) ∈ W := hIccW (left_mem_Icc.mpr zero_le_one)
  have h1W : (1 : ℝ) ∈ W := hIccW (right_mem_Icc.mpr zero_le_one)
  obtain ⟨ε₀, hε₀, hball0⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
  obtain ⟨ε₁, hε₁, hball1⟩ := Metric.isOpen_iff.mp hW_open 1 h1W
  let ε : ℝ := min ε₀ ε₁
  have hε_pos : 0 < ε := lt_min hε₀ hε₁
  have hStripW : Ioo ((0 : ℝ) - ε) (1 + ε) ⊆ W := by
    intro t ht
    by_cases ht0 : t < 0
    · apply hball0
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht0]
      have : ε ≤ ε₀ := min_le_left _ _
      linarith [ht.1]
    · by_cases ht1 : 1 < t
      · apply hball1
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        have : ε ≤ ε₁ := min_le_right _ _
        linarith [ht.2]
      · exact hIccW ⟨not_lt.mp ht0, not_lt.mp ht1⟩
  let V' : Set (Fin d → ℝ) := V ∩ U
  have hV'_open : IsOpen V' := hV_open.inter hOpen
  have hx₀V' : x₀ ∈ V' := ⟨hx₀V (Set.mem_singleton x₀), hx₀⟩
  let ev : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Fin d → ℝ) × ℝ => fderiv ℝ f (Φ p) (Pi.single i 1))
      (V' ×ˢ Ioo ((0 : ℝ) - ε) (1 + ε)) := by
    have hfd_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
      hf.fderiv_of_isOpen hOpen (by simp)
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ f (Φ p))
        (V' ×ˢ Ioo ((0 : ℝ) - ε) (1 + ε)) := by
      refine hfd_smooth.comp hΦ_contDiff.contDiffOn ?_
      rintro ⟨x, t⟩ ⟨hxV', ht⟩
      exact hVW_sub ⟨hxV'.1, hStripW ht⟩
    exact ev.contDiff.comp_contDiffOn hcomp
  have hIntSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (hadamardCoordQuotient f a i) V' :=
    TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim
      hV'_open (by norm_num : (0 : ℝ) ≤ 1) hε_pos hF_smooth
  exact (hIntSmooth.contDiffAt (hV'_open.mem_nhds hx₀V')).contDiffWithinAt

/-- Multivariate Hadamard representation identity on an open star-convex set. -/
theorem hadamardCoordQuotient_spec {d : ℕ} {U : Set (Fin d → ℝ)} (hOpen : IsOpen U)
    {a : Fin d → ℝ} (hStar : StarConvex ℝ a U) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : Fin d → ℝ} (hx : x ∈ U) :
    f x = f a + ∑ i : Fin d, (x i - a i) * hadamardCoordQuotient f a i x := by
  let γ : ℝ → Fin d → ℝ := fun t => a + t • (x - a)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U :=
    fun t ht => starConvex_segment_mem hStar hx ht
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - a) t := by
    intro t
    have hsmul : HasDerivAt (fun s : ℝ => s • (x - a)) (x - a) t := by
      convert (hasDerivAt_id' t).smul_const (x - a) using 1
      simp
    exact hsmul.const_add a
  have hdiff : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ t) (x - a)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hf_at : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
      ((hf.contDiffAt (hOpen.mem_nhds (hγ_mem t ht))).differentiableAt (by simp)).hasFDerivAt
    exact hf_at.comp_hasDerivAt t (hγ_deriv t)
  have hfd_cont : ContinuousOn (fderiv ℝ f) U :=
    hf.continuousOn_fderiv_of_isOpen hOpen (by simp)
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hint_single : ∀ i : Fin d,
      IntervalIntegrable (fun t => (x i - a i) * fderiv ℝ f (γ t) (Pi.single i 1)) volume 0 1 := by
    intro i
    let ev : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
    have hc : ContinuousOn (fun t => (x i - a i) * fderiv ℝ f (γ t) (Pi.single i 1)) (Icc 0 1) :=
      continuousOn_const.mul ((ev.continuous.comp_continuousOn hfd_cont).comp hγ_cont.continuousOn
        hγ_mem)
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hexpand : ∀ t : ℝ,
      fderiv ℝ f (γ t) (x - a) =
        ∑ i : Fin d, (x i - a i) * fderiv ℝ f (γ t) (Pi.single i 1) := by
    intro t
    have hvec : x - a = ∑ i : Fin d, (x i - a i) • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hvec]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  have hint : IntervalIntegrable (fun t => fderiv ℝ f (γ t) (x - a)) volume 0 1 := by
    have heq : (fun t => fderiv ℝ f (γ t) (x - a)) =
        ∑ i : Fin d, fun t => (x i - a i) * fderiv ℝ f (γ t) (Pi.single i 1) := by
      ext t
      rw [hexpand t, Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ fun i _ => hint_single i
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint
  have h1 : γ 1 = x := by ext j; simp [γ]
  have h0 : γ 0 = a := by ext j; simp [γ]
  rw [h1, h0] at hftc
  have hsum : ∫ t in (0 : ℝ)..1, fderiv ℝ f (γ t) (x - a) =
      ∑ i : Fin d, (x i - a i) * hadamardCoordQuotient f a i x := by
    calc ∫ t in (0 : ℝ)..1, fderiv ℝ f (γ t) (x - a)
        = ∫ t in (0 : ℝ)..1, ∑ i : Fin d, (x i - a i) * fderiv ℝ f (γ t) (Pi.single i 1) := by
            congr 1; exact funext hexpand
      _ = ∑ i : Fin d, ∫ t in (0 : ℝ)..1, (x i - a i) * fderiv ℝ f (γ t) (Pi.single i 1) :=
            intervalIntegral.integral_finsetSum fun i _ => hint_single i
      _ = ∑ i : Fin d, (x i - a i) * hadamardCoordQuotient f a i x := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [intervalIntegral.integral_const_mul]
            rfl
  linarith

/-- Multivariate smooth Hadamard lemma on an open star-convex subset `U ⊆ (Fin d → ℝ)`. -/
theorem exists_contDiffOn_hadamard_starConvex {d : ℕ} {U : Set (Fin d → ℝ)} (hOpen : IsOpen U)
    {a : Fin d → ℝ} (hStar : StarConvex ℝ a U) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∃ g : Fin d → (Fin d → ℝ) → ℝ,
      (∀ i : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (g i) U) ∧
      (∀ i : Fin d, g i a = fderiv ℝ f a (Pi.single i 1)) ∧
      ∀ x ∈ U, f x = f a + ∑ i : Fin d, (x i - a i) * g i x :=
  ⟨hadamardCoordQuotient f a,
    fun i => contDiffOn_hadamardCoordQuotient hOpen hStar hf i,
    fun i => hadamardCoordQuotient_self f a i,
    fun _ hx => hadamardCoordQuotient_spec hOpen hStar hf hx⟩

/-- Multivariate smooth Hadamard lemma on an open convex subset `U ⊆ (Fin d → ℝ)`
containing `a` (Lee, *Introduction to Smooth Manifolds*, Lemma 2.22). -/
theorem exists_contDiffOn_hadamard_convex {d : ℕ} {U : Set (Fin d → ℝ)} (hOpen : IsOpen U)
    (hConv : Convex ℝ U) {a : Fin d → ℝ} (ha : a ∈ U) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∃ g : Fin d → (Fin d → ℝ) → ℝ,
      (∀ i : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (g i) U) ∧
      (∀ i : Fin d, g i a = fderiv ℝ f a (Pi.single i 1)) ∧
      ∀ x ∈ U, f x = f a + ∑ i : Fin d, (x i - a i) * g i x :=
  exists_contDiffOn_hadamard_starConvex hOpen (hConv.starConvex ha) hf

end TruthMines.Core.Analysis.SmoothDivision
