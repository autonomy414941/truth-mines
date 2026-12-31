/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hopf Maximal Ergodic Theorem

This module proves the Hopf Maximal Ergodic Theorem via Garsia's elementary
1965 argument, together with its infinite-horizon monotone limit and
invariant-set / threshold corollaries for upper and lower Birkhoff averages.

## Main definitions

* `nonnegMaxBirkhoffSum`: for `n : ℕ`, the nonnegative maximal partial sum
  `max_{0 ≤ k ≤ n} birkhoffSum T f k x`.

## Main theorems

* `hopf_maximal_ergodic_fin_of_subset`: Garsia's finite-horizon maximal ergodic
  inequality for any null-measurable set sandwiched between the strict (`> 0`)
  and non-strict (`≥ 0`) positivity sets of `max_{1 ≤ k ≤ n} birkhoffSum T f k`.
* `hopf_maximal_ergodic_fin` / `hopf_maximal_ergodic_fin_nonneg`: finite-horizon
  Hopf Maximal Ergodic Theorem (strict and non-strict).
* `hopf_maximal_ergodic` / `hopf_maximal_ergodic_nonneg`: infinite-horizon
  Hopf Maximal Ergodic Theorem via monotone dominated convergence.
* `hopf_maximal_ergodic_invariant_set`: restriction to any null-measurable
  almost-invariant set.
* `hopf_maximal_ergodic_threshold_gt` / `hopf_maximal_ergodic_threshold_lt`:
  invariant-set upper and lower threshold bounds for Birkhoff averages.

## References

* A. M. Garsia, *A simple proof of E. Hopf's maximal ergodic theorem*,
  J. Math. Mech. 14 (1965), 381–382.
* P. Walters, *An Introduction to Ergodic Theory*, Springer GTM 79 (1982), §1.6.
* M. Einsiedler and T. Ward, *Ergodic Theory with a view towards Number Theory*,
  Springer GTM 259 (2011), Proposition 2.26.
* U. Krengel, *Ergodic Theorems*, de Gruyter (1985), Ch. 1, §1.2.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TruthMines.Core.Dynamics.Ergodic

section AlgebraicHelpers

variable {α : Type*}

/-- Shifting `f` by a constant `a` subtracts `n * a` from the `n`-th Birkhoff sum. -/
theorem birkhoffSum_sub_const (T : α → α) (f : α → ℝ) (a : ℝ) (n : ℕ) (x : α) :
    birkhoffSum T (fun y => f y - a) n x = birkhoffSum T f n x - (n : ℝ) * a := by
  simp [birkhoffSum, Finset.sum_sub_distrib]

/-- For `n ≥ 1`, positivity of `birkhoffSum T (f - a) n x` is equivalent to
`a < birkhoffAverage ℝ T f n x`. -/
theorem zero_lt_birkhoffSum_sub_const_iff {T : α → α} {f : α → ℝ} {a : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (x : α) :
    0 < birkhoffSum T (fun y => f y - a) n x ↔ a < birkhoffAverage ℝ T f n x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [birkhoffSum_sub_const, sub_pos, birkhoffAverage, smul_eq_mul, inv_mul_eq_div,
    lt_div_iff₀ hn_pos, mul_comm]

/-- For `n ≥ 1`, nonnegativity of `birkhoffSum T (f - a) n x` is equivalent to
`a ≤ birkhoffAverage ℝ T f n x`. -/
theorem zero_le_birkhoffSum_sub_const_iff {T : α → α} {f : α → ℝ} {a : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (x : α) :
    0 ≤ birkhoffSum T (fun y => f y - a) n x ↔ a ≤ birkhoffAverage ℝ T f n x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [birkhoffSum_sub_const, sub_nonneg, birkhoffAverage, smul_eq_mul, inv_mul_eq_div,
    le_div_iff₀ hn_pos, mul_comm]

/-- Garsia's nonnegative maximal partial sum `max_{0 ≤ k ≤ n} birkhoffSum T f k x`. -/
def nonnegMaxBirkhoffSum (T : α → α) (f : α → ℝ) : ℕ → α → ℝ
  | 0, _ => 0
  | n + 1, x => max (nonnegMaxBirkhoffSum T f n x) (birkhoffSum T f (n + 1) x)

@[simp]
theorem nonnegMaxBirkhoffSum_zero (T : α → α) (f : α → ℝ) (x : α) :
    nonnegMaxBirkhoffSum T f 0 x = 0 :=
  rfl

@[simp]
theorem nonnegMaxBirkhoffSum_succ (T : α → α) (f : α → ℝ) (n : ℕ) (x : α) :
    nonnegMaxBirkhoffSum T f (n + 1) x =
      max (nonnegMaxBirkhoffSum T f n x) (birkhoffSum T f (n + 1) x) :=
  rfl

theorem nonnegMaxBirkhoffSum_nonneg (T : α → α) (f : α → ℝ) (n : ℕ) (x : α) :
    0 ≤ nonnegMaxBirkhoffSum T f n x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

theorem birkhoffSum_le_nonnegMaxBirkhoffSum (T : α → α) (f : α → ℝ) {k n : ℕ}
    (hk : k ≤ n) (x : α) :
    birkhoffSum T f k x ≤ nonnegMaxBirkhoffSum T f n x := by
  induction n with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact le_max_right _ _
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (le_max_left _ _)

theorem nonnegMaxBirkhoffSum_le_iff (T : α → α) (f : α → ℝ) (n : ℕ) (x : α) (c : ℝ) :
    nonnegMaxBirkhoffSum T f n x ≤ c ↔ ∀ k ≤ n, birkhoffSum T f k x ≤ c := by
  induction n with
  | zero =>
    constructor
    · intro h k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      simpa using h
    · intro h
      simpa using h 0 le_rfl
  | succ n ih =>
    rw [nonnegMaxBirkhoffSum_succ, max_le_iff, ih]
    constructor
    · intro ⟨h1, h2⟩ k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact h2
      · exact h1 k (Nat.lt_succ_iff.mp hlt)
    · intro h
      exact ⟨fun k hk => h k (Nat.le_succ_of_le hk), h (n + 1) le_rfl⟩

/-- Garsia's pointwise inequality: whenever at least one partial sum `birkhoffSum T f k x`
(`1 ≤ k ≤ n`) is nonnegative,
`nonnegMaxBirkhoffSum T f n x ≤ f x + nonnegMaxBirkhoffSum T f n (T x)`. -/
theorem nonnegMaxBirkhoffSum_le_add_comp (T : α → α) (f : α → ℝ) {n : ℕ} {x : α}
    (hx : ∃ k ∈ Finset.Icc 1 n, 0 ≤ birkhoffSum T f k x) :
    nonnegMaxBirkhoffSum T f n x ≤ f x + nonnegMaxBirkhoffSum T f n (T x) := by
  rcases hx with ⟨k₀, hk₀, hk₀_nonneg⟩
  have hstep : ∀ k ∈ Finset.Icc 1 n,
      birkhoffSum T f k x ≤ f x + nonnegMaxBirkhoffSum T f n (T x) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [birkhoffSum_succ_apply']
    have hj : birkhoffSum T f j (T x) ≤ nonnegMaxBirkhoffSum T f n (T x) :=
      birkhoffSum_le_nonnegMaxBirkhoffSum T f (by omega) (T x)
    linarith
  rw [nonnegMaxBirkhoffSum_le_iff]
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [birkhoffSum_zero_apply]
    exact hk₀_nonneg.trans (hstep k₀ hk₀)
  · exact hstep k (Finset.mem_Icc.mpr ⟨hk_pos, hk⟩)

/-- Outside the strict positivity set `{x | ∃ k ∈ Icc 1 n, 0 < birkhoffSum T f k x}`,
`nonnegMaxBirkhoffSum T f n x = 0`. -/
theorem nonnegMaxBirkhoffSum_eq_zero_of_forall_le (T : α → α) (f : α → ℝ) {n : ℕ} {x : α}
    (hx : ∀ k ∈ Finset.Icc 1 n, birkhoffSum T f k x ≤ 0) :
    nonnegMaxBirkhoffSum T f n x = 0 := by
  apply le_antisymm _ (nonnegMaxBirkhoffSum_nonneg T f n x)
  rw [nonnegMaxBirkhoffSum_le_iff]
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · exact hx k (Finset.mem_Icc.mpr ⟨hk_pos, hk⟩)

end AlgebraicHelpers

section MeasureHelpers

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

/-- Composing an a.e. strongly measurable function with a measure-preserving map
preserves its Bochner integral. -/
theorem integral_comp_measurePreserving (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    ∫ x, f (T x) ∂μ = ∫ x, f x ∂μ := by
  rw [← integral_map hT.measurable.aemeasurable (by rwa [hT.map_eq]), hT.map_eq]

/-- If `T` preserves `μ` and `A` is null-measurable and almost invariant under `T`,
then `T` preserves the restricted measure `μ.restrict A`. -/
theorem measurePreserving_restrict_of_preimage_ae_eq
    (hT : MeasurePreserving T μ μ) {A : Set α} (hA : NullMeasurableSet A μ)
    (hAT : T ⁻¹' A =ᵐ[μ] A) :
    MeasurePreserving T (μ.restrict A) (μ.restrict A) where
  measurable := hT.measurable
  map_eq := by
    ext s hs
    rw [Measure.map_apply hT.measurable hs, Measure.restrict_apply (hT.measurable hs),
      Measure.restrict_apply hs]
    have h_ae : T ⁻¹' s ∩ A =ᵐ[μ] T ⁻¹' (s ∩ A) := by
      rw [preimage_inter]
      exact EventuallyEqSet.inter EventuallyEq.rfl hAT.symm
    rw [measure_congr h_ae, hT.measure_preimage (hs.nullMeasurableSet.inter hA)]

/-- Each Birkhoff sum of an integrable function under a measure-preserving map is integrable. -/
theorem integrable_birkhoffSum (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    (hf : Integrable f μ) (n : ℕ) :
    Integrable (birkhoffSum T f n) μ := by
  have hfun : birkhoffSum T f n = fun x => ∑ k ∈ Finset.range n, (f ∘ T^[k]) x := rfl
  rw [hfun]
  exact integrable_finsetSum _ fun k _ => (hT.iterate k).integrable_comp_of_integrable hf

/-- Each Birkhoff average of an integrable function under a measure-preserving map is integrable. -/
theorem integrable_birkhoffAverage (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    (hf : Integrable f μ) (n : ℕ) :
    Integrable (birkhoffAverage ℝ T f n) μ := by
  have hfun : birkhoffAverage ℝ T f n = fun x => (n : ℝ)⁻¹ • birkhoffSum T f n x := rfl
  rw [hfun]
  exact (integrable_birkhoffSum hT hf n).smul ((n : ℝ)⁻¹)

/-- The integral of the `n`-th Birkhoff sum equals `n` times the integral of `f`. -/
theorem integral_birkhoffSum (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    (hf : Integrable f μ) (n : ℕ) :
    ∫ x, birkhoffSum T f n x ∂μ = (n : ℝ) * ∫ x, f x ∂μ := by
  have hfun : (fun x => birkhoffSum T f n x) = fun x => ∑ k ∈ Finset.range n, (f ∘ T^[k]) x := rfl
  rw [hfun, integral_finsetSum _ fun k _ => (hT.iterate k).integrable_comp_of_integrable hf]
  have hterm : ∀ k : ℕ, ∫ x, f (T^[k] x) ∂μ = ∫ x, f x ∂μ := fun k =>
    integral_comp_measurePreserving (hT.iterate k) hf.aestronglyMeasurable
  simp [hterm]

/-- For `n ≠ 0`, the integral of the `n`-th Birkhoff average equals the integral of `f`. -/
theorem integral_birkhoffAverage (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    (hf : Integrable f μ) {n : ℕ} (hn : n ≠ 0) :
    ∫ x, birkhoffAverage ℝ T f n x ∂μ = ∫ x, f x ∂μ := by
  have hfun : (fun x => birkhoffAverage ℝ T f n x) =
      fun x => (n : ℝ)⁻¹ * birkhoffSum T f n x := by
    ext x; simp [birkhoffAverage]
  rw [hfun, integral_const_mul, integral_birkhoffSum hT hf n, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]

/-- The `L¹` norm of any Birkhoff average is bounded by the `L¹` norm of `f`. -/
theorem integral_abs_birkhoffAverage_le (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    (hf : Integrable f μ) (n : ℕ) :
    ∫ x, |birkhoffAverage ℝ T f n x| ∂μ ≤ ∫ x, |f x| ∂μ := by
  by_cases hn : n = 0
  · subst hn
    simp only [birkhoffAverage, birkhoffSum_zero_apply, smul_zero, abs_zero, integral_zero]
    exact integral_nonneg fun _ => abs_nonneg _
  · have hle : ∀ x, |birkhoffAverage ℝ T f n x| ≤ birkhoffAverage ℝ T (fun y => |f y|) n x := by
      intro x
      simp only [birkhoffAverage, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    have hIntAbs : Integrable (fun x => |f x|) μ := hf.abs
    calc
      ∫ x, |birkhoffAverage ℝ T f n x| ∂μ
          ≤ ∫ x, birkhoffAverage ℝ T (fun y => |f y|) n x ∂μ :=
        integral_mono (integrable_birkhoffAverage hT hf n).abs
          (integrable_birkhoffAverage hT hIntAbs n) hle
      _ = ∫ x, |f x| ∂μ := integral_birkhoffAverage hT hIntAbs hn

/-- If `f =ᵐ[μ] g` and `T` is measure-preserving, then all Birkhoff sums of `f` and `g`
agree simultaneously at almost every point. -/
private theorem ae_forall_birkhoffSum_eq_of_ae_eq (hT : MeasurePreserving T μ μ) {f g : α → ℝ}
    (hfg : f =ᵐ[μ] g) :
    ∀ᵐ x ∂μ, ∀ n, birkhoffSum T f n x = birkhoffSum T g n x := by
  have h_iter : ∀ k : ℕ, ∀ᵐ x ∂μ, f (T^[k] x) = g (T^[k] x) := fun k =>
    (hT.iterate k).quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [ae_all_iff.mpr h_iter] with x hx n
  exact Finset.sum_congr rfl fun k _ => hx k

/-- If `f =ᵐ[μ] g` and `T` is measure-preserving, then all Birkhoff averages of `f` and `g`
agree simultaneously at almost every point. -/
theorem ae_forall_birkhoffAverage_eq_of_ae_eq (hT : MeasurePreserving T μ μ) {f g : α → ℝ}
    (hfg : f =ᵐ[μ] g) :
    ∀ᵐ x ∂μ, ∀ n, birkhoffAverage ℝ T f n x = birkhoffAverage ℝ T g n x := by
  filter_upwards [ae_forall_birkhoffSum_eq_of_ae_eq hT hfg] with x hx n
  simp only [birkhoffAverage, hx n]

/-- `nonnegMaxBirkhoffSum T f n` is integrable whenever `f` is integrable and `T` preserves `μ`. -/
theorem integrable_nonnegMaxBirkhoffSum (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    (hf : Integrable f μ) (n : ℕ) :
    Integrable (nonnegMaxBirkhoffSum T f n) μ := by
  induction n with
  | zero => exact integrable_zero α ℝ μ
  | succ n ih => exact ih.sup (integrable_birkhoffSum hT hf (n + 1))

private theorem measurable_birkhoffSum_of_measurable {f : α → ℝ} (hTm : Measurable T)
    (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffSum T f n) := by
  have hfun : birkhoffSum T f n = fun x => ∑ k ∈ Finset.range n, f (T^[k] x) := rfl
  rw [hfun]
  exact Finset.measurable_sum _ fun k _ => hf.comp (hTm.iterate k)

private theorem nullMeasurableSet_exists_birkhoffSum_pos (hT : MeasurePreserving T μ μ)
    {f : α → ℝ} (hf : Integrable f μ) :
    NullMeasurableSet {x | ∃ n ≥ 1, 0 < birkhoffSum T f n x} μ := by
  let g := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have h_ae : {x | ∃ n ≥ 1, 0 < birkhoffSum T f n x} =ᵐ[μ]
      {x | ∃ n ≥ 1, 0 < birkhoffSum T g n x} := by
    filter_upwards [ae_forall_birkhoffSum_eq_of_ae_eq hT hfg] with x hx
    simp only [eq_iff_iff]
    exact ⟨fun ⟨n, hn, hlt⟩ => ⟨n, hn, hx n ▸ hlt⟩,
      fun ⟨n, hn, hlt⟩ => ⟨n, hn, (hx n).symm ▸ hlt⟩⟩
  have hm : MeasurableSet {x | ∃ n ≥ 1, 0 < birkhoffSum T g n x} := by
    have : {x | ∃ n ≥ 1, 0 < birkhoffSum T g n x} =
        ⋃ n : ℕ, ⋃ (_ : 1 ≤ n), {x | 0 < birkhoffSum T g n x} := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (measurable_birkhoffSum_of_measurable hT.measurable hg_meas n)
  exact hm.nullMeasurableSet.congr h_ae.symm

end MeasureHelpers

section HopfMaximal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

/-- **Hopf Maximal Ergodic Theorem (finite horizon, sandwich form via Garsia's proof).**
For any measure-preserving map `T`, integrable `f : α → ℝ`, horizon `n : ℕ`, and any
null-measurable set `A` satisfying
`{x | ∃ k ∈ Icc 1 n, 0 < birkhoffSum T f k x} ⊆ A ⊆ {x | ∃ k ∈ Icc 1 n, 0 ≤ birkhoffSum T f k x}`,
we have `0 ≤ ∫ x in A, f x ∂μ`. -/
theorem hopf_maximal_ergodic_fin_of_subset (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    (hf : Integrable f μ) (n : ℕ) {A : Set α} (hA : NullMeasurableSet A μ)
    (h_sub : {x | ∃ k ∈ Finset.Icc 1 n, 0 < birkhoffSum T f k x} ⊆ A)
    (h_sup : A ⊆ {x | ∃ k ∈ Finset.Icc 1 n, 0 ≤ birkhoffSum T f k x}) :
    0 ≤ ∫ x in A, f x ∂μ := by
  let G : α → ℝ := nonnegMaxBirkhoffSum T f n
  have hG_int : Integrable G μ := integrable_nonnegMaxBirkhoffSum hT hf n
  have hGT_int : Integrable (G ∘ T) μ := hT.integrable_comp_of_integrable hG_int
  have h_pt : ∀ᵐ x ∂(μ.restrict A), G x - G (T x) ≤ f x := by
    filter_upwards [ae_restrict_mem₀ hA] with x hx
    linarith [nonnegMaxBirkhoffSum_le_add_comp T f (h_sup hx)]
  have h_zero_compl : ∀ x ∉ A, G x = 0 := by
    intro x hx
    apply nonnegMaxBirkhoffSum_eq_zero_of_forall_le
    intro k hk
    by_contra hlt
    exact hx (h_sub ⟨k, hk, not_le.mp hlt⟩)
  have h_int_eq : ∫ x in A, G x ∂μ = ∫ x, G x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero h_zero_compl
  have h_int_le : ∫ x in A, G (T x) ∂μ ≤ ∫ x, G (T x) ∂μ :=
    setIntegral_le_integral hGT_int (ae_of_all μ fun x => nonnegMaxBirkhoffSum_nonneg T f n (T x))
  have h_comp_eq : ∫ x, G (T x) ∂μ = ∫ x, G x ∂μ :=
    integral_comp_measurePreserving hT hG_int.aestronglyMeasurable
  have h_mono : ∫ x in A, (G x - G (T x)) ∂μ ≤ ∫ x in A, f x ∂μ :=
    integral_mono_ae (hG_int.sub hGT_int).integrableOn hf.integrableOn h_pt
  have h_sub_int : ∫ x in A, (G x - G (T x)) ∂μ =
      (∫ x in A, G x ∂μ) - ∫ x in A, G (T x) ∂μ :=
    integral_sub hG_int.integrableOn hGT_int.integrableOn
  linarith

/-- **Hopf Maximal Ergodic Theorem (finite horizon, strict positivity set).** -/
theorem hopf_maximal_ergodic_fin (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    (hf : Integrable f μ) (n : ℕ) :
    0 ≤ ∫ x in {x | ∃ k ∈ Finset.Icc 1 n, 0 < birkhoffSum T f k x}, f x ∂μ := by
  let g := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hS_eq : {x | ∃ k ∈ Finset.Icc 1 n, 0 < birkhoffSum T f k x} =ᵐ[μ]
      {x | ∃ k ∈ Finset.Icc 1 n, 0 < birkhoffSum T g k x} := by
    filter_upwards [ae_forall_birkhoffSum_eq_of_ae_eq hT hfg] with x hx
    simp only [eq_iff_iff]
    exact ⟨fun ⟨k, hk, hpos⟩ => ⟨k, hk, hx k ▸ hpos⟩,
      fun ⟨k, hk, hpos⟩ => ⟨k, hk, (hx k).symm ▸ hpos⟩⟩
  have hA_meas : MeasurableSet {x | ∃ k ∈ Finset.Icc 1 n, 0 < birkhoffSum T g k x} := by
    have : {x | ∃ k ∈ Finset.Icc 1 n, 0 < birkhoffSum T g k x} =
        ⋃ k ∈ Finset.Icc 1 n, {x | 0 < birkhoffSum T g k x} := by
      ext x; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k _ =>
      measurableSet_lt measurable_const (measurable_birkhoffSum_of_measurable hT.measurable hg_meas k)
  exact hopf_maximal_ergodic_fin_of_subset hT hf n
    (hA_meas.nullMeasurableSet.congr hS_eq.symm)
    Subset.rfl
    (fun _ ⟨k, hk, hlt⟩ => ⟨k, hk, hlt.le⟩)

/-- **Hopf Maximal Ergodic Theorem (finite horizon, non-strict positivity set).** -/
theorem hopf_maximal_ergodic_fin_nonneg (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    (hf : Integrable f μ) (n : ℕ) :
    0 ≤ ∫ x in {x | ∃ k ∈ Finset.Icc 1 n, 0 ≤ birkhoffSum T f k x}, f x ∂μ := by
  let g := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hS_eq : {x | ∃ k ∈ Finset.Icc 1 n, 0 ≤ birkhoffSum T f k x} =ᵐ[μ]
      {x | ∃ k ∈ Finset.Icc 1 n, 0 ≤ birkhoffSum T g k x} := by
    filter_upwards [ae_forall_birkhoffSum_eq_of_ae_eq hT hfg] with x hx
    simp only [eq_iff_iff]
    exact ⟨fun ⟨k, hk, hle⟩ => ⟨k, hk, hx k ▸ hle⟩,
      fun ⟨k, hk, hle⟩ => ⟨k, hk, (hx k).symm ▸ hle⟩⟩
  have hA_meas : MeasurableSet {x | ∃ k ∈ Finset.Icc 1 n, 0 ≤ birkhoffSum T g k x} := by
    have : {x | ∃ k ∈ Finset.Icc 1 n, 0 ≤ birkhoffSum T g k x} =
        ⋃ k ∈ Finset.Icc 1 n, {x | 0 ≤ birkhoffSum T g k x} := by
      ext x; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k _ =>
      measurableSet_le measurable_const (measurable_birkhoffSum_of_measurable hT.measurable hg_meas k)
  exact hopf_maximal_ergodic_fin_of_subset hT hf n
    (hA_meas.nullMeasurableSet.congr hS_eq.symm)
    (fun _ ⟨k, hk, hlt⟩ => ⟨k, hk, hlt.le⟩)
    Subset.rfl

private theorem tendsto_setIntegral_iUnion_monotone {f : α → ℝ} (hf : Integrable f μ)
    {E : ℕ → Set α} (hE_meas : ∀ n, MeasurableSet (E n)) (hE_mono : Monotone E) :
    Tendsto (fun n => ∫ x in E n, f x ∂μ) atTop (𝓝 (∫ x in ⋃ n, E n, f x ∂μ)) := by
  have hU_meas : MeasurableSet (⋃ n, E n) := MeasurableSet.iUnion hE_meas
  have h_eq : ∀ n, ∫ x in E n, f x ∂μ = ∫ x, (E n).indicator f x ∂μ := fun n =>
    (integral_indicator (hE_meas n)).symm
  simp_rw [h_eq, ← integral_indicator hU_meas]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => hf.aestronglyMeasurable.indicator (hE_meas n)) hf.norm
    (fun n => ae_of_all μ fun x => ?_) (ae_of_all μ fun x => ?_)
  · by_cases hx : x ∈ E n
    · simp [hx]
    · simp [hx]
  · by_cases hx : x ∈ ⋃ n, E n
    · rcases mem_iUnion.mp hx with ⟨N, hN⟩
      rw [indicator_of_mem hx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (indicator_of_mem (hE_mono hn hN) f).symm
    · rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      have hxn : x ∉ E n := fun h => hx (mem_iUnion.mpr ⟨n, h⟩)
      exact (indicator_of_notMem hxn f).symm

/-- **Hopf Maximal Ergodic Theorem (infinite horizon, strict positivity set).**
For any measure-preserving map `T` and integrable `f : α → ℝ`,
`0 ≤ ∫ x in {x | ∃ n ≥ 1, 0 < birkhoffSum T f n x}, f x ∂μ`. -/
theorem hopf_maximal_ergodic (hT : MeasurePreserving T μ μ) {f : α → ℝ} (hf : Integrable f μ) :
    0 ≤ ∫ x in {x | ∃ n ≥ 1, 0 < birkhoffSum T f n x}, f x ∂μ := by
  let g := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g μ := hf.congr hfg
  let E : ℕ → Set α := fun n => {x | ∃ k ∈ Finset.Icc 1 n, 0 < birkhoffSum T g k x}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n => by
    have : E n = ⋃ k ∈ Finset.Icc 1 n, {x | 0 < birkhoffSum T g k x} := by ext x; simp [E]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k _ =>
      measurableSet_lt measurable_const (measurable_birkhoffSum_of_measurable hT.measurable hg_meas k)
  have hE_mono : Monotone E := by
    intro m n hmn x ⟨k, hk, hpos⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkm.trans hmn⟩, hpos⟩
  have hE_union : (⋃ n, E n) = {x | ∃ n ≥ 1, 0 < birkhoffSum T g n x} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, Finset.mem_Icc, E]
    exact ⟨fun ⟨_, k, ⟨hk1, _⟩, hpos⟩ => ⟨k, hk1, hpos⟩,
      fun ⟨n, hn1, hpos⟩ => ⟨n, n, ⟨hn1, le_rfl⟩, hpos⟩⟩
  have h_tendsto : Tendsto (fun n => ∫ x in E n, g x ∂μ) atTop
      (𝓝 (∫ x in {x | ∃ n ≥ 1, 0 < birkhoffSum T g n x}, g x ∂μ)) := by
    rw [← hE_union]
    exact tendsto_setIntegral_iUnion_monotone hg_int hE_meas hE_mono
  have h_nonneg_g : 0 ≤ ∫ x in {x | ∃ n ≥ 1, 0 < birkhoffSum T g n x}, g x ∂μ :=
    ge_of_tendsto' h_tendsto fun n => hopf_maximal_ergodic_fin hT hg_int n
  have hS_eq : {x | ∃ n ≥ 1, 0 < birkhoffSum T f n x} =ᵐ[μ]
      {x | ∃ n ≥ 1, 0 < birkhoffSum T g n x} := by
    filter_upwards [ae_forall_birkhoffSum_eq_of_ae_eq hT hfg] with x hx
    simp only [eq_iff_iff]
    exact ⟨fun ⟨n, hn, hpos⟩ => ⟨n, hn, hx n ▸ hpos⟩,
      fun ⟨n, hn, hpos⟩ => ⟨n, hn, (hx n).symm ▸ hpos⟩⟩
  rw [setIntegral_congr_set hS_eq, integral_congr_ae (ae_restrict_of_ae hfg)]
  exact h_nonneg_g

/-- **Hopf Maximal Ergodic Theorem (infinite horizon, non-strict positivity set).**
For any measure-preserving map `T` and integrable `f : α → ℝ`,
`0 ≤ ∫ x in {x | ∃ n ≥ 1, 0 ≤ birkhoffSum T f n x}, f x ∂μ`. -/
theorem hopf_maximal_ergodic_nonneg (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    (hf : Integrable f μ) :
    0 ≤ ∫ x in {x | ∃ n ≥ 1, 0 ≤ birkhoffSum T f n x}, f x ∂μ := by
  let g := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g μ := hf.congr hfg
  let E : ℕ → Set α := fun n => {x | ∃ k ∈ Finset.Icc 1 n, 0 ≤ birkhoffSum T g k x}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n => by
    have : E n = ⋃ k ∈ Finset.Icc 1 n, {x | 0 ≤ birkhoffSum T g k x} := by ext x; simp [E]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k _ =>
      measurableSet_le measurable_const (measurable_birkhoffSum_of_measurable hT.measurable hg_meas k)
  have hE_mono : Monotone E := by
    intro m n hmn x ⟨k, hk, hle⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkm.trans hmn⟩, hle⟩
  have hE_union : (⋃ n, E n) = {x | ∃ n ≥ 1, 0 ≤ birkhoffSum T g n x} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, Finset.mem_Icc, E]
    exact ⟨fun ⟨_, k, ⟨hk1, _⟩, hle⟩ => ⟨k, hk1, hle⟩,
      fun ⟨n, hn1, hle⟩ => ⟨n, n, ⟨hn1, le_rfl⟩, hle⟩⟩
  have h_tendsto : Tendsto (fun n => ∫ x in E n, g x ∂μ) atTop
      (𝓝 (∫ x in {x | ∃ n ≥ 1, 0 ≤ birkhoffSum T g n x}, g x ∂μ)) := by
    rw [← hE_union]
    exact tendsto_setIntegral_iUnion_monotone hg_int hE_meas hE_mono
  have h_nonneg_g : 0 ≤ ∫ x in {x | ∃ n ≥ 1, 0 ≤ birkhoffSum T g n x}, g x ∂μ :=
    ge_of_tendsto' h_tendsto fun n => hopf_maximal_ergodic_fin_nonneg hT hg_int n
  have hS_eq : {x | ∃ n ≥ 1, 0 ≤ birkhoffSum T f n x} =ᵐ[μ]
      {x | ∃ n ≥ 1, 0 ≤ birkhoffSum T g n x} := by
    filter_upwards [ae_forall_birkhoffSum_eq_of_ae_eq hT hfg] with x hx
    simp only [eq_iff_iff]
    exact ⟨fun ⟨n, hn, hle⟩ => ⟨n, hn, hx n ▸ hle⟩,
      fun ⟨n, hn, hle⟩ => ⟨n, hn, (hx n).symm ▸ hle⟩⟩
  rw [setIntegral_congr_set hS_eq, integral_congr_ae (ae_restrict_of_ae hfg)]
  exact h_nonneg_g

end HopfMaximal

section InvariantThreshold

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

/-- **Invariant-set Hopf Maximal Ergodic Theorem.**
For any null-measurable almost-invariant set `A`,
`0 ≤ ∫ x in A ∩ {x | ∃ n ≥ 1, 0 < birkhoffSum T f n x}, f x ∂μ`. -/
theorem hopf_maximal_ergodic_invariant_set (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    {A : Set α} (hA : NullMeasurableSet A μ) (hAT : T ⁻¹' A =ᵐ[μ] A)
    (hf : IntegrableOn f A μ) :
    0 ≤ ∫ x in A ∩ {x | ∃ n ≥ 1, 0 < birkhoffSum T f n x}, f x ∂μ := by
  have hTA : MeasurePreserving T (μ.restrict A) (μ.restrict A) :=
    measurePreserving_restrict_of_preimage_ae_eq hT hA hAT
  have h := hopf_maximal_ergodic hTA hf
  have hE_null := nullMeasurableSet_exists_birkhoffSum_pos hTA hf
  rw [Measure.restrict_restrict₀ hE_null, Set.inter_comm] at h
  exact h

/-- **Upper threshold maximal ergodic inequality on an invariant set.**
If `A` is null-measurable, almost `T`-invariant, and of finite measure, and `f` is integrable on `A`,
then on `E_a = {x | ∃ n ≥ 1, a < birkhoffAverage ℝ T f n x}` we have
`0 ≤ ∫ x in A ∩ E_a, (f x - a) ∂μ`. -/
theorem hopf_maximal_ergodic_threshold_gt_sub (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    {A : Set α} (hA : NullMeasurableSet A μ) (hAT : T ⁻¹' A =ᵐ[μ] A)
    (hA_fin : μ A ≠ ∞) (hf : IntegrableOn f A μ) (a : ℝ) :
    0 ≤ ∫ x in A ∩ {x | ∃ n ≥ 1, a < birkhoffAverage ℝ T f n x}, (f x - a) ∂μ := by
  have hTA : MeasurePreserving T (μ.restrict A) (μ.restrict A) :=
    measurePreserving_restrict_of_preimage_ae_eq hT hA hAT
  have : IsFiniteMeasure (μ.restrict A) := ⟨by simp [hA_fin.lt_top]⟩
  have hfa : Integrable (fun x => f x - a) (μ.restrict A) :=
    hf.sub (integrable_const a)
  have h_set : {x | ∃ n ≥ 1, a < birkhoffAverage ℝ T f n x} =
      {x | ∃ n ≥ 1, 0 < birkhoffSum T (fun y => f y - a) n x} := by
    ext x
    simp only [mem_ofPred_eq]
    exact ⟨fun ⟨n, hn, hlt⟩ => ⟨n, hn, (zero_lt_birkhoffSum_sub_const_iff hn x).mpr hlt⟩,
      fun ⟨n, hn, hlt⟩ => ⟨n, hn, (zero_lt_birkhoffSum_sub_const_iff hn x).mp hlt⟩⟩
  have h := hopf_maximal_ergodic hTA hfa
  have hE_null := nullMeasurableSet_exists_birkhoffSum_pos hTA hfa
  rw [Measure.restrict_restrict₀ hE_null, Set.inter_comm, ← h_set] at h
  exact h

/-- **Upper threshold maximal ergodic inequality (integrated form).**
`a * μ.real (A ∩ E_a) ≤ ∫ x in A ∩ E_a, f x ∂μ`. -/
theorem hopf_maximal_ergodic_threshold_gt (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    {A : Set α} (hA : NullMeasurableSet A μ) (hAT : T ⁻¹' A =ᵐ[μ] A)
    (hA_fin : μ A ≠ ∞) (hf : IntegrableOn f A μ) (a : ℝ) :
    a * μ.real (A ∩ {x | ∃ n ≥ 1, a < birkhoffAverage ℝ T f n x}) ≤
      ∫ x in A ∩ {x | ∃ n ≥ 1, a < birkhoffAverage ℝ T f n x}, f x ∂μ := by
  set E := A ∩ {x | ∃ n ≥ 1, a < birkhoffAverage ℝ T f n x}
  have h_sub := hopf_maximal_ergodic_threshold_gt_sub hT hA hAT hA_fin hf a
  have hE_fin : μ E ≠ ∞ := ne_top_of_le_ne_top hA_fin (measure_mono Set.inter_subset_left)
  have : IsFiniteMeasure (μ.restrict E) := ⟨by simp [hE_fin.lt_top]⟩
  have hfE : IntegrableOn f E μ := hf.mono_set Set.inter_subset_left
  rw [integral_sub hfE (integrable_const a), setIntegral_const, smul_eq_mul, mul_comm] at h_sub
  linarith

/-- **Lower threshold maximal ergodic inequality on an invariant set.**
If `A` is null-measurable, almost `T`-invariant, and of finite measure, and `f` is integrable on `A`,
then on `F_b = {x | ∃ n ≥ 1, birkhoffAverage ℝ T f n x < b}` we have
`∫ x in A ∩ F_b, (f x - b) ∂μ ≤ 0`. -/
theorem hopf_maximal_ergodic_threshold_lt_sub (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    {A : Set α} (hA : NullMeasurableSet A μ) (hAT : T ⁻¹' A =ᵐ[μ] A)
    (hA_fin : μ A ≠ ∞) (hf : IntegrableOn f A μ) (b : ℝ) :
    ∫ x in A ∩ {x | ∃ n ≥ 1, birkhoffAverage ℝ T f n x < b}, (f x - b) ∂μ ≤ 0 := by
  have h := hopf_maximal_ergodic_threshold_gt_sub hT hA hAT hA_fin hf.neg (-b)
  have hset : {x | ∃ n ≥ 1, -b < birkhoffAverage ℝ T (-f) n x} =
      {x | ∃ n ≥ 1, birkhoffAverage ℝ T f n x < b} := by
    ext x
    simp only [mem_ofPred_eq, birkhoffAverage_neg_apply, neg_lt_neg_iff]
  rw [hset] at h
  have hfun : (fun x => (-f) x - -b) = fun x => -(f x - b) := by
    ext x; simp; ring
  rw [hfun, integral_neg] at h
  linarith

/-- **Lower threshold maximal ergodic inequality (integrated form).**
`∫ x in A ∩ F_b, f x ∂μ ≤ b * μ.real (A ∩ F_b)`. -/
theorem hopf_maximal_ergodic_threshold_lt (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    {A : Set α} (hA : NullMeasurableSet A μ) (hAT : T ⁻¹' A =ᵐ[μ] A)
    (hA_fin : μ A ≠ ∞) (hf : IntegrableOn f A μ) (b : ℝ) :
    ∫ x in A ∩ {x | ∃ n ≥ 1, birkhoffAverage ℝ T f n x < b}, f x ∂μ ≤
      b * μ.real (A ∩ {x | ∃ n ≥ 1, birkhoffAverage ℝ T f n x < b}) := by
  set F := A ∩ {x | ∃ n ≥ 1, birkhoffAverage ℝ T f n x < b}
  have h_sub := hopf_maximal_ergodic_threshold_lt_sub hT hA hAT hA_fin hf b
  have hF_fin : μ F ≠ ∞ := ne_top_of_le_ne_top hA_fin (measure_mono Set.inter_subset_left)
  have : IsFiniteMeasure (μ.restrict F) := ⟨by simp [hF_fin.lt_top]⟩
  have hfF : IntegrableOn f F μ := hf.mono_set Set.inter_subset_left
  rw [integral_sub hfF (integrable_const b), setIntegral_const, smul_eq_mul, mul_comm] at h_sub
  linarith

end InvariantThreshold

end TruthMines.Core.Dynamics.Ergodic
