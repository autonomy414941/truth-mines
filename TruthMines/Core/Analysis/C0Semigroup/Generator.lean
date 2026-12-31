/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Core.Analysis.C0Semigroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Infinitesimal Generator, Uniqueness, and Laplace Resolvent of `C₀` Contraction Semigroups

This module develops the fundamental theory of the infinitesimal generator of a strongly continuous
(`C₀`) contraction semigroup `T : C0ContractionSemigroup 𝕜 E` on a Banach space `E` over `𝕜`
(`ℝ` or `ℂ`):

* `generatorDomain` and `generator`: the linear subspace `D(A)` of elements where `t ↦ T t x` has a
  right derivative at `0`, and the linear operator `A : D(A) →ₗ[𝕜] E`.
* `integral_mem_generatorDomain`, `generator_integral`, `apply_mem_generatorDomain`,
  `generator_apply_eq`, `hasDerivWithinAt_apply`, `hasDerivAt_apply`, and
  `integral_generator_eq_sub` (Pazy, Theorem 1.2.4).
* `dense_generatorDomain` and `isClosed_generator` (Pazy, Corollary 1.2.5): `D(A)` is
  dense in `E` and the graph of `A` is closed in `E × E`.
* `eq_of_isGenerator` (Pazy, Theorem 1.2.6): two `C₀` contraction semigroups with the same
  generator are equal.
* `laplaceResolvent`, `opNorm_laplaceResolvent_le`, `resolventMap_bijective`,
  `mul_norm_le_resolventMap`, and `laplaceResolvent_sub` (Pazy, Theorem 1.3.1, necessity half):
  for every `r > 0`, `r I - A : D(A) → E` is bijective with bounded inverse given by the Laplace
  transform `R(r) x = ∫ t in Set.Ioi 0, Real.exp (-r * t) • T t x`, satisfying `‖R(r)‖ ≤ r⁻¹`
  and the resolvent identity.

## References

* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Applied Mathematical Sciences 44, Springer (1983), Chapter 1, §§1.2–1.3 (Theorems 1.2.4, 1.2.6,
  1.3.1).
* K.-J. Engel & R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  GTM 194, Springer (2000), Chapter II, §1.
* L. C. Evans, *Partial Differential Equations* (2nd ed.), GSM 19, AMS (2010), Chapter 7, §7.4.1.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Analysis.C0Semigroup

open Filter Topology MeasureTheory Set
open scoped NNReal

variable {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

section GeneratorDefinition

/-- Scalar multiplication by `c : 𝕜` as a continuous `ℝ`-linear endomorphism of `E`. -/
private def smulCLM (c : 𝕜) : E →L[ℝ] E :=
  (c • ContinuousLinearMap.id 𝕜 E).restrictScalars ℝ

private theorem hasDerivWithinAt_smul_const {f : ℝ → E} {y : E} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f y s t) (c : 𝕜) :
    HasDerivWithinAt (fun u => c • f u) (c • y) s t := by
  simpa [smulCLM, Function.comp_def] using
    (smulCLM (E := E) c).hasFDerivAt.comp_hasDerivWithinAt t hf

namespace C0ContractionSemigroup

theorem map_smul_real (T : C0ContractionSemigroup 𝕜 E) (t : ℝ≥0) (r : ℝ) (x : E) :
    T t (r • x) = r • T t x := by
  rw [← algebraMap_smul 𝕜 r x, map_smul, algebraMap_smul]

/-- The domain `D(A)` of the infinitesimal generator of `T`, consisting of all `x : E` for which
the right derivative of `t ↦ T t x` exists at `0`. -/
def generatorDomain (T : C0ContractionSemigroup 𝕜 E) : Submodule 𝕜 E where
  carrier := {x : E | ∃ y : E, HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0}
  zero_mem' := ⟨0, by simpa using hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : E)⟩
  add_mem' := by
    rintro x₁ x₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    refine ⟨y₁ + y₂, ?_⟩
    simpa [map_add] using hy₁.fun_add hy₂
  smul_mem' := by
    rintro c x ⟨y, hy⟩
    refine ⟨c • y, ?_⟩
    simpa [map_smul] using hasDerivWithinAt_smul_const hy c

theorem mem_generatorDomain_iff (T : C0ContractionSemigroup 𝕜 E) (x : E) :
    x ∈ T.generatorDomain ↔
      ∃ y : E, HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0 :=
  Iff.rfl

/-- The infinitesimal generator `A : D(A) →ₗ[𝕜] E` of `T`, defined as the right derivative of
`t ↦ T t x` at `0`. -/
noncomputable def generator (T : C0ContractionSemigroup 𝕜 E) : T.generatorDomain →ₗ[𝕜] E where
  toFun x := derivWithin (fun t : ℝ => T t.toNNReal (x : E)) (Ici 0) 0
  map_add' x₁ x₂ := by
    obtain ⟨y₁, hy₁⟩ := x₁.2
    obtain ⟨y₂, hy₂⟩ := x₂.2
    have hsum : HasDerivWithinAt (fun t : ℝ => T t.toNNReal ((x₁ : E) + (x₂ : E)))
        (y₁ + y₂) (Ici 0) 0 := by
      simpa [map_add] using hy₁.fun_add hy₂
    simp only [Submodule.coe_add]
    rw [hsum.derivWithin (uniqueDiffWithinAt_Ici 0),
      hy₁.derivWithin (uniqueDiffWithinAt_Ici 0),
      hy₂.derivWithin (uniqueDiffWithinAt_Ici 0)]
  map_smul' c x := by
    obtain ⟨y, hy⟩ := x.2
    have hsm : HasDerivWithinAt (fun t : ℝ => T t.toNNReal (c • (x : E)))
        (c • y) (Ici 0) 0 := by
      simpa [map_smul] using hasDerivWithinAt_smul_const hy c
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply]
    rw [hsm.derivWithin (uniqueDiffWithinAt_Ici 0),
      hy.derivWithin (uniqueDiffWithinAt_Ici 0)]

theorem hasDerivWithinAt_generator (T : C0ContractionSemigroup 𝕜 E) (x : T.generatorDomain) :
    HasDerivWithinAt (fun t : ℝ => T t.toNNReal (x : E)) (T.generator x) (Ici 0) 0 := by
  obtain ⟨y, hy⟩ := x.2
  have hEq : T.generator x = y := hy.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [hEq]
  exact hy

theorem generator_eq_of_hasDerivWithinAt (T : C0ContractionSemigroup 𝕜 E) {x y : E}
    (h : HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) :
    T.generator ⟨x, ⟨y, h⟩⟩ = y :=
  h.derivWithin (uniqueDiffWithinAt_Ici 0)

omit [IsScalarTower ℝ 𝕜 E] in
theorem hasDerivWithinAt_Ici_zero_iff_tendsto (T : C0ContractionSemigroup 𝕜 E) (x y : E) :
    HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0 ↔
      Tendsto (fun h : ℝ => h⁻¹ • (T h.toNNReal x - x)) (𝓝[>] 0) (𝓝 y) := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by
    ext t
    simp [lt_iff_le_and_ne, ne_comm]
  rw [hset]
  refine Filter.tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp [slope_def_module, Real.toNNReal_zero]

/-- **Pazy, Theorem 1.2.4(c) (invariance of `D(A)` and commutation):** for `x ∈ D(A)` and
`t : ℝ≥0`, `T t x ∈ D(A)` and `A (T t x) = T t (A x)`. -/
theorem hasDerivWithinAt_apply_zero (T : C0ContractionSemigroup 𝕜 E) (x : T.generatorDomain)
    (t : ℝ≥0) :
    HasDerivWithinAt (fun h : ℝ => T h.toNNReal (T t (x : E))) (T t (T.generator x)) (Ici 0) 0 := by
  have h0 := ((T t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
    (T.hasDerivWithinAt_generator x)
  refine h0.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h _
    simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    exact T.apply_comm h.toNNReal t (x : E)
  · simp [Real.toNNReal_zero]

theorem apply_mem_generatorDomain (T : C0ContractionSemigroup 𝕜 E) (x : T.generatorDomain)
    (t : ℝ≥0) : T t (x : E) ∈ T.generatorDomain :=
  ⟨T t (T.generator x), T.hasDerivWithinAt_apply_zero x t⟩

theorem generator_apply_eq (T : C0ContractionSemigroup 𝕜 E) (x : T.generatorDomain) (t : ℝ≥0) :
    T.generator ⟨T t (x : E), T.apply_mem_generatorDomain x t⟩ = T t (T.generator x) :=
  T.generator_eq_of_hasDerivWithinAt (T.hasDerivWithinAt_apply_zero x t)

/-- Right derivative of `s ↦ T s x` at any `t ≥ 0` for `x ∈ D(A)`. -/
theorem hasDerivWithinAt_Ici_apply (T : C0ContractionSemigroup 𝕜 E) (x : T.generatorDomain)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => T s.toNNReal (x : E))
      (T t.toNNReal (T.generator x)) (Ici t) t := by
  have h0 : HasDerivWithinAt (fun h : ℝ => T h.toNNReal (T t.toNNReal (x : E)))
      (T t.toNNReal (T.generator x)) (Ici 0) ((fun s : ℝ => s - t) t) := by
    simpa only [sub_self] using T.hasDerivWithinAt_apply_zero x t.toNNReal
  have hsub : HasDerivWithinAt (fun s : ℝ => s - t) 1 (Ici t) t :=
    (hasDerivWithinAt_id t (Ici t)).sub_const t
  have hshift := HasDerivWithinAt.scomp (h := fun s : ℝ => s - t) t h0 hsub
    (fun s (hs : t ≤ s) => sub_nonneg.mpr hs)
  simp only [one_smul] at hshift
  refine hshift.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
    simp only [Function.comp_apply]
    rw [← T.map_add_real_apply (sub_nonneg.mpr hs) ht, sub_add_cancel]
  · simp [Real.toNNReal_zero]

/-- Left derivative of `s ↦ T s x` at any `t > 0` for `x ∈ D(A)`. -/
theorem hasDerivWithinAt_Iic_apply (T : C0ContractionSemigroup 𝕜 E) (x : T.generatorDomain)
    {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt (fun s : ℝ => T s.toNNReal (x : E))
      (T t.toNNReal (T.generator x)) (Iic t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right, Metric.tendsto_nhds]
  intro ε hε
  have hright := Metric.tendsto_nhds.mp
    ((T.hasDerivWithinAt_Ici_zero_iff_tendsto (x : E) (T.generator x)).mp
      (T.hasDerivWithinAt_generator x)) (ε / 2) (half_pos hε)
  have hcont := Metric.tendsto_nhds.mp
    ((T.continuous_apply_real (T.generator x)).tendsto t) (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, hright'⟩ := Metric.mem_nhdsWithin_iff.mp hright
  rw [Metric.eventually_nhds_iff] at hcont
  obtain ⟨δ₂, hδ₂, hcont'⟩ := hcont
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
  refine ⟨min t (min δ₁ δ₂), lt_min ht (lt_min hδ₁ hδ₂), ?_⟩
  intro s ⟨hs_dist, hs_lt⟩
  have hs_lt' : s < t := hs_lt
  have hts_pos : 0 < t - s := sub_pos.mpr hs_lt'
  have hts_lt : t - s < min t (min δ₁ δ₂) := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt'), neg_sub] at hs_dist
    exact hs_dist
  have hs_nonneg : 0 ≤ s := by
    have : t - s < t := lt_of_lt_of_le hts_lt (min_le_left _ _)
    linarith
  have h1_mem : t - s ∈ Metric.ball (0 : ℝ) δ₁ ∩ Ioi 0 := by
    refine ⟨?_, hts_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hts_pos]
    exact lt_of_lt_of_le (lt_of_lt_of_le hts_lt (min_le_right _ _)) (min_le_left _ _)
  have h2_dist : dist s t < δ₂ :=
    lt_of_lt_of_le (Metric.mem_ball.mp hs_dist) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hslope_eq :
      slope (fun u : ℝ => T u.toNNReal (x : E)) t s - T t.toNNReal (T.generator x) =
        T s.toNNReal ((t - s)⁻¹ • (T (t - s).toNNReal (x : E) - (x : E)) - T.generator x) +
          (T s.toNNReal (T.generator x) - T t.toNNReal (T.generator x)) := by
    rw [slope_def_module, map_sub, T.map_smul_real, map_sub]
    have hadd : T s.toNNReal (T (t - s).toNNReal (x : E)) = T t.toNNReal (x : E) := by
      rw [← T.map_add_real_apply hs_nonneg hts_pos.le, add_sub_cancel]
    rw [hadd]
    have hneg : (s - t)⁻¹ = -((t - s)⁻¹) := by
      rw [← inv_neg, neg_sub]
    rw [hneg, neg_smul, ← smul_neg, neg_sub]
    abel
  change dist (slope (fun u : ℝ => T u.toNNReal (x : E)) t s) (T t.toNNReal (T.generator x)) < ε
  rw [dist_eq_norm, hslope_eq]
  have hterm1 :
      ‖T s.toNNReal ((t - s)⁻¹ • (T (t - s).toNNReal (x : E) - (x : E)) - T.generator x)‖ <
        ε / 2 := by
    calc
      ‖T s.toNNReal ((t - s)⁻¹ • (T (t - s).toNNReal (x : E) - (x : E)) - T.generator x)‖
        ≤ ‖(t - s)⁻¹ • (T (t - s).toNNReal (x : E) - (x : E)) - T.generator x‖ :=
          T.norm_apply_le _ _
      _ = dist ((t - s)⁻¹ • (T (t - s).toNNReal (x : E) - (x : E))) (T.generator x) :=
          (dist_eq_norm _ _).symm
      _ < ε / 2 := hright' h1_mem
  have hterm2 : ‖T s.toNNReal (T.generator x) - T t.toNNReal (T.generator x)‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact hcont' h2_dist
  calc
    ‖T s.toNNReal ((t - s)⁻¹ • (T (t - s).toNNReal (x : E) - (x : E)) - T.generator x) +
        (T s.toNNReal (T.generator x) - T t.toNNReal (T.generator x))‖
      ≤ ‖T s.toNNReal ((t - s)⁻¹ • (T (t - s).toNNReal (x : E) - (x : E)) - T.generator x)‖ +
          ‖T s.toNNReal (T.generator x) - T t.toNNReal (T.generator x)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

/-- **Pazy, Theorem 1.2.4(c):** for `x ∈ D(A)` and `t > 0`, `s ↦ T s x` is differentiable at `t`
with derivative `T t (A x)`. -/
theorem hasDerivAt_apply (T : C0ContractionSemigroup 𝕜 E) (x : T.generatorDomain)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => T s.toNNReal (x : E)) (T t.toNNReal (T.generator x)) t := by
  have hleft := T.hasDerivWithinAt_Iic_apply x ht
  have hright := T.hasDerivWithinAt_Ici_apply x ht.le
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
  exact hleft.union hright

/-- **Pazy, Theorem 1.2.4(c):** for `x ∈ D(A)` and `t ≥ 0`, `s ↦ T s x` has derivative
`T t (A x)` within `[0, ∞)` at `t`. -/
theorem hasDerivWithinAt_apply (T : C0ContractionSemigroup 𝕜 E) (x : T.generatorDomain)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => T s.toNNReal (x : E))
      (T t.toNNReal (T.generator x)) (Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa [Real.toNNReal_zero] using T.hasDerivWithinAt_generator x
  · exact (T.hasDerivAt_apply x ht_pos).hasDerivWithinAt

end C0ContractionSemigroup

/-- Predicate asserting that an unbounded linear operator `A : D →ₗ[𝕜] E` is the infinitesimal
generator of a `C₀` contraction semigroup `T`. -/
def IsGenerator {D : Submodule 𝕜 E} (A : D →ₗ[𝕜] E) (T : C0ContractionSemigroup 𝕜 E) : Prop :=
  D = T.generatorDomain ∧
    ∀ (x : E) (hx : x ∈ D) (hx' : x ∈ T.generatorDomain), A ⟨x, hx⟩ = T.generator ⟨x, hx'⟩

theorem C0ContractionSemigroup.isGenerator_generator (T : C0ContractionSemigroup 𝕜 E) :
    IsGenerator T.generator T :=
  ⟨rfl, fun _ _ _ => rfl⟩

theorem isGenerator_iff_hasDerivWithinAt {D : Submodule 𝕜 E} (A : D →ₗ[𝕜] E)
    (T : C0ContractionSemigroup 𝕜 E) :
    IsGenerator A T ↔
      (∀ x : D, HasDerivWithinAt (fun t : ℝ => T t.toNNReal (x : E)) (A x) (Ici 0) 0) ∧
      (∀ x y : E, HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0 → x ∈ D) := by
  constructor
  · rintro ⟨hD, hA⟩
    refine ⟨fun x => ?_, fun x y hxy => ?_⟩
    · have hx' : (x : E) ∈ T.generatorDomain := hD ▸ x.2
      rw [hA (x : E) x.2 hx']
      exact T.hasDerivWithinAt_generator ⟨(x : E), hx'⟩
    · rw [hD]
      exact ⟨y, hxy⟩
  · rintro ⟨hderiv, hdom⟩
    have hD : D = T.generatorDomain := by
      ext x
      constructor
      · intro hx
        exact ⟨A ⟨x, hx⟩, hderiv ⟨x, hx⟩⟩
      · rintro ⟨y, hy⟩
        exact hdom x y hy
    refine ⟨hD, fun x hx hx' => ?_⟩
    have h1 := hderiv ⟨x, hx⟩
    have h2 := T.hasDerivWithinAt_generator ⟨x, hx'⟩
    rw [← h1.derivWithin (uniqueDiffWithinAt_Ici 0), h2.derivWithin (uniqueDiffWithinAt_Ici 0)]

end GeneratorDefinition

section CoreProperties

variable [CompleteSpace E]

namespace C0ContractionSemigroup

/-- **Pazy, Theorem 1.2.4(b) (domain membership & value):** for every `x : E` and `t ≥ 0`,
`∫ s in 0..t, T s x` lies in `D(A)` and its image under `A` is `T t x - x`. -/
theorem hasDerivWithinAt_integral (T : C0ContractionSemigroup 𝕜 E) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun h : ℝ => T h.toNNReal (∫ s in (0 : ℝ)..t, T s.toNNReal x))
      (T t.toNNReal x - x) (Ici 0) 0 := by
  rw [T.hasDerivWithinAt_Ici_zero_iff_tendsto]
  have hcont : Continuous (fun s : ℝ => T s.toNNReal x) := T.continuous_apply_real x
  have hderiv_t : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, T s.toNNReal x)
      (T t.toNNReal x) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
  have hderiv_0 : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, T s.toNNReal x) x 0 := by
    simpa [Real.toNNReal_zero] using
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 0)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 0)) hcont.continuousAt
  have hlim_t : Tendsto (fun h : ℝ => h⁻¹ • ∫ s in t..(t + h), T s.toNNReal x)
      (𝓝[>] 0) (𝓝 (T t.toNNReal x)) := by
    have hshift0 : Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝 t) := by
      have h' : Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 (t + 0)) :=
        (continuous_const_add t).tendsto 0
      rw [add_zero] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    have hshift : Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝[≠] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hshift0 (by
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact ne_of_gt (lt_add_of_pos_right t hh))
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hderiv_t).comp hshift
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp only [Function.comp_apply, slope_def_module, add_sub_cancel_left]
    congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t (t + h))]
    abel
  have hlim_0 : Tendsto (fun h : ℝ => h⁻¹ • ∫ s in (0 : ℝ)..h, T s.toNNReal x)
      (𝓝[>] 0) (𝓝 x) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hderiv_0).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun h (hh : 0 < h) => ne_of_gt hh))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp [slope_def_module]
  have hlim := hlim_t.sub hlim_0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hcomm :
      T h.toNNReal (∫ s in (0 : ℝ)..t, T s.toNNReal x) =
        ∫ s in (0 : ℝ)..t, T (s + h).toNNReal x := by
    have h1 := ((T h.toNNReal).restrictScalars ℝ).intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) 0 t)
    change ((T h.toNNReal).restrictScalars ℝ) (∫ s in (0 : ℝ)..t, T s.toNNReal x) = _
    rw [← h1]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 : 0 ≤ s := by
      rw [Set.uIcc_of_le ht] at hs
      exact hs.1
    simp only [ContinuousLinearMap.coe_restrictScalars']
    rw [add_comm s h, T.map_add_real_apply hh.le hs0]
  have hshift : ∫ s in (0 : ℝ)..t, T (s + h).toNNReal x =
      ∫ s in h..(t + h), T s.toNNReal x := by
    simpa [zero_add] using
      intervalIntegral.integral_comp_add_right (f := fun s : ℝ => T s.toNNReal x) (a := 0) (b := t) h
  have hsplit :
      (∫ s in h..(t + h), T s.toNNReal x) - (∫ s in (0 : ℝ)..t, T s.toNNReal x) =
        (∫ s in t..(t + h), T s.toNNReal x) - (∫ s in (0 : ℝ)..h, T s.toNNReal x) := by
    have hA := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 h) (hcont.intervalIntegrable (μ := volume) h (t + h))
    have hB := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 t) (hcont.intervalIntegrable (μ := volume) t (t + h))
    have hAB : (∫ s in (0 : ℝ)..h, T s.toNNReal x) + (∫ s in h..(t + h), T s.toNNReal x) =
        (∫ s in (0 : ℝ)..t, T s.toNNReal x) + (∫ s in t..(t + h), T s.toNNReal x) :=
      hA.trans hB.symm
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, hAB, add_comm])
  rw [hcomm, hshift, hsplit, smul_sub]

theorem integral_mem_generatorDomain (T : C0ContractionSemigroup 𝕜 E) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, T s.toNNReal x) ∈ T.generatorDomain :=
  ⟨T t.toNNReal x - x, T.hasDerivWithinAt_integral x ht⟩

theorem generator_integral (T : C0ContractionSemigroup 𝕜 E) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    T.generator ⟨∫ s in (0 : ℝ)..t, T s.toNNReal x, T.integral_mem_generatorDomain x ht⟩ =
      T t.toNNReal x - x :=
  T.generator_eq_of_hasDerivWithinAt (T.hasDerivWithinAt_integral x ht)

/-- **Pazy, Theorem 1.2.4(d):** for `x ∈ D(A)` and `t ≥ 0`,
`∫ s in 0..t, T s (A x) = T t x - x`. -/
theorem integral_generator_eq_sub (T : C0ContractionSemigroup 𝕜 E) (x : T.generatorDomain)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, T s.toNNReal (T.generator x) = T t.toNNReal (x : E) - (x : E) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (T.continuous_apply_real (x : E)).continuousOn
    (fun s hs => T.hasDerivAt_apply x hs.1)
    ((T.continuous_apply_real (T.generator x)).intervalIntegrable 0 t)
  simpa [Real.toNNReal_zero] using h

/-- **Pazy, Corollary 1.2.5 (density of domain):** the domain `D(A)` of the infinitesimal
generator is dense in `E`. -/
theorem dense_generatorDomain (T : C0ContractionSemigroup 𝕜 E) :
    Dense (T.generatorDomain : Set E) := by
  rw [Metric.dense_iff]
  intro x ε hε
  have hcont : Continuous (fun s : ℝ => T s.toNNReal x) := T.continuous_apply_real x
  have hderiv : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, T s.toNNReal x) x 0 := by
    simpa [Real.toNNReal_zero] using
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 0)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 0)) hcont.continuousAt
  have hlim : Tendsto (fun h : ℝ => h⁻¹ • ∫ s in (0 : ℝ)..h, T s.toNNReal x)
      (𝓝[>] 0) (𝓝 x) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun h (hh : 0 < h) => ne_of_gt hh))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp [slope_def_module]
  have hev := Metric.tendsto_nhds.mp hlim ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let h := δ / 2
  have hh_pos : 0 < h := half_pos hδ
  have hh_lt : h < δ := half_lt_self hδ
  have hh_mem : h ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
    refine ⟨?_, hh_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact hh_lt
  have hy_mem : ((h⁻¹ : ℝ) : 𝕜) • (∫ s in (0 : ℝ)..h, T s.toNNReal x) ∈ T.generatorDomain :=
    T.generatorDomain.smul_mem _ (T.integral_mem_generatorDomain x hh_pos.le)
  refine ⟨((h⁻¹ : ℝ) : 𝕜) • (∫ s in (0 : ℝ)..h, T s.toNNReal x), ?_, hy_mem⟩
  rw [Metric.mem_ball, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
  exact hδ' hh_mem

/-- **Pazy, Corollary 1.2.5 (closedness of generator):** the infinitesimal generator `T.generator`
is a closed operator in `E × E`. -/
theorem isClosed_generator (T : C0ContractionSemigroup 𝕜 E) :
    (⟨T.generatorDomain, T.generator⟩ : E →ₗ.[𝕜] E).IsClosed := by
  rw [linearPMap_isClosed_iff_seq]
  intro u x y hux huy
  have hint_eq : ∀ t : ℝ, 0 ≤ t →
      T t.toNNReal x - x = ∫ s in (0 : ℝ)..t, T s.toNNReal y := by
    intro t ht
    have hlimL : Tendsto (fun n => T t.toNNReal (u n : E) - (u n : E)) atTop
        (𝓝 (T t.toNNReal x - x)) :=
      (((T t.toNNReal).continuous.tendsto x).comp hux).sub hux
    have hlimR : Tendsto (fun n => ∫ s in (0 : ℝ)..t, T s.toNNReal (T.generator (u n))) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, T s.toNNReal y)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact Eventually.of_forall fun n => by simpa using hε
      · have hev := Metric.tendsto_nhds.mp huy (ε / t) (div_pos hε ht_pos)
        filter_upwards [hev] with n hn
        rw [dist_eq_norm, ← intervalIntegral.integral_sub
          ((T.continuous_apply_real (T.generator (u n))).intervalIntegrable 0 t)
          ((T.continuous_apply_real y).intervalIntegrable 0 t)]
        have hbound : ‖∫ s in (0 : ℝ)..t, (T s.toNNReal (T.generator (u n)) - T s.toNNReal y)‖ ≤
            ‖T.generator (u n) - y‖ * |t - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
          rw [← map_sub]
          exact T.norm_apply_le s.toNNReal _
        rw [sub_zero, abs_of_pos ht_pos] at hbound
        calc
          ‖∫ s in (0 : ℝ)..t, (T s.toNNReal (T.generator (u n)) - T s.toNNReal y)‖
            ≤ ‖T.generator (u n) - y‖ * t := hbound
          _ = dist (T.generator (u n)) y * t := by rw [dist_eq_norm]
          _ < (ε / t) * t := mul_lt_mul_of_pos_right hn ht_pos
          _ = ε := div_mul_cancel₀ ε ht_pos.ne'
    have heq_n : ∀ n, T t.toNNReal (u n : E) - (u n : E) =
        ∫ s in (0 : ℝ)..t, T s.toNNReal (T.generator (u n)) :=
      fun n => (T.integral_generator_eq_sub (u n) ht).symm
    exact tendsto_nhds_unique hlimL (hlimR.congr fun n => (heq_n n).symm)
  have hderiv : HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0 := by
    rw [T.hasDerivWithinAt_Ici_zero_iff_tendsto]
    have hcont := T.continuous_apply_real y
    have h0 : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, T s.toNNReal y) y 0 := by
      simpa [Real.toNNReal_zero] using
        intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 0)
          (hcont.stronglyMeasurableAtFilter volume (𝓝 0)) hcont.continuousAt
    have hlim := (hasDerivAt_iff_tendsto_slope.mp h0).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun h (hh : 0 < h) => ne_of_gt hh))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp only [slope_def_module, sub_zero, intervalIntegral.integral_same]
    rw [hint_eq h hh.le]
  exact ⟨⟨y, hderiv⟩, T.generator_eq_of_hasDerivWithinAt hderiv⟩

/-- **Pazy, Theorem 1.2.6 (uniqueness of semigroup):** two `C₀` contraction semigroups sharing the
same infinitesimal generator are equal. -/
theorem eq_of_isGenerator {D : Submodule 𝕜 E} {A : D →ₗ[𝕜] E}
    {S T : C0ContractionSemigroup 𝕜 E} (hS : IsGenerator A S) (hT : IsGenerator A T) :
    S = T := by
  apply C0ContractionSemigroup.ext
  intro t
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2) with ht0 | ht_pos
  · have ht_zero : t = 0 := NNReal.eq ht0.symm
    subst ht_zero
    simp
  · have hEq_on_D : ∀ x : D, S t (x : E) = T t (x : E) := by
      intro x
      have hxS : (x : E) ∈ S.generatorDomain := hS.1 ▸ x.2
      let φ : ℝ → E := fun s => T ((t : ℝ) - s).toNNReal (S s.toNNReal (x : E))
      have hφ_cont : ContinuousOn φ (Icc 0 (t : ℝ)) := by
        have h1 : Continuous (fun s : ℝ => ((t : ℝ) - s, S s.toNNReal (x : E))) :=
          (continuous_const.sub continuous_id).prodMk (S.continuous_apply_real (x : E))
        exact (T.continuous_uncurry_real.comp h1).continuousOn
      have hφ_deriv : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ), HasDerivAt φ 0 s := by
        intro s hs
        have hSx_dom : S s.toNNReal (x : E) ∈ D :=
          hS.1.symm ▸ S.apply_mem_generatorDomain ⟨(x : E), hxS⟩ s.toNNReal
        have hSx_T : S s.toNNReal (x : E) ∈ T.generatorDomain := hT.1 ▸ hSx_dom
        have hTSx_eq : T.generator ⟨S s.toNNReal (x : E), hSx_T⟩ =
            S s.toNNReal (A x) := by
          rw [← hT.2 _ hSx_dom hSx_T, hS.2 _ hSx_dom (hS.1 ▸ hSx_dom),
            S.generator_apply_eq ⟨(x : E), hxS⟩ s.toNNReal, ← hS.2 _ x.2 hxS]
        have hderivS : HasDerivAt (fun u : ℝ => S u.toNNReal (x : E)) (S s.toNNReal (A x)) s := by
          rw [hS.2 _ x.2 hxS]
          exact S.hasDerivAt_apply ⟨(x : E), hxS⟩ hs.1
        have hderivT : HasDerivAt (fun u : ℝ => T ((t : ℝ) - u).toNNReal (S s.toNNReal (x : E)))
            (-T ((t : ℝ) - s).toNNReal (S s.toNNReal (A x))) s := by
          have h1 := T.hasDerivAt_apply ⟨S s.toNNReal (x : E), hSx_T⟩ (sub_pos.mpr hs.2)
          rw [hTSx_eq] at h1
          have h2 := h1.scomp s ((hasDerivAt_const s (t : ℝ)).sub (hasDerivAt_id s))
          simpa [Function.comp_def] using h2
        rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
        intro ε hε
        have hS_lim := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderivS)
          (ε / 3) (by positivity)
        have hT_lim := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderivT)
          (ε / 3) (by positivity)
        have hC_cont : Continuous (fun u : ℝ => T ((t : ℝ) - u).toNNReal (S s.toNNReal (A x))) :=
          (T.continuous_apply_real (S s.toNNReal (A x))).comp (continuous_const.sub continuous_id)
        have hC_lim := Metric.tendsto_nhds.mp (hC_cont.tendsto s) (ε / 3) (by positivity)
        have hC_lim' : ∀ᶠ u in 𝓝[≠] s,
            dist (T ((t : ℝ) - u).toNNReal (S s.toNNReal (A x)))
              (T ((t : ℝ) - s).toNNReal (S s.toNNReal (A x))) < ε / 3 :=
          hC_lim.filter_mono nhdsWithin_le_nhds
        filter_upwards [hS_lim, hT_lim, hC_lim', self_mem_nhdsWithin] with u huS huT huC _
        have hsplit :
            slope φ s u =
              T ((t : ℝ) - u).toNNReal
                (slope (fun v : ℝ => S v.toNNReal (x : E)) s u - S s.toNNReal (A x)) +
              (T ((t : ℝ) - u).toNNReal (S s.toNNReal (A x)) -
                T ((t : ℝ) - s).toNNReal (S s.toNNReal (A x))) +
              (slope (fun v : ℝ => T ((t : ℝ) - v).toNNReal (S s.toNNReal (x : E))) s u -
                (-T ((t : ℝ) - s).toNNReal (S s.toNNReal (A x)))) := by
          simp only [φ, slope_def_module, map_sub, T.map_smul_real, smul_sub, sub_neg_eq_add]
          abel
        rw [dist_zero_right, hsplit]
        have h1 : ‖T ((t : ℝ) - u).toNNReal
            (slope (fun v : ℝ => S v.toNNReal (x : E)) s u - S s.toNNReal (A x))‖ < ε / 3 := by
          calc
            ‖T ((t : ℝ) - u).toNNReal
                (slope (fun v : ℝ => S v.toNNReal (x : E)) s u - S s.toNNReal (A x))‖
              ≤ ‖slope (fun v : ℝ => S v.toNNReal (x : E)) s u - S s.toNNReal (A x)‖ :=
                T.norm_apply_le _ _
            _ = dist _ _ := (dist_eq_norm _ _).symm
            _ < ε / 3 := huS
        have h2 : ‖T ((t : ℝ) - u).toNNReal (S s.toNNReal (A x)) -
            T ((t : ℝ) - s).toNNReal (S s.toNNReal (A x))‖ < ε / 3 := by
          rw [← dist_eq_norm]
          exact huC
        have h3 : ‖slope (fun v : ℝ => T ((t : ℝ) - v).toNNReal (S s.toNNReal (x : E))) s u -
            (-T ((t : ℝ) - s).toNNReal (S s.toNNReal (A x)))‖ < ε / 3 := by
          rw [← dist_eq_norm]
          exact huT
        calc
          ‖T ((t : ℝ) - u).toNNReal
                (slope (fun v : ℝ => S v.toNNReal (x : E)) s u - S s.toNNReal (A x)) +
              (T ((t : ℝ) - u).toNNReal (S s.toNNReal (A x)) -
                T ((t : ℝ) - s).toNNReal (S s.toNNReal (A x))) +
              (slope (fun v : ℝ => T ((t : ℝ) - v).toNNReal (S s.toNNReal (x : E))) s u -
                (-T ((t : ℝ) - s).toNNReal (S s.toNNReal (A x))))‖
            ≤ ‖T ((t : ℝ) - u).toNNReal
                (slope (fun v : ℝ => S v.toNNReal (x : E)) s u - S s.toNNReal (A x)) +
              (T ((t : ℝ) - u).toNNReal (S s.toNNReal (A x)) -
                T ((t : ℝ) - s).toNNReal (S s.toNNReal (A x)))‖ +
              ‖slope (fun v : ℝ => T ((t : ℝ) - v).toNNReal (S s.toNNReal (x : E))) s u -
                (-T ((t : ℝ) - s).toNNReal (S s.toNNReal (A x)))‖ := norm_add_le _ _
          _ ≤ ‖T ((t : ℝ) - u).toNNReal
                (slope (fun v : ℝ => S v.toNNReal (x : E)) s u - S s.toNNReal (A x))‖ +
              ‖T ((t : ℝ) - u).toNNReal (S s.toNNReal (A x)) -
                T ((t : ℝ) - s).toNNReal (S s.toNNReal (A x))‖ +
              ‖slope (fun v : ℝ => T ((t : ℝ) - v).toNNReal (S s.toNNReal (x : E))) s u -
                (-T ((t : ℝ) - s).toNNReal (S s.toNNReal (A x)))‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ < ε / 3 + ε / 3 + ε / 3 := by linarith
          _ = ε := by ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2)
        hφ_cont hφ_deriv (intervalIntegrable_const (c := (0 : E)))
      simp only [intervalIntegral.integral_zero, φ, sub_self, sub_zero, Real.toNNReal_zero,
        Real.toNNReal_coe, T.map_zero_apply, S.map_zero_apply] at hftc
      exact sub_eq_zero.mp hftc.symm
    have hD_dense : Dense (D : Set E) := by
      rw [hS.1]
      exact S.dense_generatorDomain
    exact DFunLike.coe_injective ((S t).continuous.ext_on hD_dense (T t).continuous
      (fun y hy => hEq_on_D ⟨y, hy⟩))

theorem eq_of_generator_eq {S T : C0ContractionSemigroup 𝕜 E} (h : IsGenerator S.generator T) :
    S = T :=
  eq_of_isGenerator S.isGenerator_generator h

end C0ContractionSemigroup

end CoreProperties

section LaplaceResolvent

variable [CompleteSpace E]

namespace C0ContractionSemigroup

omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
theorem integrableOn_exp_smul_apply (T : C0ContractionSemigroup 𝕜 E) {r : ℝ} (hr : 0 < r) (x : E) :
    IntegrableOn (fun t : ℝ => Real.exp (-r * t) • T t.toNNReal x) (Ioi 0) volume := by
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-r * t) * ‖x‖) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).mul_const ‖x‖
  have hcont : Continuous (fun t : ℝ => Real.exp (-r * t) • T t.toNNReal x) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (T.continuous_apply_real x)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (T.norm_apply_le _ x) (Real.exp_pos _).le

omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
theorem norm_integral_exp_smul_apply_le (T : C0ContractionSemigroup 𝕜 E) {r : ℝ} (hr : 0 < r)
    (x : E) :
    ‖∫ t in Ioi (0 : ℝ), Real.exp (-r * t) • T t.toNNReal x‖ ≤ r⁻¹ * ‖x‖ := by
  calc
    ‖∫ t in Ioi (0 : ℝ), Real.exp (-r * t) • T t.toNNReal x‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖Real.exp (-r * t) • T t.toNNReal x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * ‖x‖ := by
        refine setIntegral_mono_on (T.integrableOn_exp_smul_apply hr x).norm
          ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).mul_const ‖x‖) measurableSet_Ioi ?_
        intro t _
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (T.norm_apply_le _ x) (Real.exp_pos _).le
    _ = (∫ t in Ioi (0 : ℝ), Real.exp (-r * t)) * ‖x‖ := integral_mul_const _ _
    _ = r⁻¹ * ‖x‖ := by
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hr) 0]
        simp [div_eq_mul_inv]

/-- The Laplace transform resolvent operator `R(r) x = ∫_{0}^{∞} e^{-r t} T(t) x dt` for `r > 0`
(and `0` for `r ≤ 0`), giving the bounded inverse `(r I - A)⁻¹` of `resolventMap T.generator r`. -/
noncomputable def laplaceResolvent (T : C0ContractionSemigroup 𝕜 E) (r : ℝ) : E →L[𝕜] E :=
  if hr : 0 < r then
    let L : E →ₗ[𝕜] E :=
      { toFun := fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) • T t.toNNReal x
        map_add' := fun x y => by
          have hfun : (fun t : ℝ => Real.exp (-r * t) • T t.toNNReal (x + y)) =
              fun t : ℝ => Real.exp (-r * t) • T t.toNNReal x +
                Real.exp (-r * t) • T t.toNNReal y := by
            ext t
            rw [_root_.map_add, smul_add]
          rw [hfun]
          exact integral_add (T.integrableOn_exp_smul_apply hr x)
            (T.integrableOn_exp_smul_apply hr y)
        map_smul' := fun c x => by
          have hfun : (fun t : ℝ => Real.exp (-r * t) • T t.toNNReal (c • x)) =
              fun t : ℝ => smulCLM (E := E) c (Real.exp (-r * t) • T t.toNNReal x) := by
            ext t
            rw [map_smul, smulCLM, ContinuousLinearMap.coe_restrictScalars', smul_apply,
              ContinuousLinearMap.id_apply, smul_comm]
          rw [hfun]
          exact (smulCLM (E := E) c).integral_comp_comm
            (T.integrableOn_exp_smul_apply hr x) }
    L.mkContinuous r⁻¹ (fun x => T.norm_integral_exp_smul_apply_le hr x)
  else
    0

theorem laplaceResolvent_apply (T : C0ContractionSemigroup 𝕜 E) {r : ℝ} (hr : 0 < r) (x : E) :
    T.laplaceResolvent r x = ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) • T t.toNNReal x := by
  simp [laplaceResolvent, hr]

theorem opNorm_laplaceResolvent_le (T : C0ContractionSemigroup 𝕜 E) {r : ℝ} (hr : 0 < r) :
    ‖T.laplaceResolvent r‖ ≤ r⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le) fun x => ?_
  rw [T.laplaceResolvent_apply hr x]
  exact T.norm_integral_exp_smul_apply_le hr x

omit [CompleteSpace E] in
private theorem integral_Ioi_comp_add_right {f : ℝ → E} {h : ℝ} :
    ∫ t in Ioi (0 : ℝ), f (t + h) = ∫ u in Ioi h, f u := by
  have h1 := MeasureTheory.integral_add_right_eq_self (μ := volume) (fun u => (Ioi h).indicator f u) h
  have h2 : (fun t : ℝ => (Ioi h).indicator f (t + h)) =
      (Ioi (0 : ℝ)).indicator (fun t => f (t + h)) := by
    ext t
    by_cases ht : 0 < t
    · have hth : h < t + h := lt_add_of_pos_left h ht
      rw [Set.indicator_of_mem (show t + h ∈ Ioi h from hth),
        Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
    · have hth : ¬ h < t + h := by linarith
      rw [Set.indicator_of_notMem (show t + h ∉ Ioi h from hth),
        Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, ← h2]
  exact h1

/-- **Pazy, Theorem 1.3.1 (right inverse):** for `r > 0` and `x : E`, `R(r) x ∈ D(A)` and
`(r I - A) (R(r) x) = x`. -/
theorem hasDerivWithinAt_laplaceResolvent (T : C0ContractionSemigroup 𝕜 E) {r : ℝ} (hr : 0 < r)
    (x : E) :
    HasDerivWithinAt (fun h : ℝ => T h.toNNReal (T.laplaceResolvent r x))
      (r • T.laplaceResolvent r x - x) (Ici 0) 0 := by
  rw [T.hasDerivWithinAt_Ici_zero_iff_tendsto]
  let g : ℝ → E := fun t => Real.exp (-r * t) • T t.toNNReal x
  have hg_int : IntegrableOn g (Ioi 0) volume := T.integrableOn_exp_smul_apply hr x
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (T.continuous_apply_real x)
  have hderiv_exp : HasDerivAt (fun h : ℝ => Real.exp (r * h)) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).exp
  have hexp_lim : Tendsto (fun h : ℝ => h⁻¹ * (Real.exp (r * h) - 1)) (𝓝[>] 0) (𝓝 r) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hderiv_exp).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun h (hh : 0 < h) => ne_of_gt hh))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp [slope_def_field, div_eq_inv_mul]
  have hderiv_int0 : HasDerivAt (fun h : ℝ => ∫ t in (0 : ℝ)..h, g t) x 0 := by
    simpa [g, Real.toNNReal_zero] using
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 0)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 0)) hg_cont.continuousAt
  have hint0_lim : Tendsto (fun h : ℝ => h⁻¹ • ∫ t in (0 : ℝ)..h, g t) (𝓝[>] 0) (𝓝 x) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hderiv_int0).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun h (hh : 0 < h) => ne_of_gt hh))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp [slope_def_module]
  have htail_lim : Tendsto (fun h : ℝ => ∫ t in Ioi h, g t) (𝓝[>] 0)
      (𝓝 (T.laplaceResolvent r x)) := by
    have hzero : Tendsto (fun h : ℝ => ∫ t in (0 : ℝ)..h, g t) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun h : ℝ => ∫ t in (0 : ℝ)..h, g t) (𝓝[>] 0)
          (𝓝 (∫ t in (0 : ℝ)..0, g t)) :=
        hderiv_int0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1
    have hsub : Tendsto (fun h : ℝ => T.laplaceResolvent r x - ∫ t in (0 : ℝ)..h, g t)
        (𝓝[>] 0) (𝓝 (T.laplaceResolvent r x - 0)) := tendsto_const_nhds.sub hzero
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hsplit : (∫ t in Ioi (0 : ℝ), g t) =
        (∫ t in Ioc (0 : ℝ) h, g t) + (∫ t in Ioi h, g t) := by
      rw [← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
        (hg_int.mono_set Ioc_subset_Ioi_self) (hg_int.mono_set (Ioi_subset_Ioi hh.le)),
        Ioc_union_Ioi_eq_Ioi hh.le]
    rw [T.laplaceResolvent_apply hr x, intervalIntegral.integral_of_le hh.le, hsplit,
      add_sub_cancel_left]
  have hmain_lim : Tendsto (fun h : ℝ =>
      (h⁻¹ * (Real.exp (r * h) - 1)) • (∫ t in Ioi h, g t) -
        h⁻¹ • (∫ t in (0 : ℝ)..h, g t))
      (𝓝[>] 0) (𝓝 (r • T.laplaceResolvent r x - x)) :=
    (hexp_lim.smul htail_lim).sub hint0_lim
  refine hmain_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hcomm :
      T h.toNNReal (T.laplaceResolvent r x) =
        Real.exp (r * h) • (∫ u in Ioi h, g u) := by
    rw [T.laplaceResolvent_apply hr x]
    have h1 := ((T h.toNNReal).restrictScalars ℝ).integral_comp_comm hg_int
    change ((T h.toNNReal).restrictScalars ℝ) (∫ t in Ioi (0 : ℝ), g t) = _
    rw [← h1]
    have h2 : (∫ t in Ioi (0 : ℝ), ((T h.toNNReal).restrictScalars ℝ) (g t)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (r * h) • g (t + h) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      simp only [g, ContinuousLinearMap.coe_restrictScalars', T.map_smul_real, smul_smul]
      rw [← Real.exp_add, add_comm t h, T.map_add_real_apply hh.le ht.le]
      congr 2
      ring
    rw [h2, integral_smul, integral_Ioi_comp_add_right]
  have hsplit : T.laplaceResolvent r x = (∫ t in (0 : ℝ)..h, g t) + (∫ u in Ioi h, g u) := by
    rw [T.laplaceResolvent_apply hr x, intervalIntegral.integral_of_le hh.le,
      ← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
        (hg_int.mono_set Ioc_subset_Ioi_self) (hg_int.mono_set (Ioi_subset_Ioi hh.le)),
      Ioc_union_Ioi_eq_Ioi hh.le]
  rw [hcomm, hsplit]
  have hsub : Real.exp (r * h) • (∫ u in Ioi h, g u) -
      ((∫ t in (0 : ℝ)..h, g t) + (∫ u in Ioi h, g u)) =
      (Real.exp (r * h) - 1) • (∫ u in Ioi h, g u) - (∫ t in (0 : ℝ)..h, g t) := by
    rw [sub_smul, one_smul]
    abel
  rw [hsub, smul_sub, smul_smul]

theorem laplaceResolvent_mem_generatorDomain (T : C0ContractionSemigroup 𝕜 E) {r : ℝ} (hr : 0 < r)
    (x : E) : T.laplaceResolvent r x ∈ T.generatorDomain :=
  ⟨r • T.laplaceResolvent r x - x, T.hasDerivWithinAt_laplaceResolvent hr x⟩

theorem resolventMap_laplaceResolvent (T : C0ContractionSemigroup 𝕜 E) {r : ℝ} (hr : 0 < r)
    (x : E) :
    resolventMap T.generator r
      ⟨T.laplaceResolvent r x, T.laplaceResolvent_mem_generatorDomain hr x⟩ = x := by
  rw [resolventMap_apply_real]
  have hgen := T.generator_eq_of_hasDerivWithinAt (T.hasDerivWithinAt_laplaceResolvent hr x)
  rw [hgen]
  abel

/-- **Pazy, Theorem 1.3.1 (left inverse):** for `r > 0` and `x ∈ D(A)`,
`R(r) ((r I - A) x) = x`. -/
theorem laplaceResolvent_resolventMap (T : C0ContractionSemigroup 𝕜 E) {r : ℝ} (hr : 0 < r)
    (x : T.generatorDomain) :
    T.laplaceResolvent r (resolventMap T.generator r x) = (x : E) := by
  let f : ℝ → E := fun t => Real.exp (-r * t) • T t.toNNReal (x : E)
  let f' : ℝ → E := fun t => -(Real.exp (-r * t) • T t.toNNReal (resolventMap T.generator r x))
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (T.continuous_apply_real (x : E))
  have hf'_cont : Continuous f' :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (T.continuous_apply_real (resolventMap T.generator r x))).neg
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t (ht : 0 < t)
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-r * s)) (-r * Real.exp (-r * t)) t := by
      have := ((hasDerivAt_id t).const_mul (-r)).exp
      simpa [mul_comm] using this
    have h2 : HasDerivAt (fun s : ℝ => T s.toNNReal (x : E)) (T t.toNNReal (T.generator x)) t :=
      T.hasDerivAt_apply x ht
    have hsm := h1.smul h2
    refine hsm.congr_deriv ?_
    simp only [f', resolventMap_apply_real, map_sub, T.map_smul_real, smul_sub, smul_smul]
    rw [mul_comm (-r) (Real.exp (-r * t)), mul_neg, neg_smul]
    abel
  have hftc : ∀ M : ℝ, 0 ≤ M →
      ∫ t in (0 : ℝ)..M, Real.exp (-r * t) • T t.toNNReal (resolventMap T.generator r x) =
        (x : E) - f M := by
    intro M hM
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hM hf_cont.continuousOn
      (fun t ht => hderiv t ht.1) (hf'_cont.intervalIntegrable 0 M)
    have hneg : ∫ t in (0 : ℝ)..M, f' t =
        -(∫ t in (0 : ℝ)..M, Real.exp (-r * t) • T t.toNNReal (resolventMap T.generator r x)) := by
      simp [f']
    have hf0 : f 0 = (x : E) := by simp [f, Real.toNNReal_zero]
    rw [hneg, hf0] at h
    have h' := congrArg Neg.neg h
    rw [neg_neg, neg_sub] at h'
    exact h'
  have hlimL : Tendsto
      (fun M : ℝ => ∫ t in (0 : ℝ)..M,
        Real.exp (-r * t) • T t.toNNReal (resolventMap T.generator r x))
      atTop (𝓝 (T.laplaceResolvent r (resolventMap T.generator r x))) := by
    rw [T.laplaceResolvent_apply hr]
    exact intervalIntegral_tendsto_integral_Ioi 0
      (T.integrableOn_exp_smul_apply hr (resolventMap T.generator r x)) tendsto_id
  have hlim_fM : Tendsto f atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hexp_zero : Tendsto (fun M : ℝ => Real.exp (-r * M) * ‖(x : E)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℝ => -r * M) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).mul_const ‖(x : E)‖
    refine squeeze_zero (fun M => norm_nonneg _) (fun M => ?_) hexp_zero
    simp only [f, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (T.norm_apply_le _ (x : E)) (Real.exp_pos _).le
  have hlimR : Tendsto (fun M : ℝ => (x : E) - f M) atTop (𝓝 (x : E)) := by
    simpa using tendsto_const_nhds.sub hlim_fM
  have hlimR' : Tendsto
      (fun M : ℝ => ∫ t in (0 : ℝ)..M,
        Real.exp (-r * t) • T t.toNNReal (resolventMap T.generator r x))
      atTop (𝓝 (x : E)) := by
    refine hlimR.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    exact (hftc M hM).symm
  exact tendsto_nhds_unique hlimL hlimR'

/-- **Pazy, Theorem 1.3.1 (necessity):** for every `r > 0`, `r I - A : D(A) → E` is bijective. -/
theorem resolventMap_bijective (T : C0ContractionSemigroup 𝕜 E) {r : ℝ} (hr : 0 < r) :
    Function.Bijective (resolventMap T.generator r) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    rw [← T.laplaceResolvent_resolventMap hr x, ← T.laplaceResolvent_resolventMap hr y, hxy]
  · intro y
    exact ⟨⟨T.laplaceResolvent r y, T.laplaceResolvent_mem_generatorDomain hr y⟩,
      T.resolventMap_laplaceResolvent hr y⟩

/-- **Pazy, Theorem 1.3.1 (resolvent norm bound):** for every `r > 0` and `x ∈ D(A)`,
`r * ‖x‖ ≤ ‖(r I - A) x‖`. -/
theorem mul_norm_le_resolventMap (T : C0ContractionSemigroup 𝕜 E) {r : ℝ} (hr : 0 < r)
    (x : T.generatorDomain) :
    r * ‖(x : E)‖ ≤ ‖resolventMap T.generator r x‖ := by
  have h1 : ‖(x : E)‖ ≤ r⁻¹ * ‖resolventMap T.generator r x‖ := by
    rw [← T.laplaceResolvent_resolventMap hr x]
    calc
      ‖T.laplaceResolvent r (resolventMap T.generator r x)‖
        ≤ ‖T.laplaceResolvent r‖ * ‖resolventMap T.generator r x‖ :=
          (T.laplaceResolvent r).le_opNorm _
      _ ≤ r⁻¹ * ‖resolventMap T.generator r x‖ :=
          mul_le_mul_of_nonneg_right (T.opNorm_laplaceResolvent_le hr) (norm_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 hr.le
  rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h2

/-- **Resolvent identity:** for `r, s > 0`,
`R(r) - R(s) = (s - r) • R(r) ∘L R(s)`. -/
theorem laplaceResolvent_sub (T : C0ContractionSemigroup 𝕜 E) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    T.laplaceResolvent r - T.laplaceResolvent s =
      ((s - r : ℝ) : 𝕜) • (T.laplaceResolvent r).comp (T.laplaceResolvent s) := by
  ext x
  let y : T.generatorDomain := ⟨T.laplaceResolvent s x, T.laplaceResolvent_mem_generatorDomain hs x⟩
  have hdiff : resolventMap T.generator r y = x - ((s - r : ℝ) : 𝕜) • (y : E) := by
    have hs_eq : resolventMap T.generator s y = x := T.resolventMap_laplaceResolvent hs x
    rw [resolventMap_apply] at hs_eq ⊢
    have hsr : ((s - r : ℝ) : 𝕜) = (s : 𝕜) - (r : 𝕜) := by push_cast; rfl
    rw [← hs_eq, hsr, sub_smul]
    abel
  have happly := congrArg (T.laplaceResolvent r) hdiff
  rw [T.laplaceResolvent_resolventMap hr y, map_sub, map_smul] at happly
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, y] at happly ⊢
  have hsub := congrArg (fun z => T.laplaceResolvent r x - z) happly
  simpa using hsub

end C0ContractionSemigroup

end LaplaceResolvent

end TruthMines.Core.Analysis.C0Semigroup
