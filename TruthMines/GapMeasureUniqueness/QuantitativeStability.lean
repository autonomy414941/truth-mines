/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.GapMeasureUniqueness.Uniqueness

/-!
# One-Step Linear-Rank and Multi-Copy Three-Error Quantitative Stability of Finite-Dimensional GAP Measures

This module establishes continuity-free, state-uniform, non-asymptotic three-error quantitative
stability for approximate wave-function ensembles on finite-dimensional complex Hilbert spaces
`ℂ^d` (`d ≥ 1`), directly addressing the finite-dimensional quantitative stability question of
`Open Quantum Problems F20` ("a quantitative stability statement, that a family approximately
satisfying (1)–(3) is close to GAP") and the intermediate-state tested-rank stability regime of
J. Nistal, *Which bath measurements determine the Scrooge ensemble?*, `aiXiv:2612.04111` (12 Dec
2026, §5.6 and §6–7, pp. 18–20):

* **Bounded-Lipschitz Metric & Born-Conditioning Associativity** (`boundedLipschitzDist`,
  `boundedLipschitzDist_bornConditionalMeasure_le_four_mul`,
  `bornConditionalMeasure_bornConditionalMeasure`):
  $$\mathrm{d}_{\mathrm{BL}}(\mu_1, \mu_2) =
    \sup_{\|f\|_\infty \le 1,\, \mathrm{Lip}(f) \le 1}
      \left|\int_{\mathbb{S}(\mathbb{C}^d)} f\,\mathrm{d}\mu_1 -
            \int_{\mathbb{S}(\mathbb{C}^d)} f\,\mathrm{d}\mu_2\right|,$$
  metric separation (`boundedLipschitzDist_eq_zero_iff`), isometric unitary invariance,
  Powers–Størmer GAP continuity (`boundedLipschitzDist_gapMeasure_le`), Lipschitz-`4` contraction
  of Born conditioning, and exact associativity of sequential single-copy Born measurements into
  product frames (`B₂.kron B₃`) without exponential Lipschitz blowup.
* **Trace-Norm Barycenter Equivalence & One-Step Rank-`≤ d` Self-Copy DFT Postulate**
  (`forall_frame_first_moment_le_iff_traceNorm_le`,
  `IsApproxOneStepSelfCopyDFTHereditaryCovariantFamily`,
  `IsApproxSelfCopyDFTHereditaryCovariantFamily`): proves that `ℓ¹` Born first-moment error `≤ ε₁`
  across orthonormal bases is **identically equivalent** to Schatten-1 / trace-norm barycenter error
  `‖𝔼_{ψ~μ(ρ)}[|ψ⟩⟨ψ|] - ρ‖₁ ≤ ε₁`, and formulates one-step linear-rank self-copy DFT heredity
  testing **solely single-copy baths `ρ` of dimension `d` and rank `rank(ρ) ≤ d`** in the fixed
  `d`-dimensional Fourier basis `dftFrame d` across intermediate powers `ρ^{⊗(k+1)} ⊗ ρ → ρ^{⊗(k+1)}`.
  (Under exact covariance, applying `U ρ U*` with `U B = dftFrame d` transports `dftFrame d` to any
  homogeneous single-copy basis `B`, whereas neither independent environment states `ρ₂ ≠ ρ` nor
  multi-copy / entangled joint bath measurements are postulated.)
* **One-Step Linear-Rank (`rank(bath) ≤ d`) Uniform Three-Error Stability Without Continuity**
  (`boundedLipschitzDist_le_oneStepFiniteHorizonBound`,
  `boundedLipschitzDist_le_oneStepUniformStabilityBound`,
  `exists_uniform_delta_approxOneStepSelfCopyDFTHereditary`): whereas Nistal (`aiXiv:2612.04111`)
  proves that fixed finite lists of independent bath spectra fail one-step uniform stability without
  a continuity modulus (Proposition 14, p. 18), that sublinear bath rank `r = o(d)` fails
  dimension-uniform one-step stability (Theorem 15, p. 19), and obtains two-qubit one-step stability
  only for exact `(1)–(2)` (`ε₁ = ε₂ = 0`) under an a priori common continuity modulus
  `ω(‖ρ - σ‖₁) → 0` (§7, pp. 19–20; while §5.6 charges a single `ε` to arbitrarily long whole
  products over an uncountable `G = ℝ_{>0}` bath family), telescoping single-copy rank-`≤ d`
  self-tests (`(4m + 1)ε₃`) up to horizon `m = ⌊(d / ε₃⁴)^{1/5}⌋` (for `ε₃ > 0`, and passing
  `m → ∞` for `ε₃ = 0`) yields the continuity-free, `ρ`-uniform bound
  $$\mathrm{d}_{\mathrm{BL}}\bigl(\mu(\rho),\, \mathrm{GAP}(\rho)\bigr) \;\le\;
    \varepsilon_3 + 5\varepsilon_2 + 14\,(d \varepsilon_3)^{1/5} +
    4\sqrt{\sqrt{2 d \varepsilon_1}} + 4\sqrt{\varepsilon_1}$$
  across **all** `d ≥ 1` and **all** `ρ : DensityMatrix d` (requiring approximate postulates only up
  to finite dimension `d^{m+2}` when `ε₃ > 0`), alongside the sharpened whole-product bound
  `ε₃ + 5ε₂ + 4(2dε₁)^{1/4} + 4√ε₁` (`boundedLipschitzDist_le_uniformStabilityBound`).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric Set Finset Filter
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder ENNReal NNReal Topology

namespace TruthMines.GapMeasureUniqueness

/-! ## Part 1: Bounded-Lipschitz Metric on `Measure (UnitSphere d)` -/

instance instIsProbabilityMeasureBornConditionalMeasure
    {d₁ d₂ : ℕ} [NeZero d₁] (B : OrthonormalFrame d₂)
    (ν : Measure (UnitSphere (d₁ * d₂))) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (bornConditionalMeasure B ν) := by
  refine ⟨?_⟩
  rw [bornConditionalMeasure, Measure.coe_finsetSum, Finset.sum_apply]
  have hterm : ∀ j : Fin d₂,
      ((ν.withDensity (fun Ψ => ENNReal.ofReal (‖partialInnerRight (B j) Ψ.1‖ ^ 2))).map
        (fun Ψ => projSphere (partialInnerRight (B j) Ψ.1))) Set.univ =
      ∫⁻ Ψ, ENNReal.ofReal (‖partialInnerRight (B j) Ψ.1‖ ^ 2) ∂ν := by
    intro j
    have hm : Measurable (fun Ψ : UnitSphere (d₁ * d₂) =>
        projSphere (partialInnerRight (B j) Ψ.1)) :=
      measurable_projSphere.comp
        ((continuous_partialInnerRight (B j)).comp continuous_subtype_val).measurable
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [hterm]
  rw [← lintegral_finsetSum _ fun j _ => by fun_prop]
  have hsum1 : ∀ Ψ : UnitSphere (d₁ * d₂),
      (∑ j : Fin d₂, ENNReal.ofReal (‖partialInnerRight (B j) Ψ.1‖ ^ 2)) = 1 := by
    intro Ψ
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      sum_norm_sq_partialInnerRight B Ψ.1, mem_sphere_zero_iff_norm.mp Ψ.2, one_pow,
      ENNReal.ofReal_one]
  simp_rw [hsum1, lintegral_const, one_mul, measure_univ]

/-- Test function predicate `‖f‖_∞ ≤ 1` and `LipschitzWith 1 f` on `UnitSphere d`. -/
def IsBoundedLipschitzTest {d : ℕ} (f : UnitSphere d → ℝ) : Prop :=
  (∀ ψ : UnitSphere d, |f ψ| ≤ 1) ∧ LipschitzWith 1 f

theorem isBoundedLipschitzTest_zero (d : ℕ) :
    IsBoundedLipschitzTest (fun _ : UnitSphere d => (0 : ℝ)) :=
  ⟨fun _ => by simp, LipschitzWith.of_dist_le_mul fun _ _ => by simp⟩

/-- Bounded-Lipschitz distance `d_BL(μ₁, μ₂)` between measures on `UnitSphere d`. -/
noncomputable def boundedLipschitzDist {d : ℕ}
    (μ₁ μ₂ : Measure (UnitSphere d)) : ℝ :=
  sSup { r : ℝ | ∃ f : UnitSphere d → ℝ, IsBoundedLipschitzTest f ∧
    r = |(∫ ψ, f ψ ∂μ₁) - (∫ ψ, f ψ ∂μ₂)| }

theorem integrable_of_isBoundedLipschitzTest {d : ℕ}
    (μ : Measure (UnitSphere d)) [IsFiniteMeasure μ]
    {f : UnitSphere d → ℝ} (hf : IsBoundedLipschitzTest f) :
    Integrable f μ :=
  Integrable.of_bound hf.2.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun ψ => by simpa [Real.norm_eq_abs] using hf.1 ψ)

theorem abs_integral_le_measureReal_univ {d : ℕ}
    (μ : Measure (UnitSphere d)) [IsFiniteMeasure μ]
    {f : UnitSphere d → ℝ} (hf : IsBoundedLipschitzTest f) :
    |∫ ψ, f ψ ∂μ| ≤ μ.real Set.univ := by
  calc
    |∫ ψ, f ψ ∂μ| ≤ ∫ ψ, |f ψ| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ψ, (1 : ℝ) ∂μ :=
          integral_mono (integrable_of_isBoundedLipschitzTest μ hf).abs
            (integrable_const 1) hf.1
    _ = μ.real Set.univ := by simp

theorem nonempty_boundedLipschitzSet {d : ℕ}
    (μ₁ μ₂ : Measure (UnitSphere d)) :
    ({ r : ℝ | ∃ f : UnitSphere d → ℝ, IsBoundedLipschitzTest f ∧
      r = |(∫ ψ, f ψ ∂μ₁) - (∫ ψ, f ψ ∂μ₂)| }).Nonempty :=
  ⟨0, fun _ => 0, isBoundedLipschitzTest_zero d, by simp⟩

theorem bddAbove_boundedLipschitzSet {d : ℕ}
    (μ₁ μ₂ : Measure (UnitSphere d)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    BddAbove { r : ℝ | ∃ f : UnitSphere d → ℝ, IsBoundedLipschitzTest f ∧
      r = |(∫ ψ, f ψ ∂μ₁) - (∫ ψ, f ψ ∂μ₂)| } := by
  refine ⟨μ₁.real Set.univ + μ₂.real Set.univ, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  calc
    |(∫ ψ, f ψ ∂μ₁) - (∫ ψ, f ψ ∂μ₂)|
        ≤ |∫ ψ, f ψ ∂μ₁| + |∫ ψ, f ψ ∂μ₂| := abs_sub _ _
    _ ≤ μ₁.real Set.univ + μ₂.real Set.univ :=
          add_le_add (abs_integral_le_measureReal_univ μ₁ hf)
            (abs_integral_le_measureReal_univ μ₂ hf)

theorem abs_integral_sub_le_boundedLipschitzDist {d : ℕ}
    (μ₁ μ₂ : Measure (UnitSphere d)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f : UnitSphere d → ℝ} (hf : IsBoundedLipschitzTest f) :
    |(∫ ψ, f ψ ∂μ₁) - (∫ ψ, f ψ ∂μ₂)| ≤ boundedLipschitzDist μ₁ μ₂ :=
  le_csSup (bddAbove_boundedLipschitzSet μ₁ μ₂) ⟨f, hf, rfl⟩

theorem boundedLipschitzDist_le_iff {d : ℕ}
    (μ₁ μ₂ : Measure (UnitSphere d)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {B : ℝ} (hB : 0 ≤ B) :
    boundedLipschitzDist μ₁ μ₂ ≤ B ↔
      ∀ f : UnitSphere d → ℝ, IsBoundedLipschitzTest f →
        |(∫ ψ, f ψ ∂μ₁) - (∫ ψ, f ψ ∂μ₂)| ≤ B := by
  let _ := hB
  constructor
  · intro hle f hf
    exact (abs_integral_sub_le_boundedLipschitzDist μ₁ μ₂ hf).trans hle
  · intro hall
    refine csSup_le (nonempty_boundedLipschitzSet μ₁ μ₂) ?_
    rintro r ⟨f, hf, rfl⟩
    exact hall f hf

theorem boundedLipschitzDist_nonneg {d : ℕ}
    (μ₁ μ₂ : Measure (UnitSphere d)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    0 ≤ boundedLipschitzDist μ₁ μ₂ := by
  have h := abs_integral_sub_le_boundedLipschitzDist μ₁ μ₂ (isBoundedLipschitzTest_zero d)
  simpa using h

@[simp]
theorem boundedLipschitzDist_self {d : ℕ} (μ : Measure (UnitSphere d)) :
    boundedLipschitzDist μ μ = 0 := by
  have hset : { r : ℝ | ∃ f : UnitSphere d → ℝ, IsBoundedLipschitzTest f ∧
      r = |(∫ ψ, f ψ ∂μ) - (∫ ψ, f ψ ∂μ)| } = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ => hr, fun hr => ⟨fun _ => 0, isBoundedLipschitzTest_zero d, hr⟩⟩
  rw [boundedLipschitzDist, hset, csSup_singleton]

theorem boundedLipschitzDist_symm {d : ℕ}
    (μ₁ μ₂ : Measure (UnitSphere d)) :
    boundedLipschitzDist μ₁ μ₂ = boundedLipschitzDist μ₂ μ₁ := by
  unfold boundedLipschitzDist
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, abs_sub_comm]

theorem boundedLipschitzDist_triangle {d : ℕ}
    (μ₁ μ₂ μ₃ : Measure (UnitSphere d))
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃] :
    boundedLipschitzDist μ₁ μ₃ ≤
      boundedLipschitzDist μ₁ μ₂ + boundedLipschitzDist μ₂ μ₃ := by
  rw [boundedLipschitzDist_le_iff μ₁ μ₃
    (add_nonneg (boundedLipschitzDist_nonneg μ₁ μ₂) (boundedLipschitzDist_nonneg μ₂ μ₃))]
  intro f hf
  calc
    |(∫ ψ, f ψ ∂μ₁) - (∫ ψ, f ψ ∂μ₃)|
        ≤ |(∫ ψ, f ψ ∂μ₁) - (∫ ψ, f ψ ∂μ₂)| +
            |(∫ ψ, f ψ ∂μ₂) - (∫ ψ, f ψ ∂μ₃)| := by
          have : (∫ ψ, f ψ ∂μ₁) - (∫ ψ, f ψ ∂μ₃) =
              ((∫ ψ, f ψ ∂μ₁) - (∫ ψ, f ψ ∂μ₂)) +
                ((∫ ψ, f ψ ∂μ₂) - (∫ ψ, f ψ ∂μ₃)) := by ring
          rw [this]
          exact abs_add_le _ _
    _ ≤ boundedLipschitzDist μ₁ μ₂ + boundedLipschitzDist μ₂ μ₃ :=
          add_le_add (abs_integral_sub_le_boundedLipschitzDist μ₁ μ₂ hf)
            (abs_integral_sub_le_boundedLipschitzDist μ₂ μ₃ hf)

theorem boundedLipschitzDist_le_two {d : ℕ}
    (μ₁ μ₂ : Measure (UnitSphere d))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    boundedLipschitzDist μ₁ μ₂ ≤ 2 := by
  rw [boundedLipschitzDist_le_iff μ₁ μ₂ (by norm_num)]
  intro f hf
  calc
    |(∫ ψ, f ψ ∂μ₁) - (∫ ψ, f ψ ∂μ₂)|
        ≤ |∫ ψ, f ψ ∂μ₁| + |∫ ψ, f ψ ∂μ₂| := abs_sub _ _
    _ ≤ μ₁.real Set.univ + μ₂.real Set.univ :=
          add_le_add (abs_integral_le_measureReal_univ μ₁ hf)
            (abs_integral_le_measureReal_univ μ₂ hf)
    _ = 2 := by simp; norm_num

/-- **Exact Metric Separation of Probability Measures on `UnitSphere d`**:
`boundedLipschitzDist μ₁ μ₂ = 0` if and only if `μ₁ = μ₂`. -/
theorem boundedLipschitzDist_eq_zero_iff {d : ℕ}
    (μ₁ μ₂ : Measure (UnitSphere d))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    boundedLipschitzDist μ₁ μ₂ = 0 ↔ μ₁ = μ₂ := by
  constructor
  · intro h0
    apply unitSphere_measure_ext_of_lipschitz
    intro f hf_bdd hf_lip
    have hle := abs_integral_sub_le_boundedLipschitzDist μ₁ μ₂ ⟨hf_bdd, hf_lip⟩
    rw [h0] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  · rintro rfl
    exact boundedLipschitzDist_self μ₁

/-! ### Isometric Unitary Invariance and `bornTestFun` Transfer -/

theorem dist_unitarySphereAct {d : ℕ} (U : UnitaryMat d) (ψ₁ ψ₂ : UnitSphere d) :
    dist (unitarySphereAct U ψ₁) (unitarySphereAct U ψ₂) = dist ψ₁ ψ₂ := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  have hsub : (unitarySphereAct U ψ₁).1 - (unitarySphereAct U ψ₂).1 =
      matApply U.1 (ψ₁.1 - ψ₂.1) := by
    ext i; simp [unitarySphereAct, matApply, Matrix.mulVec_sub]
  rw [hsub, norm_unitary_matApply]

theorem unitarySphereAct_one {d : ℕ} (ψ : UnitSphere d) :
    unitarySphereAct (1 : UnitaryMat d) ψ = ψ := by
  ext i
  simp [unitarySphereAct, matApply]

theorem unitarySphereAct_mul {d : ℕ} (U V : UnitaryMat d) (ψ : UnitSphere d) :
    unitarySphereAct (U * V) ψ = unitarySphereAct U (unitarySphereAct V ψ) := by
  ext i
  simp [unitarySphereAct, matApply, Matrix.mulVec_mulVec]

theorem isBoundedLipschitzTest_comp_unitarySphereAct {d : ℕ}
    {f : UnitSphere d → ℝ} (hf : IsBoundedLipschitzTest f) (U : UnitaryMat d) :
    IsBoundedLipschitzTest (f ∘ unitarySphereAct U) := by
  refine ⟨fun ψ => hf.1 (unitarySphereAct U ψ), ?_⟩
  refine LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ => ?_
  dsimp only [Function.comp_apply]
  have h := hf.2.dist_le_mul (unitarySphereAct U ψ₁) (unitarySphereAct U ψ₂)
  rwa [dist_unitarySphereAct] at h

theorem boundedLipschitzDist_map_unitarySphereAct_le {d : ℕ}
    (μ₁ μ₂ : Measure (UnitSphere d)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (U : UnitaryMat d) :
    boundedLipschitzDist (μ₁.map (unitarySphereAct U)) (μ₂.map (unitarySphereAct U)) ≤
      boundedLipschitzDist μ₁ μ₂ := by
  have : IsFiniteMeasure (μ₁.map (unitarySphereAct U)) :=
    Measure.isFiniteMeasure_map μ₁ (unitarySphereAct U)
  have : IsFiniteMeasure (μ₂.map (unitarySphereAct U)) :=
    Measure.isFiniteMeasure_map μ₂ (unitarySphereAct U)
  rw [boundedLipschitzDist_le_iff _ _ (boundedLipschitzDist_nonneg μ₁ μ₂)]
  intro f hf
  rw [integral_map (measurable_unitarySphereAct U).aemeasurable
      hf.2.continuous.aestronglyMeasurable,
    integral_map (measurable_unitarySphereAct U).aemeasurable
      hf.2.continuous.aestronglyMeasurable]
  exact abs_integral_sub_le_boundedLipschitzDist μ₁ μ₂
    (isBoundedLipschitzTest_comp_unitarySphereAct hf U)

/-- **Isometric Unitary Invariance of `boundedLipschitzDist`** on `Measure (UnitSphere d)`. -/
theorem boundedLipschitzDist_map_unitarySphereAct {d : ℕ}
    (μ₁ μ₂ : Measure (UnitSphere d)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (U : UnitaryMat d) :
    boundedLipschitzDist (μ₁.map (unitarySphereAct U)) (μ₂.map (unitarySphereAct U)) =
      boundedLipschitzDist μ₁ μ₂ := by
  have : IsFiniteMeasure (μ₁.map (unitarySphereAct U)) :=
    Measure.isFiniteMeasure_map μ₁ (unitarySphereAct U)
  have : IsFiniteMeasure (μ₂.map (unitarySphereAct U)) :=
    Measure.isFiniteMeasure_map μ₂ (unitarySphereAct U)
  refine le_antisymm (boundedLipschitzDist_map_unitarySphereAct_le μ₁ μ₂ U) ?_
  have hinv := boundedLipschitzDist_map_unitarySphereAct_le
    (μ₁.map (unitarySphereAct U)) (μ₂.map (unitarySphereAct U)) U⁻¹
  have hmap_inv : ∀ μ : Measure (UnitSphere d),
      (μ.map (unitarySphereAct U)).map (unitarySphereAct U⁻¹) = μ := by
    intro μ
    rw [Measure.map_map (measurable_unitarySphereAct U⁻¹) (measurable_unitarySphereAct U)]
    have hcomp : (unitarySphereAct U⁻¹ ∘ unitarySphereAct U) = id := by
      ext1 ψ
      simp [Function.comp_apply, ← unitarySphereAct_mul, unitarySphereAct_one]
    rw [hcomp, Measure.map_id]
  rwa [hmap_inv μ₁, hmap_inv μ₂] at hinv

/-- Rescaled `bornTestFun B f` has bounded-Lipschitz norm at most `4`:
`|(∫ bornTestFun B f ∂ν₁) - (∫ bornTestFun B f ∂ν₂)| ≤ 4 * boundedLipschitzDist ν₁ ν₂`. -/
theorem abs_integral_bornTestFun_sub_le_four_mul_boundedLipschitzDist
    {d₁ d₂ : ℕ} [NeZero d₁] (B : OrthonormalFrame d₂)
    (ν₁ ν₂ : Measure (UnitSphere (d₁ * d₂)))
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {f : UnitSphere d₁ → ℝ} (hf : IsBoundedLipschitzTest f) :
    |(∫ Ψ, bornTestFun B f Ψ ∂ν₁) - (∫ Ψ, bornTestFun B f Ψ ∂ν₂)| ≤
      4 * boundedLipschitzDist ν₁ ν₂ := by
  let g : UnitSphere (d₁ * d₂) → ℝ := fun Ψ => (1 / 4 : ℝ) * bornTestFun B f Ψ
  have hg : IsBoundedLipschitzTest g := by
    refine ⟨fun Ψ => ?_, ?_⟩
    · dsimp only [g]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have h1 := abs_bornTestFun_le_one B hf.1 Ψ
      linarith
    · refine LipschitzWith.of_dist_le_mul fun Ψ₁ Ψ₂ => ?_
      dsimp only [g]
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
        NNReal.coe_one, one_mul]
      have h4 := (lipschitzWith_four_bornTestFun B hf.1 hf.2).dist_le_mul Ψ₁ Ψ₂
      rw [Real.dist_eq] at h4
      have h4' : |bornTestFun B f Ψ₁ - bornTestFun B f Ψ₂| ≤ 4 * dist Ψ₁ Ψ₂ := by
        simpa using h4
      linarith
  have hle := abs_integral_sub_le_boundedLipschitzDist ν₁ ν₂ hg
  dsimp only [g] at hle
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hle
  linarith

/-- Born conditioning in any orthonormal frame `B` is `4`-Lipschitz in `boundedLipschitzDist`:
`d_BL(bornConditionalMeasure B ν₁, bornConditionalMeasure B ν₂) ≤ 4 * d_BL(ν₁, ν₂)`. -/
theorem boundedLipschitzDist_bornConditionalMeasure_le_four_mul
    {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (B : OrthonormalFrame d₂)
    (ν₁ ν₂ : Measure (UnitSphere (d₁ * d₂)))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    boundedLipschitzDist (bornConditionalMeasure B ν₁) (bornConditionalMeasure B ν₂) ≤
      4 * boundedLipschitzDist ν₁ ν₂ := by
  rw [boundedLipschitzDist_le_iff _ _
    (mul_nonneg (by norm_num) (boundedLipschitzDist_nonneg ν₁ ν₂))]
  intro f hf
  rw [integral_bornConditionalMeasure B ν₁ hf.2.continuous.measurable ⟨1, hf.1⟩,
    integral_bornConditionalMeasure B ν₂ hf.2.continuous.measurable ⟨1, hf.1⟩]
  exact abs_integral_bornTestFun_sub_le_four_mul_boundedLipschitzDist B ν₁ ν₂ hf

/-! ### Dimension-Free Powers–Størmer GAP Continuity in Bounded-Lipschitz Metric -/

/-- **Dimension-Free Powers–Størmer GAP Continuity in `boundedLipschitzDist`**:
`d_BL(GAP(σ), GAP(ρ)) ≤ 4 * ‖√σ - √ρ‖_HS` for all `d ≥ 1` and all `σ, ρ : DensityMatrix d`. -/
theorem boundedLipschitzDist_gapMeasure_le {d : ℕ} [NeZero d]
    (σ ρ : DensityMatrix d) :
    boundedLipschitzDist (gapMeasure σ) (gapMeasure ρ) ≤
      4 * Real.sqrt (frobeniusNormSq (CFC.sqrt σ.mat - CFC.sqrt ρ.mat)) := by
  rw [boundedLipschitzDist_le_iff _ _ (by positivity)]
  intro f hf
  exact abs_integral_gapMeasure_sub_le σ ρ hf.1 hf.2

/-- `ℓ¹` eigenvalue continuity of `gapMeasure` on diagonal density matrices in `boundedLipschitzDist`. -/
theorem boundedLipschitzDist_gapMeasure_diag_le_l1 {d : ℕ} [NeZero d]
    {p q : Fin d → ℝ}
    (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    (hq_nn : ∀ a, 0 ≤ q a) (hq_sum : ∑ a, q a = 1) :
    boundedLipschitzDist
      (gapMeasure (DensityMatrix.diag p hp_nn hp_sum))
      (gapMeasure (DensityMatrix.diag q hq_nn hq_sum)) ≤
      4 * Real.sqrt (∑ a : Fin d, |p a - q a|) := by
  rw [boundedLipschitzDist_le_iff _ _ (by positivity)]
  intro f hf
  exact abs_integral_gapMeasure_diag_sub_le_l1 hp_nn hp_sum hq_nn hq_sum hf.1 hf.2

/-! ## Part 2: Approximate Hereditary Covariant Ensembles and Trace-Norm Barycenter Equivalence -/

/-- Empirical first-moment (barycenter) matrix `𝔼_{ψ ~ ν}[|ψ⟩⟨ψ|]` of a measure `ν` on
`UnitSphere d`, with entries `(barycenterMat ν)_{i,j} = ∫ ψ, ψ_i conj(ψ_j) ∂ν`. -/
noncomputable def barycenterMat {d : ℕ} (ν : Measure (UnitSphere d)) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ∫ ψ : UnitSphere d, ψ.1.ofLp i * star (ψ.1.ofLp j) ∂ν

theorem integrable_coord_mul_star_unitSphere {d : ℕ}
    (ν : Measure (UnitSphere d)) [IsFiniteMeasure ν] (i j : Fin d) :
    Integrable (fun ψ : UnitSphere d => ψ.1.ofLp i * star (ψ.1.ofLp j)) ν := by
  refine Integrable.of_bound
    ((((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).mul
      (continuous_star.comp ((PiLp.continuous_apply 2 _ j).comp
        continuous_subtype_val))).aestronglyMeasurable)
    1 (ae_of_all _ fun ψ => ?_)
  rw [norm_mul, norm_star]
  have hi : ‖ψ.1.ofLp i‖ ≤ 1 := by
    have hsq : ‖ψ.1.ofLp i‖ ^ 2 ≤ ‖ψ.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun b : Fin d => ‖ψ.1.ofLp b‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [mem_sphere_zero_iff_norm.mp ψ.2, one_pow] at hsq
    nlinarith [norm_nonneg (ψ.1.ofLp i)]
  have hj : ‖ψ.1.ofLp j‖ ≤ 1 := by
    have hsq : ‖ψ.1.ofLp j‖ ^ 2 ≤ ‖ψ.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun b : Fin d => ‖ψ.1.ofLp b‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [mem_sphere_zero_iff_norm.mp ψ.2, one_pow] at hsq
    nlinarith [norm_nonneg (ψ.1.ofLp j)]
  nlinarith [norm_nonneg (ψ.1.ofLp i), norm_nonneg (ψ.1.ofLp j)]

theorem isHermitian_barycenterMat {d : ℕ}
    (ν : Measure (UnitSphere d)) [IsFiniteMeasure ν] :
    (barycenterMat ν).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, barycenterMat, Matrix.of_apply]
  have hstar := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
    (integrable_coord_mul_star_unitSphere ν j i)
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.star_def] at hstar ⊢
  rw [← hstar]
  refine integral_congr_ae (ae_of_all _ fun ψ => ?_)
  dsimp only
  rw [map_mul, Complex.conj_conj, mul_comm]

theorem isHermitian_barycenterMat_sub {d : ℕ}
    (ν : Measure (UnitSphere d)) [IsFiniteMeasure ν] (ρ : DensityMatrix d) :
    (barycenterMat ν - ρ.mat).IsHermitian :=
  (isHermitian_barycenterMat ν).sub ρ.posSemidef.isHermitian

theorem integral_inner_sq_eq_barycenterMat {d : ℕ}
    (ν : Measure (UnitSphere d)) [IsFiniteMeasure ν] (u : CHilbert d) :
    ∫ ψ : UnitSphere d, ‖inner ℂ u ψ.1‖ ^ 2 ∂ν =
      (inner ℂ u (matApply (barycenterMat ν) u)).re := by
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun ψ : UnitSphere d =>
        (star (u.ofLp i) * u.ofLp j) * (ψ.1.ofLp i * star (ψ.1.ofLp j))) ν :=
    fun i j => (integrable_coord_mul_star_unitSphere ν i j).const_mul _
  have hexpand : ∀ ψ : UnitSphere d,
      ((‖inner ℂ u ψ.1‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin d, ∑ j : Fin d,
          (star (u.ofLp i) * u.ofLp j) * (ψ.1.ofLp i * star (ψ.1.ofLp j)) := by
    intro ψ
    have h1 : ((‖inner ℂ u ψ.1‖ ^ 2 : ℝ) : ℂ) =
        (inner ℂ u ψ.1) * star (inner ℂ u ψ.1) := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [h1, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hint_tot : Integrable
      (fun ψ : UnitSphere d => ((‖inner ℂ u ψ.1‖ ^ 2 : ℝ) : ℂ)) ν := by
    simp_rw [hexpand]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j
  have hc : ∫ ψ : UnitSphere d, ((‖inner ℂ u ψ.1‖ ^ 2 : ℝ) : ℂ) ∂ν =
      inner ℂ u (matApply (barycenterMat ν) u) := by
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
    simp_rw [integral_finsetSum _ fun j _ => hint_ij _ j, integral_const_mul]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, matApply_ofLp, Matrix.mulVec, barycenterMat, Matrix.of_apply,
      Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hre := (Complex.reCLM.integral_comp_comm hint_tot).symm
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  rw [← hre, hc]

/-- Schatten-1 / trace norm `‖M‖₁ = ∑_j |λ_j(M)|` of a Hermitian `d × d` complex matrix `M`. -/
noncomputable def traceNormHermitian {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) : ℝ :=
  ∑ j : Fin d, |hM.eigenvalues j|

/-- **Spectral / Schur–Horn Characterization of the Hermitian Trace Norm**:
For every Hermitian `d × d` matrix `M`, bounding the `ℓ¹` diagonal sum `∑_k |Re⟨B_k, M B_k⟩| ≤ ε₁`
across all orthonormal frames `B` of `ℂ^d` is **identically equivalent** to `‖M‖₁ ≤ ε₁`. -/
theorem forall_frame_inner_le_iff_traceNormHermitian_le {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) {ε₁ : ℝ} :
    (∀ B : OrthonormalFrame d,
      ∑ k : Fin d, |(inner ℂ (B k) (matApply M (B k))).re| ≤ ε₁) ↔
    traceNormHermitian hM ≤ ε₁ := by
  let E : OrthonormalFrame d := hM.eigenvectorBasis
  have hM_eig : ∀ j : Fin d, matApply M (E j) = ((hM.eigenvalues j : ℂ)) • (E j) := by
    intro j
    ext i
    have hmv := congr_fun (hM.mulVec_eigenvectorBasis j) i
    simpa [E, matApply, RCLike.real_smul_eq_coe_mul] using hmv
  constructor
  · intro hall
    have hE := hall E
    have hterm : ∀ k : Fin d,
        |(inner ℂ (E k) (matApply M (E k))).re| = |hM.eigenvalues k| := by
      intro k
      rw [hM_eig k, inner_smul_right, orthonormal_iff_ite.mp E.orthonormal k k]
      simp
    simpa only [traceNormHermitian, hterm] using hE
  · intro htr B
    have hexp_k : ∀ k : Fin d,
        (inner ℂ (B k) (matApply M (B k))).re =
          ∑ j : Fin d, hM.eigenvalues j * ‖inner ℂ (E j) (B k)‖ ^ 2 := by
      intro k
      have hBk : B k = ∑ j : Fin d, (inner ℂ (E j) (B k)) • (E j) :=
        (E.sum_repr' (B k)).symm
      have hMBk : matApply M (B k) =
          ∑ j : Fin d, ((inner ℂ (E j) (B k)) * (hM.eigenvalues j : ℂ)) • (E j) := by
        conv_lhs => rw [hBk]
        have hlin : ∀ (s : Finset (Fin d)) (g : Fin d → CHilbert d),
            matApply M (∑ j ∈ s, g j) = ∑ j ∈ s, matApply M (g j) := by
          intro s g
          classical
          induction s using Finset.induction_on with
          | empty => ext i; simp [matApply]
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
            ext i
            simp [matApply, Matrix.mulVec_add]
        rw [hlin]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsmul : ∀ (c : ℂ) (v : CHilbert d), matApply M (c • v) = c • matApply M v := by
          intro c v; ext i; simp [matApply, Matrix.mulVec_smul]
        rw [hsmul, hM_eig j, smul_smul]
      conv_lhs => rw [hMBk]
      rw [inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right]
      have hsym : inner ℂ (B k) (E j) = star (inner ℂ (E j) (B k)) := by
        rw [← inner_conj_symm, Complex.star_def]
      rw [hsym]
      have hnorm : (inner ℂ (E j) (B k) * (hM.eigenvalues j : ℂ) *
          star (inner ℂ (E j) (B k))) =
          (((hM.eigenvalues j * ‖inner ℂ (E j) (B k)‖ ^ 2 : ℝ)) : ℂ) := by
        have hc : inner ℂ (E j) (B k) * star (inner ℂ (E j) (B k)) =
            ((‖inner ℂ (E j) (B k)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
        calc
          inner ℂ (E j) (B k) * (hM.eigenvalues j : ℂ) * star (inner ℂ (E j) (B k))
              = (hM.eigenvalues j : ℂ) *
                  (inner ℂ (E j) (B k) * star (inner ℂ (E j) (B k))) := by ring
          _ = (((hM.eigenvalues j * ‖inner ℂ (E j) (B k)‖ ^ 2 : ℝ)) : ℂ) := by
                rw [hc]; push_cast; ring
      rw [hnorm, Complex.ofReal_re]
    calc
      ∑ k : Fin d, |(inner ℂ (B k) (matApply M (B k))).re|
          ≤ ∑ k : Fin d, ∑ j : Fin d,
              |hM.eigenvalues j| * ‖inner ℂ (E j) (B k)‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [hexp_k k]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖inner ℂ (E j) (B k)‖)]
      _ = ∑ j : Fin d, |hM.eigenvalues j| *
            (∑ k : Fin d, ‖inner ℂ (B k) (E j)‖ ^ 2) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← inner_conj_symm (B k) (E j), RCLike.norm_conj]
      _ = traceNormHermitian hM := by
            dsimp only [traceNormHermitian]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hpars : ∑ k : Fin d, ‖inner ℂ (B k) (E j)‖ ^ 2 = ‖E j‖ ^ 2 :=
              B.sum_sq_norm_inner_right (E j)
            have hnorm1 : ‖E j‖ = 1 := E.orthonormal.1 j
            rw [hpars, hnorm1, one_pow, mul_one]
      _ ≤ ε₁ := htr

/-- **Exact Equivalence Between Operational Born-Measurement `ℓ¹` Error and Trace-Norm Barycenter
Error**: for any probability (or finite) measure `ν` on `UnitSphere d` and any `ρ : DensityMatrix d`,
`∀ B, ∑_k |𝔼_{ψ~ν}[|⟨B_k, ψ⟩|²] - ⟨B_k, ρ B_k⟩| ≤ ε₁` holds if and only if the Schatten-1 / trace
norm of `𝔼_{ψ~ν}[|ψ⟩⟨ψ|] - ρ` is at most `ε₁`. -/
theorem forall_frame_first_moment_le_iff_traceNorm_le {d : ℕ}
    (ν : Measure (UnitSphere d)) [IsFiniteMeasure ν]
    (ρ : DensityMatrix d) {ε₁ : ℝ} :
    (∀ B : OrthonormalFrame d,
      ∑ k : Fin d,
        |(∫ ψ : UnitSphere d, ‖inner ℂ (B k) ψ.1‖ ^ 2 ∂ν) -
          (inner ℂ (B k) (matApply ρ.mat (B k))).re| ≤ ε₁) ↔
    traceNormHermitian (isHermitian_barycenterMat_sub ν ρ) ≤ ε₁ := by
  have hsub : ∀ u : CHilbert d,
      (∫ ψ : UnitSphere d, ‖inner ℂ u ψ.1‖ ^ 2 ∂ν) - (inner ℂ u (matApply ρ.mat u)).re =
        (inner ℂ u (matApply (barycenterMat ν - ρ.mat) u)).re := by
    intro u
    rw [integral_inner_sq_eq_barycenterMat ν u, ← Complex.sub_re, ← inner_sub_right]
    congr 2
    ext i
    simp [matApply, Matrix.sub_mulVec]
  simp_rw [hsub]
  exact forall_frame_inner_le_iff_traceNormHermitian_le (isHermitian_barycenterMat_sub ν ρ)

/-- **Approximate One-Step Linear-Rank Self-Copy DFT Hereditary Covariant Family**
(`(ε₁, ε₂, ε₃)`-approximate ensemble on finite-dimensional Hilbert spaces `ℂ^d`):
* `first_moment_l1`: in every orthonormal basis `B` of `ℂ^d`, the `ℓ¹` Born-measurement first-moment
  discrepancy is at most `ε₁` (equivalently, by `forall_frame_first_moment_le_iff_traceNorm_le`, the
  trace-norm barycenter error `‖𝔼_{ψ~μ(ρ)}[|ψ⟩⟨ψ|] - ρ‖₁` is at most `ε₁`);
* `unitary_covariant_approx`: `d_BL(U_* μ(ρ), μ(U ρ U*)) ≤ ε₂` for every `U ∈ U(d)`;
* `one_step_self_dft_hereditary_approx`:
  `d_BL(bornConditionalMeasure (dftFrame d) (μ(ρ^{⊗(k+1)} ⊗ ρ)), μ(ρ^{⊗(k+1)})) ≤ ε₃`
  tested **solely on single-copy baths `ρ` of dimension `d` and rank `rank(ρ) ≤ d`** measured in the
  fixed `d`-dimensional Fourier basis `dftFrame d` across intermediate powers `ρ^{⊗(k+1)}`.

Note on unitary covariance: under exact covariance (`ε₂ = 0`), applying the fixed-DFT rule to
`U ρ U*` with `U B = dftFrame d` transports `dftFrame d` to any single-copy orthonormal basis `B`
(and at `ε₂ > 0`, doing so incurs extra covariance error); what is genuinely excluded is choosing an
independent bath state `ρ₂ ≠ ρ` or testing multi-copy / entangled joint bath measurements in a
single step. -/
structure IsApproxOneStepSelfCopyDFTHereditaryCovariantFamily
    (μ : MeasureFamily) (ε₁ ε₂ ε₃ : ℝ) : Prop where
  isProb : ∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d), IsProbabilityMeasure (μ ρ)
  first_moment_l1 : ∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (B : OrthonormalFrame d),
    ∑ k : Fin d,
      |(∫ ψ : UnitSphere d, ‖inner ℂ (B k) ψ.1‖ ^ 2 ∂(μ ρ)) -
        (inner ℂ (B k) (matApply ρ.mat (B k))).re| ≤ ε₁
  unitary_covariant_approx : ∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (U : UnitaryMat d),
    boundedLipschitzDist ((μ ρ).map (unitarySphereAct U)) (μ (ρ.conj U)) ≤ ε₂
  one_step_self_dft_hereditary_approx : ∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (k : ℕ),
    boundedLipschitzDist
      (bornConditionalMeasure (dftFrame d)
        (μ ((tensorPowDensity ρ k).kron ρ)))
      (μ (tensorPowDensity ρ k)) ≤ ε₃

/-- **Approximate Multi-Copy Self-Copy DFT Hereditary Covariant Family**: charges a single
discrepancy `ε₃` to `(m + 1)`-copy self-tests `ρ ⊗ ρ^{⊗(m+1)}` in `dftProdFrame d m`.
(Under exact covariance `ε₂ = 0`, rotating `ρ` transports `dftProdFrame d m` to homogeneous
`B^{⊗(m+1)}`, while neither independent bath states `ρ₂ ≠ ρ` nor heterogeneous per-copy or entangled
joint bath frames are postulated.) -/
structure IsApproxSelfCopyDFTHereditaryCovariantFamily
    (μ : MeasureFamily) (ε₁ ε₂ ε₃ : ℝ) : Prop where
  isProb : ∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d), IsProbabilityMeasure (μ ρ)
  first_moment_l1 : ∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (B : OrthonormalFrame d),
    ∑ k : Fin d,
      |(∫ ψ : UnitSphere d, ‖inner ℂ (B k) ψ.1‖ ^ 2 ∂(μ ρ)) -
        (inner ℂ (B k) (matApply ρ.mat (B k))).re| ≤ ε₁
  unitary_covariant_approx : ∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (U : UnitaryMat d),
    boundedLipschitzDist ((μ ρ).map (unitarySphereAct U)) (μ (ρ.conj U)) ≤ ε₂
  self_dft_hereditary_approx : ∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (m : ℕ),
    boundedLipschitzDist
      (bornConditionalMeasure (dftProdFrame d m)
        (μ (ρ.kron (tensorPowDensity ρ m))))
      (μ ρ) ≤ ε₃

theorem IsApproxOneStepSelfCopyDFTHereditaryCovariantFamily.ε₁_nonneg
    {μ : MeasureFamily} {ε₁ ε₂ ε₃ : ℝ}
    (hμ : IsApproxOneStepSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃) :
    0 ≤ ε₁ := by
  let p1 : Fin 1 → ℝ := fun _ => 1
  have hp1_nn : ∀ a : Fin 1, 0 ≤ p1 a := fun _ => by norm_num
  have hp1_sum : ∑ a : Fin 1, p1 a = 1 := by simp [p1]
  let ρ1 := DensityMatrix.diag p1 hp1_nn hp1_sum
  have h := hμ.first_moment_l1 ρ1 (EuclideanSpace.basisFun (Fin 1) ℂ)
  exact (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans h

theorem IsApproxOneStepSelfCopyDFTHereditaryCovariantFamily.ε₂_nonneg
    {μ : MeasureFamily} {ε₁ ε₂ ε₃ : ℝ}
    (hμ : IsApproxOneStepSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃) :
    0 ≤ ε₂ := by
  let p1 : Fin 1 → ℝ := fun _ => 1
  have hp1_nn : ∀ a : Fin 1, 0 ≤ p1 a := fun _ => by norm_num
  have hp1_sum : ∑ a : Fin 1, p1 a = 1 := by simp [p1]
  let ρ1 := DensityMatrix.diag p1 hp1_nn hp1_sum
  have : IsProbabilityMeasure (μ ρ1) := hμ.isProb ρ1
  have : IsProbabilityMeasure (μ (ρ1.conj 1)) := hμ.isProb (ρ1.conj 1)
  have : IsFiniteMeasure ((μ ρ1).map (unitarySphereAct (1 : UnitaryMat 1))) :=
    Measure.isFiniteMeasure_map (μ ρ1) (unitarySphereAct 1)
  exact (boundedLipschitzDist_nonneg _ _).trans (hμ.unitary_covariant_approx ρ1 1)

theorem IsApproxOneStepSelfCopyDFTHereditaryCovariantFamily.ε₃_nonneg
    {μ : MeasureFamily} {ε₁ ε₂ ε₃ : ℝ}
    (hμ : IsApproxOneStepSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃) :
    0 ≤ ε₃ := by
  let p1 : Fin 1 → ℝ := fun _ => 1
  have hp1_nn : ∀ a : Fin 1, 0 ≤ p1 a := fun _ => by norm_num
  have hp1_sum : ∑ a : Fin 1, p1 a = 1 := by simp [p1]
  let ρ1 := DensityMatrix.diag p1 hp1_nn hp1_sum
  have : IsProbabilityMeasure (μ (tensorPowDensity ρ1 0)) := hμ.isProb (tensorPowDensity ρ1 0)
  have : IsProbabilityMeasure (μ ((tensorPowDensity ρ1 0).kron ρ1)) :=
    hμ.isProb ((tensorPowDensity ρ1 0).kron ρ1)
  exact (boundedLipschitzDist_nonneg _ _).trans
    (hμ.one_step_self_dft_hereditary_approx ρ1 0)

theorem IsApproxSelfCopyDFTHereditaryCovariantFamily.ε₁_nonneg
    {μ : MeasureFamily} {ε₁ ε₂ ε₃ : ℝ}
    (hμ : IsApproxSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃) :
    0 ≤ ε₁ := by
  let p1 : Fin 1 → ℝ := fun _ => 1
  have hp1_nn : ∀ a : Fin 1, 0 ≤ p1 a := fun _ => by norm_num
  have hp1_sum : ∑ a : Fin 1, p1 a = 1 := by simp [p1]
  let ρ1 := DensityMatrix.diag p1 hp1_nn hp1_sum
  have h := hμ.first_moment_l1 ρ1 (EuclideanSpace.basisFun (Fin 1) ℂ)
  exact (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans h

theorem IsApproxSelfCopyDFTHereditaryCovariantFamily.ε₂_nonneg
    {μ : MeasureFamily} {ε₁ ε₂ ε₃ : ℝ}
    (hμ : IsApproxSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃) :
    0 ≤ ε₂ := by
  let p1 : Fin 1 → ℝ := fun _ => 1
  have hp1_nn : ∀ a : Fin 1, 0 ≤ p1 a := fun _ => by norm_num
  have hp1_sum : ∑ a : Fin 1, p1 a = 1 := by simp [p1]
  let ρ1 := DensityMatrix.diag p1 hp1_nn hp1_sum
  have : IsProbabilityMeasure (μ ρ1) := hμ.isProb ρ1
  have : IsProbabilityMeasure (μ (ρ1.conj 1)) := hμ.isProb (ρ1.conj 1)
  have : IsFiniteMeasure ((μ ρ1).map (unitarySphereAct (1 : UnitaryMat 1))) :=
    Measure.isFiniteMeasure_map (μ ρ1) (unitarySphereAct 1)
  exact (boundedLipschitzDist_nonneg _ _).trans (hμ.unitary_covariant_approx ρ1 1)

theorem IsApproxSelfCopyDFTHereditaryCovariantFamily.ε₃_nonneg
    {μ : MeasureFamily} {ε₁ ε₂ ε₃ : ℝ}
    (hμ : IsApproxSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃) :
    0 ≤ ε₃ := by
  let p1 : Fin 1 → ℝ := fun _ => 1
  have hp1_nn : ∀ a : Fin 1, 0 ≤ p1 a := fun _ => by norm_num
  have hp1_sum : ∑ a : Fin 1, p1 a = 1 := by simp [p1]
  let ρ1 := DensityMatrix.diag p1 hp1_nn hp1_sum
  have : IsProbabilityMeasure (μ ρ1) := hμ.isProb ρ1
  have : IsProbabilityMeasure (μ (ρ1.kron (tensorPowDensity ρ1 0))) :=
    hμ.isProb (ρ1.kron (tensorPowDensity ρ1 0))
  exact (boundedLipschitzDist_nonneg _ _).trans
    (hμ.self_dft_hereditary_approx ρ1 0)

/-- Every exact `IsCovariantFirstMomentFamily` has zero Born-measurement `ℓ¹` first-moment error
in every orthonormal basis `B : OrthonormalFrame d`. -/
theorem IsCovariantFirstMomentFamily.first_moment_inner_sq_eq
    {μ : MeasureFamily} (hμ : IsCovariantFirstMomentFamily μ)
    {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (u : CHilbert d) :
    ∫ ψ : UnitSphere d, ‖inner ℂ u ψ.1‖ ^ 2 ∂(μ ρ) =
      (inner ℂ u (matApply ρ.mat u)).re := by
  have : IsProbabilityMeasure (μ ρ) := hμ.isProb ρ
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun ψ : UnitSphere d =>
        (star (u.ofLp i) * u.ofLp j) * (ψ.1.ofLp i * star (ψ.1.ofLp j))) (μ ρ) := by
    intro i j
    refine Integrable.of_bound
      ((((((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).mul
        (continuous_star.comp ((PiLp.continuous_apply 2 _ j).comp
          continuous_subtype_val)))).const_mul _).aestronglyMeasurable)
      (‖star (u.ofLp i) * u.ofLp j‖)
      (ae_of_all _ fun ψ => ?_)
    rw [norm_mul]
    have hi : ‖ψ.1.ofLp i‖ ≤ 1 := by
      have hsq : ‖ψ.1.ofLp i‖ ^ 2 ≤ ‖ψ.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (f := fun b : Fin d => ‖ψ.1.ofLp b‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [mem_sphere_zero_iff_norm.mp ψ.2, one_pow] at hsq
      nlinarith [norm_nonneg (ψ.1.ofLp i)]
    have hj : ‖ψ.1.ofLp j‖ ≤ 1 := by
      have hsq : ‖ψ.1.ofLp j‖ ^ 2 ≤ ‖ψ.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (f := fun b : Fin d => ‖ψ.1.ofLp b‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      rw [mem_sphere_zero_iff_norm.mp ψ.2, one_pow] at hsq
      nlinarith [norm_nonneg (ψ.1.ofLp j)]
    have hprod : ‖ψ.1.ofLp i * star (ψ.1.ofLp j)‖ ≤ 1 := by
      rw [norm_mul, norm_star]
      nlinarith [norm_nonneg (ψ.1.ofLp i), norm_nonneg (ψ.1.ofLp j)]
    exact mul_le_of_le_one_right (norm_nonneg _) hprod
  have hexpand : ∀ ψ : UnitSphere d,
      ((‖inner ℂ u ψ.1‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin d, ∑ j : Fin d,
          (star (u.ofLp i) * u.ofLp j) * (ψ.1.ofLp i * star (ψ.1.ofLp j)) := by
    intro ψ
    have h1 : ((‖inner ℂ u ψ.1‖ ^ 2 : ℝ) : ℂ) =
        (inner ℂ u ψ.1) * star (inner ℂ u ψ.1) := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [h1, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hint_tot : Integrable
      (fun ψ : UnitSphere d => ((‖inner ℂ u ψ.1‖ ^ 2 : ℝ) : ℂ)) (μ ρ) := by
    simp_rw [hexpand]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j
  have hc : ∫ ψ : UnitSphere d, ((‖inner ℂ u ψ.1‖ ^ 2 : ℝ) : ℂ) ∂(μ ρ) =
      inner ℂ u (matApply ρ.mat u) := by
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
    simp_rw [integral_finsetSum _ fun j _ => hint_ij _ j, integral_const_mul,
      hμ.first_moment ρ]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, matApply_ofLp, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hre := (Complex.reCLM.integral_comp_comm hint_tot).symm
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  rw [← hre, hc]

theorem IsSelfCopyDFTHereditaryCovariantFamily.toIsApproxSelfCopyDFTHereditaryCovariantFamily
    {μ : MeasureFamily} (hμ : IsSelfCopyDFTHereditaryCovariantFamily μ) :
    IsApproxSelfCopyDFTHereditaryCovariantFamily μ 0 0 0 where
  isProb := hμ.isProb
  first_moment_l1 := fun ρ B => by
    have h0 : ∀ k : Fin _,
        |(∫ ψ : UnitSphere _, ‖inner ℂ (B k) ψ.1‖ ^ 2 ∂(μ ρ)) -
          (inner ℂ (B k) (matApply ρ.mat (B k))).re| = 0 := fun k => by
      rw [hμ.toIsCovariantFirstMomentFamily.first_moment_inner_sq_eq ρ (B k), sub_self, abs_zero]
    simp_rw [h0, Finset.sum_const_zero, le_rfl]
  unitary_covariant_approx := fun ρ U => by
    rw [hμ.unitary_covariant ρ U, boundedLipschitzDist_self]
  self_dft_hereditary_approx := fun ρ m => by
    rw [hμ.self_dft_hereditary ρ m, boundedLipschitzDist_self]

theorem IsHereditaryCovariantFamily.toIsApproxOneStepSelfCopyDFTHereditaryCovariantFamily
    {μ : MeasureFamily} (hμ : IsHereditaryCovariantFamily μ) :
    IsApproxOneStepSelfCopyDFTHereditaryCovariantFamily μ 0 0 0 where
  isProb := hμ.isProb
  first_moment_l1 :=
    hμ.toIsSelfCopyDFTHereditaryCovariantFamily.toIsApproxSelfCopyDFTHereditaryCovariantFamily.first_moment_l1
  unitary_covariant_approx := fun ρ U => by
    rw [hμ.unitary_covariant ρ U, boundedLipschitzDist_self]
  one_step_self_dft_hereditary_approx := fun ρ k => by
    rw [hμ.hereditary (tensorPowDensity ρ k) ρ (dftFrame _), boundedLipschitzDist_self]

/-- Non-vacuity at `(0, 0, 0)`: `gapMeasure` satisfies both the one-step linear-rank self-copy DFT
postulate and the multi-copy self-copy DFT postulate at `(0, 0, 0)`. -/
theorem gapMeasure_isApproxOneStepSelfCopyDFTHereditaryCovariantFamily :
    IsApproxOneStepSelfCopyDFTHereditaryCovariantFamily (@gapMeasure) 0 0 0 :=
  gapMeasure_isHereditaryCovariantFamily.toIsApproxOneStepSelfCopyDFTHereditaryCovariantFamily

theorem gapMeasure_isApproxSelfCopyDFTHereditaryCovariantFamily :
    IsApproxSelfCopyDFTHereditaryCovariantFamily (@gapMeasure) 0 0 0 :=
  gapMeasure_isHereditaryCovariantFamily.toIsSelfCopyDFTHereditaryCovariantFamily.toIsApproxSelfCopyDFTHereditaryCovariantFamily

/-! ### Standard Computational Basis Extraction of `ℓ¹` First-Moment Error -/

theorem sum_abs_coord_first_moment_le
    {D : ℕ} [NeZero D] {ν : Measure (UnitSphere D)} {σ : DensityMatrix D} {ε₁ : ℝ}
    (h : ∀ B : OrthonormalFrame D,
      ∑ k : Fin D,
        |(∫ ψ : UnitSphere D, ‖inner ℂ (B k) ψ.1‖ ^ 2 ∂ν) -
          (inner ℂ (B k) (matApply σ.mat (B k))).re| ≤ ε₁) :
    ∑ k : Fin D,
      |(∫ ψ : UnitSphere D, ‖ψ.1.ofLp k‖ ^ 2 ∂ν) - (σ.mat k k).re| ≤ ε₁ := by
  let B0 : OrthonormalFrame D := EuclideanSpace.basisFun (Fin D) ℂ
  have hB0 := h B0
  have hterm : ∀ k : Fin D,
      |(∫ ψ : UnitSphere D, ‖inner ℂ (B0 k) ψ.1‖ ^ 2 ∂ν) -
        (inner ℂ (B0 k) (matApply σ.mat (B0 k))).re| =
      |(∫ ψ : UnitSphere D, ‖ψ.1.ofLp k‖ ^ 2 ∂ν) - (σ.mat k k).re| := by
    intro k
    dsimp only [B0]
    rw [EuclideanSpace.basisFun_apply]
    have h1 : ∀ ψ : UnitSphere D,
        ‖inner ℂ (EuclideanSpace.single k (1 : ℂ)) ψ.1‖ ^ 2 = ‖ψ.1.ofLp k‖ ^ 2 := by
      intro ψ
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    have h2 : inner ℂ (EuclideanSpace.single k (1 : ℂ))
        (matApply σ.mat (EuclideanSpace.single k (1 : ℂ))) = σ.mat k k := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul, matApply_ofLp]
      simp [Matrix.mulVec, dotProduct]
    simp_rw [h1, h2]
  simpa only [hterm] using hB0

/-! ### Exact Associativity of Sequential Born Conditioning and One-Step Rank-`≤ d` Telescoping -/

/-- Isometric Hilbert-space dimension cast along `h : M = N`. -/
def castVec {M N : ℕ} (h : M = N) (x : CHilbert M) : CHilbert N :=
  WithLp.toLp 2 (fun i : Fin N => x.ofLp (Fin.cast h.symm i))

theorem norm_castVec {M N : ℕ} (h : M = N) (x : CHilbert M) :
    ‖castVec h x‖ = ‖x‖ := by
  subst h; rfl

/-- Isometric unit-sphere cast along `h : M = N`. -/
def castSphere {M N : ℕ} (h : M = N) (Ψ : UnitSphere M) : UnitSphere N :=
  ⟨castVec h Ψ.1, by
    rw [mem_sphere_zero_iff_norm, norm_castVec]
    exact mem_sphere_zero_iff_norm.mp Ψ.2⟩

theorem measurable_castSphere {M N : ℕ} (h : M = N) :
    Measurable (castSphere h) := by
  subst h; exact measurable_id

theorem map_castSphere_mu {M N : ℕ} [NeZero M] [NeZero N] (h : M = N)
    (μ : MeasureFamily) (σ₁ : DensityMatrix M) (σ₂ : DensityMatrix N)
    (hmat : ∀ i j : Fin N, σ₂.mat i j = σ₁.mat (Fin.cast h.symm i) (Fin.cast h.symm j)) :
    (μ σ₁).map (castSphere h) = μ σ₂ := by
  subst h
  have hσ : σ₁ = σ₂ := by
    cases σ₁; cases σ₂
    simp only [DensityMatrix.mk.injEq] at hmat ⊢
    ext i j; exact (hmat i j).symm
  subst hσ
  have hid : (castSphere (rfl : M = M)) = id := by
    ext Ψ i; rfl
  rw [hid, Measure.map_id]

theorem boundedLipschitzDist_map_castSphere {M N : ℕ} [NeZero M] [NeZero N] (h : M = N)
    (ν₁ ν₂ : Measure (UnitSphere M)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    boundedLipschitzDist (ν₁.map (castSphere h)) (ν₂.map (castSphere h)) =
      boundedLipschitzDist ν₁ ν₂ := by
  subst h
  have hid : (castSphere (rfl : M = M)) = id := by
    ext Ψ i; rfl
  simp [hid]

theorem map_castSphere_bornConditionalMeasure {M N d₂ : ℕ} [NeZero M] [NeZero N] [NeZero d₂]
    (h : M = N) (B : OrthonormalFrame d₂)
    (ν₁ : Measure (UnitSphere (M * d₂))) (ν₂ : Measure (UnitSphere (N * d₂)))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hν : ν₁.map (castSphere (congrArg (· * d₂) h)) = ν₂) :
    (bornConditionalMeasure B ν₁).map (castSphere h) = bornConditionalMeasure B ν₂ := by
  subst h
  have hid1 : (castSphere (rfl : M = M)) = id := by ext Ψ i; rfl
  have hid2 : (castSphere (rfl : M * d₂ = M * d₂)) = id := by ext Ψ i; rfl
  rw [hid2, Measure.map_id] at hν
  subst hν
  rw [hid1, Measure.map_id]

theorem fin_cast_mul_assoc_finProdFinEquiv {d₁ d₂ d₃ : ℕ}
    (i₁ : Fin d₁) (i₂ : Fin d₂) (i₃ : Fin d₃) :
    Fin.cast (Nat.mul_assoc d₁ d₂ d₃).symm
      (finProdFinEquiv (i₁, finProdFinEquiv (i₂, i₃))) =
    finProdFinEquiv (finProdFinEquiv (i₁, i₂), i₃) := by
  apply Fin.ext
  change (↑i₃ + d₃ * ↑i₂) + (d₂ * d₃) * ↑i₁ = ↑i₃ + d₃ * (↑i₂ + d₂ * ↑i₁)
  ring

theorem partialInnerRight_smul_real {d₁ d₂ : ℕ} (q : CHilbert d₂) (c : ℝ)
    (w : CHilbert (d₁ * d₂)) :
    partialInnerRight q (c • w) = c • partialInnerRight q w := by
  ext i
  simp only [partialInnerRight_apply, WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem homogExt_bornTestFun {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    (B₂ : OrthonormalFrame d₂) (f : UnitSphere d₁ → ℝ) (w : CHilbert (d₁ * d₂)) :
    homogExt (bornTestFun B₂ f) w = bornVecFun B₂ f w := by
  by_cases hw : w = 0
  · subst hw
    have h0 : ∀ j : Fin d₂, partialInnerRight (B₂ j) (0 : CHilbert (d₁ * d₂)) = 0 := by
      intro j; ext i; simp [partialInnerRight_apply]
    simp [homogExt, bornVecFun, h0]
  · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hproj : (projSphere w).1 = ‖w‖⁻¹ • w := by simp [projSphere, hw]
    unfold homogExt
    rw [bornTestFun, hproj, bornVecFun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialInnerRight_smul_real, homogExt_smul_nonneg f (inv_nonneg.mpr hnw.le),
      inv_pow, mul_inv_cancel_left₀ (pow_ne_zero 2 hnw.ne')]

theorem partialInnerRight_partialInnerRight {d₁ d₂ d₃ : ℕ}
    (q₂ : CHilbert d₂) (q₃ : CHilbert d₃) (Φ : CHilbert ((d₁ * d₂) * d₃)) :
    partialInnerRight q₂ (partialInnerRight q₃ Φ) =
      partialInnerRight (kronVec q₂ q₃) (castVec (Nat.mul_assoc d₁ d₂ d₃) Φ) := by
  ext i₁
  simp only [partialInnerRight_apply, Finset.mul_sum]
  symm
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ => ?_
  simp only [kronVec_apply, star_mul', castVec,
    fin_cast_mul_assoc_finProdFinEquiv i₁ i₂ i₃]
  ring

theorem bornTestFun_bornTestFun {d₁ d₂ d₃ : ℕ} [NeZero d₁] [NeZero d₂]
    (B₂ : OrthonormalFrame d₂) (B₃ : OrthonormalFrame d₃)
    (f : UnitSphere d₁ → ℝ) (Ψ : UnitSphere ((d₁ * d₂) * d₃)) :
    bornTestFun B₃ (bornTestFun B₂ f) Ψ =
      bornTestFun (B₂.kron B₃) f (castSphere (Nat.mul_assoc d₁ d₂ d₃) Ψ) := by
  simp only [bornTestFun, bornVecFun, homogExt_bornTestFun,
    partialInnerRight_partialInnerRight]
  rw [Finset.sum_comm]
  symm
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₃ _ => ?_
  simp [orthonormalFrame_kron_apply, castSphere]

/-- **Exact Associativity of Sequential Born Conditioning**:
Measuring the third factor `ℂ^{d₃}` in `B₃` and then measuring the second factor `ℂ^{d₂}` in `B₂`
yields identically the Born conditional wave-function distribution of measuring `ℂ^{d₂} ⊗ ℂ^{d₃}`
in the product orthonormal basis `B₂.kron B₃` (up to `Nat.mul_assoc`, with zero covariance error). -/
theorem isProbabilityMeasure_map_castSphere {M N : ℕ} (h : M = N)
    (ν : Measure (UnitSphere M)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.map (castSphere h)) := by
  subst h
  have hid : (castSphere (rfl : M = M)) = id := by ext Ψ i; rfl
  rw [hid, Measure.map_id]
  infer_instance

theorem bornConditionalMeasure_bornConditionalMeasure
    {d₁ d₂ d₃ : ℕ} [NeZero d₁] [NeZero d₂] [NeZero d₃]
    (B₂ : OrthonormalFrame d₂) (B₃ : OrthonormalFrame d₃)
    (ν : Measure (UnitSphere ((d₁ * d₂) * d₃))) [IsProbabilityMeasure ν] :
    bornConditionalMeasure B₂ (bornConditionalMeasure B₃ ν) =
      bornConditionalMeasure (B₂.kron B₃) (ν.map (castSphere (Nat.mul_assoc d₁ d₂ d₃))) := by
  have : IsProbabilityMeasure (ν.map (castSphere (Nat.mul_assoc d₁ d₂ d₃))) :=
    isProbabilityMeasure_map_castSphere _ ν
  apply unitSphere_measure_ext_of_lipschitz
  intro f hf_bdd hf_lip
  have hg_cont : Continuous (bornTestFun B₂ f) := continuous_bornTestFun B₂ hf_bdd hf_lip
  have hg_bdd : ∀ φ, |bornTestFun B₂ f φ| ≤ 1 := abs_bornTestFun_le_one B₂ hf_bdd
  rw [integral_bornConditionalMeasure B₂ _ hf_lip.continuous.measurable ⟨1, hf_bdd⟩]
  change ∫ φ, bornTestFun B₂ f φ ∂(bornConditionalMeasure B₃ ν) = _
  rw [integral_bornConditionalMeasure B₃ ν hg_cont.measurable ⟨1, hg_bdd⟩]
  change ∫ Ψ, bornTestFun B₃ (bornTestFun B₂ f) Ψ ∂ν = _
  rw [integral_bornConditionalMeasure (B₂.kron B₃) _ hf_lip.continuous.measurable ⟨1, hf_bdd⟩]
  change _ = ∫ Ψ', bornTestFun (B₂.kron B₃) f Ψ' ∂(ν.map (castSphere (Nat.mul_assoc d₁ d₂ d₃)))
  rw [integral_map (measurable_castSphere _).aemeasurable
    (continuous_bornTestFun (B₂.kron B₃) hf_bdd hf_lip).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun Ψ => bornTestFun_bornTestFun B₂ B₃ f Ψ)

theorem kronMatrix_assoc_apply {d₁ d₂ d₃ : ℕ}
    (A₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (A₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (A₃ : Matrix (Fin d₃) (Fin d₃) ℂ)
    (i j : Fin (d₁ * (d₂ * d₃))) :
    kronMatrix A₁ (kronMatrix A₂ A₃) i j =
      kronMatrix (kronMatrix A₁ A₂) A₃
        (Fin.cast (Nat.mul_assoc d₁ d₂ d₃).symm i)
        (Fin.cast (Nat.mul_assoc d₁ d₂ d₃).symm j) := by
  obtain ⟨⟨i₁, k₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨i₂, i₃⟩, rfl⟩ := finProdFinEquiv.surjective k₁
  obtain ⟨⟨j₁, l₁⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨j₂, j₃⟩, rfl⟩ := finProdFinEquiv.surjective l₁
  simp only [fin_cast_mul_assoc_finProdFinEquiv, kronMatrix_apply, mul_assoc]

theorem tensorPowDim_succ_eq_mul (d : ℕ) :
    ∀ m : ℕ, tensorPowDim d (m + 1) = d * tensorPowDim d m
  | 0 => rfl
  | m + 1 => by
    calc
      tensorPowDim d (m + 2) = tensorPowDim d (m + 1) * d := rfl
      _ = (d * tensorPowDim d m) * d := by rw [tensorPowDim_succ_eq_mul d m]
      _ = d * (tensorPowDim d m * d) := Nat.mul_assoc d (tensorPowDim d m) d
      _ = d * tensorPowDim d (m + 1) := rfl

theorem kron_tensorPowDensity_eq_mat {d : ℕ} (ρ : DensityMatrix d) :
    ∀ (m : ℕ) (i j : Fin (d * tensorPowDim d m)),
      (ρ.kron (tensorPowDensity ρ m)).mat i j =
        (tensorPowDensity ρ (m + 1)).mat
          (Fin.cast (tensorPowDim_succ_eq_mul d m).symm i)
          (Fin.cast (tensorPowDim_succ_eq_mul d m).symm j)
  | 0, _, _ => rfl
  | m + 1, i, j => by
    let i' : Fin (d * (tensorPowDim d m * d)) := i
    let j' : Fin (d * (tensorPowDim d m * d)) := j
    have lhs_eq : (ρ.kron (tensorPowDensity ρ (m + 1))).mat i j =
        kronMatrix ρ.mat (kronMatrix (tensorPowDensity ρ m).mat ρ.mat) i' j' := rfl
    rw [lhs_eq, kronMatrix_assoc_apply]
    set p := finProdFinEquiv.symm (Fin.cast (Nat.mul_assoc d (tensorPowDim d m) d).symm i') with hp
    set q := finProdFinEquiv.symm (Fin.cast (Nat.mul_assoc d (tensorPowDim d m) d).symm j') with hq
    have hi : Fin.cast (Nat.mul_assoc d (tensorPowDim d m) d).symm i' = finProdFinEquiv p := by
      rw [hp, Equiv.apply_symm_apply]
    have hj : Fin.cast (Nat.mul_assoc d (tensorPowDim d m) d).symm j' = finProdFinEquiv q := by
      rw [hq, Equiv.apply_symm_apply]
    have hcast_p : Fin.cast (tensorPowDim_succ_eq_mul d (m + 1)).symm i =
        (finProdFinEquiv (Fin.cast (tensorPowDim_succ_eq_mul d m).symm p.1, p.2) :
          Fin (tensorPowDim d (m + 2))) := by
      apply Fin.ext
      exact (congr_arg Fin.val hi : _)
    have hcast_q : Fin.cast (tensorPowDim_succ_eq_mul d (m + 1)).symm j =
        (finProdFinEquiv (Fin.cast (tensorPowDim_succ_eq_mul d m).symm q.1, q.2) :
          Fin (tensorPowDim d (m + 2))) := by
      apply Fin.ext
      exact (congr_arg Fin.val hj : _)
    rw [hi, hj, hcast_p, hcast_q]
    change kronMatrix (ρ.kron (tensorPowDensity ρ m)).mat ρ.mat (finProdFinEquiv p)
        (finProdFinEquiv q) =
      kronMatrix (tensorPowDensity ρ (m + 1)).mat ρ.mat
        (finProdFinEquiv (Fin.cast (tensorPowDim_succ_eq_mul d m).symm p.1, p.2))
        (finProdFinEquiv (Fin.cast (tensorPowDim_succ_eq_mul d m).symm q.1, q.2))
    rw [kronMatrix_apply, kronMatrix_apply, kron_tensorPowDensity_eq_mat ρ m p.1 q.1]

/-- **One-Step Rank-`≤ d` Self-Copy DFT Telescoping Without Exponential Lipschitz Blowup**:
If single-copy `d`-dimensional self-tests `ρ^{⊗(k+1)} ⊗ ρ → ρ^{⊗(k+1)}` in `dftFrame d` have
bounded-Lipschitz discrepancy at most `ε₃` for `0 ≤ k ≤ m`, then the `(m + 1)`-copy product DFT
conditioning `bornConditionalMeasure (dftProdFrame d m) (μ(ρ ⊗ ρ^{⊗(m+1)}))` lies within
`(4 * m + 1) * ε₃` of `μ(ρ)` (with linear factor `4 * m + 1`, not exponential `4^m`). -/
theorem boundedLipschitzDist_dftProdFrame_le_of_oneStep
    {μ : MeasureFamily} {d : ℕ} [NeZero d] (ρ : DensityMatrix d)
    (hprob : ∀ {D : ℕ} [NeZero D] (σ : DensityMatrix D), IsProbabilityMeasure (μ σ))
    {ε₃ : ℝ} (m : ℕ)
    (hstep : ∀ k ≤ m,
      boundedLipschitzDist
        (bornConditionalMeasure (dftFrame d) (μ ((tensorPowDensity ρ k).kron ρ)))
        (μ (tensorPowDensity ρ k)) ≤ ε₃) :
    boundedLipschitzDist
      (bornConditionalMeasure (dftProdFrame d m) (μ (ρ.kron (tensorPowDensity ρ m))))
      (μ ρ) ≤ (4 * (m : ℝ) + 1) * ε₃ := by
  induction m with
  | zero =>
    have h0 := hstep 0 (Nat.zero_le 0)
    change boundedLipschitzDist
        (bornConditionalMeasure (dftFrame d) (μ ((tensorPowDensity ρ 0).kron ρ)))
        (μ (tensorPowDensity ρ 0)) ≤ (4 * ((0 : ℕ) : ℝ) + 1) * ε₃
    simpa using h0
  | succ m ih =>
    have hih := ih (fun k hk => hstep k (Nat.le_succ_of_le hk))
    have hlast := hstep (m + 1) le_rfl
    have hdim := tensorPowDim_succ_eq_mul d m
    have hdim_mul : tensorPowDim d (m + 1) * d = (d * tensorPowDim d m) * d :=
      congrArg (· * d) hdim
    have : IsProbabilityMeasure (μ (tensorPowDensity ρ (m + 1))) := hprob _
    have : IsProbabilityMeasure (μ ((tensorPowDensity ρ (m + 1)).kron ρ)) := hprob _
    have : IsProbabilityMeasure (μ (ρ.kron (tensorPowDensity ρ m))) := hprob _
    have : IsProbabilityMeasure (μ ((ρ.kron (tensorPowDensity ρ m)).kron ρ)) := hprob _
    have : IsProbabilityMeasure (μ (ρ.kron (tensorPowDensity ρ (m + 1)))) := hprob _
    have hmap_base :
        (μ (tensorPowDensity ρ (m + 1))).map (castSphere hdim) =
          μ (ρ.kron (tensorPowDensity ρ m)) :=
      map_castSphere_mu hdim μ (tensorPowDensity ρ (m + 1)) (ρ.kron (tensorPowDensity ρ m))
        (kron_tensorPowDensity_eq_mat ρ m)
    have hmap_kron :
        (μ ((tensorPowDensity ρ (m + 1)).kron ρ)).map (castSphere hdim_mul) =
          μ ((ρ.kron (tensorPowDensity ρ m)).kron ρ) := by
      refine map_castSphere_mu hdim_mul μ
        ((tensorPowDensity ρ (m + 1)).kron ρ) ((ρ.kron (tensorPowDensity ρ m)).kron ρ)
        fun i j => ?_
      obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
      have hci : Fin.cast hdim_mul.symm (finProdFinEquiv (i₁, i₂)) =
          finProdFinEquiv (Fin.cast hdim.symm i₁, i₂) := by
        apply Fin.ext; rfl
      have hcj : Fin.cast hdim_mul.symm (finProdFinEquiv (j₁, j₂)) =
          finProdFinEquiv (Fin.cast hdim.symm j₁, j₂) := by
        apply Fin.ext; rfl
      rw [hci, hcj]
      change kronMatrix (ρ.kron (tensorPowDensity ρ m)).mat ρ.mat
          (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) =
        kronMatrix (tensorPowDensity ρ (m + 1)).mat ρ.mat
          (finProdFinEquiv (Fin.cast hdim.symm i₁, i₂))
          (finProdFinEquiv (Fin.cast hdim.symm j₁, j₂))
      rw [kronMatrix_apply, kronMatrix_apply, kron_tensorPowDensity_eq_mat ρ m i₁ j₁]
    have hmap_born :
        (bornConditionalMeasure (dftFrame d) (μ ((tensorPowDensity ρ (m + 1)).kron ρ))).map
          (castSphere hdim) =
        bornConditionalMeasure (dftFrame d) (μ ((ρ.kron (tensorPowDensity ρ m)).kron ρ)) :=
      map_castSphere_bornConditionalMeasure hdim (dftFrame d) _ _ hmap_kron
    have hstep_cast :
        boundedLipschitzDist
          (bornConditionalMeasure (dftFrame d) (μ ((ρ.kron (tensorPowDensity ρ m)).kron ρ)))
          (μ (ρ.kron (tensorPowDensity ρ m))) ≤ ε₃ := by
      rw [← hmap_born, ← hmap_base, boundedLipschitzDist_map_castSphere]
      exact hlast
    have hmap_assoc :
        (μ ((ρ.kron (tensorPowDensity ρ m)).kron ρ)).map
          (castSphere (Nat.mul_assoc d (tensorPowDim d m) d)) =
          (μ (ρ.kron ((tensorPowDensity ρ m).kron ρ)) :
            Measure (UnitSphere (d * (tensorPowDim d m * d)))) :=
      map_castSphere_mu (Nat.mul_assoc d (tensorPowDim d m) d) μ
        ((ρ.kron (tensorPowDensity ρ m)).kron ρ) (ρ.kron ((tensorPowDensity ρ m).kron ρ))
        (fun i j => kronMatrix_assoc_apply ρ.mat (tensorPowDensity ρ m).mat ρ.mat i j)
    have hcomp :
        bornConditionalMeasure (dftProdFrame d (m + 1)) (μ (ρ.kron (tensorPowDensity ρ (m + 1)))) =
          bornConditionalMeasure (dftProdFrame d m)
            (bornConditionalMeasure (dftFrame d) (μ ((ρ.kron (tensorPowDensity ρ m)).kron ρ))) := by
      change bornConditionalMeasure ((dftProdFrame d m).kron (dftFrame d))
          (μ (ρ.kron ((tensorPowDensity ρ m).kron ρ)) :
            Measure (UnitSphere (d * (tensorPowDim d m * d)))) = _
      rw [← hmap_assoc,
        ← bornConditionalMeasure_bornConditionalMeasure (dftProdFrame d m) (dftFrame d)
          (μ ((ρ.kron (tensorPowDensity ρ m)).kron ρ))]
    rw [hcomp]
    calc
      boundedLipschitzDist
          (bornConditionalMeasure (dftProdFrame d m)
            (bornConditionalMeasure (dftFrame d) (μ ((ρ.kron (tensorPowDensity ρ m)).kron ρ))))
          (μ ρ)
          ≤ boundedLipschitzDist
              (bornConditionalMeasure (dftProdFrame d m)
                (bornConditionalMeasure (dftFrame d) (μ ((ρ.kron (tensorPowDensity ρ m)).kron ρ))))
              (bornConditionalMeasure (dftProdFrame d m) (μ (ρ.kron (tensorPowDensity ρ m)))) +
            boundedLipschitzDist
              (bornConditionalMeasure (dftProdFrame d m) (μ (ρ.kron (tensorPowDensity ρ m))))
              (μ ρ) :=
            boundedLipschitzDist_triangle _ _ _
      _ ≤ 4 * boundedLipschitzDist
            (bornConditionalMeasure (dftFrame d) (μ ((ρ.kron (tensorPowDensity ρ m)).kron ρ)))
            (μ (ρ.kron (tensorPowDensity ρ m))) +
          (4 * (m : ℝ) + 1) * ε₃ :=
            add_le_add
              (boundedLipschitzDist_bornConditionalMeasure_le_four_mul (dftProdFrame d m) _ _)
              hih
      _ ≤ 4 * ε₃ + (4 * (m : ℝ) + 1) * ε₃ :=
            add_le_add_left (mul_le_mul_of_nonneg_left hstep_cast (by norm_num)) _
      _ = (4 * ((m + 1 : ℕ) : ℝ) + 1) * ε₃ := by push_cast; ring

/-! ## Part 3: Uniform State-Independent Non-Asymptotic Stability Across `DensityMatrix d` -/

/-- Elementary Bernoulli inequality `1 + n * x ≤ (1 + x) ^ n` for `x ≥ 0`. -/
theorem one_add_mul_le_one_add_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul : (1 + (n : ℝ) * x) * (1 + x) ≤ (1 + x) ^ n * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hnn : 0 ≤ (n : ℝ) * (x ^ 2) := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
    nlinarith

/-- Elementary `log`-free spectral-power decay: if `0 ≤ q ≤ 1 - η` and `0 < η`, then for every
`N ≥ 1`, `q ^ N ≤ 1 / (N * η)`. -/
theorem pow_le_one_div_mul_of_le_one_sub {q η : ℝ} {N : ℕ}
    (hq_nn : 0 ≤ q) (hη_pos : 0 < η) (hq_le : q ≤ 1 - η) (hN : 0 < N) :
    q ^ N ≤ 1 / ((N : ℝ) * η) := by
  have hprod_le1 : q * (1 + η) ≤ 1 := by
    have h1 : q * (1 + η) ≤ (1 - η) * (1 + η) :=
      mul_le_mul_of_nonneg_right hq_le (by linarith)
    nlinarith [sq_nonneg η]
  have hpow_le1 : (q * (1 + η)) ^ N ≤ 1 :=
    pow_le_one₀ (mul_nonneg hq_nn (by linarith)) hprod_le1
  rw [mul_pow] at hpow_le1
  have hbern : (N : ℝ) * η ≤ (1 + η) ^ N := by
    have h := one_add_mul_le_one_add_pow hη_pos.le N
    linarith
  have hNη_pos : 0 < (N : ℝ) * η := mul_pos (Nat.cast_pos.mpr hN) hη_pos
  have hmul : q ^ N * ((N : ℝ) * η) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hbern (pow_nonneg hq_nn N)).trans hpow_le1
  rwa [le_div_iff₀ hNη_pos]

/-- Subadditivity of `Real.sqrt` on nonnegative reals: `√(a + b) ≤ √a + √b`. -/
theorem sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 =
      a + b + 2 * (Real.sqrt a * Real.sqrt b) := by
    ring_nf
    rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [hsq]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Finite-horizon copy-indexed stability bound at step count `m` with `(m + 1)`-copy DFT heredity
discrepancy `δ₃`:
$$\delta_3 + 5arepsilon_2 + 4\sqrt{arepsilon_1} + 4\sqrt{\sqrt{2 d arepsilon_1}} +
  10\sqrt{\sqrt{rac{d}{m + 1}}}.$$ -/
noncomputable def finiteHorizonStabilityBound (d m : ℕ) (ε₁ ε₂ δ₃ : ℝ) : ℝ :=
  δ₃ + 5 * ε₂ + 4 * Real.sqrt ε₁ +
    4 * Real.sqrt (Real.sqrt (2 * (d : ℝ) * ε₁)) +
    10 * Real.sqrt (Real.sqrt ((d : ℝ) / ((m + 1 : ℕ) : ℝ)))

/-- **State-Local Finite-Horizon Three-Error Stability Lemma**:
At a fixed target state `ρ : DensityMatrix d` (`ρ = U (diag p) U*`) and a fixed copy count `m : ℕ`,
requiring first-moment tolerance `ε₁` and unitary-covariance tolerance `ε₂` **only** at `ρ_diag`
(dimension `d`) and `ρ_diag ⊗ ρ_diag^{⊗(m+1)}` (dimension `d^{m+2}`), together with `(m + 1)`-copy
DFT heredity tolerance `δ₃` at `ρ_diag`, gives
`d_BL(μ(ρ), GAP(ρ)) ≤ finiteHorizonStabilityBound d m ε₁ ε₂ δ₃`. -/
theorem boundedLipschitzDist_le_finiteHorizonStabilityBound_of_local
    {μ : MeasureFamily}
    (hprob : ∀ {D : ℕ} [NeZero D] (σ : DensityMatrix D), IsProbabilityMeasure (μ σ))
    {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (m : ℕ)
    {ε₁ ε₂ δ₃ : ℝ} (hε₁_nn : 0 ≤ ε₁) (hε₂_nn : 0 ≤ ε₂) (hδ₃_nn : 0 ≤ δ₃)
    (hmom_d : ∀ (σ : DensityMatrix d) (B : OrthonormalFrame d),
      ∑ k : Fin d,
        |(∫ ψ : UnitSphere d, ‖inner ℂ (B k) ψ.1‖ ^ 2 ∂(μ σ)) -
          (inner ℂ (B k) (matApply σ.mat (B k))).re| ≤ ε₁)
    (hmom_tot : ∀ (σ : DensityMatrix (d * tensorPowDim d m))
      (B : OrthonormalFrame (d * tensorPowDim d m)),
      ∑ k : Fin (d * tensorPowDim d m),
        |(∫ ψ : UnitSphere (d * tensorPowDim d m), ‖inner ℂ (B k) ψ.1‖ ^ 2 ∂(μ σ)) -
          (inner ℂ (B k) (matApply σ.mat (B k))).re| ≤ ε₁)
    (hcov_d : ∀ (σ : DensityMatrix d) (U : UnitaryMat d),
      boundedLipschitzDist ((μ σ).map (unitarySphereAct U)) (μ (σ.conj U)) ≤ ε₂)
    (hcov_tot : ∀ (σ : DensityMatrix (d * tensorPowDim d m))
      (U : UnitaryMat (d * tensorPowDim d m)),
      boundedLipschitzDist ((μ σ).map (unitarySphereAct U)) (μ (σ.conj U)) ≤ ε₂)
    (hhered_m : ∀ (σ : DensityMatrix d),
      boundedLipschitzDist
        (bornConditionalMeasure (dftProdFrame d m) (μ (σ.kron (tensorPowDensity σ m))))
        (μ σ) ≤ δ₃) :
    boundedLipschitzDist (μ ρ) (gapMeasure ρ) ≤
      finiteHorizonStabilityBound d m ε₁ ε₂ δ₃ := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨U, p, hp_nn, hp_sum, rfl⟩ := DensityMatrix.exists_unitary_conj_diag ρ
  set ρ_diag := DensityMatrix.diag p hp_nn hp_sum
  have : IsProbabilityMeasure (μ ρ_diag) := hprob ρ_diag
  have : IsProbabilityMeasure (μ (ρ_diag.conj U)) := hprob (ρ_diag.conj U)
  have : IsFiniteMeasure ((μ ρ_diag).map (unitarySphereAct U)) :=
    Measure.isFiniteMeasure_map (μ ρ_diag) (unitarySphereAct U)
  have hspec : boundedLipschitzDist (μ (ρ_diag.conj U)) (gapMeasure (ρ_diag.conj U)) ≤
      ε₂ + boundedLipschitzDist (μ ρ_diag) (gapMeasure ρ_diag) := by
    rw [← gapMeasure_map_unitary ρ_diag U]
    calc
      boundedLipschitzDist (μ (ρ_diag.conj U)) ((gapMeasure ρ_diag).map (unitarySphereAct U))
          ≤ boundedLipschitzDist (μ (ρ_diag.conj U)) ((μ ρ_diag).map (unitarySphereAct U)) +
              boundedLipschitzDist ((μ ρ_diag).map (unitarySphereAct U))
                ((gapMeasure ρ_diag).map (unitarySphereAct U)) :=
            boundedLipschitzDist_triangle _ _ _
      _ = boundedLipschitzDist ((μ ρ_diag).map (unitarySphereAct U)) (μ (ρ_diag.conj U)) +
            boundedLipschitzDist (μ ρ_diag) (gapMeasure ρ_diag) := by
            rw [boundedLipschitzDist_symm (μ (ρ_diag.conj U)),
              boundedLipschitzDist_map_unitarySphereAct]
      _ ≤ ε₂ + boundedLipschitzDist (μ ρ_diag) (gapMeasure ρ_diag) :=
            add_le_add_left (hcov_d ρ_diag U) _
  have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty
  obtain ⟨a₀, _, ha₀_max⟩ := Finset.exists_max_image Finset.univ p hne_univ
  set M : ℝ := ((m + 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hM_ge1 : (1 : ℝ) ≤ M := by
    dsimp only [M]
    exact_mod_cast Nat.succ_pos m
  set N : ℝ := ((m + 2 : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  have hM_le_N : M ≤ N := by dsimp only [M, N]; push_cast; linarith
  have hinvN_le_invM : 1 / N ≤ 1 / M := one_div_le_one_div_of_le hM_pos hM_le_N
  set η : ℝ := 1 / Real.sqrt M
  have hη_pos : 0 < η := div_pos one_pos (Real.sqrt_pos.mpr hM_pos)
  have hinvM_le_η : 1 / M ≤ η := by
    dsimp only [η]
    refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr hM_pos) ?_
    calc
      Real.sqrt M ≤ Real.sqrt (M * M) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_left hM_pos.le hM_ge1)
      _ = M := Real.sqrt_mul_self hM_pos.le
  have hη_le_sqrt_dM : Real.sqrt η ≤ Real.sqrt (Real.sqrt ((d : ℝ) / M)) := by
    have hη_eq : η = Real.sqrt (1 / M) := by
      dsimp only [η]
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [hη_eq]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right hd_ge1 hM_pos.le))
  have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_le_sqrt (by norm_num)
  by_cases hnear : 1 - p a₀ ≤ η
  · -- Near-pure regime (`1 - p a₀ ≤ 1 / √(m + 1)`)
    have hdiag_le : boundedLipschitzDist (μ ρ_diag) (gapMeasure ρ_diag) ≤
        ε₂ + Real.sqrt (2 * (η + ε₁)) + 4 * Real.sqrt (2 * η) := by
      rw [boundedLipschitzDist_le_iff _ _ (by positivity)]
      intro f hf
      have hmom_a₀ : |(∫ ψ : UnitSphere d, ‖ψ.1.ofLp a₀‖ ^ 2 ∂(μ ρ_diag)) - p a₀| ≤ ε₁ := by
        have htot := sum_abs_coord_first_moment_le (hmom_d ρ_diag)
        have h1 : |(∫ ψ : UnitSphere d, ‖ψ.1.ofLp a₀‖ ^ 2 ∂(μ ρ_diag)) -
            (ρ_diag.mat a₀ a₀).re| ≤
            ∑ k : Fin d,
              |(∫ ψ : UnitSphere d, ‖ψ.1.ofLp k‖ ^ 2 ∂(μ ρ_diag)) - (ρ_diag.mat k k).re| :=
          Finset.single_le_sum
            (f := fun k : Fin d =>
              |(∫ ψ : UnitSphere d, ‖ψ.1.ofLp k‖ ^ 2 ∂(μ ρ_diag)) - (ρ_diag.mat k k).re|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ a₀)
        have hdiag_a₀ : (ρ_diag.mat a₀ a₀).re = p a₀ := by
          simp [ρ_diag, DensityMatrix.diag, diagMat]
        rw [hdiag_a₀] at h1
        exact h1.trans htot
      have hcov_u : ∀ u : Matrix.unitaryGroup (Fin 1) ℂ,
          |(∫ ψ, f ψ ∂((μ ρ_diag).map (unitarySphereAct (scalarUnitary d u)))) -
            (∫ ψ, f ψ ∂(μ ρ_diag))| ≤ ε₂ := by
        intro u
        have : IsFiniteMeasure ((μ ρ_diag).map (unitarySphereAct (scalarUnitary d u))) :=
          Measure.isFiniteMeasure_map (μ ρ_diag) (unitarySphereAct (scalarUnitary d u))
        have hbl := hcov_d ρ_diag (scalarUnitary d u)
        rw [conj_scalarUnitary] at hbl
        exact (abs_integral_sub_le_boundedLipschitzDist _ _ hf).trans hbl
      have h := abs_integral_sub_pure_gapMeasure_le hp_nn hp_sum a₀ (μ ρ_diag) hf.1 hf.2
        hε₁_nn hmom_a₀ hcov_u
      calc
        |(∫ ψ, f ψ ∂(μ ρ_diag)) - (∫ ψ, f ψ ∂(gapMeasure ρ_diag))|
            ≤ ε₂ + Real.sqrt (2 * (1 - p a₀ + ε₁)) + 4 * Real.sqrt (2 * (1 - p a₀)) := h
        _ ≤ ε₂ + Real.sqrt (2 * (η + ε₁)) + 4 * Real.sqrt (2 * η) := by gcongr
    have hsplit1 : Real.sqrt (2 * (η + ε₁)) ≤
        2 * Real.sqrt (Real.sqrt ((d : ℝ) / M)) + 2 * Real.sqrt ε₁ := by
      calc
        Real.sqrt (2 * (η + ε₁)) = Real.sqrt (2 * η + 2 * ε₁) := by ring_nf
        _ ≤ Real.sqrt (2 * η) + Real.sqrt (2 * ε₁) :=
              sqrt_add_le (by positivity) (by positivity)
        _ = Real.sqrt 2 * Real.sqrt η + Real.sqrt 2 * Real.sqrt ε₁ := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
        _ ≤ 2 * Real.sqrt (Real.sqrt ((d : ℝ) / M)) + 2 * Real.sqrt ε₁ := by
              nlinarith [Real.sqrt_nonneg η, Real.sqrt_nonneg ε₁, hη_le_sqrt_dM, hsqrt2_le2]
    have hsplit2 : 4 * Real.sqrt (2 * η) ≤ 8 * Real.sqrt (Real.sqrt ((d : ℝ) / M)) := by
      rw [Real.sqrt_mul (by norm_num)]
      nlinarith [Real.sqrt_nonneg η, hη_le_sqrt_dM, hsqrt2_le2]
    dsimp only [finiteHorizonStabilityBound]
    have hnn_fourth : 0 ≤ 4 * Real.sqrt (Real.sqrt (2 * (d : ℝ) * ε₁)) := by positivity
    have hsqrt_nn : 0 ≤ Real.sqrt ε₁ := Real.sqrt_nonneg ε₁
    change _ ≤ δ₃ + 5 * ε₂ + 4 * Real.sqrt ε₁ +
      4 * Real.sqrt (Real.sqrt (2 * (d : ℝ) * ε₁)) +
      10 * Real.sqrt (Real.sqrt ((d : ℝ) / M))
    linarith
  · -- Mixed regime (`1 - p a₀ > 1 / √(m + 1)`): sharpened dimension-free `∑ p_a^{m+2} ≤ 1 / √(m + 1)`
    have hp_le : ∀ a : Fin d, p a ≤ 1 - η := by
      intro a
      have ha : p a ≤ p a₀ := ha₀_max a (Finset.mem_univ a)
      linarith
    have hpow_sum_le : ∑ a : Fin d, (p a) ^ (m + 2) ≤ η := by
      have hpt : ∀ a : Fin d, (p a) ^ (m + 2) ≤ p a * η := by
        intro a
        have h1 := pow_le_one_div_mul_of_le_one_sub (hp_nn a) hη_pos (hp_le a)
          (Nat.succ_pos m)
        have hMη : M * η = Real.sqrt M := by
          dsimp only [η]
          have hs_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
          calc
            M * (1 / Real.sqrt M) = (Real.sqrt M * Real.sqrt M) / Real.sqrt M := by
              rw [Real.mul_self_sqrt hM_pos.le, mul_one_div]
            _ = Real.sqrt M := mul_div_cancel_right₀ _ hs_ne
        have hp_m1 : (p a) ^ (m + 1) ≤ η := by
          simpa only [M, hMη, η] using h1
        calc
          (p a) ^ (m + 2) = p a * (p a) ^ (m + 1) := by rw [pow_succ']
          _ ≤ p a * η := mul_le_mul_of_nonneg_left hp_m1 (hp_nn a)
      calc
        ∑ a : Fin d, (p a) ^ (m + 2) ≤ ∑ a : Fin d, p a * η :=
          Finset.sum_le_sum fun a _ => hpt a
        _ = (∑ a : Fin d, p a) * η := (Finset.sum_mul _ _ _).symm
        _ = η := by rw [hp_sum, one_mul]
    set ρ_tot := ρ_diag.kron (tensorPowDensity ρ_diag m)
    have : IsProbabilityMeasure (μ ρ_tot) := hprob ρ_tot
    have hdiag_le : boundedLipschitzDist (μ ρ_diag) (gapMeasure ρ_diag) ≤
        δ₃ + 4 * ε₂ +
          4 * Real.sqrt (2 * η + ε₁) +
          4 * Real.sqrt (Real.sqrt ((d : ℝ) / M + 2 * (d : ℝ) * ε₁)) := by
      rw [boundedLipschitzDist_le_iff _ _ (by positivity)]
      intro f hf
      have hhered : |(∫ ψ, f ψ ∂(μ ρ_diag)) -
          (∫ ψ, f ψ ∂(bornConditionalMeasure (dftProdFrame d m) (μ ρ_tot)))| ≤ δ₃ := by
        rw [abs_sub_comm]
        exact (abs_integral_sub_le_boundedLipschitzDist _ _ hf).trans (hhered_m ρ_diag)
      have hcov : ∀ V : (∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ),
          |(∫ Ψ, bornTestFun (dftProdFrame d m) f Ψ
              ∂((μ ρ_tot).map (unitarySphereAct (blockUnitary V)))) -
            (∫ Ψ, bornTestFun (dftProdFrame d m) f Ψ ∂(μ ρ_tot))| ≤ 4 * ε₂ := by
        intro V
        have : IsFiniteMeasure ((μ ρ_tot).map (unitarySphereAct (blockUnitary V))) :=
          Measure.isFiniteMeasure_map (μ ρ_tot) (unitarySphereAct (blockUnitary V))
        have h4 := abs_integral_bornTestFun_sub_le_four_mul_boundedLipschitzDist
          (dftProdFrame d m) ((μ ρ_tot).map (unitarySphereAct (blockUnitary V))) (μ ρ_tot) hf
        have hbl := hcov_tot ρ_tot (blockUnitary V)
        rw [conj_blockUnitary_kron_tensorPow_diag p hp_nn hp_sum m V] at hbl
        linarith
      have hmom : (∑ idx : Fin (d * tensorPowDim d m),
          |(∫ Ψ : UnitSphere (d * tensorPowDim d m), ‖Ψ.1.ofLp idx‖ ^ 2 ∂(μ ρ_tot)) -
            (∏ t : Fin (m + 2), p (totTupleEquiv d m idx t))|) ≤ ε₁ := by
        have htot := sum_abs_coord_first_moment_le (hmom_tot ρ_tot)
        have hdiag_idx : ∀ idx : Fin (d * tensorPowDim d m),
            (ρ_tot.mat idx idx).re = ∏ t : Fin (m + 2), p (totTupleEquiv d m idx t) := by
          intro idx
          rw [kron_tensorPowDensity_diag_mat p hp_nn hp_sum m idx idx]
          simp only [↓reduceIte]
          have hcast : (∏ t : Fin (m + 2), (p (totTupleEquiv d m idx t) : ℂ)) =
              (((∏ t : Fin (m + 2), p (totTupleEquiv d m idx t) : ℝ)) : ℂ) := by
            push_cast; rfl
          rw [hcast, Complex.ofReal_re]
        simpa only [hdiag_idx] using htot
      have hdft := abs_integral_sub_gapMeasure_of_dft_heredity_le hp_nn hp_sum m
        (μ ρ_diag) (μ ρ_tot) hf.1 hf.2 hhered hcov hmom
      have hrad_arg : (∑ a : Fin d, (p a) ^ (m + 2)) + 1 / N + ε₁ ≤ 2 * η + ε₁ := by
        linarith [hpow_sum_le, hinvN_le_invM, hinvM_le_η]
      have hemp_arg : (d : ℝ) * (1 / N + 2 * ε₁) ≤ (d : ℝ) / M + 2 * (d : ℝ) * ε₁ := by
        have h1 : (d : ℝ) * (1 / N) ≤ (d : ℝ) * (1 / M) :=
          mul_le_mul_of_nonneg_left hinvN_le_invM (Nat.cast_nonneg d)
        have h2 : (d : ℝ) * (1 / M) = (d : ℝ) / M := mul_one_div _ _
        linarith
      calc
        |(∫ ψ, f ψ ∂(μ ρ_diag)) - (∫ ψ, f ψ ∂(gapMeasure ρ_diag))|
            ≤ δ₃ + 4 * ε₂ +
                4 * Real.sqrt ((∑ a : Fin d, (p a) ^ (m + 2)) + 1 / N + ε₁) +
                4 * Real.sqrt (Real.sqrt ((d : ℝ) * (1 / N + 2 * ε₁))) := hdft
        _ ≤ δ₃ + 4 * ε₂ +
              4 * Real.sqrt (2 * η + ε₁) +
              4 * Real.sqrt (Real.sqrt ((d : ℝ) / M + 2 * (d : ℝ) * ε₁)) := by gcongr
    have h4sqrt2 : 4 * Real.sqrt 2 ≤ 6 := by
      have : (4 * Real.sqrt 2) ^ 2 ≤ (6 : ℝ) ^ 2 := by
        ring_nf
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hsplit_rad : 4 * Real.sqrt (2 * η + ε₁) ≤
        6 * Real.sqrt (Real.sqrt ((d : ℝ) / M)) + 4 * Real.sqrt ε₁ := by
      have h1 := sqrt_add_le (by positivity : 0 ≤ 2 * η) hε₁_nn
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
      nlinarith [Real.sqrt_nonneg η, hη_le_sqrt_dM, h4sqrt2]
    have hsplit_emp : 4 * Real.sqrt (Real.sqrt ((d : ℝ) / M + 2 * (d : ℝ) * ε₁)) ≤
        4 * Real.sqrt (Real.sqrt ((d : ℝ) / M)) +
          4 * Real.sqrt (Real.sqrt (2 * (d : ℝ) * ε₁)) := by
      have h1 : Real.sqrt ((d : ℝ) / M + 2 * (d : ℝ) * ε₁) ≤
          Real.sqrt ((d : ℝ) / M) + Real.sqrt (2 * (d : ℝ) * ε₁) :=
        sqrt_add_le (by positivity) (by positivity)
      have h2 : Real.sqrt (Real.sqrt ((d : ℝ) / M + 2 * (d : ℝ) * ε₁)) ≤
          Real.sqrt (Real.sqrt ((d : ℝ) / M)) +
            Real.sqrt (Real.sqrt (2 * (d : ℝ) * ε₁)) :=
        (Real.sqrt_le_sqrt h1).trans (sqrt_add_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      linarith
    dsimp only [finiteHorizonStabilityBound]
    change _ ≤ δ₃ + 5 * ε₂ + 4 * Real.sqrt ε₁ +
      4 * Real.sqrt (Real.sqrt (2 * (d : ℝ) * ε₁)) +
      10 * Real.sqrt (Real.sqrt ((d : ℝ) / M))
    linarith

/-! ### Headline Theorem 1: One-Step Linear-Rank (`rank(bath) ≤ d`) Uniform Three-Error Stability -/

/-- **Finite-Horizon One-Step Linear-Rank (`dim(bath) = d`, `rank(bath) ≤ d`) Stability Theorem**:
At any fixed step count `m : ℕ`, requiring single-copy `d`-dimensional self-tests
`ρ^{⊗(k+1)} ⊗ ρ → ρ^{⊗(k+1)}` in `dftFrame d` **only for `0 ≤ k ≤ m`** (and first-moment /
covariance tolerances `(ε₁, ε₂)` only at dimensions `d` and `d^{m+2}`) yields
$$d_{\mathrm{BL}}igl(\mu(ho),\, \mathrm{GAP}(ho)igr) \;\le\;
  (4 m + 1)arepsilon_3 + 5arepsilon_2 + 4\sqrt{arepsilon_1} +
  4\sqrt{\sqrt{2 d arepsilon_1}} + 10\sqrt{\sqrt{rac{d}{m + 1}}}.$$ -/
theorem boundedLipschitzDist_le_oneStepFiniteHorizonBound
    {μ : MeasureFamily}
    (hprob : ∀ {D : ℕ} [NeZero D] (σ : DensityMatrix D), IsProbabilityMeasure (μ σ))
    {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (m : ℕ)
    {ε₁ ε₂ ε₃ : ℝ} (hε₁_nn : 0 ≤ ε₁) (hε₂_nn : 0 ≤ ε₂) (hε₃_nn : 0 ≤ ε₃)
    (hmom_d : ∀ (σ : DensityMatrix d) (B : OrthonormalFrame d),
      ∑ k : Fin d,
        |(∫ ψ : UnitSphere d, ‖inner ℂ (B k) ψ.1‖ ^ 2 ∂(μ σ)) -
          (inner ℂ (B k) (matApply σ.mat (B k))).re| ≤ ε₁)
    (hmom_tot : ∀ (σ : DensityMatrix (d * tensorPowDim d m))
      (B : OrthonormalFrame (d * tensorPowDim d m)),
      ∑ k : Fin (d * tensorPowDim d m),
        |(∫ ψ : UnitSphere (d * tensorPowDim d m), ‖inner ℂ (B k) ψ.1‖ ^ 2 ∂(μ σ)) -
          (inner ℂ (B k) (matApply σ.mat (B k))).re| ≤ ε₁)
    (hcov_d : ∀ (σ : DensityMatrix d) (U : UnitaryMat d),
      boundedLipschitzDist ((μ σ).map (unitarySphereAct U)) (μ (σ.conj U)) ≤ ε₂)
    (hcov_tot : ∀ (σ : DensityMatrix (d * tensorPowDim d m))
      (U : UnitaryMat (d * tensorPowDim d m)),
      boundedLipschitzDist ((μ σ).map (unitarySphereAct U)) (μ (σ.conj U)) ≤ ε₂)
    (hstep : ∀ (σ : DensityMatrix d), ∀ k ≤ m,
      boundedLipschitzDist
        (bornConditionalMeasure (dftFrame d) (μ ((tensorPowDensity σ k).kron σ)))
        (μ (tensorPowDensity σ k)) ≤ ε₃) :
    boundedLipschitzDist (μ ρ) (gapMeasure ρ) ≤
      finiteHorizonStabilityBound d m ε₁ ε₂ ((4 * (m : ℝ) + 1) * ε₃) :=
  boundedLipschitzDist_le_finiteHorizonStabilityBound_of_local hprob ρ m
    hε₁_nn hε₂_nn (by positivity) hmom_d hmom_tot hcov_d hcov_tot
    (fun σ => boundedLipschitzDist_dftProdFrame_le_of_oneStep σ hprob m (hstep σ))

/-- Closed-form `m`-free one-step linear-rank (`dim(bath) = d`, `rank(bath) ≤ d`) uniform
three-error quantitative stability bound across **all** `ρ : DensityMatrix d`:
$$arepsilon_3 + 5arepsilon_2 + 14\,(d arepsilon_3)^{1/5} +
  4\sqrt{\sqrt{2 d arepsilon_1}} + 4\sqrt{arepsilon_1}.$$ -/
noncomputable def oneStepUniformStabilityBound (d : ℕ) (ε₁ ε₂ ε₃ : ℝ) : ℝ :=
  ε₃ + 5 * ε₂ +
    14 * ((d : ℝ) * ε₃) ^ (1 / 5 : ℝ) +
    4 * Real.sqrt (Real.sqrt (2 * (d : ℝ) * ε₁)) +
    4 * Real.sqrt ε₁

/-- Optimization helper balancing linear one-step telescoping `4 m ε₃` against `(d / (m + 1))^{1/4}`
at finite step horizon `m = ⌊(d / ε₃⁴)^{1/5}⌋` when `ε₃ > 0`. -/
theorem exists_horizon_oneStep_opt_le {d : ℕ} [NeZero d] {ε₃ : ℝ} (hε₃ : 0 < ε₃) :
    ∃ m : ℕ,
      4 * (m : ℝ) * ε₃ + 10 * Real.sqrt (Real.sqrt ((d : ℝ) / ((m + 1 : ℕ) : ℝ))) ≤
        14 * ((d : ℝ) * ε₃) ^ (1 / 5 : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  let t : ℝ := ((d : ℝ) / (ε₃ ^ 4)) ^ (1 / 5 : ℝ)
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  let m : ℕ := Nat.floor t
  refine ⟨m, ?_⟩
  have hm_le : (m : ℝ) ≤ t := Nat.floor_le ht_pos.le
  have ht_lt : t < ((m + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one t
  have ht5 : t ^ (5 : ℝ) = (d : ℝ) / (ε₃ ^ 4) := by
    dsimp only [t]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have htε : t * ε₃ = ((d : ℝ) * ε₃) ^ (1 / 5 : ℝ) := by
    have hlhs_nn : 0 ≤ t * ε₃ := by positivity
    have hpow5 : (t * ε₃) ^ (5 : ℝ) = (d : ℝ) * ε₃ := by
      rw [Real.mul_rpow ht_pos.le hε₃.le, ht5]
      have hε5 : ε₃ ^ (5 : ℝ) = ε₃ ^ 4 * ε₃ := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      rw [hε5]
      field_simp [hε₃.ne']
    rw [← hpow5, ← Real.rpow_mul hlhs_nn]
    norm_num
  have hdt : Real.sqrt (Real.sqrt ((d : ℝ) / t)) = ((d : ℝ) * ε₃) ^ (1 / 5 : ℝ) := by
    have hdiv_pos : 0 < (d : ℝ) / t := div_pos hd_pos ht_pos
    have h1 : Real.sqrt (Real.sqrt ((d : ℝ) / t)) = ((d : ℝ) / t) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hdiv_pos.le]
      norm_num
    rw [h1]
    have hpow5 : (((d : ℝ) / t) ^ (1 / 4 : ℝ)) ^ (5 : ℝ) = (d : ℝ) * ε₃ := by
      rw [← Real.rpow_mul hdiv_pos.le, show (1 / 4 : ℝ) * 5 = 5 / 4 by norm_num,
        show (5 / 4 : ℝ) = 5 * (1 / 4 : ℝ) by norm_num, Real.rpow_mul hdiv_pos.le,
        show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
      have ht5_nat : t ^ 5 = (d : ℝ) / (ε₃ ^ 4) := by
        rw [← Real.rpow_natCast]
        exact ht5
      rw [ht5_nat]
      have hsimpl : (d : ℝ) ^ 5 / ((d : ℝ) / ε₃ ^ 4) = ((d : ℝ) * ε₃) ^ 4 := by
        field_simp [hd_pos.ne', hε₃.ne']
      rw [hsimpl, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hlhs_nn : 0 ≤ ((d : ℝ) / t) ^ (1 / 4 : ℝ) := by positivity
    rw [← hpow5, ← Real.rpow_mul hlhs_nn]
    norm_num
  have h1 : 4 * (m : ℝ) * ε₃ ≤ 4 * ((d : ℝ) * ε₃) ^ (1 / 5 : ℝ) := by
    calc
      4 * (m : ℝ) * ε₃ ≤ 4 * (t * ε₃) := by nlinarith
      _ = 4 * ((d : ℝ) * ε₃) ^ (1 / 5 : ℝ) := by rw [htε]
  have h2 : 10 * Real.sqrt (Real.sqrt ((d : ℝ) / ((m + 1 : ℕ) : ℝ))) ≤
      10 * ((d : ℝ) * ε₃) ^ (1 / 5 : ℝ) := by
    have hdiv_le : (d : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (d : ℝ) / t :=
      div_le_div_of_nonneg_left hd_pos.le ht_pos ht_lt.le
    calc
      10 * Real.sqrt (Real.sqrt ((d : ℝ) / ((m + 1 : ℕ) : ℝ)))
          ≤ 10 * Real.sqrt (Real.sqrt ((d : ℝ) / t)) := by gcongr
      _ = 10 * ((d : ℝ) * ε₃) ^ (1 / 5 : ℝ) := by rw [hdt]
  linarith

/-- **Main One-Step Linear-Rank Uniform State-Independent Three-Error Stability Theorem
(`ℂ^d`, `d ≥ 1`)**:
Without any continuity hypothesis on `ρ ↦ μ(ρ)`, for every finite dimension `d ≥ 1`, every
`(ε₁, ε₂, ε₃)`-approximate one-step self-copy DFT hereditary covariant ensemble `μ` (testing
**only single-copy baths `ρ` of dimension `d` and rank `rank(ρ) ≤ d`** in `dftFrame d`), and
**every** density operator `ρ : DensityMatrix d`,
$$d_{\mathrm{BL}}igl(\mu(ho),\, \mathrm{GAP}(ho)igr) \;\le\;
  arepsilon_3 + 5arepsilon_2 + 14\,(d arepsilon_3)^{1/5} +
  4\sqrt{\sqrt{2 d arepsilon_1}} + 4\sqrt{arepsilon_1}.$$
(For `ε₃ > 0`, the proof evaluates `boundedLipschitzDist_le_oneStepFiniteHorizonBound` at the finite
step horizon `m = ⌊(d / ε₃⁴)^{1/5}⌋`; for `ε₃ = 0`, it passes `m → ∞`.) -/
theorem boundedLipschitzDist_le_oneStepUniformStabilityBound
    {μ : MeasureFamily} {ε₁ ε₂ ε₃ : ℝ}
    (hμ : IsApproxOneStepSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃)
    {d : ℕ} [NeZero d] (ρ : DensityMatrix d) :
    boundedLipschitzDist (μ ρ) (gapMeasure ρ) ≤
      oneStepUniformStabilityBound d ε₁ ε₂ ε₃ := by
  have hε₁_nn : 0 ≤ ε₁ := hμ.ε₁_nonneg
  have hε₂_nn : 0 ≤ ε₂ := hμ.ε₂_nonneg
  have hε₃_nn : 0 ≤ ε₃ := hμ.ε₃_nonneg
  rcases eq_or_lt_of_le hε₃_nn with hε₃0 | hε₃_pos
  · subst hε₃0
    have hbound_m : ∀ m : ℕ,
        boundedLipschitzDist (μ ρ) (gapMeasure ρ) ≤
          5 * ε₂ + 4 * Real.sqrt ε₁ +
            4 * Real.sqrt (Real.sqrt (2 * (d : ℝ) * ε₁)) +
            10 * Real.sqrt (Real.sqrt ((d : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
      intro m
      have hm := boundedLipschitzDist_le_oneStepFiniteHorizonBound hμ.isProb ρ m
        hε₁_nn hε₂_nn le_rfl
        (fun σ B => hμ.first_moment_l1 σ B)
        (fun σ B => hμ.first_moment_l1 σ B)
        (fun σ U => hμ.unitary_covariant_approx σ U)
        (fun σ U => hμ.unitary_covariant_approx σ U)
        (fun σ k _ => hμ.one_step_self_dft_hereditary_approx σ k)
      simpa [finiteHorizonStabilityBound] using hm
    have hlim_inv : Tendsto (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      convert h1 using 1
      ext1 m; push_cast; rfl
    have hsqrt0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
      simpa using Real.continuous_sqrt.tendsto 0
    have htail : Tendsto
        (fun m : ℕ => 10 * Real.sqrt (Real.sqrt ((d : ℝ) / ((m + 1 : ℕ) : ℝ))))
        atTop (𝓝 0) := by
      have hd_inv : Tendsto (fun m : ℕ => (d : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have : (fun m : ℕ => (d : ℝ) / ((m + 1 : ℕ) : ℝ)) =
            fun m => (d : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) := by ext1 m; ring
        rw [this]
        simpa using hlim_inv.const_mul (d : ℝ)
      simpa using (hsqrt0.comp (hsqrt0.comp hd_inv)).const_mul 10
    have hlim : Tendsto
        (fun m : ℕ =>
          5 * ε₂ + 4 * Real.sqrt ε₁ +
            4 * Real.sqrt (Real.sqrt (2 * (d : ℝ) * ε₁)) +
            10 * Real.sqrt (Real.sqrt ((d : ℝ) / ((m + 1 : ℕ) : ℝ))))
        atTop
        (𝓝 (5 * ε₂ + 4 * Real.sqrt ε₁ + 4 * Real.sqrt (Real.sqrt (2 * (d : ℝ) * ε₁)))) := by
      simpa using (tendsto_const_nhds.add htail)
    have hle := ge_of_tendsto hlim (Filter.Eventually.of_forall hbound_m)
    unfold oneStepUniformStabilityBound
    rw [mul_zero, Real.zero_rpow (by norm_num : (1 / 5 : ℝ) ≠ 0)]
    linarith
  · obtain ⟨m, hm_opt⟩ := exists_horizon_oneStep_opt_le (d := d) hε₃_pos
    have hm := boundedLipschitzDist_le_oneStepFiniteHorizonBound hμ.isProb ρ m
      hε₁_nn hε₂_nn hε₃_pos.le
      (fun σ B => hμ.first_moment_l1 σ B)
      (fun σ B => hμ.first_moment_l1 σ B)
      (fun σ U => hμ.unitary_covariant_approx σ U)
      (fun σ U => hμ.unitary_covariant_approx σ U)
      (fun σ k _ => hμ.one_step_self_dft_hereditary_approx σ k)
    dsimp only [finiteHorizonStabilityBound, oneStepUniformStabilityBound] at hm ⊢
    linarith

/-- Exact `(0, 0, 0)` recovery from **one-step (`dim(bath) = d`) self-copy DFT heredity alone**:
any family satisfying `(0, 0, 0)`-approximate one-step self-copy DFT heredity agrees identically
with `gapMeasure` across all `d ≥ 1` and all `ρ : DensityMatrix d`. -/
theorem eq_gapMeasure_of_isApproxOneStepSelfCopyDFTHereditaryCovariantFamily_zero
    {μ : MeasureFamily}
    (hμ : IsApproxOneStepSelfCopyDFTHereditaryCovariantFamily μ 0 0 0)
    {d : ℕ} [NeZero d] (ρ : DensityMatrix d) :
    μ ρ = gapMeasure ρ := by
  have : IsProbabilityMeasure (μ ρ) := hμ.isProb ρ
  rw [← boundedLipschitzDist_eq_zero_iff (μ ρ) (gapMeasure ρ)]
  have hle := boundedLipschitzDist_le_oneStepUniformStabilityBound hμ ρ
  have h0 : oneStepUniformStabilityBound d 0 0 0 = 0 := by
    simp [oneStepUniformStabilityBound]
  rw [h0] at hle
  exact le_antisymm hle (boundedLipschitzDist_nonneg _ _)

@[simp]
theorem oneStepUniformStabilityBound_zero (d : ℕ) :
    oneStepUniformStabilityBound d 0 0 0 = 0 := by
  simp [oneStepUniformStabilityBound]

theorem exists_uniform_delta_approxOneStepSelfCopyDFTHereditary (d : ℕ) [NeZero d]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (μ : MeasureFamily) (ε₁ ε₂ ε₃ : ℝ),
        IsApproxOneStepSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃ →
        ε₁ < η → ε₂ < η → ε₃ < η →
        ∀ ρ : DensityMatrix d, boundedLipschitzDist (μ ρ) (gapMeasure ρ) < δ := by
  have hcont_at : ContinuousAt
      (fun e : ℝ × ℝ × ℝ => oneStepUniformStabilityBound d e.1 e.2.1 e.2.2) (0, 0, 0) := by
    unfold oneStepUniformStabilityBound
    have hrpow : ContinuousAt
        (fun e : ℝ × ℝ × ℝ => ((d : ℝ) * e.2.2) ^ (1 / 5 : ℝ)) (0, 0, 0) := by
      have hf : Continuous (fun e : ℝ × ℝ × ℝ => (d : ℝ) * e.2.2) := by fun_prop
      exact (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 5))).comp
        hf.continuousAt
    have hrest : Continuous
        (fun e : ℝ × ℝ × ℝ =>
          e.2.2 + 5 * e.2.1 + 4 * Real.sqrt (Real.sqrt (2 * (d : ℝ) * e.1)) +
            4 * Real.sqrt e.1) := by fun_prop
    have hsum := (hrest.continuousAt (x := (0, 0, 0))).add (hrpow.const_mul 14)
    convert hsum using 1
    ext1 e
    simp only [Pi.add_apply]
    ring
  have hcont := hcont_at.tendsto
  rw [oneStepUniformStabilityBound_zero, Metric.tendsto_nhds_nhds] at hcont
  obtain ⟨η, hη_pos, hη⟩ := hcont δ hδ
  refine ⟨η, hη_pos, fun μ ε₁ ε₂ ε₃ hμ h1 h2 h3 ρ => ?_⟩
  have hε₁_nn := hμ.ε₁_nonneg
  have hε₂_nn := hμ.ε₂_nonneg
  have hε₃_nn := hμ.ε₃_nonneg
  have hdist : dist (ε₁, ε₂, ε₃) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) < η := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rwa [Real.dist_eq, sub_zero, abs_of_nonneg hε₁_nn]
    · rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rwa [Real.dist_eq, sub_zero, abs_of_nonneg hε₂_nn]
      · rwa [Real.dist_eq, sub_zero, abs_of_nonneg hε₃_nn]
  have hub_lt : oneStepUniformStabilityBound d ε₁ ε₂ ε₃ < δ := by
    have h := hη hdist
    have hub_nn : 0 ≤ oneStepUniformStabilityBound d ε₁ ε₂ ε₃ := by
      dsimp only [oneStepUniformStabilityBound]; positivity
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hub_nn] at h
  exact lt_of_le_of_lt (boundedLipschitzDist_le_oneStepUniformStabilityBound hμ ρ) hub_lt

/-! ### Theorem 2: Sharpened Multi-Copy Self-Copy DFT Uniform Three-Error Stability -/

/-- Sharpened closed-form multi-copy uniform stability bound across **all** `ρ : DensityMatrix d`
when a single discrepancy `ε₃` holds across `(m + 1)`-copy DFT tests (`IsApproxSelfCopyDFTHereditaryCovariantFamily`):
$$arepsilon_3 + 5arepsilon_2 + 4\sqrt{\sqrt{2 d arepsilon_1}} + 4\sqrt{arepsilon_1}.$$ -/
noncomputable def uniformStabilityBound (d : ℕ) (ε₁ ε₂ ε₃ : ℝ) : ℝ :=
  ε₃ + 5 * ε₂ +
    4 * Real.sqrt (Real.sqrt (2 * (d : ℝ) * ε₁)) +
    4 * Real.sqrt ε₁

/-- Copy-indexed uniform stability bound under `IsApproxSelfCopyDFTHereditaryCovariantFamily`. -/
theorem boundedLipschitzDist_le_uniformCopyStabilityBound
    {μ : MeasureFamily} {ε₁ ε₂ ε₃ : ℝ}
    (hμ : IsApproxSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃)
    {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (m : ℕ) :
    boundedLipschitzDist (μ ρ) (gapMeasure ρ) ≤
      finiteHorizonStabilityBound d m ε₁ ε₂ ε₃ :=
  boundedLipschitzDist_le_finiteHorizonStabilityBound_of_local hμ.isProb ρ m
    hμ.ε₁_nonneg hμ.ε₂_nonneg hμ.ε₃_nonneg
    (fun σ B => hμ.first_moment_l1 σ B)
    (fun σ B => hμ.first_moment_l1 σ B)
    (fun σ U => hμ.unitary_covariant_approx σ U)
    (fun σ U => hμ.unitary_covariant_approx σ U)
    (fun σ => hμ.self_dft_hereditary_approx σ m)

/-- **Sharpened Multi-Copy Uniform State-Independent Three-Error Stability Theorem**:
Under `IsApproxSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃`, passing `m → ∞` in
`boundedLipschitzDist_le_uniformCopyStabilityBound` yields
`d_BL(μ(ρ), GAP(ρ)) ≤ ε₃ + 5ε₂ + 4(2dε₁)^{1/4} + 4√ε₁` for all `d ≥ 1` and all `ρ : DensityMatrix d`
(eliminating the earlier `√d · ε₁^{1/4}` term). -/
theorem boundedLipschitzDist_le_uniformStabilityBound
    {μ : MeasureFamily} {ε₁ ε₂ ε₃ : ℝ}
    (hμ : IsApproxSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃)
    {d : ℕ} [NeZero d] (ρ : DensityMatrix d) :
    boundedLipschitzDist (μ ρ) (gapMeasure ρ) ≤
      uniformStabilityBound d ε₁ ε₂ ε₃ := by
  have hlim_inv : Tendsto (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    convert h1 using 1
    ext1 m; push_cast; rfl
  have hsqrt0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
    simpa using Real.continuous_sqrt.tendsto 0
  have htail : Tendsto
      (fun m : ℕ => 10 * Real.sqrt (Real.sqrt ((d : ℝ) / ((m + 1 : ℕ) : ℝ))))
      atTop (𝓝 0) := by
    have hd_inv : Tendsto (fun m : ℕ => (d : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have : (fun m : ℕ => (d : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          fun m => (d : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) := by ext1 m; ring
      rw [this]
      simpa using hlim_inv.const_mul (d : ℝ)
    simpa using (hsqrt0.comp (hsqrt0.comp hd_inv)).const_mul 10
  have hlim : Tendsto
      (fun m : ℕ => finiteHorizonStabilityBound d m ε₁ ε₂ ε₃)
      atTop (𝓝 (uniformStabilityBound d ε₁ ε₂ ε₃)) := by
    unfold finiteHorizonStabilityBound uniformStabilityBound
    have hconst :
        ε₃ + 5 * ε₂ + 4 * Real.sqrt (Real.sqrt (2 * (d : ℝ) * ε₁)) + 4 * Real.sqrt ε₁ =
        (ε₃ + 5 * ε₂ + 4 * Real.sqrt ε₁ + 4 * Real.sqrt (Real.sqrt (2 * (d : ℝ) * ε₁))) + 0 := by
      ring
    rw [hconst]
    exact tendsto_const_nhds.add htail
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun m =>
    boundedLipschitzDist_le_uniformCopyStabilityBound hμ ρ m)

/-- Exact recovery at `(0, 0, 0)` for `IsApproxSelfCopyDFTHereditaryCovariantFamily`. -/
theorem eq_gapMeasure_of_isApproxSelfCopyDFTHereditaryCovariantFamily_zero
    {μ : MeasureFamily}
    (hμ : IsApproxSelfCopyDFTHereditaryCovariantFamily μ 0 0 0)
    {d : ℕ} [NeZero d] (ρ : DensityMatrix d) :
    μ ρ = gapMeasure ρ := by
  have : IsProbabilityMeasure (μ ρ) := hμ.isProb ρ
  rw [← boundedLipschitzDist_eq_zero_iff (μ ρ) (gapMeasure ρ)]
  have hle := boundedLipschitzDist_le_uniformStabilityBound hμ ρ
  have h0 : uniformStabilityBound d 0 0 0 = 0 := by simp [uniformStabilityBound]
  rw [h0] at hle
  exact le_antisymm hle (boundedLipschitzDist_nonneg _ _)

theorem continuous_uniformStabilityBound (d : ℕ) :
    Continuous (fun e : ℝ × ℝ × ℝ => uniformStabilityBound d e.1 e.2.1 e.2.2) := by
  unfold uniformStabilityBound
  fun_prop

@[simp]
theorem uniformStabilityBound_zero (d : ℕ) :
    uniformStabilityBound d 0 0 0 = 0 := by
  simp [uniformStabilityBound]

theorem exists_uniform_delta_approxSelfCopyDFTHereditary (d : ℕ) [NeZero d]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (μ : MeasureFamily) (ε₁ ε₂ ε₃ : ℝ),
        IsApproxSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃ →
        ε₁ < η → ε₂ < η → ε₃ < η →
        ∀ ρ : DensityMatrix d, boundedLipschitzDist (μ ρ) (gapMeasure ρ) < δ := by
  have hcont := (continuous_uniformStabilityBound d).tendsto (0, 0, 0)
  rw [uniformStabilityBound_zero, Metric.tendsto_nhds_nhds] at hcont
  obtain ⟨η, hη_pos, hη⟩ := hcont δ hδ
  refine ⟨η, hη_pos, fun μ ε₁ ε₂ ε₃ hμ h1 h2 h3 ρ => ?_⟩
  have hε₁_nn := hμ.ε₁_nonneg
  have hε₂_nn := hμ.ε₂_nonneg
  have hε₃_nn := hμ.ε₃_nonneg
  have hdist : dist (ε₁, ε₂, ε₃) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) < η := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rwa [Real.dist_eq, sub_zero, abs_of_nonneg hε₁_nn]
    · rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rwa [Real.dist_eq, sub_zero, abs_of_nonneg hε₂_nn]
      · rwa [Real.dist_eq, sub_zero, abs_of_nonneg hε₃_nn]
  have hub_lt : uniformStabilityBound d ε₁ ε₂ ε₃ < δ := by
    have h := hη hdist
    have hub_nn : 0 ≤ uniformStabilityBound d ε₁ ε₂ ε₃ := by
      dsimp only [uniformStabilityBound]; positivity
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hub_nn] at h
  exact lt_of_le_of_lt (boundedLipschitzDist_le_uniformStabilityBound hμ ρ) hub_lt

end TruthMines.GapMeasureUniqueness
