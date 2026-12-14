/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.GapMeasureUniqueness.Uniqueness

/-!
# Uniform Three-Error Quantitative Stability of Finite-Dimensional GAP (Scrooge) Measures

This module establishes uniform, state-independent, non-asymptotic quantitative stability for
approximate hereditary covariant wave-function ensembles on finite-dimensional complex Hilbert spaces
`ℂ^d` (`d ≥ 1`, addressing the finite-dimensional quantitative stability question of `Open Quantum
Problems F20` without any continuity hypothesis on `ρ ↦ μ(ρ)`):

* **Bounded-Lipschitz Metric on `Measure (UnitSphere d)`** (`boundedLipschitzDist`):
  $$\mathrm{d}_{\mathrm{BL}}(\mu_1, \mu_2) =
    \sup_{\|f\|_\infty \le 1,\, \mathrm{Lip}(f) \le 1}
      \left|\int_{\mathbb{S}(\mathbb{C}^d)} f\,\mathrm{d}\mu_1 -
            \int_{\mathbb{S}(\mathbb{C}^d)} f\,\mathrm{d}\mu_2\right|,$$
  together with nonnegativity, symmetry, triangle inequality, exact metric separation on
  probability measures (`boundedLipschitzDist_eq_zero_iff : d_BL(μ₁, μ₂) = 0 ↔ μ₁ = μ₂`),
  isometric unitary invariance (`boundedLipschitzDist_map_unitarySphereAct`), and dimension-free
  Powers–Størmer GAP continuity (`boundedLipschitzDist_gapMeasure_le`).
* **Approximate Self-Copy DFT and Full Hereditary Covariant Ensembles & Trace-Norm Equivalence**
  (`IsApproxSelfCopyDFTHereditaryCovariantFamily`, `IsApproxHereditaryCovariantFamily`,
  `forall_frame_first_moment_le_iff_traceNorm_le`): allows simultaneous errors `(ε₁, ε₂, ε₃)` across
  all three postulates — operational Born-measurement `ℓ¹` first-moment error `≤ ε₁` (proved in
  `forall_frame_first_moment_le_iff_traceNorm_le` to be **identically equivalent** to Schatten-1 /
  trace-norm barycenter error `‖𝔼_{ψ~μ(ρ)}[|ψ⟩⟨ψ|] - ρ‖₁ ≤ ε₁`), unitary-covariance
  bounded-Lipschitz error `≤ ε₂`, and Born-rule heredity bounded-Lipschitz error `≤ ε₃` restricted
  **solely** to homogeneous self-copies `ρ ⊗ ρ^{⊗(m+1)}` measured in the single fixed canonical DFT
  product basis `dftProdFrame d m`.
* **Uniform State-Independent Non-Asymptotic Three-Error Stability Without Continuity**
  (`boundedLipschitzDist_le_uniformCopyStabilityBound`,
  `boundedLipschitzDist_le_uniformStabilityBound`,
  `exists_uniform_delta_approxSelfCopyDFTHereditary`): whereas Nistal (`aiXiv:2612.04111`, §6–7,
  pp. 19–20) assumes exact first moment and unitary covariance (`ε₁ = ε₂ = 0`) and requires an
  a priori common trace-norm continuity modulus `ω(‖ρ - σ‖₁) → 0` to stabilize finitely many bath
  settings (and proves in Theorem 15 that sublinear bath rank cannot yield dimension-free one-step
  stability), testing homogeneous self-copies up to copy count `m = ⌈1 / ε₁⌉` (dimension `d^{m+2}`)
  and combining our scalar-phase near-pure estimate with a `log`-free Bernoulli spectral crossover
  (`η = 1 / √(m + 2)`) yields the explicit, continuity-free, `ρ`-uniform bound
  $$\mathrm{d}_{\mathrm{BL}}\bigl(\mu(\rho),\, \mathrm{GAP}(\rho)\bigr) \le
    \varepsilon_3 + 5\varepsilon_2 +
    8\sqrt{d\sqrt{\varepsilon_1} + 2\varepsilon_1} +
    4\sqrt{\sqrt{3 d \varepsilon_1}}$$
  for **every** `d ≥ 1` and **every** `ρ : DensityMatrix d` (pure, rank-deficient, near-pure, and
  full-rank mixed states alike).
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

/-- **Approximate Self-Copy DFT Hereditary Covariant Family** (`(ε₁, ε₂, ε₃)`-approximate ensemble
on finite-dimensional Hilbert spaces `ℂ^d`):
* `first_moment_l1`: in every orthonormal basis `B` of `ℂ^d`, the `ℓ¹` Born-measurement first-moment
  discrepancy is at most `ε₁` (equivalently, by `forall_frame_first_moment_le_iff_traceNorm_le`, the
  trace-norm barycenter error `‖𝔼_{ψ~μ(ρ)}[|ψ⟩⟨ψ|] - ρ‖₁` is at most `ε₁`);
* `unitary_covariant_approx`: `d_BL(U_* μ(ρ), μ(U ρ U*)) ≤ ε₂` for every `U ∈ U(d)`;
* `self_dft_hereditary_approx`: `d_BL(bornConditionalMeasure (dftProdFrame d m) (μ(ρ ⊗ ρ^{⊗(m+1)})), μ(ρ)) ≤ ε₃`
  tested **solely** on homogeneous self-copies `ρ ⊗ ρ^{⊗(m+1)}` of the target state `ρ` in the
  **single fixed canonical DFT product basis** `dftProdFrame d m`. -/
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

/-- **Approximate Full Hereditary Covariant Family**: allows general bipartite environments `ρ₂`
and arbitrary orthonormal frames `B` of `ℂ^{d₂}` with tolerance `(ε₁, ε₂, ε₃)`. -/
structure IsApproxHereditaryCovariantFamily
    (μ : MeasureFamily) (ε₁ ε₂ ε₃ : ℝ) : Prop where
  isProb : ∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d), IsProbabilityMeasure (μ ρ)
  first_moment_l1 : ∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (B : OrthonormalFrame d),
    ∑ k : Fin d,
      |(∫ ψ : UnitSphere d, ‖inner ℂ (B k) ψ.1‖ ^ 2 ∂(μ ρ)) -
        (inner ℂ (B k) (matApply ρ.mat (B k))).re| ≤ ε₁
  unitary_covariant_approx : ∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (U : UnitaryMat d),
    boundedLipschitzDist ((μ ρ).map (unitarySphereAct U)) (μ (ρ.conj U)) ≤ ε₂
  hereditary_approx : ∀ {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    (ρ₁ : DensityMatrix d₁) (ρ₂ : DensityMatrix d₂) (B : OrthonormalFrame d₂),
    boundedLipschitzDist (bornConditionalMeasure B (μ (ρ₁.kron ρ₂))) (μ ρ₁) ≤ ε₃

theorem IsApproxHereditaryCovariantFamily.toIsApproxSelfCopyDFTHereditaryCovariantFamily
    {μ : MeasureFamily} {ε₁ ε₂ ε₃ : ℝ}
    (hμ : IsApproxHereditaryCovariantFamily μ ε₁ ε₂ ε₃) :
    IsApproxSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃ where
  isProb := hμ.isProb
  first_moment_l1 := hμ.first_moment_l1
  unitary_covariant_approx := hμ.unitary_covariant_approx
  self_dft_hereditary_approx := fun ρ m =>
    hμ.hereditary_approx ρ (tensorPowDensity ρ m) (dftProdFrame _ m)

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

theorem IsHereditaryCovariantFamily.toIsApproxHereditaryCovariantFamily
    {μ : MeasureFamily} (hμ : IsHereditaryCovariantFamily μ) :
    IsApproxHereditaryCovariantFamily μ 0 0 0 where
  isProb := hμ.isProb
  first_moment_l1 :=
    hμ.toIsSelfCopyDFTHereditaryCovariantFamily.toIsApproxSelfCopyDFTHereditaryCovariantFamily.first_moment_l1
  unitary_covariant_approx := fun ρ U => by
    rw [hμ.unitary_covariant ρ U, boundedLipschitzDist_self]
  hereditary_approx := fun ρ₁ ρ₂ B => by
    rw [hμ.hereditary ρ₁ ρ₂ B, boundedLipschitzDist_self]

/-- Non-vacuity at `(0, 0, 0)`: `gapMeasure` is an `(0, 0, 0)`-approximate hereditary covariant
family. -/
theorem gapMeasure_isApproxHereditaryCovariantFamily :
    IsApproxHereditaryCovariantFamily (@gapMeasure) 0 0 0 :=
  gapMeasure_isHereditaryCovariantFamily.toIsApproxHereditaryCovariantFamily

/-! ### Standard Computational Basis Extraction of `ℓ¹` First-Moment Error -/

theorem sum_abs_coord_first_moment_le_of_approx
    {μ : MeasureFamily} {ε₁ ε₂ ε₃ : ℝ}
    (hμ : IsApproxSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃)
    {D : ℕ} [NeZero D] (σ : DensityMatrix D) :
    ∑ k : Fin D,
      |(∫ ψ : UnitSphere D, ‖ψ.1.ofLp k‖ ^ 2 ∂(μ σ)) - (σ.mat k k).re| ≤ ε₁ := by
  let B0 : OrthonormalFrame D := EuclideanSpace.basisFun (Fin D) ℂ
  have h := hμ.first_moment_l1 σ B0
  have hterm : ∀ k : Fin D,
      |(∫ ψ : UnitSphere D, ‖inner ℂ (B0 k) ψ.1‖ ^ 2 ∂(μ σ)) -
        (inner ℂ (B0 k) (matApply σ.mat (B0 k))).re| =
      |(∫ ψ : UnitSphere D, ‖ψ.1.ofLp k‖ ^ 2 ∂(μ σ)) - (σ.mat k k).re| := by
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
  simpa only [hterm] using h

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

/-- Near-pure regime copy-indexed stability bound (with threshold `η = 1 / √(m + 2)`). -/
noncomputable def nearPureStabilityBound (m : ℕ) (ε₁ ε₂ : ℝ) : ℝ :=
  2 * ε₂ +
    Real.sqrt (2 * (1 / Real.sqrt ((m + 2 : ℕ) : ℝ) + ε₁)) +
    4 * Real.sqrt (2 / Real.sqrt ((m + 2 : ℕ) : ℝ))

/-- Mixed regime `(m + 1)`-copy DFT product-basis stability bound (with threshold `η = 1 / √(m + 2)`). -/
noncomputable def mixedCopyStabilityBound (d m : ℕ) (ε₁ ε₂ ε₃ : ℝ) : ℝ :=
  ε₃ + 5 * ε₂ +
    4 * Real.sqrt ((d : ℝ) / Real.sqrt ((m + 2 : ℕ) : ℝ) +
      1 / ((m + 2 : ℕ) : ℝ) + ε₁) +
    4 * Real.sqrt (Real.sqrt ((d : ℝ) * (1 / ((m + 2 : ℕ) : ℝ) + 2 * ε₁)))

/-- Combined copy-indexed uniform stability bound across **all** `ρ : DensityMatrix d`. -/
noncomputable def uniformCopyStabilityBound (d m : ℕ) (ε₁ ε₂ ε₃ : ℝ) : ℝ :=
  max (nearPureStabilityBound m ε₁ ε₂) (mixedCopyStabilityBound d m ε₁ ε₂ ε₃)

/-- Single closed-form `m`-free uniform quantitative stability bound across **all**
`ρ : DensityMatrix d`:
$$\varepsilon_3 + 5\varepsilon_2 + 8\sqrt{d\sqrt{\varepsilon_1} + 2\varepsilon_1} +
  4\sqrt{\sqrt{3 d \varepsilon_1}}.$$ -/
noncomputable def uniformStabilityBound (d : ℕ) (ε₁ ε₂ ε₃ : ℝ) : ℝ :=
  ε₃ + 5 * ε₂ +
    8 * Real.sqrt ((d : ℝ) * Real.sqrt ε₁ + 2 * ε₁) +
    4 * Real.sqrt (Real.sqrt (3 * (d : ℝ) * ε₁))

/-- **Copy-Indexed Uniform State-Independent Stability Theorem**:
For every `d ≥ 1`, every `m : ℕ`, every `(ε₁, ε₂, ε₃)`-approximate self-copy DFT hereditary
covariant family `μ`, and **every** `ρ : DensityMatrix d` (with zero dependence on the spectrum or
purity of `ρ`),
`boundedLipschitzDist (μ ρ) (gapMeasure ρ) ≤ uniformCopyStabilityBound d m ε₁ ε₂ ε₃`. -/
theorem boundedLipschitzDist_le_uniformCopyStabilityBound
    {μ : MeasureFamily} {ε₁ ε₂ ε₃ : ℝ}
    (hμ : IsApproxSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃)
    {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (m : ℕ) :
    boundedLipschitzDist (μ ρ) (gapMeasure ρ) ≤
      uniformCopyStabilityBound d m ε₁ ε₂ ε₃ := by
  have hε₁_nn : 0 ≤ ε₁ := hμ.ε₁_nonneg
  have hε₂_nn : 0 ≤ ε₂ := hμ.ε₂_nonneg
  have hε₃_nn : 0 ≤ ε₃ := hμ.ε₃_nonneg
  obtain ⟨U, p, hp_nn, hp_sum, rfl⟩ := DensityMatrix.exists_unitary_conj_diag ρ
  set ρ_diag := DensityMatrix.diag p hp_nn hp_sum
  have : IsProbabilityMeasure (μ ρ_diag) := hμ.isProb ρ_diag
  have : IsProbabilityMeasure (μ (ρ_diag.conj U)) := hμ.isProb (ρ_diag.conj U)
  have : IsFiniteMeasure ((μ ρ_diag).map (unitarySphereAct U)) :=
    Measure.isFiniteMeasure_map (μ ρ_diag) (unitarySphereAct U)
  -- Spectral reduction to diagonal `ρ_diag` at cost `ε₂`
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
            add_le_add_left (hμ.unitary_covariant_approx ρ_diag U) _
  -- Let `a₀` achieve the maximum eigenvalue of `p`
  have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty
  obtain ⟨a₀, _, ha₀_max⟩ := Finset.exists_max_image Finset.univ p hne_univ
  set N : ℝ := ((m + 2 : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  set η : ℝ := 1 / Real.sqrt N
  have hη_pos : 0 < η := div_pos one_pos (Real.sqrt_pos.mpr hN_pos)
  by_cases hnear : 1 - p a₀ ≤ η
  · -- Near-pure regime: apply scalar-phase near-pure estimate
    have hdiag_le : boundedLipschitzDist (μ ρ_diag) (gapMeasure ρ_diag) ≤
        ε₂ + Real.sqrt (2 * (η + ε₁)) + 4 * Real.sqrt (2 * η) := by
      rw [boundedLipschitzDist_le_iff _ _ (by positivity)]
      intro f hf
      have hmom_a₀ : |(∫ ψ : UnitSphere d, ‖ψ.1.ofLp a₀‖ ^ 2 ∂(μ ρ_diag)) - p a₀| ≤ ε₁ := by
        have htot := sum_abs_coord_first_moment_le_of_approx hμ ρ_diag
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
        have hbl := hμ.unitary_covariant_approx ρ_diag (scalarUnitary d u)
        rw [conj_scalarUnitary] at hbl
        exact (abs_integral_sub_le_boundedLipschitzDist _ _ hf).trans hbl
      have h := abs_integral_sub_pure_gapMeasure_le hp_nn hp_sum a₀ (μ ρ_diag) hf.1 hf.2
        hε₁_nn hmom_a₀ hcov_u
      calc
        |(∫ ψ, f ψ ∂(μ ρ_diag)) - (∫ ψ, f ψ ∂(gapMeasure ρ_diag))|
            ≤ ε₂ + Real.sqrt (2 * (1 - p a₀ + ε₁)) + 4 * Real.sqrt (2 * (1 - p a₀)) := h
        _ ≤ ε₂ + Real.sqrt (2 * (η + ε₁)) + 4 * Real.sqrt (2 * η) := by
              gcongr
    have hnear_tot : boundedLipschitzDist (μ (ρ_diag.conj U)) (gapMeasure (ρ_diag.conj U)) ≤
        nearPureStabilityBound m ε₁ ε₂ := by
      dsimp only [nearPureStabilityBound]
      have h2η : 2 * η = 2 / Real.sqrt N := by dsimp only [η]; ring
      rw [← h2η]
      linarith
    exact hnear_tot.trans (le_max_left _ _)
  · -- Mixed regime (`1 - p a₀ > η`): apply `(m + 1)`-copy homogeneous DFT coupling + Bernoulli decay
    have hp_le : ∀ a : Fin d, p a ≤ 1 - η := by
      intro a
      have ha : p a ≤ p a₀ := ha₀_max a (Finset.mem_univ a)
      linarith
    have hpow_sum_le : ∑ a : Fin d, (p a) ^ (m + 2) ≤ (d : ℝ) / Real.sqrt N := by
      have hpt : ∀ a : Fin d, (p a) ^ (m + 2) ≤ 1 / Real.sqrt N := by
        intro a
        have h1 := pow_le_one_div_mul_of_le_one_sub (hp_nn a) hη_pos (hp_le a)
          (Nat.succ_pos (m + 1))
        have hNη : N * η = Real.sqrt N := by
          dsimp only [η]
          have hs_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
          calc
            N * (1 / Real.sqrt N) = (Real.sqrt N * Real.sqrt N) / Real.sqrt N := by
              rw [Real.mul_self_sqrt hN_pos.le, mul_one_div]
            _ = Real.sqrt N := mul_div_cancel_right₀ _ hs_ne
        simpa only [N, hNη] using h1
      calc
        ∑ a : Fin d, (p a) ^ (m + 2) ≤ ∑ _a : Fin d, (1 / Real.sqrt N) :=
          Finset.sum_le_sum fun a _ => hpt a
        _ = (d : ℝ) / Real.sqrt N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    set ρ_tot := ρ_diag.kron (tensorPowDensity ρ_diag m)
    have : IsProbabilityMeasure (μ ρ_tot) := hμ.isProb ρ_tot
    have hdiag_le : boundedLipschitzDist (μ ρ_diag) (gapMeasure ρ_diag) ≤
        ε₃ + 4 * ε₂ +
          4 * Real.sqrt ((d : ℝ) / Real.sqrt N + 1 / N + ε₁) +
          4 * Real.sqrt (Real.sqrt ((d : ℝ) * (1 / N + 2 * ε₁))) := by
      rw [boundedLipschitzDist_le_iff _ _ (by positivity)]
      intro f hf
      have hhered : |(∫ ψ, f ψ ∂(μ ρ_diag)) -
          (∫ ψ, f ψ ∂(bornConditionalMeasure (dftProdFrame d m) (μ ρ_tot)))| ≤ ε₃ := by
        rw [abs_sub_comm]
        have hbl := hμ.self_dft_hereditary_approx ρ_diag m
        exact (abs_integral_sub_le_boundedLipschitzDist _ _ hf).trans hbl
      have hcov : ∀ V : (∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ),
          |(∫ Ψ, bornTestFun (dftProdFrame d m) f Ψ
              ∂((μ ρ_tot).map (unitarySphereAct (blockUnitary V)))) -
            (∫ Ψ, bornTestFun (dftProdFrame d m) f Ψ ∂(μ ρ_tot))| ≤ 4 * ε₂ := by
        intro V
        have : IsFiniteMeasure ((μ ρ_tot).map (unitarySphereAct (blockUnitary V))) :=
          Measure.isFiniteMeasure_map (μ ρ_tot) (unitarySphereAct (blockUnitary V))
        have h4 := abs_integral_bornTestFun_sub_le_four_mul_boundedLipschitzDist
          (dftProdFrame d m) ((μ ρ_tot).map (unitarySphereAct (blockUnitary V))) (μ ρ_tot) hf
        have hbl := hμ.unitary_covariant_approx ρ_tot (blockUnitary V)
        rw [conj_blockUnitary_kron_tensorPow_diag p hp_nn hp_sum m V] at hbl
        linarith
      have hmom : (∑ idx : Fin (d * tensorPowDim d m),
          |(∫ Ψ : UnitSphere (d * tensorPowDim d m), ‖Ψ.1.ofLp idx‖ ^ 2 ∂(μ ρ_tot)) -
            (∏ t : Fin (m + 2), p (totTupleEquiv d m idx t))|) ≤ ε₁ := by
        have htot := sum_abs_coord_first_moment_le_of_approx hμ ρ_tot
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
      calc
        |(∫ ψ, f ψ ∂(μ ρ_diag)) - (∫ ψ, f ψ ∂(gapMeasure ρ_diag))|
            ≤ ε₃ + 4 * ε₂ +
                4 * Real.sqrt ((∑ a : Fin d, (p a) ^ (m + 2)) + 1 / N + ε₁) +
                4 * Real.sqrt (Real.sqrt ((d : ℝ) * (1 / N + 2 * ε₁))) := hdft
        _ ≤ ε₃ + 4 * ε₂ +
              4 * Real.sqrt ((d : ℝ) / Real.sqrt N + 1 / N + ε₁) +
              4 * Real.sqrt (Real.sqrt ((d : ℝ) * (1 / N + 2 * ε₁))) := by
              gcongr
    have hmix_tot : boundedLipschitzDist (μ (ρ_diag.conj U)) (gapMeasure (ρ_diag.conj U)) ≤
        mixedCopyStabilityBound d m ε₁ ε₂ ε₃ := by
      dsimp only [mixedCopyStabilityBound, N] at hdiag_le ⊢
      linarith
    exact hmix_tot.trans (le_max_right _ _)

/-- Dominance helper optimizing out the copy count `m` into the closed-form bound
`uniformStabilityBound d ε₁ ε₂ ε₃`. -/
theorem max_near_mix_le_uniformStabilityBound {d : ℕ} [NeZero d]
    {ε₁ ε₂ ε₃ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε₃ : 0 ≤ ε₃) :
    max (2 * ε₂ + Real.sqrt (2 * (Real.sqrt ε₁ + ε₁)) + 4 * Real.sqrt (2 * Real.sqrt ε₁))
      (ε₃ + 5 * ε₂ +
        4 * Real.sqrt ((d : ℝ) * Real.sqrt ε₁ + 2 * ε₁) +
        4 * Real.sqrt (Real.sqrt (3 * (d : ℝ) * ε₁))) ≤
      uniformStabilityBound d ε₁ ε₂ ε₃ := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  set X : ℝ := (d : ℝ) * Real.sqrt ε₁ + 2 * ε₁
  have hX_nn : 0 ≤ X := by dsimp only [X]; positivity
  refine max_le ?_ ?_
  · have h1 : Real.sqrt (2 * (Real.sqrt ε₁ + ε₁)) ≤ 2 * Real.sqrt X := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      conv_rhs => rw [h4, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      refine Real.sqrt_le_sqrt ?_
      have hmul : 1 * Real.sqrt ε₁ ≤ (d : ℝ) * Real.sqrt ε₁ :=
        mul_le_mul_of_nonneg_right hd_ge1 (Real.sqrt_nonneg ε₁)
      dsimp only [X]
      linarith [Real.sqrt_nonneg ε₁]
    have h2 : 4 * Real.sqrt (2 * Real.sqrt ε₁) ≤ 6 * Real.sqrt X := by
      have h6 : 6 * Real.sqrt X = 4 * ((3 / 2 : ℝ) * Real.sqrt X) := by ring
      rw [h6]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h94 : (3 / 2 : ℝ) = Real.sqrt (9 / 4) := by
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h94, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9 / 4)]
      refine Real.sqrt_le_sqrt ?_
      have hmul : 1 * Real.sqrt ε₁ ≤ (d : ℝ) * Real.sqrt ε₁ :=
        mul_le_mul_of_nonneg_right hd_ge1 (Real.sqrt_nonneg ε₁)
      dsimp only [X]
      linarith [Real.sqrt_nonneg ε₁]
    have h3 : 0 ≤ 4 * Real.sqrt (Real.sqrt (3 * (d : ℝ) * ε₁)) := by positivity
    dsimp only [uniformStabilityBound]
    change _ ≤ ε₃ + 5 * ε₂ + 8 * Real.sqrt X + 4 * Real.sqrt (Real.sqrt (3 * (d : ℝ) * ε₁))
    linarith
  · dsimp only [uniformStabilityBound]
    have hsqrtX_nn : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
    change _ ≤ ε₃ + 5 * ε₂ + 8 * Real.sqrt X + 4 * Real.sqrt (Real.sqrt (3 * (d : ℝ) * ε₁))
    linarith

/-- **Main Uniform State-Independent Non-Asymptotic Three-Error Stability Theorem (`ℂ^d`, `d ≥ 1`)**:
For every finite dimension `d ≥ 1`, every `(ε₁, ε₂, ε₃)`-approximate self-copy DFT hereditary
covariant wave-function ensemble `μ`, and **every** density operator `ρ : DensityMatrix d`
(uniformly across pure, rank-deficient, near-pure, and mixed states alike),
$$d_{\mathrm{BL}}\bigl(\mu(\rho),\, \mathrm{GAP}(\rho)\bigr) \;\le\;
  \varepsilon_3 + 5\varepsilon_2 +
  8\sqrt{d\sqrt{\varepsilon_1} + 2\varepsilon_1} +
  4\sqrt{\sqrt{3 d \varepsilon_1}}.$$ -/
theorem boundedLipschitzDist_le_uniformStabilityBound
    {μ : MeasureFamily} {ε₁ ε₂ ε₃ : ℝ}
    (hμ : IsApproxSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃)
    {d : ℕ} [NeZero d] (ρ : DensityMatrix d) :
    boundedLipschitzDist (μ ρ) (gapMeasure ρ) ≤
      uniformStabilityBound d ε₁ ε₂ ε₃ := by
  have hε₁_nn : 0 ≤ ε₁ := hμ.ε₁_nonneg
  have hε₂_nn : 0 ≤ ε₂ := hμ.ε₂_nonneg
  have hε₃_nn : 0 ≤ ε₃ := hμ.ε₃_nonneg
  have hdom := max_near_mix_le_uniformStabilityBound (d := d) hε₁_nn hε₂_nn hε₃_nn
  rcases eq_or_lt_of_le hε₁_nn with hε₁0 | hε₁_pos
  · -- Case `ε₁ = 0`: pass `m → ∞` in `boundedLipschitzDist_le_uniformCopyStabilityBound`
    subst hε₁0
    have hlim_inv : Tendsto (fun m : ℕ => 1 / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp := h1.comp (Filter.tendsto_add_atTop_nat 1)
      convert hcomp using 1
      ext1 m
      simp only [Function.comp_apply]
      push_cast; ring_nf
    have hsqrt0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
      simpa using Real.continuous_sqrt.tendsto 0
    have hlim_inv_sqrt :
        Tendsto (fun m : ℕ => 1 / Real.sqrt ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have heq : (fun m : ℕ => 1 / Real.sqrt ((m + 2 : ℕ) : ℝ)) =
          fun m => Real.sqrt (1 / ((m + 2 : ℕ) : ℝ)) := by
        ext1 m
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [heq]
      exact hsqrt0.comp hlim_inv
    have hlim_near : Tendsto (fun m : ℕ => nearPureStabilityBound m 0 ε₂) atTop
        (𝓝 (2 * ε₂)) := by
      dsimp only [nearPureStabilityBound]
      have ht1 : Tendsto
          (fun m : ℕ => Real.sqrt (2 * (1 / Real.sqrt ((m + 2 : ℕ) : ℝ) + 0)))
          atTop (𝓝 0) := by
        have hm : Tendsto (fun m : ℕ => 2 * (1 / Real.sqrt ((m + 2 : ℕ) : ℝ) + 0))
            atTop (𝓝 0) := by
          simpa using hlim_inv_sqrt.const_mul 2
        exact hsqrt0.comp hm
      have ht2 : Tendsto
          (fun m : ℕ => 4 * Real.sqrt (2 / Real.sqrt ((m + 2 : ℕ) : ℝ)))
          atTop (𝓝 0) := by
        have hm : Tendsto (fun m : ℕ => 2 / Real.sqrt ((m + 2 : ℕ) : ℝ))
            atTop (𝓝 0) := by
          have : (fun m : ℕ => 2 / Real.sqrt ((m + 2 : ℕ) : ℝ)) =
              fun m => 2 * (1 / Real.sqrt ((m + 2 : ℕ) : ℝ)) := by
            ext1 m; ring
          rw [this]
          simpa using hlim_inv_sqrt.const_mul 2
        simpa using (hsqrt0.comp hm).const_mul 4
      have htot := ((tendsto_const_nhds (x := 2 * ε₂)).add ht1).add ht2
      simpa using htot
    have hlim_mix : Tendsto (fun m : ℕ => mixedCopyStabilityBound d m 0 ε₂ ε₃) atTop
        (𝓝 (ε₃ + 5 * ε₂)) := by
      dsimp only [mixedCopyStabilityBound]
      have ht1 : Tendsto
          (fun m : ℕ => 4 * Real.sqrt ((d : ℝ) / Real.sqrt ((m + 2 : ℕ) : ℝ) +
            1 / ((m + 2 : ℕ) : ℝ) + 0))
          atTop (𝓝 0) := by
        have hd_sqrt : Tendsto (fun m : ℕ => (d : ℝ) / Real.sqrt ((m + 2 : ℕ) : ℝ))
            atTop (𝓝 0) := by
          have : (fun m : ℕ => (d : ℝ) / Real.sqrt ((m + 2 : ℕ) : ℝ)) =
              fun m => (d : ℝ) * (1 / Real.sqrt ((m + 2 : ℕ) : ℝ)) := by
            ext1 m; ring
          rw [this]
          simpa using hlim_inv_sqrt.const_mul (d : ℝ)
        have hsum : Tendsto
            (fun m : ℕ => (d : ℝ) / Real.sqrt ((m + 2 : ℕ) : ℝ) +
              1 / ((m + 2 : ℕ) : ℝ) + 0)
            atTop (𝓝 0) := by
          simpa using hd_sqrt.add hlim_inv
        simpa using (hsqrt0.comp hsum).const_mul 4
      have ht2 : Tendsto
          (fun m : ℕ =>
            4 * Real.sqrt (Real.sqrt ((d : ℝ) * (1 / ((m + 2 : ℕ) : ℝ) + 2 * 0))))
          atTop (𝓝 0) := by
        have hm : Tendsto (fun m : ℕ => (d : ℝ) * (1 / ((m + 2 : ℕ) : ℝ) + 2 * 0))
            atTop (𝓝 0) := by
          simpa using hlim_inv.const_mul (d : ℝ)
        simpa using (hsqrt0.comp (hsqrt0.comp hm)).const_mul 4
      have htot := ((tendsto_const_nhds (x := ε₃ + 5 * ε₂)).add ht1).add ht2
      simpa using htot
    have hlim_max : Tendsto (fun m : ℕ => uniformCopyStabilityBound d m 0 ε₂ ε₃) atTop
        (𝓝 (max (2 * ε₂) (ε₃ + 5 * ε₂))) :=
      hlim_near.max hlim_mix
    have hle_lim : boundedLipschitzDist (μ ρ) (gapMeasure ρ) ≤ max (2 * ε₂) (ε₃ + 5 * ε₂) :=
      ge_of_tendsto hlim_max (Filter.Eventually.of_forall fun m =>
        boundedLipschitzDist_le_uniformCopyStabilityBound hμ ρ m)
    refine hle_lim.trans ?_
    simpa [uniformStabilityBound] using hdom
  · -- Case `ε₁ > 0`: instantiate at `m := Nat.ceil (1 / ε₁)`
    let m : ℕ := Nat.ceil (1 / ε₁)
    have hm_ge : 1 / ε₁ ≤ ((m + 2 : ℕ) : ℝ) := by
      have hc : 1 / ε₁ ≤ (m : ℝ) := Nat.le_ceil (1 / ε₁)
      have hm2 : (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact hc.trans hm2
    have hN_pos : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
    have hinv_le : 1 / ((m + 2 : ℕ) : ℝ) ≤ ε₁ := by
      rw [one_div_le hN_pos hε₁_pos]
      simpa [one_div] using hm_ge
    have hinv_sqrt_le : 1 / Real.sqrt ((m + 2 : ℕ) : ℝ) ≤ Real.sqrt ε₁ := by
      have heq : 1 / Real.sqrt ((m + 2 : ℕ) : ℝ) = Real.sqrt (1 / ((m + 2 : ℕ) : ℝ)) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [heq]
      exact Real.sqrt_le_sqrt hinv_le
    have hcopy := boundedLipschitzDist_le_uniformCopyStabilityBound hμ ρ m
    have hnear_le : nearPureStabilityBound m ε₁ ε₂ ≤
        2 * ε₂ + Real.sqrt (2 * (Real.sqrt ε₁ + ε₁)) + 4 * Real.sqrt (2 * Real.sqrt ε₁) := by
      dsimp only [nearPureStabilityBound]
      have h2div : 2 / Real.sqrt ((m + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ε₁ := by
        have : 2 / Real.sqrt ((m + 2 : ℕ) : ℝ) = 2 * (1 / Real.sqrt ((m + 2 : ℕ) : ℝ)) := by
          ring
        rw [this]
        linarith
      gcongr
    have hmix_le : mixedCopyStabilityBound d m ε₁ ε₂ ε₃ ≤
        ε₃ + 5 * ε₂ +
          4 * Real.sqrt ((d : ℝ) * Real.sqrt ε₁ + 2 * ε₁) +
          4 * Real.sqrt (Real.sqrt (3 * (d : ℝ) * ε₁)) := by
      dsimp only [mixedCopyStabilityBound]
      have hd_div : (d : ℝ) / Real.sqrt ((m + 2 : ℕ) : ℝ) + 1 / ((m + 2 : ℕ) : ℝ) + ε₁ ≤
          (d : ℝ) * Real.sqrt ε₁ + 2 * ε₁ := by
        have : (d : ℝ) / Real.sqrt ((m + 2 : ℕ) : ℝ) =
            (d : ℝ) * (1 / Real.sqrt ((m + 2 : ℕ) : ℝ)) := by ring
        rw [this]
        have hmul : (d : ℝ) * (1 / Real.sqrt ((m + 2 : ℕ) : ℝ)) ≤ (d : ℝ) * Real.sqrt ε₁ :=
          mul_le_mul_of_nonneg_left hinv_sqrt_le (Nat.cast_nonneg d)
        linarith
      have h3d : (d : ℝ) * (1 / ((m + 2 : ℕ) : ℝ) + 2 * ε₁) ≤ 3 * (d : ℝ) * ε₁ := by
        have h1 : 1 / ((m + 2 : ℕ) : ℝ) + 2 * ε₁ ≤ 3 * ε₁ := by linarith
        calc
          (d : ℝ) * (1 / ((m + 2 : ℕ) : ℝ) + 2 * ε₁) ≤ (d : ℝ) * (3 * ε₁) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
          _ = 3 * (d : ℝ) * ε₁ := by ring
      gcongr
    exact hcopy.trans ((max_le_max hnear_le hmix_le).trans hdom)

/-- Full-environment specialization of `boundedLipschitzDist_le_uniformStabilityBound`. -/
theorem boundedLipschitzDist_le_uniformStabilityBound_of_approxHereditary
    {μ : MeasureFamily} {ε₁ ε₂ ε₃ : ℝ}
    (hμ : IsApproxHereditaryCovariantFamily μ ε₁ ε₂ ε₃)
    {d : ℕ} [NeZero d] (ρ : DensityMatrix d) :
    boundedLipschitzDist (μ ρ) (gapMeasure ρ) ≤
      uniformStabilityBound d ε₁ ε₂ ε₃ :=
  boundedLipschitzDist_le_uniformStabilityBound
    hμ.toIsApproxSelfCopyDFTHereditaryCovariantFamily ρ

/-- Exact recovery at `(0, 0, 0)`: any `(0, 0, 0)`-approximate product-basis hereditary covariant
family agrees identically with `gapMeasure` (even without assuming off-diagonal first-moment entries
separately). -/
theorem eq_gapMeasure_of_isApproxProductHereditaryCovariantFamily_zero
    {μ : MeasureFamily}
    (hμ : IsApproxSelfCopyDFTHereditaryCovariantFamily μ 0 0 0)
    {d : ℕ} [NeZero d] (ρ : DensityMatrix d) :
    μ ρ = gapMeasure ρ := by
  have : IsProbabilityMeasure (μ ρ) := hμ.isProb ρ
  rw [← boundedLipschitzDist_eq_zero_iff (μ ρ) (gapMeasure ρ)]
  have hle := boundedLipschitzDist_le_uniformStabilityBound hμ ρ
  have h0 : uniformStabilityBound d 0 0 0 = 0 := by
    simp [uniformStabilityBound]
  rw [h0] at hle
  exact le_antisymm hle (boundedLipschitzDist_nonneg _ _)

/-- **Uniform Convergence of Approximate Hereditary Covariant Ensembles to `GAP`**:
`uniformStabilityBound d ε₁ ε₂ ε₃ → 0` as `(ε₁, ε₂, ε₃) → (0, 0, 0)`, so for every `d ≥ 1` and
every `δ > 0` there exists `η > 0` such that any `(ε₁, ε₂, ε₃)`-approximate self-copy DFT
hereditary covariant family with `max ε₁ (max ε₂ ε₃) < η` satisfies
`boundedLipschitzDist (μ ρ) (gapMeasure ρ) < δ` simultaneously for **all** `ρ : DensityMatrix d`. -/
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
