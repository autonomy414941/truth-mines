module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Core.MeasureTheory.GaugeTheory.BalancedTubeBlockSpin

/-!
# Triangular Fiberwise Haar Centering, Secant-Green Chord Positivity, and Anisotropic Pair-Step Telescoping

Foundational multiscale renormalization and log-concavity tools for block-spin lattice gauge
coarsening on `SU(N)`:

1. **Triangular Multi-Layer Fiberwise Haar Centering (`triangularFiberCenteringEquiv`,
   `measurePreserving_triangularFiberCenteringEquiv`)**:
   - Extends `indexedBalancedTubeEquiv` (`BalancedTubeBlockSpin.lean`) to arbitrary triangular
     multi-layer coarsening DAGs `(Coarse → SUN N) × (Mid → SUN N) × (Fine → SUN N)`: shifting
     each intermediate and fine layer around measurable conditional modes `uMid V` and
     `uFine V U_mid` preserves product Haar measure `Measure.pi (fun _ => sunHaar N)` with unit
     Jacobian.
2. **Exact Taylor–Green Secant Kernel, Barycenter Moments, and Multi-Tile Chord Positivity Beyond
   Pointwise Convexity (`secantGreenKernel`, `chordBarrier_eq_integral_secantGreenKernel_deriv2`,
   `integral_secantGreenKernel`, `integral_one_sub_mul_secantGreenKernel`,
   `chordBarrier_ge_barycenter_lipschitz`, `chordBarrier_ge_twoZone_core_concavity`,
   `chordBarrier_multiTile_sum_ge`)**:
   - Establishes the exact $C^2$ Taylor–Green integral representation of the Prékopa–Leindler
     chord barrier `((1 - λ) φ(0) + λ φ(1) - φ(λ)) / (1 - λ) = ∫₀¹ K̃_λ(t) φ''(t) dt` against the
     nonnegative piecewise-linear Green kernel `K̃_λ(t) = min(t, λ(1 - t)/(1 - λ))`, proves its
     exact barycenter contraction moments (`∫ K̃_λ = λ/2`, `∫ (1 - t) K̃_λ = λ(2 - λ)/6`,
     endpoint weight ratio `(2 - λ)/3`), and derives multi-tile additive chord lower bounds that
     remain strictly positive up to `3 / (2 - λ)` times beyond the pointwise convexity threshold.
3. **All-Group Five-Segment Plaquette Cauchy–Schwarz, Anisotropic Pair-Step Telescope Recursion,
   and Spectral-Mixture Cubic Trace Inequality (`fiveSegment_sq_le_weighted_sum`,
   `anisotropicPairStep_transverse_floor`, `pairStep_threeLayer_rational_weights`,
   `spectralMixture_cubic_pointwise_le`)**:
   - Proves the sharp five-segment weighted Cauchy–Schwarz inequality and all-group `SU(N)`
     unitary plaquette transverse coarsening coefficient `(θ c_tr c_mix) / (θ c_mix + 2 c_tr)`,
     certifies the exact three-layer rational pair-step weight schedule
     `(1, 1, 1) → (1/2, 1/4, 1/3) → (1/10, 1/16, 1/6)`, and establishes the non-commuting
     eigenbasis cubic spectral-mixture inequality `(x + y)³ ≤ (1 + 9 l / (4 R)) x³ +
     (R + 3 l + 3 l² / R) y²` on `[0, l] × [0, R]`.
4. **Typical-Set Volume-Scaling Dichotomy, Asymmetric Pivot Möbius Symmetry & Core Ceiling,
   Fused Two-Step Schur Complement, and Terminal `[1.04, 1.08]` / Macroscopic Winding Certificates
   (`chordBarrier_le_neg_of_uniform_concave_segment`, `typicalSet_product_prob_le_pow`,
   `typicalSet_negLog_volume_penalty_ge`, `asymmetricPivotTransfer_comm`,
   `asymmetricPivotTransfer_mono`, `asymmetricPivot_niFace_ceiling_at_g0095`,
   `schurComplement_quadratic_min_eq`, `fusedJoint_sheetGauge_schur_eq`,
   `prismStar_108_eta097_gate_certificate`, `dyadicWinding_macroscopicScale_bracket_c00552`)**:
   - Proves both sides of the finite-coupling small-`y` typical-set dichotomy (negative chord
     barrier `≤ -(λ / 2) κ < 0` on uniformly concave unexited chords vs linear volume divergence
     `|S| log(1 / p₀)` when `p_w ≤ p₀ < 1`), establishes the exact Möbius permutation symmetry and
     Step-A `r_g < 19/200` rational ceiling of asymmetric four-letter `WilsonPivot` recursions,
     and proves the fused two-step variational Schur-complement drop with exact odd-`B` sheet-gauge
     nullity.
5. **Determinant-Free Quaternionic Block-Spin RG Identities, Uncapped Covariance Transfer,
   and Sharp `Ω((1 + β)⁻²)` Two-Stage Staple-Wedge Plaquette Covariance Algebra
   (`onePathPin_globalDecomposition_and_surplus_nonneg`, `fullGroup_externalRotation_min_bound`,
   `weightedFullCovariance_abs_le_setCovariance_add_compl_osc`,
   `unitVectorStar_misalignment_sum_eq`, `wedgeLagrange_invariant_sub_smul`,
   `sixUnitVectors_longitudinal_proj_sq_ge`, `sixUnitVectors_avg_wedgeShift_normSq_ge`,
   `sharpBetaSq_twoStage_plaquetteCovariance_budget`, `fusionDelete_fourDimBall_and_budget_cert`)**:
   - Proves the determinant-free quaternionic pin decomposition and external-rotation bounds,
     transfers local capped log-concavity to volume-uniform uncapped covariance decay, and
     establishes the exact six-staple misalignment, Lagrange-wedge shift invariance
     `‖A ∧ (B - c₀ A)‖² = ‖A ∧ B‖²`, and two-stage longitudinal + transverse vMF conditioning
     inequalities upgrading all-coupling 4D `SU(2)` plaquette-trace covariance positivity from
     `(1 + β)⁻³` to sharp `Ω((1 + β)⁻²)` across all `6|Λ|` modes.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Filter
open scoped BigOperators Topology

/-! ## Section 1: Triangular Multi-Layer Fiberwise Product-Haar Centering -/

/-- **Triangular Two-Layer Fiberwise Centering Measurable Equivalence**:
Given measurable conditional saddle/center maps `uMid : (Coarse → SUN N) → Mid → SUN N` and
`uFine : (Coarse → SUN N) → (Mid → SUN N) → Fine → SUN N`, maps
`(V, (Ξ_mid, Ξ_fine))` bijectively to `(V, (U_mid, U_fine))` where
`U_mid m = uMid V m * Ξ_mid m` and `U_fine e = uFine V U_mid e * Ξ_fine e`. -/
noncomputable def triangularFiberCenteringEquiv {N : ℕ}
    {Coarse Mid Fine : Type*} [Fintype Coarse] [Fintype Mid] [Fintype Fine]
    (uMid : (Coarse → SUN N) → Mid → SUN N)
    (uFine : (Coarse → SUN N) → (Mid → SUN N) → Fine → SUN N)
    (huMid : ∀ m : Mid, Measurable (fun V : Coarse → SUN N => uMid V m))
    (huFine : ∀ e : Fine,
      Measurable (fun p : (Coarse → SUN N) × (Mid → SUN N) => uFine p.1 p.2 e)) :
    ((Coarse → SUN N) × ((Mid → SUN N) × (Fine → SUN N))) ≃ᵐ
      ((Coarse → SUN N) × ((Mid → SUN N) × (Fine → SUN N))) :=
  let stepMid :
      ((Coarse → SUN N) × ((Mid → SUN N) × (Fine → SUN N))) ≃ᵐ
        ((Coarse → SUN N) × ((Mid → SUN N) × (Fine → SUN N))) :=
    { toFun := fun p => (p.1, (fun m => uMid p.1 m * p.2.1 m, p.2.2))
      invFun := fun q => (q.1, (fun m => (uMid q.1 m)⁻¹ * q.2.1 m, q.2.2))
      left_inv := fun ⟨V, ⟨Ξm, Ξf⟩⟩ => by ext m <;> simp
      right_inv := fun ⟨V, ⟨Um, Ξf⟩⟩ => by ext m <;> simp
      measurable_toFun :=
        measurable_fst.prodMk
          ((measurable_pi_iff.mpr fun m =>
            ((huMid m).comp measurable_fst).mul
              ((measurable_pi_apply m).comp (measurable_fst.comp measurable_snd))).prodMk
            (measurable_snd.comp measurable_snd))
      measurable_invFun :=
        measurable_fst.prodMk
          ((measurable_pi_iff.mpr fun m =>
            (((huMid m).comp measurable_fst).inv).mul
              ((measurable_pi_apply m).comp (measurable_fst.comp measurable_snd))).prodMk
            (measurable_snd.comp measurable_snd)) }
  let stepFine :
      ((Coarse → SUN N) × ((Mid → SUN N) × (Fine → SUN N))) ≃ᵐ
        ((Coarse → SUN N) × ((Mid → SUN N) × (Fine → SUN N))) :=
    { toFun := fun q => (q.1, (q.2.1, fun e => uFine q.1 q.2.1 e * q.2.2 e))
      invFun := fun r => (r.1, (r.2.1, fun e => (uFine r.1 r.2.1 e)⁻¹ * r.2.2 e))
      left_inv := fun ⟨V, ⟨Um, Ξf⟩⟩ => by ext e <;> simp
      right_inv := fun ⟨V, ⟨Um, Uf⟩⟩ => by ext e <;> simp
      measurable_toFun :=
        measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            (measurable_pi_iff.mpr fun e =>
              ((huFine e).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
                ((measurable_pi_apply e).comp (measurable_snd.comp measurable_snd))))
      measurable_invFun :=
        measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            (measurable_pi_iff.mpr fun e =>
              (((huFine e).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inv).mul
                ((measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)))) }
  stepMid.trans stepFine

/-- **Exact Product-Haar Preservation of Triangular Multi-Layer Fiberwise Centering**:
Left-translating intermediate and fine link fibers around conditional modes `(uMid V, uFine V U_mid)`
preserves the joint product Haar measure `(μ_Coarse × (μ_Mid × μ_Fine))` identically. -/
theorem measurePreserving_triangularFiberCenteringEquiv {N : ℕ}
    {Coarse Mid Fine : Type*} [Fintype Coarse] [Fintype Mid] [Fintype Fine]
    (uMid : (Coarse → SUN N) → Mid → SUN N)
    (uFine : (Coarse → SUN N) → (Mid → SUN N) → Fine → SUN N)
    (huMid : ∀ m : Mid, Measurable (fun V : Coarse → SUN N => uMid V m))
    (huFine : ∀ e : Fine,
      Measurable (fun p : (Coarse → SUN N) × (Mid → SUN N) => uFine p.1 p.2 e)) :
    MeasurePreserving (triangularFiberCenteringEquiv uMid uFine huMid huFine)
      ((Measure.pi fun _ : Coarse => sunHaar N).prod
        ((Measure.pi fun _ : Mid => sunHaar N).prod (Measure.pi fun _ : Fine => sunHaar N)))
      ((Measure.pi fun _ : Coarse => sunHaar N).prod
        ((Measure.pi fun _ : Mid => sunHaar N).prod (Measure.pi fun _ : Fine => sunHaar N))) := by
  let μC := Measure.pi fun _ : Coarse => sunHaar N
  let μM := Measure.pi fun _ : Mid => sunHaar N
  let μF := Measure.pi fun _ : Fine => sunHaar N
  let stepMid :
      (Coarse → SUN N) × ((Mid → SUN N) × (Fine → SUN N)) →
        (Coarse → SUN N) × ((Mid → SUN N) × (Fine → SUN N)) :=
    fun p => (p.1, (fun m => uMid p.1 m * p.2.1 m, p.2.2))
  let stepFine :
      (Coarse → SUN N) × ((Mid → SUN N) × (Fine → SUN N)) →
        (Coarse → SUN N) × ((Mid → SUN N) × (Fine → SUN N)) :=
    fun q => (q.1, (q.2.1, fun e => uFine q.1 q.2.1 e * q.2.2 e))
  have hcoe : (⇑(triangularFiberCenteringEquiv uMid uFine huMid huFine) :
      (Coarse → SUN N) × ((Mid → SUN N) × (Fine → SUN N)) →
        (Coarse → SUN N) × ((Mid → SUN N) × (Fine → SUN N))) =
      stepFine ∘ stepMid := rfl
  rw [hcoe]
  have hmpMid : MeasurePreserving stepMid (μC.prod (μM.prod μF)) (μC.prod (μM.prod μF)) :=
    (MeasurePreserving.id μC).skew_product
      ((measurable_pi_iff.mpr fun m =>
        ((huMid m).comp measurable_fst).mul
          ((measurable_pi_apply m).comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd))
      (Eventually.of_forall fun V => by
        have hleft : MeasurePreserving (fun (Ξm : Mid → SUN N) (m : Mid) => uMid V m * Ξm m)
            μM μM := by
          simpa [μM, leftRightMulPiEquiv] using
            (measurePreserving_leftRightMulPiEquiv (N := N) (ι := Mid)
              (fun m => uMid V m) (fun _ => (1 : SUN N)))
        exact (hleft.prod (MeasurePreserving.id μF)).map_eq)
  have hmpFine : MeasurePreserving stepFine (μC.prod (μM.prod μF)) (μC.prod (μM.prod μF)) :=
    (MeasurePreserving.id μC).skew_product
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_pi_iff.mpr fun e =>
          ((huFine e).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
            ((measurable_pi_apply e).comp (measurable_snd.comp measurable_snd))))
      (Eventually.of_forall fun V => by
        have hskew : MeasurePreserving
            (fun r : (Mid → SUN N) × (Fine → SUN N) =>
              (r.1, fun e => uFine V r.1 e * r.2 e))
            (μM.prod μF) (μM.prod μF) :=
          (MeasurePreserving.id μM).skew_product
            (measurable_pi_iff.mpr fun e =>
              ((huFine e).comp (measurable_const.prodMk measurable_fst)).mul
                ((measurable_pi_apply e).comp measurable_snd))
            (Eventually.of_forall fun Um => by
              have hleft : MeasurePreserving
                  (fun (Ξf : Fine → SUN N) (e : Fine) => uFine V Um e * Ξf e) μF μF := by
                simpa [μF, leftRightMulPiEquiv] using
                  (measurePreserving_leftRightMulPiEquiv (N := N) (ι := Fine)
                    (fun e => uFine V Um e) (fun _ => (1 : SUN N)))
              exact hleft.map_eq)
        exact hskew.map_eq)
  exact hmpFine.comp hmpMid

/-! ## Section 2: Taylor–Green Secant Kernel, Moments, and Multi-Tile Chord Positivity -/

/-- Normalized piecewise-linear Taylor–Green secant kernel on `[0, 1]` for interpolation parameter
`λ ∈ (0, 1)`: equals `t` on `[0, λ]` and `λ (1 - t) / (1 - λ)` on `(λ, 1]`. -/
noncomputable def secantGreenKernel (lam t : ℝ) : ℝ :=
  if t ≤ lam then t else lam * (1 - t) / (1 - lam)

/-- The Prékopa–Leindler chord barrier along a unit parameter segment `[0, 1]`. -/
noncomputable def chordBarrier (lam : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ((1 - lam) * φ 0 + lam * φ 1 - φ lam) / (1 - lam)

theorem secantGreenKernel_of_le {lam t : ℝ} (ht : t ≤ lam) :
    secantGreenKernel lam t = t := by
  simp [secantGreenKernel, ht]

theorem secantGreenKernel_of_ge {lam t : ℝ} (hlam1 : lam < 1) (ht : lam ≤ t) :
    secantGreenKernel lam t = lam * (1 - t) / (1 - lam) := by
  by_cases h : t ≤ lam
  · have heq : t = lam := le_antisymm h ht
    subst heq
    rw [secantGreenKernel_of_le le_rfl]
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlam1)
    field_simp [hne]
  · simp [secantGreenKernel, h]

theorem secantGreenKernel_nonneg {lam t : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ secantGreenKernel lam t := by
  by_cases h : t ≤ lam
  · rw [secantGreenKernel_of_le h]; exact ht0
  · have hlt : lam < t := lt_of_not_ge h
    rw [secantGreenKernel_of_ge hlam1 hlt.le]
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have h2 : 0 < 1 - lam := sub_pos.mpr hlam1
    positivity

theorem continuous_secantGreenKernel {lam : ℝ} (hlam1 : lam < 1) :
    Continuous (secantGreenKernel lam) := by
  refine Continuous.if_le continuous_id
    ((continuous_const.mul (continuous_const.sub continuous_id)).div_const _)
    continuous_id continuous_const ?_
  intro t ht
  have hne : 1 - lam ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlam1)
  have hteq : t = lam := ht
  rw [hteq]
  change lam = lam * (1 - lam) / (1 - lam)
  field_simp [hne]

/-- **Exact $C^2$ Taylor–Green Integral Representation of the Chord Barrier**:
For any $C^2$ function `φ : ℝ → ℝ` on `[0, 1]` and `0 < λ < 1`,
`((1 - λ) φ(0) + λ φ(1) - φ(λ)) / (1 - λ) = ∫ t in (0)..1, secantGreenKernel λ t * φ''(t)`. -/
theorem chordBarrier_eq_integral_secantGreenKernel_deriv2
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hcont'' : ContinuousOn φ'' (Icc (0 : ℝ) 1)) :
    chordBarrier lam φ = ∫ t in (0 : ℝ)..1, secantGreenKernel lam t * φ'' t := by
  have hne : 1 - lam ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlam1)
  have hcont_φ' : ContinuousOn φ' (Icc (0 : ℝ) 1) :=
    fun t ht => (hφ' t ht).continuousAt.continuousWithinAt
  have hcont_φ : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hsub1 : Icc (0 : ℝ) lam ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hlam1.le
  have hsub2 : Icc lam 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hlam0.le
  let G₁ : ℝ → ℝ := fun t => t * φ' t - φ t
  have hG₁_deriv : ∀ t ∈ Icc (0 : ℝ) lam, HasDerivAt G₁ (t * φ'' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => s * φ' s) (1 * φ' t + t * φ'' t) t :=
      (hasDerivAt_id' t).mul (hφ' t (hsub1 ht))
    have h2 : HasDerivAt G₁ (1 * φ' t + t * φ'' t - φ' t) t :=
      h1.sub (hφ t (hsub1 ht))
    exact h2.congr_deriv (by ring)
  have hG₁_cont : ContinuousOn G₁ (Icc (0 : ℝ) lam) :=
    ((continuousOn_id.mul (hcont_φ'.mono hsub1)).sub (hcont_φ.mono hsub1))
  have hint1 : IntervalIntegrable (fun t => t * φ'' t) volume 0 lam :=
    (continuousOn_id.mul (hcont''.mono hsub1)).intervalIntegrable_of_Icc hlam0.le
  have hftc1 : (∫ t in (0 : ℝ)..lam, t * φ'' t) = G₁ lam - G₁ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlam0.le hG₁_cont
      (fun t ht => hG₁_deriv t (Ioo_subset_Icc_self ht)) hint1
  let G₂ : ℝ → ℝ := fun t => (1 - t) * φ' t + φ t
  have hG₂_deriv : ∀ t ∈ Icc lam 1, HasDerivAt G₂ ((1 - t) * φ'' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) * φ' s) ((0 - 1) * φ' t + (1 - t) * φ'' t) t :=
      hlin.mul (hφ' t (hsub2 ht))
    have h2 : HasDerivAt G₂ ((0 - 1) * φ' t + (1 - t) * φ'' t + φ' t) t :=
      h1.add (hφ t (hsub2 ht))
    exact h2.congr_deriv (by ring)
  have hG₂_cont : ContinuousOn G₂ (Icc lam 1) :=
    (((continuousOn_const.sub continuousOn_id).mul (hcont_φ'.mono hsub2)).add
      (hcont_φ.mono hsub2))
  have hint2 : IntervalIntegrable (fun t => (1 - t) * φ'' t) volume lam 1 :=
    ((continuousOn_const.sub continuousOn_id).mul
      (hcont''.mono hsub2)).intervalIntegrable_of_Icc hlam1.le
  have hftc2 : (∫ t in lam..1, (1 - t) * φ'' t) = G₂ 1 - G₂ lam :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlam1.le hG₂_cont
      (fun t ht => hG₂_deriv t (Ioo_subset_Icc_self ht)) hint2
  have hK_cont : ContinuousOn (fun t => secantGreenKernel lam t * φ'' t) (Icc (0 : ℝ) 1) :=
    ((continuous_secantGreenKernel hlam1).continuousOn).mul hcont''
  have hsplit :
      (∫ t in (0 : ℝ)..lam, secantGreenKernel lam t * φ'' t) +
        (∫ t in lam..1, secantGreenKernel lam t * φ'' t) =
      ∫ t in (0 : ℝ)..1, secantGreenKernel lam t * φ'' t :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hK_cont.mono hsub1).intervalIntegrable_of_Icc hlam0.le)
      ((hK_cont.mono hsub2).intervalIntegrable_of_Icc hlam1.le)
  have hcongr1 : (∫ t in (0 : ℝ)..lam, secantGreenKernel lam t * φ'' t) =
      ∫ t in (0 : ℝ)..lam, t * φ'' t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hlam0.le] at ht
    rw [secantGreenKernel_of_le ht.2]
  have hcongr2 : (∫ t in lam..1, secantGreenKernel lam t * φ'' t) =
      (lam / (1 - lam)) * ∫ t in lam..1, (1 - t) * φ'' t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hlam1.le] at ht
    rw [secantGreenKernel_of_ge hlam1 ht.1]
    ring
  rw [← hsplit, hcongr1, hcongr2, hftc1, hftc2]
  simp only [G₁, G₂, chordBarrier]
  field_simp [hne]
  ring

/-- Exact zeroth moment of the Taylor–Green secant kernel: `∫₀¹ K̃_λ(t) dt = λ / 2`. -/
theorem integral_secantGreenKernel {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (∫ t in (0 : ℝ)..1, secantGreenKernel lam t) = lam / 2 := by
  have h := chordBarrier_eq_integral_secantGreenKernel_deriv2 hlam0 hlam1
    (φ := fun t => t ^ 2 / 2) (φ' := fun t => t) (φ'' := fun _ => 1)
    (fun t _ => ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv (by push_cast; ring))
    (fun t _ => hasDerivAt_id' t)
    continuousOn_const
  simp only [mul_one] at h
  rw [← h]
  unfold chordBarrier
  have hne : 1 - lam ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlam1)
  field_simp [hne]
  ring

/-- Exact far-endpoint barycenter moment: `∫₀¹ (1 - t) K̃_λ(t) dt = λ (2 - λ) / 6`
(reducing the endpoint Lipschitz penalty by `(2 - λ) / 3`, i.e., `2.727×` at `λ = 0.9`). -/
theorem integral_one_sub_mul_secantGreenKernel {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (∫ t in (0 : ℝ)..1, secantGreenKernel lam t * (1 - t)) = lam * (2 - lam) / 6 := by
  have h := chordBarrier_eq_integral_secantGreenKernel_deriv2 hlam0 hlam1
    (φ := fun t => (1 - t) ^ 3 / 6)
    (φ' := fun t => -((1 - t) ^ 2 / 2))
    (φ'' := fun t => 1 - t)
    (fun t _ => by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
      have hd : HasDerivAt (fun s : ℝ => (1 - s) ^ 3 / 6)
          ((3 : ℕ) * (1 - t) ^ (3 - 1) * (0 - 1) / 6) t :=
        (hsub.pow 3).div_const (6 : ℝ)
      exact hd.congr_deriv (by push_cast; ring))
    (fun t _ => by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
      have hd : HasDerivAt (fun s : ℝ => -((1 - s) ^ 2 / 2))
          (-((2 : ℕ) * (1 - t) ^ (2 - 1) * (0 - 1) / 2)) t :=
        ((hsub.pow 2).div_const (2 : ℝ)).neg
      exact hd.congr_deriv (by push_cast; ring))
    (continuousOn_const.sub continuousOn_id)
  rw [← h]
  unfold chordBarrier
  have hne : 1 - lam ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlam1)
  field_simp [hne]
  ring

/-- Exact near-center barycenter moment: `∫₀¹ t K̃_λ(t) dt = λ (1 + λ) / 6`. -/
theorem integral_id_mul_secantGreenKernel {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (∫ t in (0 : ℝ)..1, secantGreenKernel lam t * t) = lam * (1 + lam) / 6 := by
  have h := chordBarrier_eq_integral_secantGreenKernel_deriv2 hlam0 hlam1
    (φ := fun t => t ^ 3 / 6)
    (φ' := fun t => t ^ 2 / 2)
    (φ'' := fun t => t)
    (fun t _ => ((hasDerivAt_pow 3 t).div_const (6 : ℝ)).congr_deriv (by push_cast; ring))
    (fun t _ => ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv (by push_cast; ring))
    continuousOn_id
  rw [← h]
  unfold chordBarrier
  have hne : 1 - lam ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlam1)
  field_simp [hne]
  ring

/-- Exact second far-endpoint moment:
`∫₀¹ (1 - t)² K̃_λ(t) dt = λ (3 - 3 λ + λ²) / 12`. -/
theorem integral_one_sub_sq_mul_secantGreenKernel {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (∫ t in (0 : ℝ)..1, secantGreenKernel lam t * (1 - t) ^ 2) =
      lam * (3 - 3 * lam + lam ^ 2) / 12 := by
  have h := chordBarrier_eq_integral_secantGreenKernel_deriv2 hlam0 hlam1
    (φ := fun t => (1 - t) ^ 4 / 12)
    (φ' := fun t => -((1 - t) ^ 3 / 3))
    (φ'' := fun t => (1 - t) ^ 2)
    (fun t _ => by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
      have hd : HasDerivAt (fun s : ℝ => (1 - s) ^ 4 / 12)
          ((4 : ℕ) * (1 - t) ^ (4 - 1) * (0 - 1) / 12) t :=
        (hsub.pow 4).div_const (12 : ℝ)
      exact hd.congr_deriv (by push_cast; ring))
    (fun t _ => by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
      have hd : HasDerivAt (fun s : ℝ => -((1 - s) ^ 3 / 3))
          (-((3 : ℕ) * (1 - t) ^ (3 - 1) * (0 - 1) / 3)) t :=
        ((hsub.pow 3).div_const (3 : ℝ)).neg
      exact hd.congr_deriv (by push_cast; ring))
    ((continuousOn_const.sub continuousOn_id).pow 2)
  rw [← h]
  unfold chordBarrier
  have hne : 1 - lam ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlam1)
  field_simp [hne]
  ring

/-- **Smooth Quadratic-Radial Secant Positivity Theorem**:
If `φ''(t) ≥ (μ₀ - L₁ ρ(t) - L₂ ρ(t)²) * δsq` with `ρ(t) = (1 - t) R₁ + t r_y` along `[0, 1]`,
then `chordBarrier λ φ` is bounded below by the exact polynomial combination of the zeroth, first,
and second Green-kernel moments (remaining strictly positive well beyond the pointwise convexity
root of `μ₀ - L₁ ρ - L₂ ρ² = 0`). -/
theorem chordBarrier_ge_quadratic_radial_envelope
    {lam μ₀ L₁ L₂ R₁ r_y δsq : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hcont'' : ContinuousOn φ'' (Icc (0 : ℝ) 1))
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      (μ₀ - L₁ * ((1 - t) * R₁ + t * r_y) - L₂ * ((1 - t) * R₁ + t * r_y) ^ 2) * δsq ≤ φ'' t) :
    ((μ₀ - L₁ * r_y - L₂ * r_y ^ 2) * (lam / 2) -
        (L₁ + 2 * L₂ * r_y) * (R₁ - r_y) * (lam * (2 - lam) / 6) -
        L₂ * (R₁ - r_y) ^ 2 * (lam * (3 - 3 * lam + lam ^ 2) / 12)) * δsq ≤
      chordBarrier lam φ := by
  rw [chordBarrier_eq_integral_secantGreenKernel_deriv2 hlam0 hlam1 hφ hφ' hcont'']
  let g : ℝ → ℝ := fun t =>
    secantGreenKernel lam t *
      ((μ₀ - L₁ * ((1 - t) * R₁ + t * r_y) - L₂ * ((1 - t) * R₁ + t * r_y) ^ 2) * δsq)
  have hK_cont : Continuous (secantGreenKernel lam) := continuous_secantGreenKernel hlam1
  have hρ_cont : Continuous (fun t : ℝ => (1 - t) * R₁ + t * r_y) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hg_int : IntervalIntegrable g volume 0 1 :=
    (hK_cont.mul
      (((continuous_const.sub (continuous_const.mul hρ_cont)).sub
        (continuous_const.mul (hρ_cont.pow 2))).mul continuous_const)).intervalIntegrable 0 1
  have hf_int : IntervalIntegrable (fun t => secantGreenKernel lam t * φ'' t) volume 0 1 :=
    (hK_cont.continuousOn.mul hcont'').intervalIntegrable_of_Icc zero_le_one
  have hmono : (∫ t in (0 : ℝ)..1, g t) ≤
      ∫ t in (0 : ℝ)..1, secantGreenKernel lam t * φ'' t := by
    refine intervalIntegral.integral_mono_on zero_le_one hg_int hf_int fun t ht => ?_
    exact mul_le_mul_of_nonneg_left (hbound t ht)
      (secantGreenKernel_nonneg hlam0 hlam1 ht.1 ht.2)
  refine le_trans ?_ hmono
  have hg_eq : g = fun t =>
      ((μ₀ - L₁ * r_y - L₂ * r_y ^ 2) * δsq) * secantGreenKernel lam t +
        ((-(L₁ + 2 * L₂ * r_y) * (R₁ - r_y) * δsq) * (secantGreenKernel lam t * (1 - t)) +
          ((-L₂ * (R₁ - r_y) ^ 2 * δsq) * (secantGreenKernel lam t * (1 - t) ^ 2))) := by
    ext t; simp only [g]; ring
  rw [hg_eq]
  have hi0 : IntervalIntegrable (secantGreenKernel lam) volume 0 1 :=
    hK_cont.intervalIntegrable 0 1
  have hi1 : IntervalIntegrable (fun t => secantGreenKernel lam t * (1 - t)) volume 0 1 :=
    (hK_cont.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => secantGreenKernel lam t * (1 - t) ^ 2) volume 0 1 :=
    (hK_cont.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi0.const_mul _) ((hi1.const_mul _).add (hi2.const_mul _)),
      intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_secantGreenKernel hlam0 hlam1,
      integral_one_sub_mul_secantGreenKernel hlam0 hlam1,
      integral_one_sub_sq_mul_secantGreenKernel hlam0 hlam1]
  linarith

/-- **Secant-Barycenter Chord Positivity Beyond Pointwise Convexity**:
If `φ''(t) ≥ (μ₀ - L_H ((1 - t) R₁ + t r_y)) * δsq` along `[0, 1]` (allowing `φ''(0) < 0` when
`L_H R₁ > μ₀`), then `chordBarrier λ φ ≥ (λ / 2) [μ₀ - L_H ((2 - λ)/3 * R₁ + (1 + λ)/3 * r_y)] * δsq`. -/
theorem chordBarrier_ge_barycenter_lipschitz
    {lam μ₀ L_H R₁ r_y δsq : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hcont'' : ContinuousOn φ'' (Icc (0 : ℝ) 1))
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      (μ₀ - L_H * ((1 - t) * R₁ + t * r_y)) * δsq ≤ φ'' t) :
    (lam / 2) * (μ₀ - L_H * ((2 - lam) / 3 * R₁ + (1 + lam) / 3 * r_y)) * δsq ≤
      chordBarrier lam φ := by
  rw [chordBarrier_eq_integral_secantGreenKernel_deriv2 hlam0 hlam1 hφ hφ' hcont'']
  let g : ℝ → ℝ := fun t =>
    secantGreenKernel lam t * ((μ₀ - L_H * ((1 - t) * R₁ + t * r_y)) * δsq)
  have hK_cont : Continuous (secantGreenKernel lam) := continuous_secantGreenKernel hlam1
  have hg_int : IntervalIntegrable g volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    exact hK_cont.continuousOn.mul
      (((continuousOn_const.sub
        (continuousOn_const.mul
          (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
            (continuousOn_id.mul continuousOn_const))))).mul continuousOn_const)
  have hf_int : IntervalIntegrable (fun t => secantGreenKernel lam t * φ'' t) volume 0 1 :=
    (hK_cont.continuousOn.mul hcont'').intervalIntegrable_of_Icc zero_le_one
  have hmono : (∫ t in (0 : ℝ)..1, g t) ≤
      ∫ t in (0 : ℝ)..1, secantGreenKernel lam t * φ'' t := by
    refine intervalIntegral.integral_mono_on zero_le_one hg_int hf_int fun t ht => ?_
    exact mul_le_mul_of_nonneg_left (hbound t ht)
      (secantGreenKernel_nonneg hlam0 hlam1 ht.1 ht.2)
  refine le_trans ?_ hmono
  have hg_eq : g = fun t =>
      (μ₀ * δsq) * secantGreenKernel lam t +
        ((-L_H * R₁ * δsq) * (secantGreenKernel lam t * (1 - t)) +
          (-L_H * r_y * δsq) * (secantGreenKernel lam t * t)) := by
    ext t; simp only [g]; ring
  rw [hg_eq]
  have hi0 : IntervalIntegrable (secantGreenKernel lam) volume 0 1 :=
    hK_cont.intervalIntegrable 0 1
  have hi1 : IntervalIntegrable (fun t => secantGreenKernel lam t * (1 - t)) volume 0 1 :=
    (hK_cont.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => secantGreenKernel lam t * t) volume 0 1 :=
    (hK_cont.mul continuous_id).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi0.const_mul _) ((hi1.const_mul _).add (hi2.const_mul _)),
      intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_secantGreenKernel hlam0 hlam1,
      integral_one_sub_mul_secantGreenKernel hlam0 hlam1,
      integral_id_mul_secantGreenKernel hlam0 hlam1]
  linarith

/-- **Two-Zone Core-vs-Concavity Secant Lower Bound**:
If `φ''(t) ≥ -M₁ * δsq` on `[0, t_*]` (far concave zone) and `φ''(t) ≥ μ_core * δsq` on `[t_*, 1]`
(inner convex core) with `0 ≤ t_* ≤ λ < 1`, then
`chordBarrier λ φ ≥ ((λ * μ_core - (μ_core + M₁) * t_*²) / 2) * δsq`. -/
theorem chordBarrier_ge_twoZone_core_concavity
    {lam t_star μ_core M₁ δsq : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (ht0 : 0 ≤ t_star) (htlam : t_star ≤ lam)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hcont'' : ContinuousOn φ'' (Icc (0 : ℝ) 1))
    (hfar : ∀ t ∈ Icc (0 : ℝ) t_star, -M₁ * δsq ≤ φ'' t)
    (hcore : ∀ t ∈ Icc t_star 1, μ_core * δsq ≤ φ'' t) :
    ((lam * μ_core - (μ_core + M₁) * t_star ^ 2) / 2) * δsq ≤ chordBarrier lam φ := by
  rw [chordBarrier_eq_integral_secantGreenKernel_deriv2 hlam0 hlam1 hφ hφ' hcont'']
  have hK_cont : Continuous (secantGreenKernel lam) := continuous_secantGreenKernel hlam1
  have ht1 : t_star ≤ 1 := le_trans htlam hlam1.le
  have hf1 : IntervalIntegrable (fun t => secantGreenKernel lam t * φ'' t) volume 0 t_star :=
    (hK_cont.continuousOn.mul
      (hcont''.mono (Icc_subset_Icc_right ht1))).intervalIntegrable_of_Icc ht0
  have hf2 : IntervalIntegrable (fun t => secantGreenKernel lam t * φ'' t) volume t_star 1 :=
    (hK_cont.continuousOn.mul
      (hcont''.mono (Icc_subset_Icc_left ht0))).intervalIntegrable_of_Icc ht1
  rw [← intervalIntegral.integral_add_adjacent_intervals hf1 hf2]
  have hpow : (∫ t in (0 : ℝ)..t_star, t) = t_star ^ 2 / 2 := by
    let sqHalf : ℝ → ℝ := fun s => s ^ 2 / 2
    have hftc : (∫ t in (0 : ℝ)..t_star, t) = sqHalf t_star - sqHalf 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0
        ((continuous_pow 2).div_const 2).continuousOn
        (fun s _ => ((hasDerivAt_pow 2 s).div_const (2 : ℝ)).congr_deriv (by push_cast; ring))
        (continuous_id.intervalIntegrable 0 t_star)
    simp only [sqHalf] at hftc
    linarith
  have hlow1 : (-M₁ * δsq) * (t_star ^ 2 / 2) ≤
      ∫ t in (0 : ℝ)..t_star, secantGreenKernel lam t * φ'' t := by
    have hg1 : IntervalIntegrable (fun t => secantGreenKernel lam t * (-M₁ * δsq))
        volume 0 t_star :=
      (hK_cont.mul continuous_const).intervalIntegrable 0 t_star
    have hm1 := intervalIntegral.integral_mono_on ht0 hg1 hf1 fun t ht =>
      mul_le_mul_of_nonneg_left (hfar t ht)
        (secantGreenKernel_nonneg hlam0 hlam1 ht.1 (le_trans ht.2 ht1))
    have hc : (∫ t in (0 : ℝ)..t_star, secantGreenKernel lam t * (-M₁ * δsq)) =
        ∫ t in (0 : ℝ)..t_star, (-M₁ * δsq) * t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le ht0] at ht
      rw [secantGreenKernel_of_le (le_trans ht.2 htlam)]
      ring
    rw [hc, intervalIntegral.integral_const_mul, hpow] at hm1
    exact hm1
  have hlow2 : (μ_core * δsq) * (lam / 2 - t_star ^ 2 / 2) ≤
      ∫ t in t_star..1, secantGreenKernel lam t * φ'' t := by
    have hg2 : IntervalIntegrable (fun t => secantGreenKernel lam t * (μ_core * δsq))
        volume t_star 1 :=
      (hK_cont.mul continuous_const).intervalIntegrable t_star 1
    have hm2 := intervalIntegral.integral_mono_on ht1 hg2 hf2 fun t ht =>
      mul_le_mul_of_nonneg_left (hcore t ht)
        (secantGreenKernel_nonneg hlam0 hlam1 (le_trans ht0 ht.1) ht.2)
    have hsplitK :
        (∫ t in (0 : ℝ)..t_star, secantGreenKernel lam t) +
          (∫ t in t_star..1, secantGreenKernel lam t) =
        ∫ t in (0 : ℝ)..1, secantGreenKernel lam t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hK_cont.intervalIntegrable 0 t_star) (hK_cont.intervalIntegrable t_star 1)
    rw [integral_secantGreenKernel hlam0 hlam1] at hsplitK
    have hc : (∫ t in (0 : ℝ)..t_star, secantGreenKernel lam t) =
        ∫ t in (0 : ℝ)..t_star, t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le ht0] at ht
      exact secantGreenKernel_of_le (le_trans ht.2 htlam)
    rw [hc, hpow] at hsplitK
    have hrest : (∫ t in t_star..1, secantGreenKernel lam t) = lam / 2 - t_star ^ 2 / 2 := by
      linarith
    have hmul : (∫ t in t_star..1, secantGreenKernel lam t * (μ_core * δsq)) =
        (μ_core * δsq) * ∫ t in t_star..1, secantGreenKernel lam t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => mul_comm _ _
    rw [hmul, hrest] at hm2
    exact hm2
  linarith

/-- **Global-Hessian Multi-Tile Additivity Without Fringe Stiffness Loss**:
When `chordBarrier λ φ ≥ μ_bar * ∑_{w ∈ T} δsq(w)` holds from the global secant operator with
`μ_bar ≥ 0` and `δsq(w) ≥ 0` for all tiles `w ∈ T`, restricting to any subset `X ⊆ T` of exited
tiles satisfying `δsq(w) ≥ d_exit` (`w ∈ X`) yields `chordBarrier λ φ ≥ |X| * (μ_bar * d_exit)`. -/
theorem chordBarrier_multiTile_sum_ge {ι : Type*} [DecidableEq ι]
    {T X : Finset ι} (hXT : X ⊆ T)
    {lam μ_bar d_exit : ℝ} {φ : ℝ → ℝ} {δsq : ι → ℝ}
    (hμ : 0 ≤ μ_bar)
    (hnonneg : ∀ w ∈ T, 0 ≤ δsq w)
    (hexit : ∀ w ∈ X, d_exit ≤ δsq w)
    (hglob : μ_bar * (∑ w ∈ T, δsq w) ≤ chordBarrier lam φ) :
    (X.card : ℝ) * (μ_bar * d_exit) ≤ chordBarrier lam φ := by
  have hsum1 : (∑ w ∈ X, d_exit) ≤ ∑ w ∈ X, δsq w :=
    Finset.sum_le_sum hexit
  have hsum2 : (∑ w ∈ X, δsq w) ≤ ∑ w ∈ T, δsq w :=
    Finset.sum_le_sum_of_subset_of_nonneg hXT fun w hw _ => hnonneg w hw
  rw [Finset.sum_const, nsmul_eq_mul] at hsum1
  have hmul : μ_bar * ((X.card : ℝ) * d_exit) ≤ μ_bar * (∑ w ∈ T, δsq w) :=
    mul_le_mul_of_nonneg_left (le_trans hsum1 hsum2) hμ
  linarith

/-! ## Section 3: Five-Segment All-Group Transverse Floor, 3-Layer Telescope, and Cubic Mixing -/

/-- **Sharp Five-Segment Weighted Cauchy–Schwarz Inequality**:
For any real segment lengths `a₀, a₁, a₂, a₃, a₄` and positive weights `w₀, w₁ > 0`,
`(w₁ * w₀ / (w₁ + 4 * w₀)) * (a₀ + a₁ + a₂ + a₃ + a₄)² ≤ w₀ * a₀² + w₁ * (a₁² + a₂² + a₃² + a₄²)`. -/
theorem fiveSegment_sq_le_weighted_sum
    {w₀ w₁ a₀ a₁ a₂ a₃ a₄ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) :
    (w₁ * w₀ / (w₁ + 4 * w₀)) * (a₀ + a₁ + a₂ + a₃ + a₄) ^ 2 ≤
      w₀ * a₀ ^ 2 + w₁ * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
  have hden : 0 < w₁ + 4 * w₀ := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have hid :
      (w₀ * a₀ ^ 2 + w₁ * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2)) * (w₁ + 4 * w₀) -
          w₁ * w₀ * (a₀ + a₁ + a₂ + a₃ + a₄) ^ 2 =
        (2 * w₀ * a₀ - (w₁ / 2) * (a₁ + a₂ + a₃ + a₄)) ^ 2 +
          (w₀ * w₁ + w₁ ^ 2 / 4) * ((a₁ - a₂) ^ 2 + (a₁ - a₃) ^ 2 + (a₁ - a₄) ^ 2 +
            (a₂ - a₃) ^ 2 + (a₂ - a₄) ^ 2 + (a₃ - a₄) ^ 2) := by
    ring
  have hsq : 0 ≤
      (2 * w₀ * a₀ - (w₁ / 2) * (a₁ + a₂ + a₃ + a₄)) ^ 2 +
        (w₀ * w₁ + w₁ ^ 2 / 4) * ((a₁ - a₂) ^ 2 + (a₁ - a₃) ^ 2 + (a₁ - a₄) ^ 2 +
          (a₂ - a₃) ^ 2 + (a₂ - a₄) ^ 2 + (a₃ - a₄) ^ 2) := by
    positivity
  linarith

/-- **All-Group Transverse Plaquette Coarsening Coefficient**:
Under the unitary/quaternion triangle inequality `d_V ≤ d_U + d₁ + d₂ + d₃ + d₄` (`d_V ≥ 0`),
with plaquette defect convention `s = d² / 2` (`c_tr * s_U = (c_tr / 2) * d_U²`), any `c_tr > 0`,
`c_mix > 0`, and allocation fraction `θ > 0` satisfy
`((θ * c_tr * c_mix) / (θ * c_mix + 2 * c_tr)) * (d_V² / 2) ≤
  c_tr * (d_U² / 2) + (θ * c_mix) * (d₁² + d₂² + d₃² + d₄²)`. -/
theorem anisotropicPairStep_transverse_floor
    {c_tr c_mix θ d_V d_U d₁ d₂ d₃ d₄ : ℝ}
    (hctr : 0 < c_tr) (hcmix : 0 < c_mix) (hθ : 0 < θ)
    (hdV : 0 ≤ d_V) (htri : d_V ≤ d_U + d₁ + d₂ + d₃ + d₄) :
    ((θ * c_tr * c_mix) / (θ * c_mix + 2 * c_tr)) * (d_V ^ 2 / 2) ≤
      c_tr * (d_U ^ 2 / 2) + (θ * c_mix) * (d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 + d₄ ^ 2) := by
  have hw₀ : 0 < c_tr / 2 := by positivity
  have hw₁ : 0 < θ * c_mix := by positivity
  have h5 := fiveSegment_sq_le_weighted_sum hw₀ hw₁ (a₀ := d_U) (a₁ := d₁) (a₂ := d₂)
    (a₃ := d₃) (a₄ := d₄)
  have hsq : d_V ^ 2 ≤ (d_U + d₁ + d₂ + d₃ + d₄) ^ 2 :=
    pow_le_pow_left₀ hdV htri 2
  have hcoef_pos : 0 ≤ (θ * c_mix) * (c_tr / 2) / (θ * c_mix + 4 * (c_tr / 2)) := by positivity
  have hle1 : ((θ * c_mix) * (c_tr / 2) / (θ * c_mix + 4 * (c_tr / 2))) * d_V ^ 2 ≤
      (c_tr / 2) * d_U ^ 2 + (θ * c_mix) * (d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 + d₄ ^ 2) :=
    le_trans (mul_le_mul_of_nonneg_left hsq hcoef_pos) h5
  have hrew : ((θ * c_tr * c_mix) / (θ * c_mix + 2 * c_tr)) * (d_V ^ 2 / 2) =
      ((θ * c_mix) * (c_tr / 2) / (θ * c_mix + 4 * (c_tr / 2))) * d_V ^ 2 := by
    have hden1 : θ * c_mix + 2 * c_tr ≠ 0 := ne_of_gt (by positivity)
    have hden2 : θ * c_mix + 4 * (c_tr / 2) ≠ 0 := ne_of_gt (by positivity)
    field_simp [hden1, hden2]
    ring
  linarith

/-- One-step all-group anisotropic pair-step weight update `(c_in, c_mix, c_tr) ↦ (c_in', c_mix', c_tr')`. -/
noncomputable def pairStepFloorUpdate (θ : ℝ) (c : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let (c_in, c_mix, c_tr) := c
  (c_in / 2, c_mix / 4, (θ * c_tr * c_mix) / (θ * c_mix + 2 * c_tr))

/-- Exact rational certificate for the two-step `(0,1) → (2,3)` all-group pair-step telescope
entering Cycle 2 Step A: `(1, 1, 1) → (1/2, 1/4, 1/3)` on `(01, mix, 23)` and
`(1/3, 1/4, 1/2) → (1/6, 1/16, 1/10)` after exchanging `(01) ↔ (23)`. -/
theorem pairStep_threeLayer_rational_weights :
    pairStepFloorUpdate 1 (1, 1, 1) = (1 / 2, 1 / 4, 1 / 3) ∧
      pairStepFloorUpdate 1 (1 / 3, 1 / 4, 1 / 2) = (1 / 6, 1 / 16, 1 / 10) := by
  unfold pairStepFloorUpdate
  norm_num

/-- **Pointwise Non-Commuting Spectral-Mixture Cubic Trace Inequality**:
For `0 ≤ x ≤ l`, `0 ≤ y ≤ R`, and `0 < R`,
`(x + y)³ ≤ (1 + 9 l / (4 R)) x³ + (R + 3 l + 3 l² / R) y²`. -/
theorem spectralMixture_cubic_pointwise_le
    {x y l R : ℝ} (hx0 : 0 ≤ x) (hxl : x ≤ l) (hy0 : 0 ≤ y) (hyR : y ≤ R) (hR : 0 < R) :
    (x + y) ^ 3 ≤ (1 + 9 * l / (4 * R)) * x ^ 3 + (R + 3 * l + 3 * l ^ 2 / R) * y ^ 2 := by
  have hl0 : 0 ≤ l := le_trans hx0 hxl
  have hxy2 : 3 * x * y ^ 2 ≤ 3 * l * y ^ 2 := by
    have : 0 ≤ y ^ 2 := sq_nonneg y
    nlinarith
  by_cases hcase : R * y ≤ 3 * l ^ 2
  · have h1 : 3 * x ^ 2 * y ≤ (9 * l / (4 * R)) * x ^ 3 + R * y ^ 2 := by
      rw [show (9 * l / (4 * R)) * x ^ 3 + R * y ^ 2 =
          ((9 * l) * x ^ 3 + 4 * R ^ 2 * y ^ 2) / (4 * R) by
        field_simp [ne_of_gt hR]]
      rw [le_div_iff₀ (by positivity)]
      have hsq : 0 ≤ (3 * x ^ 2 - 2 * R * y) ^ 2 := sq_nonneg _
      have hx4 : x ^ 4 ≤ l * x ^ 3 := by
        have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
        nlinarith
      nlinarith
    have hy3_sharp : y ^ 3 ≤ (3 * l ^ 2 / R) * y ^ 2 := by
      have hy_le : y ≤ 3 * l ^ 2 / R := (le_div_iff₀ hR).mpr (by linarith)
      have : 0 ≤ y ^ 2 := sq_nonneg y
      have hmul := mul_le_mul_of_nonneg_right hy_le this
      linarith
    linarith
  · have hgt : 3 * l ^ 2 < R * y := lt_of_not_ge hcase
    have hx2 : x ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hx0 hxl 2
    have hx2y : 3 * x ^ 2 * y ≤ 3 * l ^ 2 * y := by nlinarith
    have hquad : 3 * l ^ 2 * y + y ^ 3 ≤ (R + 3 * l ^ 2 / R) * y ^ 2 := by
      have hrew : (R + 3 * l ^ 2 / R) * y ^ 2 - (3 * l ^ 2 * y + y ^ 3) =
          (y / R) * (R - y) * (R * y - 3 * l ^ 2) := by
        field_simp [ne_of_gt hR]
        ring
      have hpos : 0 ≤ (y / R) * (R - y) * (R * y - 3 * l ^ 2) := by
        have h1 : 0 ≤ y / R := div_nonneg hy0 hR.le
        have h2 : 0 ≤ R - y := sub_nonneg.mpr hyR
        have h3 : 0 ≤ R * y - 3 * l ^ 2 := sub_nonneg.mpr hgt.le
        positivity
      linarith
    have hbonus : 0 ≤ (9 * l / (4 * R)) * x ^ 3 := by positivity
    linarith

/-- Closed-form quadratic-radial secant modulus corresponding to
`chordBarrier_ge_quadratic_radial_envelope`. -/
noncomputable def quadraticRadialSecantModulus (lam μ₀ L₁ L₂ R₁ r_y : ℝ) : ℝ :=
  (μ₀ - L₁ * r_y - L₂ * r_y ^ 2) * (lam / 2) -
    (L₁ + 2 * L₂ * r_y) * (R₁ - r_y) * (lam * (2 - lam) / 6) -
    L₂ * (R₁ - r_y) ^ 2 * (lam * (3 - 3 * lam + lam ^ 2) / 12)

/-- Rational positivity certificates for the pair-step quadratic-radial secant moduli across
`R₁ ∈ [0.42, 0.48]` (Step A: `μ₀ = 199/100, L₁ = 29/4, L₂ = 13/2`, where pointwise convexity
already turns negative past `0.244`) and `R₁ = 0.55` (Step B: `μ₀ = 78/25, L₁ = 9/2, L₂ = 27/2`,
where pointwise convexity turns negative past `0.356`). -/
theorem pairStep_quadraticRadialSecantModulus_pos :
    (12 / 100 : ℝ) <
        quadraticRadialSecantModulus (94 / 100) (199 / 100) (29 / 4) (13 / 2) (48 / 100) (4 / 100) ∧
      (14 / 100 : ℝ) <
        quadraticRadialSecantModulus (9 / 10) (199 / 100) (29 / 4) (13 / 2) (42 / 100) (6 / 100) ∧
      (49 / 100 : ℝ) <
        quadraticRadialSecantModulus (9 / 10) (78 / 25) (9 / 2) (27 / 2) (55 / 100) (6 / 100) := by
  unfold quadraticRadialSecantModulus
  norm_num

/-! ## Section 4: Typical-Set Volume-Scaling Dichotomy, Asymmetric Pivot Ceiling,
    Fused Two-Step Schur Complement, and Terminal `[1.04, 1.08]` / Winding Certificates -/

/-- **Uniformly Concave Unexited-Segment Negative Chord Barrier**:
Whenever a $C^2$ radial chord slice `φ : ℝ → ℝ` lies entirely outside the pointwise-convex core
along a negative-curvature direction (`∀ t ∈ [0, 1], φ''(t) ≤ -κ`), its exact Prékopa–Leindler
chord barrier satisfies `chordBarrier λ φ ≤ -(λ / 2) * κ` (hence strictly `< 0` when `κ > 0`). -/
theorem chordBarrier_le_neg_of_uniform_concave_segment
    {lam κ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hcont'' : ContinuousOn φ'' (Icc (0 : ℝ) 1))
    (hconcave : ∀ t ∈ Icc (0 : ℝ) 1, φ'' t ≤ -κ) :
    chordBarrier lam φ ≤ -(lam / 2) * κ := by
  rw [chordBarrier_eq_integral_secantGreenKernel_deriv2 hlam0 hlam1 hφ hφ' hcont'']
  have hK_cont : Continuous (secantGreenKernel lam) := continuous_secantGreenKernel hlam1
  have hf_int : IntervalIntegrable (fun t => secantGreenKernel lam t * φ'' t) volume 0 1 :=
    (hK_cont.continuousOn.mul hcont'').intervalIntegrable_of_Icc zero_le_one
  have hg_int : IntervalIntegrable (fun t => (-κ) * secantGreenKernel lam t) volume 0 1 :=
    (continuous_const.mul hK_cont).intervalIntegrable 0 1
  have hmono :
      (∫ t in (0 : ℝ)..1, secantGreenKernel lam t * φ'' t) ≤
        ∫ t in (0 : ℝ)..1, (-κ) * secantGreenKernel lam t := by
    refine intervalIntegral.integral_mono_on zero_le_one hf_int hg_int fun t ht => ?_
    have hK_nn : 0 ≤ secantGreenKernel lam t :=
      secantGreenKernel_nonneg hlam0 hlam1 ht.1 ht.2
    have hmul := mul_le_mul_of_nonneg_left (hconcave t ht) hK_nn
    linarith
  refine le_trans hmono ?_
  rw [intervalIntegral.integral_const_mul, integral_secantGreenKernel hlam0 hlam1]
  linarith

/-- **Global Small-`y` Typical-Set Multiplicative Mass Decay**:
If every unflagged tile `w ∈ S` has core probability `0 ≤ p w ≤ p₀`, then the joint product mass
satisfies `∏ w ∈ S, p w ≤ p₀ ^ S.card`. -/
theorem typicalSet_product_prob_le_pow
    {Tile : Type*} [DecidableEq Tile] (S : Finset Tile) {p : Tile → ℝ} {p₀ : ℝ}
    (hp₀_nn : 0 ≤ p₀) (hp_nn : ∀ w ∈ S, 0 ≤ p w) (hp_ub : ∀ w ∈ S, p w ≤ p₀) :
    (∏ w ∈ S, p w) ≤ p₀ ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha_nn : 0 ≤ p a := hp_nn a (Finset.mem_insert_self a s)
    have ha_ub : p a ≤ p₀ := hp_ub a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∏ w ∈ s, p w :=
      Finset.prod_nonneg fun w hw => hp_nn w (Finset.mem_insert_of_mem hw)
    have hs_ih : (∏ w ∈ s, p w) ≤ p₀ ^ s.card :=
      ih (fun w hw => hp_nn w (Finset.mem_insert_of_mem hw))
        (fun w hw => hp_ub w (Finset.mem_insert_of_mem hw))
    exact mul_le_mul ha_ub hs_ih hs_nn hp₀_nn

/-- **Global Small-`y` Typical-Set Linear Volume Log-Penalty**:
If every unflagged tile `w ∈ S` has strictly positive core probability `0 < p w ≤ p₀ < 1`, then
the negative log-mass penalty satisfies `(S.card : ℝ) * log(1 / p₀) ≤ -log(∏ w ∈ S, p w)` with
strictly positive per-tile rate `0 < log(1 / p₀)`, diverging linearly as `S.card → ∞`. -/
theorem typicalSet_negLog_volume_penalty_ge
    {Tile : Type*} [DecidableEq Tile] (S : Finset Tile) {p : Tile → ℝ} {p₀ : ℝ}
    (hp₀_pos : 0 < p₀) (hp_pos : ∀ w ∈ S, 0 < p w) (hp_ub : ∀ w ∈ S, p w ≤ p₀)
    (hp₀_lt : p₀ < 1) :
    0 < Real.log (1 / p₀) ∧
      (S.card : ℝ) * Real.log (1 / p₀) ≤ -Real.log (∏ w ∈ S, p w) := by
  have hprod_pos : 0 < ∏ w ∈ S, p w := Finset.prod_pos hp_pos
  have hinv_gt : 1 < 1 / p₀ := one_lt_one_div hp₀_pos hp₀_lt
  have hlog_pos : 0 < Real.log (1 / p₀) := Real.log_pos hinv_gt
  refine ⟨hlog_pos, ?_⟩
  have hprod_le : (∏ w ∈ S, p w) ≤ p₀ ^ S.card :=
    typicalSet_product_prob_le_pow S hp₀_pos.le (fun w hw => (hp_pos w hw).le) hp_ub
  have hlog_le : Real.log (∏ w ∈ S, p w) ≤ Real.log (p₀ ^ S.card) :=
    Real.log_le_log hprod_pos hprod_le
  rw [Real.log_pow] at hlog_le
  rw [one_div, Real.log_inv]
  linarith

/-- Asymmetric four-letter `WilsonPivot` scalar transfer step
`Φ_d(c, a) = c - (c² + d²) / (c + a)`. -/
noncomputable def asymmetricPivotTransfer (d c a : ℝ) : ℝ :=
  c - (c ^ 2 + d ^ 2) / (c + a)

/-- **Exact Möbius Permutation Symmetry of Asymmetric `WilsonPivot` Steps**:
Two successive pivot transfers commute identically (`Φ_d(Φ_d(c, a₁), a₂) = Φ_d(Φ_d(c, a₂), a₁)`)
whenever their denominators are nonzero, representing cotangent angle addition in `PGL₂(ℝ)`. -/
theorem asymmetricPivotTransfer_comm
    {d c a₁ a₂ : ℝ}
    (h1 : c + a₁ ≠ 0) (h2 : c + a₂ ≠ 0)
    (h12 : asymmetricPivotTransfer d c a₁ + a₂ ≠ 0)
    (h21 : asymmetricPivotTransfer d c a₂ + a₁ ≠ 0) :
    asymmetricPivotTransfer d (asymmetricPivotTransfer d c a₁) a₂ =
      asymmetricPivotTransfer d (asymmetricPivotTransfer d c a₂) a₁ := by
  have hrat : ∀ (x y : ℝ), x + y ≠ 0 →
      asymmetricPivotTransfer d x y = (x * y - d ^ 2) / (x + y) := by
    intro x y hxy
    unfold asymmetricPivotTransfer
    rw [eq_div_iff hxy, sub_mul, div_mul_cancel₀ _ hxy]
    ring
  have hform : ∀ (u v : ℝ), c + u ≠ 0 → asymmetricPivotTransfer d c u + v ≠ 0 →
      asymmetricPivotTransfer d (asymmetricPivotTransfer d c u) v =
        (c * u * v - d ^ 2 * (c + u + v)) / (c * u + c * v + u * v - d ^ 2) := by
    intro u v hu huv
    rw [hrat (asymmetricPivotTransfer d c u) v huv]
    have hstep : asymmetricPivotTransfer d c u = (c * u - d ^ 2) / (c + u) := hrat c u hu
    have hden_eq : ((c * u - d ^ 2) / (c + u) + v) * (c + u) =
        c * u + c * v + u * v - d ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ hu]
      ring
    have huv' : (c * u - d ^ 2) / (c + u) + v ≠ 0 := by rwa [← hstep]
    have hden_uv : c * u + c * v + u * v - d ^ 2 ≠ 0 := by
      rw [← hden_eq]
      exact mul_ne_zero huv' hu
    rw [hstep, div_eq_div_iff huv' hden_uv]
    have hnum_eq : ((c * u - d ^ 2) / (c + u) * v - d ^ 2) * (c + u) =
        c * u * v - d ^ 2 * (c + u + v) := by
      rw [sub_mul, mul_right_comm _ v (c + u), div_mul_cancel₀ _ hu]
      ring
    calc
      ((c * u - d ^ 2) / (c + u) * v - d ^ 2) * (c * u + c * v + u * v - d ^ 2) =
          (((c * u - d ^ 2) / (c + u) * v - d ^ 2) * (c + u)) *
            ((c * u - d ^ 2) / (c + u) + v) := by
        rw [← hden_eq]
        ring
      _ = (c * u * v - d ^ 2 * (c + u + v)) * ((c * u - d ^ 2) / (c + u) + v) := by
        rw [hnum_eq]
  rw [hform a₁ a₂ h1 h12, hform a₂ a₁ h2 h21]
  have hnum : c * a₁ * a₂ - d ^ 2 * (c + a₁ + a₂) = c * a₂ * a₁ - d ^ 2 * (c + a₂ + a₁) := by
    ring
  have hden : c * a₁ + c * a₂ + a₁ * a₂ - d ^ 2 = c * a₂ + c * a₁ + a₂ * a₁ - d ^ 2 := by
    ring
  rw [hnum, hden]

/-- **Joint Monotonicity of the Asymmetric Pivot Transfer Map**:
For `0 < c₁ + a₁`, `c₁ ≤ c₂`, and `a₁ ≤ a₂`,
`asymmetricPivotTransfer d c₁ a₁ ≤ asymmetricPivotTransfer d c₂ a₂`. -/
theorem asymmetricPivotTransfer_mono
    {d c₁ c₂ a₁ a₂ : ℝ}
    (hpos1 : 0 < c₁ + a₁) (hc : c₁ ≤ c₂) (ha : a₁ ≤ a₂) :
    asymmetricPivotTransfer d c₁ a₁ ≤ asymmetricPivotTransfer d c₂ a₂ := by
  have hpos12 : 0 < c₂ + a₁ := by linarith
  have hpos22 : 0 < c₂ + a₂ := by linarith
  have hstep_c : asymmetricPivotTransfer d c₁ a₁ ≤ asymmetricPivotTransfer d c₂ a₁ := by
    unfold asymmetricPivotTransfer
    rw [sub_le_sub_iff]
    field_simp [ne_of_gt hpos1, ne_of_gt hpos12]
    have hnn : 0 ≤ (c₂ - c₁) * (a₁ ^ 2 + d ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hc) (add_nonneg (sq_nonneg a₁) (sq_nonneg d))
    linarith
  have hstep_a : asymmetricPivotTransfer d c₂ a₁ ≤ asymmetricPivotTransfer d c₂ a₂ := by
    unfold asymmetricPivotTransfer
    have hdiv : (c₂ ^ 2 + d ^ 2) / (c₂ + a₂) ≤ (c₂ ^ 2 + d ^ 2) / (c₂ + a₁) :=
      div_le_div_of_nonneg_left (add_nonneg (sq_nonneg c₂) (sq_nonneg d)) hpos12 (by linarith)
    linarith
  exact le_trans hstep_c hstep_a

/-- **Step-A Active `(n, i)`-Face Asymmetric `WilsonPivot` Core Ceiling at `r_g = 19/200` (`0.095`)**:
At `b = 18`, exterior defect `δ = 3/200` (`0.015`), and transverse radius `r = 21/200` (`0.105`),
testing `r_g = 9/100` (`0.090`, `d_ni = 81/200`) with rational upper stiffness budgets
`a_tr = 586/1000` and `a_g = 445/1000` keeps the fourth pivot denominator positive, whereas at
`r_g = 19/200` (`0.095`, `d_ni = 83/200`, `a_tr ≤ 585/1000`, `a_g ≤ 442/1000`) the fourth pivot
denominator `c₃ + a_g` is strictly negative (`< -1/50 < 0`). -/
theorem asymmetricPivot_niFace_ceiling_at_g0095 :
    let d90 : ℝ := 81 / 200
    let c0_90 : ℝ := 1 - d90 ^ 2 / 2
    let c3_90 : ℝ :=
      asymmetricPivotTransfer d90
        (asymmetricPivotTransfer d90 (asymmetricPivotTransfer d90 c0_90 (586 / 1000)) (586 / 1000))
        (445 / 1000)
    let d95 : ℝ := 83 / 200
    let c0_95 : ℝ := 1 - d95 ^ 2 / 2
    let c3_95 : ℝ :=
      asymmetricPivotTransfer d95
        (asymmetricPivotTransfer d95 (asymmetricPivotTransfer d95 c0_95 (585 / 1000)) (585 / 1000))
        (442 / 1000)
    0 < c3_90 + 445 / 1000 ∧ c3_95 + 442 / 1000 < -(1 / 50 : ℝ) := by
  unfold asymmetricPivotTransfer
  norm_num

/-- **Variational Schur-Complement Completion of Squares for Fused Raw+Spin Marginals**:
For any joint quadratic energy `a * u² / 2 + c * u * l + m * l² / 2` with `m > 0`, minimizing over
the intermediate spin coordinate `l : ℝ` yields `(a - c² / m) * u² / 2`. -/
theorem schurComplement_quadratic_min_eq
    {a c m u l : ℝ} (hm : 0 < m) :
    a * u ^ 2 / 2 + c * u * l + m * l ^ 2 / 2 =
        (a - c ^ 2 / m) * u ^ 2 / 2 + m * (l + (c / m) * u) ^ 2 / 2 ∧
      (a - c ^ 2 / m) * u ^ 2 / 2 ≤ a * u ^ 2 / 2 + c * u * l + m * l ^ 2 / 2 := by
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hid :
      a * u ^ 2 / 2 + c * u * l + m * l ^ 2 / 2 =
        (a - c ^ 2 / m) * u ^ 2 / 2 + m * (l + (c / m) * u) ^ 2 / 2 := by
    field_simp [hm_ne]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hnn : 0 ≤ m * (l + (c / m) * u) ^ 2 / 2 := by positivity
  linarith

/-- **Fused Two-Step Gauge-Covariant Tether Schur Drop & Exact Odd-`B` Sheet-Gauge Nullity**:
When the intermediate spin `l` has fixed-`U` tether stiffness `m₀ > 0` (`m₀ = 12 b`) plus `B`-step
kinetic stiffness `k_B ≥ 0` (`m = m₀ + k_B`), coupled gauge-covariantly (`c = -m₀`) to a raw mode
of unsplit Wilson stiffness `k_raw` (`a = k_raw + m₀`), the marginal Schur stiffness equals
`k_raw + (m₀ * k_B) / (m₀ + k_B) ≤ k_raw + k_B`, and vanishes identically (`= 0`) on every odd-`B`
2D sheet-gauge zero mode (`k_raw = 0`, `k_B = 0`) regardless of how large `m₀` is. -/
theorem fusedJoint_sheetGauge_schur_eq
    {k_raw m₀ k_B : ℝ} (hm₀ : 0 < m₀) (hkB : 0 ≤ k_B) :
    ((k_raw + m₀) - (-m₀) ^ 2 / (m₀ + k_B) = k_raw + (m₀ * k_B) / (m₀ + k_B)) ∧
      (k_raw + (m₀ * k_B) / (m₀ + k_B) ≤ k_raw + k_B) ∧
      ((0 + m₀) - (-m₀) ^ 2 / (m₀ + 0) = 0) := by
  have hden : 0 < m₀ + k_B := by linarith
  have hden_ne : m₀ + k_B ≠ 0 := ne_of_gt hden
  have hm₀_ne : m₀ ≠ 0 := ne_of_gt hm₀
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hden_ne]
    ring
  · have hdiv : (m₀ * k_B) / (m₀ + k_B) ≤ k_B := by
      rw [div_le_iff₀ hden]
      nlinarith
    linarith
  · field_simp [hm₀_ne]
    ring

/-- **Terminal `[1.07, 1.08]` Six-Edge Star Gate Certificate at `η = 97/100` (`f = 8 × 10⁻⁶`)**:
With `w = 4958 / 1000000` (`< 0.004963`) and rational upper bound `exp(8 × 10⁻⁶) ≤ 1 + 8 × 10⁻⁶ +
64 × 10⁻¹²`, the integrated arithmetic gate strictly passes `(1 + w)/(1 - w) * exp(f) < 1.004975²`. -/
theorem prismStar_108_eta097_gate_certificate :
    ((1 + (4958 / 1000000 : ℝ)) / (1 - (4958 / 1000000 : ℝ))) *
        (1 + 8 / 1000000 + 64 / 1000000000000) <
      (1004975 / 1000000 : ℝ) ^ 2 := by
  norm_num

/-- **Macroscopic Box-Scale Winding Convergence Bracket at `[1.04, 1.08]` Transfer Gap `c = 0.00552`**:
At `c = 552 / 100000`, the dyadic winding convergence exponent `3 c R_w > 4 log 2`
(`4 * 0.693147 < 4 log 2 < 4 * 0.693148`) fails for all `R_w ≤ 167` and holds for all `R_w ≥ 168`. -/
theorem dyadicWinding_macroscopicScale_bracket_c00552 :
    3 * (552 / 100000 : ℝ) * 167 < 4 * (693147 / 1000000 : ℝ) ∧
      4 * (693148 / 1000000 : ℝ) < 3 * (552 / 100000 : ℝ) * 168 := by
  norm_num

/-! ## Section 5: Determinant-Free Quaternionic Global Pin Decomposition (`Eq. 2.1`) and
    All-Angle External-Rotation Minimization (`Eq. 6.3`) -/

section QuaternionicDeterminantFreeRG

open scoped Quaternion RealInnerProductSpace

/-- **Exact Global One-Path Pin Decomposition and Nonnegative Geometric Surplus (`Eq. 2.1`)**:
For any unit quaternion `A ∈ ℍ` (`‖A‖ = 1`) and four unit staple quaternions `H₁, H₂, H₃, H₄ ∈ ℍ`
(`‖Hᵢ‖ = 1`) with arithmetic mean `h = (H₁ + H₂ + H₃ + H₄) / 4`, the sum of the four mixed-plaquette
chords `∑ᵢ (1 - ⟪A, Hᵢ⟫_ℝ)` plus the unnormalized `η = 8` pin deficit `4 (‖A + h‖ - (A + h).re)`
decomposes identically into single-link masses `4 (1 - A.re) + ∑ᵢ (1 - Hᵢ.re)` plus the nonnegative
geometric pin surplus `4 (‖A + h‖ - ⟪A, A + h⟫_ℝ) ≥ 0`, with normalized mean norm `‖A + h‖ / 2 ≤ 1`. -/
theorem onePathPin_globalDecomposition_and_surplus_nonneg
    {A H₁ H₂ H₃ H₄ : ℍ}
    (hA : ‖A‖ = 1) (hH₁ : ‖H₁‖ = 1) (hH₂ : ‖H₂‖ = 1) (hH₃ : ‖H₃‖ = 1) (hH₄ : ‖H₄‖ = 1) :
    let h : ℍ := ((1 / 4 : ℝ) • (H₁ + H₂ + H₃ + H₄))
    ((1 - ⟪A, H₁⟫) + (1 - ⟪A, H₂⟫) + (1 - ⟪A, H₃⟫) + (1 - ⟪A, H₄⟫) +
        4 * (‖A + h‖ - (A + h).re) =
      4 * (1 - A.re) + ((1 - H₁.re) + (1 - H₂.re) + (1 - H₃.re) + (1 - H₄.re)) +
        4 * (‖A + h‖ - ⟪A, A + h⟫)) ∧
      0 ≤ ‖A + h‖ - ⟪A, A + h⟫ ∧
      ‖A + h‖ / 2 ≤ 1 := by
  intro h
  have hAA : ⟪A, A⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hA]
    norm_num
  have hAh : 4 * ⟪A, h⟫ = ⟪A, H₁⟫ + ⟪A, H₂⟫ + ⟪A, H₃⟫ + ⟪A, H₄⟫ := by
    simp only [h, inner_smul_right, inner_add_right]
    ring
  have hreh : 4 * h.re = H₁.re + H₂.re + H₃.re + H₄.re := by
    simp only [h, Quaternion.re_smul, Quaternion.re_add, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_add_right, hAA, Quaternion.re_add]
    linarith
  · have hcs : ⟪A, A + h⟫ ≤ ‖A‖ * ‖A + h‖ := real_inner_le_norm A (A + h)
    rw [hA, one_mul] at hcs
    linarith
  · have hh_norm : ‖h‖ ≤ 1 := by
      calc
        ‖h‖ = ‖(1 / 4 : ℝ) • (H₁ + H₂ + H₃ + H₄)‖ := rfl
        _ = (1 / 4 : ℝ) * ‖H₁ + H₂ + H₃ + H₄‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ (1 / 4 : ℝ) * (‖H₁‖ + ‖H₂‖ + ‖H₃‖ + ‖H₄‖) := by
          gcongr
          calc
            ‖H₁ + H₂ + H₃ + H₄‖ ≤ ‖H₁ + H₂ + H₃‖ + ‖H₄‖ := norm_add_le _ _
            _ ≤ ‖H₁ + H₂‖ + ‖H₃‖ + ‖H₄‖ := by linarith [norm_add_le (H₁ + H₂) H₃]
            _ ≤ ‖H₁‖ + ‖H₂‖ + ‖H₃‖ + ‖H₄‖ := by linarith [norm_add_le H₁ H₂]
        _ = 1 := by rw [hH₁, hH₂, hH₃, hH₄]; norm_num
    have hsum : ‖A + h‖ ≤ ‖A‖ + ‖h‖ := norm_add_le A h
    linarith

/-- **All-Angle External-Rotation Exact Minimization Bound (`Eq. 6.3`)**:
For any flagged unit quaternion `R ∈ ℍ` (`‖R‖ = 1`, unrestricted up to the antipode `θ = π`),
any unflagged unit quaternion `d ∈ ℍ` (`‖d‖ = 1`), any purely imaginary tangent vector `p ∈ ℍ`
(`p.re = 0`), and scalars `L, γ ∈ ℝ` with `0 < L + γ`, setting `W₀ = (L : ℍ) + p` satisfies
`⟪d, p⟫ - ((‖p‖² - γ L) / (L + γ)) (1 - d.re) ≤ -⟪R, W₀ * d⟫ + L + ⟪R, p⟫ + γ (1 - R.re)`,
via the exact global quaternion square identity
`Δ = ‖(L + γ) • (R - 1) - W₀ * (d - 1)‖² / (2 (L + γ)) ≥ 0` (eliminating post-equator chord concavity). -/
theorem fullGroup_externalRotation_min_bound
    {R d p : ℍ} {L γ : ℝ}
    (hR : ‖R‖ = 1) (hd : ‖d‖ = 1) (hp : p.re = 0) (hLγ : 0 < L + γ) :
    let W₀ : ℍ := (L : ℍ) + p
    ⟪d, p⟫ - ((‖p‖ ^ 2 - γ * L) / (L + γ)) * (1 - d.re) ≤
      -⟪R, W₀ * d⟫ + L + ⟪R, p⟫ + γ * (1 - R.re) := by
  intro W₀
  have hLγ_ne : L + γ ≠ 0 := ne_of_gt hLγ
  have hR_face : ‖R - 1‖ ^ 2 = 2 * (1 - R.re) := by
    rw [norm_sub_sq_real, hR, norm_one, Quaternion.inner_def]
    simp
    ring
  have hd_face : ‖d - 1‖ ^ 2 = 2 * (1 - d.re) := by
    rw [norm_sub_sq_real, hd, norm_one, Quaternion.inner_def]
    simp
    ring
  have hW₀_sq : ‖W₀‖ ^ 2 = L ^ 2 + ‖p‖ ^ 2 := by
    have hperp : ⟪(L : ℍ), p⟫ = 0 := by
      rw [Quaternion.inner_def]
      simp [hp]
    rw [show W₀ = (L : ℍ) + p from rfl, norm_add_sq_real, hperp, Quaternion.norm_coe,
      Real.norm_eq_abs, sq_abs]
    ring
  have hRW₀ : ⟪R, W₀⟫ = L * R.re + ⟪R, p⟫ := by
    rw [show W₀ = (L : ℍ) + p from rfl, inner_add_right]
    have hRL : ⟪R, (L : ℍ)⟫ = L * R.re := by
      rw [Quaternion.inner_def]
      simp [Quaternion.mul_coe_eq_smul]
    linarith
  have h1W₀ : ⟪(1 : ℍ), W₀⟫ = L := by
    rw [Quaternion.inner_def]
    simp [W₀, hp]
  have h1W₀d : ⟪(1 : ℍ), W₀ * d⟫ = L * d.re - ⟪d, p⟫ := by
    have hpd_re : (p * d).re = -⟪d, p⟫ := by
      rw [Quaternion.inner_def]
      simp [hp]
      ring
    rw [Quaternion.inner_def]
    simp only [one_mul, Quaternion.re_star, W₀, add_mul, Quaternion.coe_mul_eq_smul,
      Quaternion.re_add, Quaternion.re_smul, smul_eq_mul, hpd_re]
    ring
  have hsq_nn : 0 ≤ ‖(L + γ) • (R - 1) - W₀ * (d - 1)‖ ^ 2 := sq_nonneg _
  have hsq_exp :
      ‖(L + γ) • (R - 1) - W₀ * (d - 1)‖ ^ 2 =
        2 * (L + γ) *
          ((-⟪R, W₀ * d⟫ + L + ⟪R, p⟫ + γ * (1 - R.re)) -
            (⟪d, p⟫ - ((‖p‖ ^ 2 - γ * L) / (L + γ)) * (1 - d.re))) := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hLγ.le, mul_pow, norm_mul, mul_pow,
      hR_face, hd_face, hW₀_sq, real_inner_smul_left]
    have hinner_exp :
        ⟪R - 1, W₀ * (d - 1)⟫ =
          ⟪R, W₀ * d⟫ - ⟪R, W₀⟫ - ⟪(1 : ℍ), W₀ * d⟫ + ⟪(1 : ℍ), W₀⟫ := by
      rw [mul_sub, mul_one, inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    rw [hinner_exp, hRW₀, h1W₀d, h1W₀]
    field_simp [hLγ_ne]
    ring
  rw [hsq_exp] at hsq_nn
  have hdiff_nn :
      0 ≤ (-⟪R, W₀ * d⟫ + L + ⟪R, p⟫ + γ * (1 - R.re)) -
          (⟪d, p⟫ - ((‖p‖ ^ 2 - γ * L) / (L + γ)) * (1 - d.re)) := by
    nlinarith
  linarith

end QuaternionicDeterminantFreeRG

/-! ## Section 6: Volume-Uniform Uncapped-from-Local-Cap Covariance Transfer, Two-Plane Fused
    Curvature-Pinch Ceiling, and 27-Mode Torellon Dilation Certificates (`RT-71`–`RT-73`) -/

section UncappedCovarianceAndTorellonAudits

open MeasureTheory

/-- Connected covariance `Cov_w(f, g)` of two observables `f, g : Ω → ℝ` under a nonnegative
unnormalized Boltzmann weight `w` with respect to base measure `ν` over all of `Ω`. -/
noncomputable def weightedFullCovariance {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (w f g : Ω → ℝ) : ℝ :=
  let Z := ∫ x, w x ∂ν
  let Ef := (∫ x, f x * w x ∂ν) / Z
  let Eg := (∫ x, g x * w x ∂ν) / Z
  let Efg := (∫ x, (f x * g x) * w x ∂ν) / Z
  Efg - Ef * Eg

/-- Connected covariance `Cov_{w|G}(f, g)` conditioned on a measurable good event `G ⊆ Ω` (such as
a local buffer-ball cap around the observable supports whose complement probability `Z(Gᶜ) / Z` is
bounded uniformly in total lattice volume by a Kotecký–Preiss polymer collar estimate). -/
noncomputable def weightedSetCovariance {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (w : Ω → ℝ) (G : Set Ω) (f g : Ω → ℝ) : ℝ :=
  let ZG := ∫ x in G, w x ∂ν
  let Ef := (∫ x in G, f x * w x ∂ν) / ZG
  let Eg := (∫ x in G, g x * w x ∂ν) / ZG
  let Efg := (∫ x in G, (f x * g x) * w x ∂ν) / ZG
  Efg - Ef * Eg

/-- Pointwise deviation from the `G`-conditional expectation is bounded by the global oscillation
`Df` whenever `|f x - f y| ≤ Df` for all `x, y`. -/
theorem abs_sub_weightedSetMean_le_of_osc {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {w f : Ω → ℝ} {G : Set Ω} {Df : ℝ}
    (hw : ∀ x, 0 ≤ w x)
    (hw_int : Integrable w ν)
    (hf_int : Integrable (fun x => f x * w x) ν)
    (hZG : 0 < ∫ y in G, w y ∂ν)
    (hosc : ∀ x y, |f x - f y| ≤ Df) (x : Ω) :
    |f x - (∫ y in G, f y * w y ∂ν) / (∫ y in G, w y ∂ν)| ≤ Df := by
  set ZG := ∫ y in G, w y ∂ν
  have hZG_ne : ZG ≠ 0 := ne_of_gt hZG
  have hwG : IntegrableOn w G ν := hw_int.integrableOn
  have hfG : IntegrableOn (fun y => f y * w y) G ν := hf_int.integrableOn
  have hdiff_int : IntegrableOn (fun y => (f x - f y) * w y) G ν := by
    have : (fun y => (f x - f y) * w y) = fun y => f x * w y - f y * w y := by ext y; ring
    rw [this]
    exact (hwG.const_mul (f x)).sub hfG
  have hdiff_eq :
      (f x - (∫ y in G, f y * w y ∂ν) / ZG) * ZG =
        ∫ y in G, (f x - f y) * w y ∂ν := by
    have h1 : ∫ y in G, (f x - f y) * w y ∂ν =
        (∫ y in G, f x * w y ∂ν) - ∫ y in G, f y * w y ∂ν := by
      have : (fun y => (f x - f y) * w y) = fun y => f x * w y - f y * w y := by ext y; ring
      rw [this, integral_sub (hwG.const_mul (f x)) hfG]
    rw [h1, integral_const_mul]
    have hZG_ne' : (∫ y in G, w y ∂ν) ≠ 0 := hZG_ne
    dsimp [ZG]
    field_simp [hZG_ne']
  have hnorm :
      |∫ y in G, (f x - f y) * w y ∂ν| ≤ Df * ZG := by
    calc
      |∫ y in G, (f x - f y) * w y ∂ν|
          = ‖∫ y in G, (f x - f y) * w y ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y in G, ‖(f x - f y) * w y‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ y in G, Df * w y ∂ν := by
          apply integral_mono_ae hdiff_int.norm (hwG.const_mul Df)
          refine Filter.Eventually.of_forall fun y => ?_
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw y)]
          exact mul_le_mul_of_nonneg_right (hosc x y) (hw y)
      _ = Df * ZG := by rw [integral_const_mul]
  have hmul : |f x - (∫ y in G, f y * w y ∂ν) / ZG| * ZG ≤ Df * ZG := by
    calc
      |f x - (∫ y in G, f y * w y ∂ν) / ZG| * ZG
          = |(f x - (∫ y in G, f y * w y ∂ν) / ZG) * ZG| := by
              rw [abs_mul, abs_of_pos hZG]
      _ = |∫ y in G, (f x - f y) * w y ∂ν| := by rw [hdiff_eq]
      _ ≤ Df * ZG := hnorm
  exact le_of_mul_le_mul_right hmul hZG

/-- **Volume-Uniform Uncapped-from-Local-Cap Covariance Transfer Theorem**:
For any nonnegative integrable density `w` on `(Ω, ν)`, any measurable local good event `G ⊆ Ω`
with `Z_G = ∫_G w dν > 0`, and any observables `f, g` with global oscillations `≤ Df, Dg`:
1. `|Cov_w(f, g) - (Z_G / Z) * Cov_{w|G}(f, g)| ≤ (Z_{Gᶜ} / Z) * (1 + Z_{Gᶜ} / Z) * Df * Dg`, and
2. `|Cov_w(f, g)| ≤ |Cov_{w|G}(f, g)| + 2 * (Z_{Gᶜ} / Z) * Df * Dg`.

In particular, choosing `G` to be a local buffer-ball cap event around the supports `S, T` (rather
than the global torus-wide cap `𝒟`, whose complement approaches `1` as `|Λ| → ∞`) transfers capped
Brascamp–Lieb / log-concave covariance decay + local Kotecký–Preiss polymer collar bounds directly
into volume-uniform **uncapped** full-measure exponential covariance decay. -/
theorem weightedFullCovariance_abs_le_setCovariance_add_compl_osc {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {w f g : Ω → ℝ} {G : Set Ω} {Df Dg : ℝ}
    (hG : MeasurableSet G)
    (hw : ∀ x, 0 ≤ w x)
    (hw_int : Integrable w ν)
    (hf_int : Integrable (fun x => f x * w x) ν)
    (hg_int : Integrable (fun x => g x * w x) ν)
    (hfg_int : Integrable (fun x => (f x * g x) * w x) ν)
    (hZG : 0 < ∫ x in G, w x ∂ν)
    (hf_osc : ∀ x y, |f x - f y| ≤ Df)
    (hg_osc : ∀ x y, |g x - g y| ≤ Dg) :
    let Z := ∫ x, w x ∂ν
    let ZG := ∫ x in G, w x ∂ν
    let ZGc := ∫ x in Gᶜ, w x ∂ν
    |weightedFullCovariance ν w f g - (ZG / Z) * weightedSetCovariance ν w G f g| ≤
        (ZGc / Z) * (1 + ZGc / Z) * Df * Dg ∧
      |weightedFullCovariance ν w f g| ≤
        |weightedSetCovariance ν w G f g| + 2 * (ZGc / Z) * Df * Dg := by
  have _hneΩ : Nonempty Ω := by
    by_contra hne
    have : IsEmpty Ω := not_nonempty_iff.mp hne
    have hzero : (∫ x in G, w x ∂ν) = 0 := integral_of_isEmpty
    linarith
  have hDf_nn : 0 ≤ Df :=
    (abs_nonneg _).trans (hf_osc (Classical.arbitrary Ω) (Classical.arbitrary Ω))
  have hDg_nn : 0 ≤ Dg :=
    (abs_nonneg _).trans (hg_osc (Classical.arbitrary Ω) (Classical.arbitrary Ω))
  set Z := ∫ x, w x ∂ν
  set ZG := ∫ x in G, w x ∂ν
  set ZGc := ∫ x in Gᶜ, w x ∂ν
  have hZ_split : ZG + ZGc = Z := integral_add_compl hG hw_int
  have hZGc_nn : 0 ≤ ZGc := integral_nonneg hw
  have hZ_pos : 0 < Z := by linarith
  have hZ_ne : Z ≠ 0 := ne_of_gt hZ_pos
  have hZG_ne : ZG ≠ 0 := ne_of_gt hZG
  set mf := (∫ x in G, f x * w x ∂ν) / ZG
  set mg := (∫ x in G, g x * w x ∂ν) / ZG
  have hfm_le : ∀ x, |f x - mf| ≤ Df :=
    abs_sub_weightedSetMean_le_of_osc ν hw hw_int hf_int hZG hf_osc
  have hgm_le : ∀ x, |g x - mg| ≤ Dg :=
    abs_sub_weightedSetMean_le_of_osc ν hw hw_int hg_int hZG hg_osc
  set tf : Ω → ℝ := fun x => f x - mf
  set tg : Ω → ℝ := fun x => g x - mg
  have htf_int : Integrable (fun x => tf x * w x) ν := by
    have : (fun x => tf x * w x) = fun x => f x * w x - mf * w x := by ext x; dsimp [tf]; ring
    rw [this]
    exact hf_int.sub (hw_int.const_mul mf)
  have htg_int : Integrable (fun x => tg x * w x) ν := by
    have : (fun x => tg x * w x) = fun x => g x * w x - mg * w x := by ext x; dsimp [tg]; ring
    rw [this]
    exact hg_int.sub (hw_int.const_mul mg)
  have htfg_int : Integrable (fun x => (tf x * tg x) * w x) ν := by
    have : (fun x => (tf x * tg x) * w x) =
        fun x => (f x * g x) * w x - mg * (f x * w x) - mf * (g x * w x) + (mf * mg) * w x := by
      ext x; dsimp [tf, tg]; ring
    rw [this]
    exact ((hfg_int.sub (hf_int.const_mul mg)).sub (hg_int.const_mul mf)).add
      (hw_int.const_mul (mf * mg))
  have htf_G : ∫ x in G, tf x * w x ∂ν = 0 := by
    have : ∫ x in G, tf x * w x ∂ν = (∫ x in G, f x * w x ∂ν) - mf * ZG := by
      have heq : (fun x => tf x * w x) = fun x => f x * w x - mf * w x := by
        ext x; dsimp [tf]; ring
      rw [heq, integral_sub hf_int.integrableOn (hw_int.integrableOn.const_mul mf),
        integral_const_mul]
    rw [this]
    dsimp [mf]
    field_simp [hZG_ne]
    ring
  have htg_G : ∫ x in G, tg x * w x ∂ν = 0 := by
    have : ∫ x in G, tg x * w x ∂ν = (∫ x in G, g x * w x ∂ν) - mg * ZG := by
      have heq : (fun x => tg x * w x) = fun x => g x * w x - mg * w x := by
        ext x; dsimp [tg]; ring
      rw [heq, integral_sub hg_int.integrableOn (hw_int.integrableOn.const_mul mg),
        integral_const_mul]
    rw [this]
    dsimp [mg]
    field_simp [hZG_ne]
    ring
  have hcovG_eq : weightedSetCovariance ν w G f g = (∫ x in G, (tf x * tg x) * w x ∂ν) / ZG := by
    have heq : (fun x => (tf x * tg x) * w x) =
        fun x => ((f x * g x) * w x - mg * (f x * w x)) - (mf * (g x * w x) - (mf * mg) * w x) := by
      ext x; dsimp [tf, tg]; ring
    have hint1 : IntegrableOn (fun x => (f x * g x) * w x - mg * (f x * w x)) G ν :=
      hfg_int.integrableOn.sub (hf_int.integrableOn.const_mul mg)
    have hint2 : IntegrableOn (fun x => mf * (g x * w x) - (mf * mg) * w x) G ν :=
      (hg_int.integrableOn.const_mul mf).sub (hw_int.integrableOn.const_mul (mf * mg))
    have hsplit : ∫ x in G, (tf x * tg x) * w x ∂ν =
        (∫ x in G, (f x * g x) * w x ∂ν) - mg * (∫ x in G, f x * w x ∂ν) -
          (mf * (∫ x in G, g x * w x ∂ν) - (mf * mg) * ZG) := by
      rw [heq, integral_sub hint1 hint2,
        integral_sub hfg_int.integrableOn (hf_int.integrableOn.const_mul mg),
        integral_sub (hg_int.integrableOn.const_mul mf) (hw_int.integrableOn.const_mul (mf * mg)),
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hsplit]
    change (∫ x in G, (f x * g x) * w x ∂ν) / ZG - mf * mg = _
    dsimp [mf, mg]
    field_simp [hZG_ne]
    ring
  have hcov_eq :
      weightedFullCovariance ν w f g =
        (∫ x, (tf x * tg x) * w x ∂ν) / Z -
          ((∫ x, tf x * w x ∂ν) / Z) * ((∫ x, tg x * w x ∂ν) / Z) := by
    have heq_f : ∫ x, tf x * w x ∂ν = (∫ x, f x * w x ∂ν) - mf * Z := by
      have : (fun x => tf x * w x) = fun x => f x * w x - mf * w x := by ext x; dsimp [tf]; ring
      rw [this, integral_sub hf_int (hw_int.const_mul mf), integral_const_mul]
    have heq_g : ∫ x, tg x * w x ∂ν = (∫ x, g x * w x ∂ν) - mg * Z := by
      have : (fun x => tg x * w x) = fun x => g x * w x - mg * w x := by ext x; dsimp [tg]; ring
      rw [this, integral_sub hg_int (hw_int.const_mul mg), integral_const_mul]
    have heq_fg : ∫ x, (tf x * tg x) * w x ∂ν =
        (∫ x, (f x * g x) * w x ∂ν) - mg * (∫ x, f x * w x ∂ν) -
          (mf * (∫ x, g x * w x ∂ν) - (mf * mg) * Z) := by
      have hintA : Integrable (fun x => (f x * g x) * w x - mg * (f x * w x)) ν :=
        hfg_int.sub (hf_int.const_mul mg)
      have hintB : Integrable (fun x => mf * (g x * w x) - (mf * mg) * w x) ν :=
        (hg_int.const_mul mf).sub (hw_int.const_mul (mf * mg))
      have hfun : (fun x => (tf x * tg x) * w x) =
          fun x => ((f x * g x) * w x - mg * (f x * w x)) -
            (mf * (g x * w x) - (mf * mg) * w x) := by
        ext x; dsimp [tf, tg]; ring
      rw [hfun, integral_sub hintA hintB,
        integral_sub hfg_int (hf_int.const_mul mg),
        integral_sub (hg_int.const_mul mf) (hw_int.const_mul (mf * mg)),
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [heq_fg, heq_f, heq_g]
    change (∫ x, (f x * g x) * w x ∂ν) / Z -
        ((∫ x, f x * w x ∂ν) / Z) * ((∫ x, g x * w x ∂ν) / Z) = _
    field_simp [hZ_ne]
    ring
  have htf_full : ∫ x, tf x * w x ∂ν = ∫ x in Gᶜ, tf x * w x ∂ν := by
    rw [← integral_add_compl hG htf_int, htf_G, zero_add]
  have htg_full : ∫ x, tg x * w x ∂ν = ∫ x in Gᶜ, tg x * w x ∂ν := by
    rw [← integral_add_compl hG htg_int, htg_G, zero_add]
  have htfg_full :
      ∫ x, (tf x * tg x) * w x ∂ν =
        ZG * weightedSetCovariance ν w G f g + ∫ x in Gᶜ, (tf x * tg x) * w x ∂ν := by
    rw [← integral_add_compl hG htfg_int, hcovG_eq]
    field_simp [hZG_ne]
  have htf_Gc_le : |∫ x in Gᶜ, tf x * w x ∂ν| ≤ Df * ZGc := by
    calc
      |∫ x in Gᶜ, tf x * w x ∂ν| = ‖∫ x in Gᶜ, tf x * w x ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Gᶜ, ‖tf x * w x‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Gᶜ, Df * w x ∂ν := by
          apply integral_mono_ae htf_int.integrableOn.norm (hw_int.integrableOn.const_mul Df)
          refine Filter.Eventually.of_forall fun x => ?_
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
          exact mul_le_mul_of_nonneg_right (hfm_le x) (hw x)
      _ = Df * ZGc := by rw [integral_const_mul]
  have htg_Gc_le : |∫ x in Gᶜ, tg x * w x ∂ν| ≤ Dg * ZGc := by
    calc
      |∫ x in Gᶜ, tg x * w x ∂ν| = ‖∫ x in Gᶜ, tg x * w x ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Gᶜ, ‖tg x * w x‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Gᶜ, Dg * w x ∂ν := by
          apply integral_mono_ae htg_int.integrableOn.norm (hw_int.integrableOn.const_mul Dg)
          refine Filter.Eventually.of_forall fun x => ?_
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
          exact mul_le_mul_of_nonneg_right (hgm_le x) (hw x)
      _ = Dg * ZGc := by rw [integral_const_mul]
  have htfg_Gc_le : |∫ x in Gᶜ, (tf x * tg x) * w x ∂ν| ≤ (Df * Dg) * ZGc := by
    calc
      |∫ x in Gᶜ, (tf x * tg x) * w x ∂ν|
          = ‖∫ x in Gᶜ, (tf x * tg x) * w x ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Gᶜ, ‖(tf x * tg x) * w x‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Gᶜ, (Df * Dg) * w x ∂ν := by
          apply integral_mono_ae htfg_int.integrableOn.norm
            (hw_int.integrableOn.const_mul (Df * Dg))
          refine Filter.Eventually.of_forall fun x => ?_
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw x)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hfm_le x) (hgm_le x) (abs_nonneg _) hDf_nn) (hw x)
      _ = (Df * Dg) * ZGc := by rw [integral_const_mul]
  have hdiff_id :
      weightedFullCovariance ν w f g - (ZG / Z) * weightedSetCovariance ν w G f g =
        (∫ x in Gᶜ, (tf x * tg x) * w x ∂ν) / Z -
          ((∫ x in Gᶜ, tf x * w x ∂ν) / Z) * ((∫ x in Gᶜ, tg x * w x ∂ν) / Z) := by
    rw [hcov_eq, htfg_full, htf_full, htg_full]
    field_simp [hZ_ne]
    ring
  have hpart1 :
      |weightedFullCovariance ν w f g - (ZG / Z) * weightedSetCovariance ν w G f g| ≤
        (ZGc / Z) * (1 + ZGc / Z) * Df * Dg := by
    rw [hdiff_id]
    have hb1 : |(∫ x in Gᶜ, (tf x * tg x) * w x ∂ν) / Z| ≤ (ZGc / Z) * Df * Dg := by
      rw [abs_div, abs_of_pos hZ_pos]
      have := (div_le_div_iff_of_pos_right hZ_pos).mpr htfg_Gc_le
      linarith [show ((Df * Dg) * ZGc) / Z = (ZGc / Z) * Df * Dg by ring]
    have hbf : |(∫ x in Gᶜ, tf x * w x ∂ν) / Z| ≤ (ZGc / Z) * Df := by
      rw [abs_div, abs_of_pos hZ_pos]
      have := (div_le_div_iff_of_pos_right hZ_pos).mpr htf_Gc_le
      linarith [show (Df * ZGc) / Z = (ZGc / Z) * Df by ring]
    have hbg : |(∫ x in Gᶜ, tg x * w x ∂ν) / Z| ≤ (ZGc / Z) * Dg := by
      rw [abs_div, abs_of_pos hZ_pos]
      have := (div_le_div_iff_of_pos_right hZ_pos).mpr htg_Gc_le
      linarith [show (Dg * ZGc) / Z = (ZGc / Z) * Dg by ring]
    have hb2 :
        |((∫ x in Gᶜ, tf x * w x ∂ν) / Z) * ((∫ x in Gᶜ, tg x * w x ∂ν) / Z)| ≤
          ((ZGc / Z) * Df) * ((ZGc / Z) * Dg) := by
      rw [abs_mul]
      exact mul_le_mul hbf hbg (abs_nonneg _) (mul_nonneg (div_nonneg hZGc_nn hZ_pos.le) hDf_nn)
    have htri := abs_sub ((∫ x in Gᶜ, (tf x * tg x) * w x ∂ν) / Z)
      (((∫ x in Gᶜ, tf x * w x ∂ν) / Z) * ((∫ x in Gᶜ, tg x * w x ∂ν) / Z))
    calc
      |(∫ x in Gᶜ, (tf x * tg x) * w x ∂ν) / Z -
          ((∫ x in Gᶜ, tf x * w x ∂ν) / Z) * ((∫ x in Gᶜ, tg x * w x ∂ν) / Z)|
          ≤ (ZGc / Z) * Df * Dg + ((ZGc / Z) * Df) * ((ZGc / Z) * Dg) :=
            htri.trans (add_le_add hb1 hb2)
      _ = (ZGc / Z) * (1 + ZGc / Z) * Df * Dg := by ring
  refine ⟨hpart1, ?_⟩
  have hZG_ratio_le : ZG / Z ≤ 1 := (div_le_one hZ_pos).mpr (by linarith)
  have hZG_ratio_pos : 0 < ZG / Z := div_pos hZG hZ_pos
  have hZGc_ratio_le : ZGc / Z ≤ 1 := (div_le_one hZ_pos).mpr (by linarith)
  have hZGc_ratio_nn : 0 ≤ ZGc / Z := div_nonneg hZGc_nn hZ_pos.le
  have htri2 :
      |weightedFullCovariance ν w f g| ≤
        |(ZG / Z) * weightedSetCovariance ν w G f g| +
          |weightedFullCovariance ν w f g - (ZG / Z) * weightedSetCovariance ν w G f g| := by
    simpa [add_comm] using
      abs_add_le (weightedFullCovariance ν w f g - (ZG / Z) * weightedSetCovariance ν w G f g)
        ((ZG / Z) * weightedSetCovariance ν w G f g)
  have hterm1 :
      |(ZG / Z) * weightedSetCovariance ν w G f g| ≤ |weightedSetCovariance ν w G f g| := by
    rw [abs_mul, abs_of_pos hZG_ratio_pos]
    exact mul_le_of_le_one_left (abs_nonneg _) hZG_ratio_le
  have hterm2 :
      (ZGc / Z) * (1 + ZGc / Z) * Df * Dg ≤ 2 * (ZGc / Z) * Df * Dg := by
    have h12 : 1 + ZGc / Z ≤ 2 := by linarith
    have hprod_nn : 0 ≤ (ZGc / Z) * Df * Dg :=
      mul_nonneg (mul_nonneg hZGc_ratio_nn hDf_nn) hDg_nn
    nlinarith
  exact htri2.trans (add_le_add hterm1 (hpart1.trans hterm2))

/-- **Two-Plane Fused Raw-Centre Curvature-Pinch Ceiling (`RT-71`)**:
When global all-angle face subtraction `6 * (3 * d + d^2 / 2) + 6 * r + 1 / 1000 < 28 / 1000`
(`d = 9 * δ_W + 4 * r`) and local inverse-stencil contraction
`(32454 / 100000) * r + (714 / 100) * (9 * δ_W) + 8 * (3 / 1000000) < r` are imposed
simultaneously (`gear1-fused-pair-raw-conditional-centre.md` §§3–4), the contraction radius and
admissible coarse plaquette angle are algebraically pinched to `r < 3462 / 10000000` and
`δ_W < 327 / 100000000` (`< 3.27 × 10⁻⁶ rad`), demonstrating why outside-cap global subtraction
must be replaced by `fullGroup_externalRotation_min_bound` to reach typical `O(1 / √b)` curvature. -/
theorem fusedTwoPlane_pinch_deltaW_ceiling {r δ_W : ℝ}
    (hδ : 0 ≤ δ_W)
    (h_loss : 6 * (3 * (9 * δ_W + 4 * r)) + 6 * r + 1 / 1000 < 28 / 1000)
    (h_img : (32454 / 100000) * r + (714 / 100) * (9 * δ_W) + 8 * (3 / 1000000) < r) :
    r < 3462 / 10000000 ∧ δ_W < 327 / 100000000 := by
  constructor <;> linarith

/-- **27-Mode Torellon `s = 4` Lag Obstruction vs `s = 5` Split-Schedule Safety (`RT-73`)**:
Kernel-certifies the exact rational inequalities for the 27 low-`k_⊥` spatial winding modes
(`3` zero-momentum + `12` axial + `12` diagonal) on `(3 s) × (4 s)³` at `b = 2.48`:
1. `s = 4` (`12 × 16³`) violates the raw `1.004975²` budget `0.0049875` at `(0.54, 0.493, 0.444)`
   and violates the `δ = 0.004` interpolation-node budget `0.00297149` at `(0.52, 0.47, 0.425)`;
2. `s = 5` (`15 × 20³`, `split_grids` `[2.44, 2.48]`) satisfies `< 0.0001 < 0.00297149` at the
   physical `b = 2.48` torellon decay levels `(0.45, 0.421, 0.399)`. -/
theorem wilsonLagStars_27mode_obstruction_and_s5_safety :
    (49875 / 10000000 : ℝ) <
        3 * (54 / 100) ^ 12 + 12 * (493 / 1000) ^ 12 + 12 * (444 / 1000) ^ 12 ∧
      (297149 / 100000000 : ℝ) <
        3 * (52 / 100) ^ 12 + 12 * (47 / 100) ^ 12 + 12 * (425 / 1000) ^ 12 ∧
      3 * (45 / 100 : ℝ) ^ 15 + 12 * (421 / 1000) ^ 15 + 12 * (399 / 1000) ^ 15 <
        (1 / 10000 : ℝ) := by
  norm_num

end UncappedCovarianceAndTorellonAudits

/-! ## Section 7: Sharp `Ω((1 + β)⁻²)` Two-Stage Staple-Wedge Plaquette Covariance Algebra &
    Fused Directed-Deletion Certificates (`RT-74`–`RT-77`) -/

section SharpPlaquetteCovarianceAndFusedDeletion

open scoped RealInnerProductSpace BigOperators

/-- Unconditional lower-bound multiplication lemma for nonnegative random quantities `X ≥ 0`
weighted by `w ≥ w_min ≥ 0`: whenever `R ≤ X`, `w_min * R ≤ w * X` holds regardless of the sign of
`R` (avoiding any upper-bound requirement on `w` when `R < 0`). -/
theorem weightedNonneg_ge_min_mul_lower {w w_min X R : ℝ}
    (hw_min : 0 ≤ w_min) (hw : w_min ≤ w) (hX : 0 ≤ X) (hR : R ≤ X) :
    w_min * R ≤ w * X := by
  by_cases hR_nn : 0 ≤ R
  · calc
      w_min * R ≤ w * R := mul_le_mul_of_nonneg_right hw hR_nn
      _ ≤ w * X := mul_le_mul_of_nonneg_left hR (hw_min.trans hw)
  · have h1 : w_min * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw_min (le_of_not_ge hR_nn)
    have h2 : 0 ≤ w * X := mul_nonneg (hw_min.trans hw) hX
    exact h1.trans h2

/-- **Exact Unit-Vector Star Misalignment Identity**:
For any finite family of unit vectors `V : ι → E` (`‖V i‖ = 1`) in a real inner-product space `E`
with `n = Fintype.card ι`:
1. `∑ i, ∑ j, ‖V i - V j‖² = 2 * ((n : ℝ)² - ‖∑ i, V i‖²)`, and
2. when `0 < n`, `∑ i, ‖V i - (1 / (n : ℝ)) • ∑ j, V j‖² = ((n : ℝ)² - ‖∑ i, V i‖²) / (n : ℝ)`.
In 4D `SU(2)` lattice gauge theory (`n = 6` staples around a link `e`), `36 - ‖A_e‖²` is strictly
exterior-measurable (independent of `U_e`) and bounded pointwise by `20 ∑_{p ∋ e} (1 - u_p)`. -/
theorem unitVectorStar_misalignment_sum_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (V : ι → E) (hV : ∀ i : ι, ‖V i‖ = 1) :
    let n : ℝ := (Fintype.card ι : ℝ)
    let A : E := ∑ i : ι, V i
    (∑ i : ι, ∑ j : ι, ‖V i - V j‖ ^ 2 = 2 * (n ^ 2 - ‖A‖ ^ 2)) ∧
      (0 < Fintype.card ι →
        ∑ i : ι, ‖V i - (1 / n) • A‖ ^ 2 = (n ^ 2 - ‖A‖ ^ 2) / n) := by
  intro n A
  have hnorm_sq : ∀ i : ι, ‖V i‖ ^ 2 = 1 := fun i => by rw [hV i]; norm_num
  have hA_sq : ‖A‖ ^ 2 = ∑ i : ι, ∑ j : ι, ⟪V i, V j⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp [A]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
  have hdouble :
      ∑ i : ι, ∑ j : ι, ‖V i - V j‖ ^ 2 = 2 * (n ^ 2 - ‖A‖ ^ 2) := by
    have hterm : ∀ i j : ι, ‖V i - V j‖ ^ 2 = 2 - 2 * ⟪V i, V j⟫ := fun i j => by
      rw [norm_sub_sq_real, hnorm_sq i, hnorm_sq j]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ]
    rw [hA_sq]
    dsimp [n]
    simp only [nsmul_eq_mul]
    ring
  refine ⟨hdouble, fun hn_pos => ?_⟩
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn_pos)
  have hcent : ∀ i : ι,
      ‖V i - (1 / n) • A‖ ^ 2 =
        1 - (2 / n) * ⟪V i, A⟫ + (1 / n ^ 2) * ‖A‖ ^ 2 := fun i => by
    rw [norm_sub_sq_real, hnorm_sq i, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  simp_rw [hcent]
  have hsum_inner : ∑ i : ι, ⟪V i, A⟫ = ‖A‖ ^ 2 := by
    rw [← sum_inner]
    change ⟪A, A⟫ = ‖A‖ ^ 2
    exact real_inner_self_eq_norm_sq A
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_inner]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp [n]
  field_simp [hn_ne]
  ring

/-- **Lagrange / Exterior-Wedge Norm-Square Shift Invariance (`‖A ∧ (B - c₀ A)‖² = ‖A ∧ B‖²`)**:
In any real inner-product space `E`, subtracting an arbitrary scalar multiple `c₀ • A` of the
unweighted staple sum `A` from the `c`-weighted staple sum `B` leaves the Lagrange wedge square
`‖A‖² ‖B‖² - ⟪A, B⟫²` identically invariant. Choosing `c₀ = c_{p₁}` eliminates the opposite link
`U_{e'}` of plaquette `p₁` from the second factor `Δ_{p₁} = B - c_{p₁} • A`. -/
theorem wedgeLagrange_invariant_sub_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B : E) (c₀ : ℝ) :
    ‖A‖ ^ 2 * ‖B - c₀ • A‖ ^ 2 - ⟪A, B - c₀ • A⟫ ^ 2 =
      ‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2 := by
  rw [norm_sub_sq_real, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm B A, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **Six-Staple Longitudinal Projection Lower Bound (`RT-77`)**:
For six unit vectors `V : Fin 6 → E` (`‖V k‖ = 1`) with nonzero sum `A = ∑ k, V k ≠ 0` and weighted
sum `B = ∑ k, c k • V k` (`cbar = (∑ k, c k) / 6`), the squared longitudinal projection satisfies
`18 * cbar² - (1 / 2) * cbar² * (36 - ‖A‖²) - ((36 - ‖A‖²) / 6) * ∑ k, (c k - cbar)² ≤ ⟪A, B⟫² / ‖A‖²`. -/
theorem sixUnitVectors_longitudinal_proj_sq_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Fin 6 → E) (hV : ∀ k : Fin 6, ‖V k‖ = 1)
    (c : Fin 6 → ℝ) (hA : ∑ k : Fin 6, V k ≠ 0) :
    let A : E := ∑ k : Fin 6, V k
    let B : E := ∑ k : Fin 6, c k • V k
    let cbar : ℝ := (∑ k : Fin 6, c k) / 6
    18 * cbar ^ 2 - (1 / 2) * cbar ^ 2 * (36 - ‖A‖ ^ 2) -
        ((36 - ‖A‖ ^ 2) / 6) * (∑ k : Fin 6, (c k - cbar) ^ 2) ≤
      ⟪A, B⟫ ^ 2 / ‖A‖ ^ 2 := by
  intro A B cbar
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hA_ne : ‖A‖ ≠ 0 := ne_of_gt hA_pos
  have hA_sq_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos hA_pos
  have hsum_dev : ∑ k : Fin 6, (c k - cbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    dsimp [cbar]
    simp only [nsmul_eq_mul]
    ring
  set v : ℝ := ∑ k : Fin 6, (c k - cbar) * ⟪(1 / ‖A‖) • A, V k - (1 / 6 : ℝ) • A⟫
  have hAB_split : ⟪A, B⟫ / ‖A‖ = cbar * ‖A‖ + v := by
    have hAB : ⟪A, B⟫ = cbar * ‖A‖ ^ 2 + ∑ k : Fin 6, (c k - cbar) * ⟪A, V k⟫ := by
      dsimp [B]
      rw [inner_sum]
      have h1 : ∀ k : Fin 6, ⟪A, c k • V k⟫ = cbar * ⟪A, V k⟫ + (c k - cbar) * ⟪A, V k⟫ := by
        intro k
        rw [real_inner_smul_right]
        ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsumA : ∑ k : Fin 6, ⟪A, V k⟫ = ‖A‖ ^ 2 := by
        rw [← inner_sum]
        change ⟪A, A⟫ = ‖A‖ ^ 2
        exact real_inner_self_eq_norm_sq A
      rw [hsumA]
    have hv_eq : v = (∑ k : Fin 6, (c k - cbar) * ⟪A, V k⟫) / ‖A‖ := by
      dsimp [v]
      have h2 : ∀ k : Fin 6,
          (c k - cbar) * ⟪(1 / ‖A‖) • A, V k - (1 / 6 : ℝ) • A⟫ =
            ((c k - cbar) * ⟪A, V k⟫) / ‖A‖ -
              (c k - cbar) * ((1 / 6 : ℝ) * ‖A‖) := by
        intro k
        rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hA_ne]
      simp_rw [h2, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, hsum_dev, zero_mul,
        sub_zero]
    rw [hAB, add_div, hv_eq]
    congr 1
    field_simp [hA_ne]
  have hv_sq_le :
      v ^ 2 ≤ ((36 - ‖A‖ ^ 2) / 6) * (∑ k : Fin 6, (c k - cbar) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6))
      (fun k => c k - cbar)
      (fun k => ⟪(1 / ‖A‖) • A, V k - (1 / 6 : ℝ) • A⟫)
    have hunit : ‖(1 / ‖A‖) • A‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [hA_ne]
    have hterm_le :
        ∀ k : Fin 6,
          ⟪(1 / ‖A‖) • A, V k - (1 / 6 : ℝ) • A⟫ ^ 2 ≤ ‖V k - (1 / 6 : ℝ) • A‖ ^ 2 := by
      intro k
      have h1 : |⟪(1 / ‖A‖) • A, V k - (1 / 6 : ℝ) • A⟫| ≤
          ‖(1 / ‖A‖) • A‖ * ‖V k - (1 / 6 : ℝ) • A‖ :=
        abs_real_inner_le_norm _ _
      rw [hunit, one_mul, ← abs_of_nonneg (norm_nonneg (V k - (1 / 6 : ℝ) • A))] at h1
      exact sq_le_sq.mpr h1
    have hsum_le :
        ∑ k : Fin 6, ⟪(1 / ‖A‖) • A, V k - (1 / 6 : ℝ) • A⟫ ^ 2 ≤
          ∑ k : Fin 6, ‖V k - (1 / 6 : ℝ) • A‖ ^ 2 :=
      Finset.sum_le_sum (fun k _ => hterm_le k)
    have hmis := (unitVectorStar_misalignment_sum_eq V hV).2 (by decide)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hmis
    calc
      v ^ 2 ≤ (∑ k : Fin 6, (c k - cbar) ^ 2) *
          (∑ k : Fin 6, ⟪(1 / ‖A‖) • A, V k - (1 / 6 : ℝ) • A⟫ ^ 2) := hcs
      _ ≤ (∑ k : Fin 6, (c k - cbar) ^ 2) *
          (∑ k : Fin 6, ‖V k - (1 / 6 : ℝ) • A‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (Finset.sum_nonneg fun k _ => sq_nonneg _)
      _ = ((36 - ‖A‖ ^ 2) / 6) * (∑ k : Fin 6, (c k - cbar) ^ 2) := by
          rw [hmis]
          ring
  have hhalf_sq :
      (1 / 2 : ℝ) * (cbar * ‖A‖) ^ 2 - v ^ 2 ≤ (cbar * ‖A‖ + v) ^ 2 := by
    have : 0 ≤ ((1 / 2 : ℝ) * (cbar * ‖A‖) + v) ^ 2 + (1 / 4 : ℝ) * (cbar * ‖A‖) ^ 2 := by
      positivity
    nlinarith
  have hquot : ⟪A, B⟫ ^ 2 / ‖A‖ ^ 2 = (⟪A, B⟫ / ‖A‖) ^ 2 := (div_pow _ _ 2).symm
  rw [hquot, hAB_split]
  have hrewrite :
      18 * cbar ^ 2 - (1 / 2) * cbar ^ 2 * (36 - ‖A‖ ^ 2) =
        (1 / 2 : ℝ) * (cbar * ‖A‖) ^ 2 := by ring
  linarith

/-- **Six-Staple Wedge-Shift Norm-Square Identity & Pairwise-Defect Average Bound (`RT-77`)**:
1. For any six unit vectors `V : Fin 6 → E` (`‖V k‖ = 1`), `A = ∑ k, V k`, `B = ∑ k, c k • V k`,
   `cbar = (∑ k, c k) / 6`, and chosen reference plaquette `p₁ : Fin 6`,
   `‖B - c p₁ • A‖² = 36 * (cbar - c p₁)² - (1 / 2) * ∑ j, ∑ k, (c j - c p₁) * (c k - c p₁) * ‖V j - V k‖²`.
2. For any symmetric nonnegative pairwise staple-defect expectations `D : Fin 6 → Fin 6 → ℝ` with
   `D j j = 0` and `0 ≤ D j k ≤ D_max` (`D_max ≤ 8 (1 - q₁(β))`), averaging across `p₁ : Fin 6` gives
   `(6 - 4 * D_max) * ∑ k, (c k - cbar)² ≤ (1 / 6) * ∑ p₁, (36 * (cbar - c p₁)² - (1 / 2) * ∑ j, ∑ k, (c j - c p₁) * (c k - c p₁) * D j k)`. -/
theorem sixUnitVectors_avg_wedgeShift_normSq_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Fin 6 → E) (hV : ∀ k : Fin 6, ‖V k‖ = 1)
    (c : Fin 6 → ℝ)
    (D : Fin 6 → Fin 6 → ℝ) (D_max : ℝ)
    (hD_diag : ∀ j : Fin 6, D j j = 0)
    (hD_bounds : ∀ j k : Fin 6, 0 ≤ D j k ∧ D j k ≤ D_max) :
    let A : E := ∑ k : Fin 6, V k
    let B : E := ∑ k : Fin 6, c k • V k
    let cbar : ℝ := (∑ k : Fin 6, c k) / 6
    (∀ p₁ : Fin 6,
      ‖B - c p₁ • A‖ ^ 2 =
        36 * (cbar - c p₁) ^ 2 -
          (1 / 2) * ∑ j : Fin 6, ∑ k : Fin 6,
            (c j - c p₁) * (c k - c p₁) * ‖V j - V k‖ ^ 2) ∧
    (6 - 4 * D_max) * (∑ k : Fin 6, (c k - cbar) ^ 2) ≤
      (1 / 6 : ℝ) * ∑ p₁ : Fin 6,
        (36 * (cbar - c p₁) ^ 2 -
          (1 / 2) * ∑ j : Fin 6, ∑ k : Fin 6,
            (c j - c p₁) * (c k - c p₁) * D j k) := by
  intro A B cbar
  have hnorm_sq : ∀ k : Fin 6, ‖V k‖ ^ 2 = 1 := fun k => by rw [hV k]; norm_num
  constructor
  · intro p₁
    have hdiff : B - c p₁ • A = ∑ k : Fin 6, (c k - c p₁) • V k := by
      dsimp [A, B]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sub_smul]
    rw [hdiff, ← real_inner_self_eq_norm_sq, sum_inner]
    have hexp :
        (∑ j : Fin 6, ⟪(c j - c p₁) • V j, ∑ k : Fin 6, (c k - c p₁) • V k⟫) =
          ∑ j : Fin 6, ∑ k : Fin 6, (c j - c p₁) * (c k - c p₁) * ⟪V j, V k⟫ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hexp]
    have hpair : ∀ j k : Fin 6, ⟪V j, V k⟫ = 1 - (1 / 2 : ℝ) * ‖V j - V k‖ ^ 2 := fun j k => by
      rw [norm_sub_sq_real, hnorm_sq j, hnorm_sq k]
      ring
    dsimp [cbar]
    simp [hpair, Fin.sum_univ_six]
    ring
  · -- Prove the pairwise-defect average bound across `p₁ : Fin 6`:
    have hper_p : ∀ p₁ : Fin 6,
        (1 / 2 : ℝ) * (∑ j : Fin 6, ∑ k : Fin 6, (c j - c p₁) * (c k - c p₁) * D j k) ≤
          2 * D_max * ∑ k : Fin 6, (c k - c p₁) ^ 2 := by
      intro p₁
      have hterm : ∀ j k : Fin 6,
          (c j - c p₁) * (c k - c p₁) * D j k ≤
            (if j = p₁ ∨ k = p₁ ∨ j = k then (0 : ℝ)
             else (1 / 2 : ℝ) * ((c j - c p₁) ^ 2 + (c k - c p₁) ^ 2) * D_max) := by
        intro j k
        by_cases hj : j = p₁
        · subst hj; simp
        · by_cases hk : k = p₁
          · subst hk; simp [hj]
          · by_cases hjk : j = k
            · subst hjk; simp [hj, hD_diag j]
            · simp only [hj, hk, hjk, or_self, ↓reduceIte]
              have hD0 := (hD_bounds j k).1
              have hDM := (hD_bounds j k).2
              have hamgm : (c j - c p₁) * (c k - c p₁) ≤
                  (1 / 2 : ℝ) * ((c j - c p₁) ^ 2 + (c k - c p₁) ^ 2) := by
                nlinarith [sq_nonneg ((c j - c p₁) - (c k - c p₁))]
              have hsum_nn : 0 ≤ (1 / 2 : ℝ) * ((c j - c p₁) ^ 2 + (c k - c p₁) ^ 2) := by
                positivity
              calc
                (c j - c p₁) * (c k - c p₁) * D j k
                    ≤ ((1 / 2 : ℝ) * ((c j - c p₁) ^ 2 + (c k - c p₁) ^ 2)) * D j k :=
                      mul_le_mul_of_nonneg_right hamgm hD0
                _ ≤ ((1 / 2 : ℝ) * ((c j - c p₁) ^ 2 + (c k - c p₁) ^ 2)) * D_max :=
                      mul_le_mul_of_nonneg_left hDM hsum_nn
      have hsum_le :
          (∑ j : Fin 6, ∑ k : Fin 6, (c j - c p₁) * (c k - c p₁) * D j k) ≤
            ∑ j : Fin 6, ∑ k : Fin 6,
              (if j = p₁ ∨ k = p₁ ∨ j = k then (0 : ℝ)
               else (1 / 2 : ℝ) * ((c j - c p₁) ^ 2 + (c k - c p₁) ^ 2) * D_max) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
      have hrhs_eq :
          (∑ j : Fin 6, ∑ k : Fin 6,
              (if j = p₁ ∨ k = p₁ ∨ j = k then (0 : ℝ)
               else (1 / 2 : ℝ) * ((c j - c p₁) ^ 2 + (c k - c p₁) ^ 2) * D_max)) =
            4 * D_max * ∑ k : Fin 6, (c k - c p₁) ^ 2 := by
        fin_cases p₁ <;> simp [Fin.sum_univ_six] <;> ring
      linarith
    have hsum_p := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6)))
      (fun p₁ _ => hper_p p₁)
    have hid1 :
        ∑ p₁ : Fin 6, 36 * (cbar - c p₁) ^ 2 =
          36 * ∑ k : Fin 6, (c k - cbar) ^ 2 := by
      dsimp [cbar]
      simp [Fin.sum_univ_six]
      ring
    have hid2 :
        ∑ p₁ : Fin 6, (2 * D_max * ∑ k : Fin 6, (c k - c p₁) ^ 2) =
          24 * D_max * ∑ k : Fin 6, (c k - cbar) ^ 2 := by
      dsimp [cbar]
      simp [Fin.sum_univ_six]
      ring
    have hsub :
        36 * (∑ k : Fin 6, (c k - cbar) ^ 2) - 24 * D_max * (∑ k : Fin 6, (c k - cbar) ^ 2) ≤
          ∑ p₁ : Fin 6,
            (36 * (cbar - c p₁) ^ 2 -
              (1 / 2) * ∑ j : Fin 6, ∑ k : Fin 6,
                (c j - c p₁) * (c k - c p₁) * D j k) := by
      rw [Finset.sum_sub_distrib, hid1, ← hid2]
      linarith
    linarith

/-- **Sharp All-Coupling `Ω((1 + β)⁻²)` Two-Stage Plaquette Covariance Rational Budget (`RT-77`)**:
1. *(High-coupling two-stage vMF synthesis `β ≥ 10`)*: Whenever `β ≥ 10` and the fundamental
   Bessel ratio satisfies `q₁ ≥ 854185 / 1000000` (`wilsonNormalizedCoeff 1 10` lower bracket,
   with `q₁ ≤ 1`), combining `1 / 100` of the Stage-1 longitudinal lower bound
   (`w_par = 1 / (4 + 36 β²)`) with the Stage-1 × Stage-2 transverse wedge lower bound
   (`(1 / 18) / (4 + 6 β)²`) dominates `((1 / 2400) / (1 + β)²) * ∑_{k=1}^6 c_k²` for every
   `c : Fin 6 → ℝ` (yielding `≥ (1 / 4800) / (1 + β)² * ∑_p c_p²` across the 8-color independent
   link partition on every even 4D periodic torus `L_μ ≥ 4`).
2. *(Low/intermediate-coupling `0 ≤ β ≤ 10` continuity)*: On `0 ≤ β ≤ 10`, the single-stage
   parity-star bound `9 (4 + 12 β) / ((4 + 6 β)² (3 + 12 β)²)` strictly exceeds
   `(1 / 4800) / (1 + β)²` (`> (1 / 460) / (1 + β)²`), closing `(1 / 4800) / (1 + β)²` across
   **all couplings `β ≥ 0` with zero exceptional set**. -/
theorem sharpBetaSq_twoStage_plaquetteCovariance_budget :
    (∀ (β q₁ : ℝ) (c : Fin 6 → ℝ),
      10 ≤ β →
      854185 / 1000000 ≤ q₁ →
      q₁ ≤ 1 →
      let cbar : ℝ := (∑ k : Fin 6, c k) / 6
      let cdev2 : ℝ := ∑ k : Fin 6, (c k - cbar) ^ 2
      ((1 / 2400 : ℝ) / (1 + β) ^ 2) * (∑ k : Fin 6, (c k) ^ 2) ≤
        (1 / 100 : ℝ) * (1 / (4 + 36 * β ^ 2)) *
            ((18 - 60 * (1 - q₁)) * cbar ^ 2 - 20 * (1 - q₁) * cdev2) +
          (1 / 18 : ℝ) * (1 / (4 + 6 * β) ^ 2) * (6 - 32 * (1 - q₁)) * cdev2) ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 10 →
      (1 / 4800 : ℝ) / (1 + β) ^ 2 <
        (9 * (4 + 12 * β)) / ((4 + 6 * β) ^ 2 * (3 + 12 * β) ^ 2)) := by
  constructor
  · intro β q₁ c hβ hq_lo hq_hi cbar cdev2
    have h1b_pos : 0 < (1 + β) ^ 2 := by positivity
    have hpar_den_pos : 0 < 4 + 36 * β ^ 2 := by positivity
    have hperp_den_pos : 0 < (4 + 6 * β) ^ 2 := by positivity
    have hsum_decomp :
        ∑ k : Fin 6, (c k) ^ 2 = 6 * cbar ^ 2 + cdev2 := by
      dsimp [cbar, cdev2]
      simp [Fin.sum_univ_six]
      ring
    have hcdev_nn : 0 ≤ cdev2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hcbar_nn : 0 ≤ cbar ^ 2 := sq_nonneg cbar
    -- Lower bound on `(1 / 100) * (1 / (4 + 36 β²)) * (18 - 60 (1 - q₁))`:
    have hpar_le : 4 + 36 * β ^ 2 ≤ 36 * (1 + β) ^ 2 := by nlinarith
    have hpar_inv_ge : 1 / (36 * (1 + β) ^ 2) ≤ 1 / (4 + 36 * β ^ 2) :=
      one_div_le_one_div_of_le hpar_den_pos hpar_le
    have h18_ge : (9 : ℝ) ≤ 18 - 60 * (1 - q₁) := by linarith
    have hcoef_cbar :
        ((1 / 2400 : ℝ) / (1 + β) ^ 2) * (6 * cbar ^ 2) ≤
          (1 / 100 : ℝ) * (1 / (4 + 36 * β ^ 2)) * ((18 - 60 * (1 - q₁)) * cbar ^ 2) := by
      have h1 : (9 : ℝ) * cbar ^ 2 ≤ (18 - 60 * (1 - q₁)) * cbar ^ 2 :=
        mul_le_mul_of_nonneg_right h18_ge hcbar_nn
      calc
        ((1 / 2400 : ℝ) / (1 + β) ^ 2) * (6 * cbar ^ 2)
            = (1 / 100 : ℝ) * (1 / (36 * (1 + β) ^ 2)) * (9 * cbar ^ 2) := by
                field_simp [ne_of_gt h1b_pos]
                ring
        _ ≤ (1 / 100 : ℝ) * (1 / (4 + 36 * β ^ 2)) * (9 * cbar ^ 2) := by
              have hnn : 0 ≤ (9 : ℝ) * cbar ^ 2 := by positivity
              have hmul := mul_le_mul_of_nonneg_left hpar_inv_ge (show (0 : ℝ) ≤ 1 / 100 by norm_num)
              exact mul_le_mul_of_nonneg_right hmul hnn
        _ ≤ (1 / 100 : ℝ) * (1 / (4 + 36 * β ^ 2)) * ((18 - 60 * (1 - q₁)) * cbar ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
    -- Lower bound on transverse term minus longitudinal loss on `cdev2`:
    have hperp_le : (4 + 6 * β) ^ 2 ≤ 36 * (1 + β) ^ 2 := by nlinarith
    have hperp_inv_ge : 1 / (36 * (1 + β) ^ 2) ≤ 1 / (4 + 6 * β) ^ 2 :=
      one_div_le_one_div_of_le hperp_den_pos hperp_le
    have h6_32_ge : (4 / 3 : ℝ) ≤ 6 - 32 * (1 - q₁) := by linarith
    have htrans_ge :
        ((1 / 486 : ℝ) / (1 + β) ^ 2) * cdev2 ≤
          (1 / 18 : ℝ) * (1 / (4 + 6 * β) ^ 2) * (6 - 32 * (1 - q₁)) * cdev2 := by
      have h1 : (1 / 486 : ℝ) / (1 + β) ^ 2 =
          (1 / 18 : ℝ) * (1 / (36 * (1 + β) ^ 2)) * (4 / 3 : ℝ) := by
        field_simp [ne_of_gt h1b_pos]
        ring
      rw [h1]
      have h2 : (1 / 18 : ℝ) * (1 / (36 * (1 + β) ^ 2)) ≤
          (1 / 18 : ℝ) * (1 / (4 + 6 * β) ^ 2) :=
        mul_le_mul_of_nonneg_left hperp_inv_ge (by norm_num)
      have h3 : (1 / 18 : ℝ) * (1 / (36 * (1 + β) ^ 2)) * (4 / 3 : ℝ) ≤
          (1 / 18 : ℝ) * (1 / (4 + 6 * β) ^ 2) * (6 - 32 * (1 - q₁)) :=
        mul_le_mul h2 h6_32_ge (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_right h3 hcdev_nn
    have hpar_ge : (3600 / 121 : ℝ) * (1 + β) ^ 2 ≤ 4 + 36 * β ^ 2 := by nlinarith
    have hpar_inv_le : 1 / (4 + 36 * β ^ 2) ≤ 1 / ((3600 / 121 : ℝ) * (1 + β) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hpar_ge
    have h20_le : 20 * (1 - q₁) ≤ 3 := by linarith
    have h20_nn : 0 ≤ 20 * (1 - q₁) := by linarith
    have hloss_le :
        (1 / 100 : ℝ) * (1 / (4 + 36 * β ^ 2)) * (20 * (1 - q₁) * cdev2) ≤
          ((121 / 120000 : ℝ) / (1 + β) ^ 2) * cdev2 := by
      have h1 : (121 / 120000 : ℝ) / (1 + β) ^ 2 =
          (1 / 100 : ℝ) * (1 / ((3600 / 121 : ℝ) * (1 + β) ^ 2)) * 3 := by
        field_simp [ne_of_gt h1b_pos]
        ring
      rw [h1]
      have h2 : (1 / 100 : ℝ) * (1 / (4 + 36 * β ^ 2)) ≤
          (1 / 100 : ℝ) * (1 / ((3600 / 121 : ℝ) * (1 + β) ^ 2)) :=
        mul_le_mul_of_nonneg_left hpar_inv_le (by norm_num)
      have h3 : (1 / 100 : ℝ) * (1 / (4 + 36 * β ^ 2)) * (20 * (1 - q₁)) ≤
          (1 / 100 : ℝ) * (1 / ((3600 / 121 : ℝ) * (1 + β) ^ 2)) * 3 :=
        mul_le_mul h2 h20_le h20_nn (by positivity)
      calc
        (1 / 100 : ℝ) * (1 / (4 + 36 * β ^ 2)) * (20 * (1 - q₁) * cdev2)
            = ((1 / 100 : ℝ) * (1 / (4 + 36 * β ^ 2)) * (20 * (1 - q₁))) * cdev2 := by ring
        _ ≤ ((1 / 100 : ℝ) * (1 / ((3600 / 121 : ℝ) * (1 + β) ^ 2)) * 3) * cdev2 :=
            mul_le_mul_of_nonneg_right h3 hcdev_nn
    have hnet_cdev :
        ((1 / 2400 : ℝ) / (1 + β) ^ 2) * cdev2 ≤
          ((1 / 486 : ℝ) / (1 + β) ^ 2) * cdev2 -
            ((121 / 120000 : ℝ) / (1 + β) ^ 2) * cdev2 := by
      have hcoef_cmp : (1 / 2400 : ℝ) ≤ (1 / 486 : ℝ) - (121 / 120000 : ℝ) := by norm_num
      have hdiv_cmp :
          (1 / 2400 : ℝ) / (1 + β) ^ 2 ≤
            (1 / 486 : ℝ) / (1 + β) ^ 2 - (121 / 120000 : ℝ) / (1 + β) ^ 2 := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right hcoef_cmp h1b_pos.le
      have hsub_mul :
          ((1 / 486 : ℝ) / (1 + β) ^ 2) * cdev2 -
              ((121 / 120000 : ℝ) / (1 + β) ^ 2) * cdev2 =
            ((1 / 486 : ℝ) / (1 + β) ^ 2 - (121 / 120000 : ℝ) / (1 + β) ^ 2) * cdev2 := by ring
      rw [hsub_mul]
      exact mul_le_mul_of_nonneg_right hdiv_cmp hcdev_nn
    rw [hsum_decomp, mul_add]
    linarith
  · intro β hβ0 hβ10
    have h1b_pos : 0 < (1 + β) ^ 2 := by positivity
    have hden_pos : 0 < (4 + 6 * β) ^ 2 * (3 + 12 * β) ^ 2 := by positivity
    rw [div_lt_div_iff₀ h1b_pos hden_pos]
    nlinarith [sq_nonneg β, sq_nonneg (10 - β)]

/-- **Fused Directed-Deletion Fan-Out & Rational Screen Certificate (`RT-74`)**:
Kernel-certifies the directed deletion fan-out counts (`2 + 8 + 4 + 16 = 30` raw links per targeted
split pin, `2 + 4 = 6` per targeted `Q` face) and exact rational inequalities of
`gear1-fused-entropy-and-directed-deletion.md` (`loss < 184 / 10000`, global clipped slopes
`> 4 / 1000` and `> 122 / 1000`, and single-mark Kotecký–Preiss exponent `> 190` at
`b₀ = 2 × 10¹⁰`, `a = 59 / 100000`). -/
theorem fusionDelete_fourDimBall_and_budget_cert :
    (2 + 4 * 2 + 4 * 1 + 4 * 4 = 30) ∧
      (2 + 2 * 2 = 6) ∧
      (let r : ℝ := 6 / 10000
       let loss : ℝ := 6 * (246 / 100000) + 6 * r + 12 * r ^ 2 + 3 / 100000
       loss < 184 / 10000 ∧
         (94 / 100 : ℝ) * (24 / 1000) - loss > 4 / 1000 ∧
         (94 / 100 : ℝ) * (151 / 1000) - loss > 122 / 1000) ∧
      ((75 / 1000 : ℝ) * 20000000000 * (59 / 100000) ^ 2 / 2 - 48 > 190) := by
  norm_num

end SharpPlaquetteCovarianceAndFusedDeletion

end TruthMines.Core.MeasureTheory.GaugeTheory

