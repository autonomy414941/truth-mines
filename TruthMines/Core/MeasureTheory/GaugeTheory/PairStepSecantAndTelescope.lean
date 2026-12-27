module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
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

end TruthMines.Core.MeasureTheory.GaugeTheory
