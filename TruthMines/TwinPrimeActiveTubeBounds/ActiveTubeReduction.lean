import TruthMines.TwinPrimeActiveTubeBounds.Defs
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fin.SuccPred

/-!
# Exact `(k - 1)`-Dimensional Active-Tube Reduction and Collatz-Wielandt Simplex Bounds

This module develops the exact variational reduction and dual Collatz-Wielandt machinery for both
the standard Maynard-Tao simplex functional `M_{k+1}` (`standardMaynardConstant k`) and the
Polymath `ε`-enlarged simplex functional `M_{k+1, ε}` (`enlargedMaynardConstant k eps`):

1. **General Dual Cauchy-Schwarz Upper Bound (`standardMaynardConstant_le_of_dualWeights`)**:
   Formalizes the dual weight bound (Polymath8b Lemma 6.1) on the standard simplex `R_{k+1}` for
   any family of positive continuous coordinate weights `G_i` and continuous marginal upper bounds
   `M_i`.
2. **Universal Active-Tube Collatz-Wielandt Upper Bound
   (`enlargedMaynardConstant_le_of_collatzWielandt`)**:
   For every dimension `m + 2 ≥ 2`, every `ε ∈ [0, 1)` (with no restriction to `ε ≥ 1 / 3`), and
   every positive symmetric continuous test profile `φ > 0` on `R_{m+1}` satisfying
   `(A_{m+2} φ)(u) ≥ μ · φ(u)` on `R_{m+1}` with `μ * (1 - ε) ≤ 2`, clipping monotonicity yields
   `M_{m+2, ε} ≤ 2 - μ (1 - ε)`.
3. **Exact Active-Tube `(m + 1)`-Dimensional Variational Reduction and Rayleigh Lower Bound
   (`activeTubeLift_numerator_and_denominator_eq`,
   `enlargedMaynardConstant_ge_of_activeTubeRayleigh`)**:
   For every `ε ∈ [1 / 3, 1)` (`δ = 1 - ε ∈ (0, 2 / 3]`), every fiber `0 ≤ u ≤ 1 + ε - ∑ s` over
   `s ∈ δ • R_{m+1}` contains the full cross-tube intervals `0 ≤ u ≤ δ (1 - S_{-k}(s / δ))`, so the
   `(m + 2)`-dimensional functional `M_{m+2, ε}` on `activeTubeLift δ φ` collapses without
   remainder to the `(m + 1)`-dimensional boundary-defect operator `A_{m+2}`, yielding
   `M_{m+2, ε} ≥ 2 - (1 - ε) · ⟨φ, A_{m+2} φ⟩_{L^2(R_{m+1})} / ‖φ‖_{L^2(R_{m+1})}^2` for every
   coordinate-symmetric continuous profile `φ` (including sign-changing ground states).
-/

set_option autoImplicit false

open scoped BigOperators Pointwise
open MeasureTheory

namespace TruthMines.TwinPrimeActiveTubeBounds

/-! ## Section 1: Coordinate symmetry and two-index deletion identities -/

/-- Coordinate-permutation invariance of a function on `ℝ^n`. -/
def IsCoordSymmetric {n : ℕ} (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), φ (x ∘ σ) = φ x

/-- Canonical equivalence `Option (Fin n) ≃ Fin (n + 1)` sending `none ↦ p` and
`some l ↦ p.succAbove l`. -/
def insertIdxEquiv {n : ℕ} (p : Fin (n + 1)) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | none => p
    | some l => p.succAbove l
  invFun := Fin.succAboveCases p none (fun l => some l)
  left_inv o := by
    cases o with
    | none => simp
    | some l => simp
  right_inv r := by
    induction r using p.succAboveCases with
    | x => simp
    | p l => simp

/-- Coordinate permutation sending pivot `p` to pivot `q` and `p.succAbove l` to `q.succAbove l`. -/
def swapInsertPerm {n : ℕ} (p q : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  (insertIdxEquiv p).symm.trans (insertIdxEquiv q)

lemma insertNth_comp_swapInsertPerm {n : ℕ} (p q : Fin (n + 1))
    (u : ℝ) (v : Fin n → ℝ) :
    (q.insertNth u v) ∘ swapInsertPerm p q = p.insertNth u v := by
  ext r
  induction r using p.succAboveCases with
  | x => simp [swapInsertPerm, insertIdxEquiv]
  | p l => simp [swapInsertPerm, insertIdxEquiv]

/-- Deleting coordinate `i.succAbove k` from `i.insertNth u s` yields `deletedCoord k s` with `u`
inserted at relative rank `k.predAbove i`. -/
lemma deletedCoord_succAbove_insertNth {m : ℕ} (i : Fin (m + 2)) (k : Fin (m + 1))
    (u : ℝ) (s : Fin (m + 1) → ℝ) :
    deletedCoord (i.succAbove k) (i.insertNth u s) =
      (k.predAbove i).insertNth u (deletedCoord k s) := by
  let t : Fin (m + 2) → ℝ := i.insertNth u s
  change (i.succAbove k).removeNth t = (k.predAbove i).insertNth u (k.removeNth s)
  have hpivot : ((i.succAbove k).removeNth t) (k.predAbove i) = u := by
    change t ((i.succAbove k).succAbove (k.predAbove i)) = u
    rw [Fin.succAbove_succAbove_predAbove i k]
    dsimp [t]
    exact Fin.insertNth_apply_same (α := fun _ => ℝ) i u s
  have hrest : (k.predAbove i).removeNth ((i.succAbove k).removeNth t) = k.removeNth s := by
    rw [← Fin.removeNth_removeNth_eq_swap t k i]
    dsimp [t]
    rw [Fin.removeNth_insertNth]
  calc (i.succAbove k).removeNth t
      = (k.predAbove i).insertNth (((i.succAbove k).removeNth t) (k.predAbove i))
          ((k.predAbove i).removeNth ((i.succAbove k).removeNth t)) :=
            (Fin.insertNth_self_removeNth (k.predAbove i) ((i.succAbove k).removeNth t)).symm
    _ = (k.predAbove i).insertNth u (k.removeNth s) := by rw [hpivot, hrest]

lemma deletedSum_succAbove_insertNth {m : ℕ} (i : Fin (m + 2)) (k : Fin (m + 1))
    (u : ℝ) (s : Fin (m + 1) → ℝ) :
    deletedSum (i.succAbove k) (i.insertNth u s) = u + deletedSum k s := by
  unfold deletedSum
  rw [deletedCoord_succAbove_insertNth]
  rw [sum_eq_add_deletedSum (k.predAbove i), Fin.insertNth_apply_same, deletedSum_insertNth]

lemma continuous_insertNth_left {n : ℕ} (p : Fin (n + 1)) (v : Fin n → ℝ) :
    Continuous (fun u : ℝ => p.insertNth (α := fun _ => ℝ) u v) :=
  continuous_pi (fun r => by
    induction r using p.succAboveCases with
    | x => simpa using continuous_id'
    | p l => simpa using continuous_const)

lemma insertNth_div_const {n : ℕ} (p : Fin (n + 1)) (u c : ℝ) (v : Fin n → ℝ) :
    (fun r : Fin (n + 1) => p.insertNth (α := fun _ => ℝ) u v r / c) =
      p.insertNth (α := fun _ => ℝ) (u / c) (fun l : Fin n => v l / c) := by
  ext r
  induction r using p.succAboveCases with
  | x => simp
  | p l => simp

lemma coordSymmetric_deletedCoord_succAbove_insertNth_div {m : ℕ}
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hSymm : IsCoordSymmetric φ)
    (i : Fin (m + 2)) (k : Fin (m + 1)) (u delta : ℝ) (s : Fin (m + 1) → ℝ) :
    φ (fun r => deletedCoord (i.succAbove k) (i.insertNth u s) r / delta) =
      φ (k.insertNth (u / delta) (fun l => deletedCoord k s l / delta)) := by
  rw [deletedCoord_succAbove_insertNth, insertNth_div_const]
  rw [← insertNth_comp_swapInsertPerm k (k.predAbove i) (u / delta)
    (fun l => deletedCoord k s l / delta)]
  exact (hSymm (swapInsertPerm k (k.predAbove i)) _).symm

/-! ## Section 2: Compactness, dilation rescaling, Fubini base integrability, and Cauchy-Schwarz -/

lemma isClosed_dilatedSimplex (k : ℕ) (scale : ℝ) :
    IsClosed (dilatedSimplex k scale) := by
  unfold dilatedSimplex
  have hcoord : IsClosed {t : Fin k → ℝ | ∀ i : Fin k, 0 ≤ t i} := by
    have : {t : Fin k → ℝ | ∀ i : Fin k, 0 ≤ t i} =
        ⋂ i : Fin k, {t : Fin k → ℝ | 0 ≤ t i} := by
      ext t; simp
    rw [this]
    exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
  have hsum : IsClosed {t : Fin k → ℝ | ∑ i : Fin k, t i ≤ scale} :=
    isClosed_le (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)) continuous_const
  exact hcoord.inter hsum

lemma isCompact_dilatedSimplex (k : ℕ) {scale : ℝ} (_hscale : 0 ≤ scale) :
    IsCompact (dilatedSimplex k scale) := by
  let box : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) scale)
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset (isClosed_dilatedSimplex k scale) ?_
  intro t ht i _
  refine ⟨ht.1 i, ?_⟩
  calc t i ≤ ∑ j : Fin k, t j :=
        Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
    _ ≤ scale := ht.2

lemma isCompact_standardSimplex (k : ℕ) :
    IsCompact (standardSimplex k) :=
  isCompact_dilatedSimplex k zero_le_one

lemma integrableOn_of_measurable_bounded_on_compact {X : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : IsCompact K) (hKm : MeasurableSet K)
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hbound : ∀ x ∈ K, ‖f x‖ ≤ C) :
    IntegrableOn f K μ := by
  have hconst : IntegrableOn (fun _ : X => (1 : ℝ)) K μ :=
    continuousOn_const.integrableOn_compact hK
  show Integrable _ (μ.restrict K)
  simpa only [mul_one] using
    hconst.bdd_mul hf.aestronglyMeasurable (ae_restrict_of_forall_mem hKm hbound)

lemma smul_dilatedSimplex (k : ℕ) {R : ℝ} (hR : 0 < R) (scale : ℝ) :
    R • dilatedSimplex k scale = dilatedSimplex k (R * scale) := by
  ext x
  simp only [Set.mem_smul_set]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i => mul_nonneg hR.le (hu.1 i), ?_⟩
    change ∑ i : Fin k, R * u i ≤ R * scale
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hu.2 hR.le
  · rintro ⟨hx_nonneg, hx_sum⟩
    refine ⟨fun i => x i / R, ⟨fun i => div_nonneg (hx_nonneg i) hR.le, ?_⟩, ?_⟩
    · rw [← Finset.sum_div]
      exact (div_le_iff₀ hR).mpr (by linarith)
    · ext i
      change R * (x i / R) = x i
      exact mul_div_cancel₀ (x i) hR.ne'

/-- Jacobian rescaling identity on the dilated simplex:
`∫_{R • R_k} G(s / R) ds = R^k ∫_{R_k} G(u) du` for `R > 0`. -/
theorem setIntegral_dilatedSimplex_div_of_pos (k : ℕ) {R : ℝ} (hR : 0 < R)
    (G : (Fin k → ℝ) → ℝ) :
    (∫ s in dilatedSimplex k R, G (fun j => s j / R)) =
      R ^ k * ∫ u in standardSimplex k, G u := by
  have hhaar := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Fin k → ℝ)))
    (fun s : Fin k → ℝ => G (fun j => s j / R)) (standardSimplex k) hR
  have hlhs : (∫ u in standardSimplex k,
      (fun s : Fin k → ℝ => G (fun j => s j / R)) (R • u)) =
      ∫ u in standardSimplex k, G u := by
    refine setIntegral_congr_fun (measurableSet_standardSimplex k) (fun u _ => ?_)
    dsimp only
    congr 1; ext j
    exact mul_div_cancel_left₀ (u j) hR.ne'
  rw [hlhs, Module.finrank_fin_fun, smul_eq_mul] at hhaar
  have hset : R • standardSimplex k = dilatedSimplex k R := by
    unfold standardSimplex
    rw [smul_dilatedSimplex k hR 1, mul_one]
  rw [hset] at hhaar
  have hpow_ne : R ^ k ≠ 0 := pow_ne_zero k hR.ne'
  calc (∫ s in dilatedSimplex k R, G (fun j => s j / R))
      = R ^ k * ((R ^ k)⁻¹ * ∫ s in dilatedSimplex k R, G (fun j => s j / R)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]
    _ = R ^ k * ∫ u in standardSimplex k, G u := by rw [← hhaar]

/-- Weighted `L^2` Cauchy-Schwarz inequality on any measurable set `s` via non-negative quadratic
discriminant: `(∫_s f)^2 ≤ (∫_s g) (∫_s f^2 / g)` for `g > 0` on `s`. -/
lemma sq_setIntegral_le_mul_setIntegral_div {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s)
    {f g : α → ℝ} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hfg : IntegrableOn (fun x => (f x) ^ 2 / g x) s μ)
    (hg_pos : ∀ x ∈ s, 0 < g x) :
    (∫ x in s, f x ∂μ) ^ 2 ≤
      (∫ x in s, g x ∂μ) * (∫ x in s, (f x) ^ 2 / g x ∂μ) := by
  let A : ℝ := ∫ x in s, g x ∂μ
  let B : ℝ := ∫ x in s, f x ∂μ
  let C : ℝ := ∫ x in s, (f x) ^ 2 / g x ∂μ
  have hA_nonneg : 0 ≤ A :=
    setIntegral_nonneg hs (fun x hx => (hg_pos x hx).le)
  have hquad : ∀ r : ℝ, 0 ≤ C - 2 * r * B + r ^ 2 * A := by
    intro r
    have hnonneg : 0 ≤ ∫ x in s, (f x - r * g x) ^ 2 / g x ∂μ :=
      setIntegral_nonneg hs (fun x hx => div_nonneg (sq_nonneg _) (hg_pos x hx).le)
    have hcongr : ∫ x in s, (f x - r * g x) ^ 2 / g x ∂μ =
        ∫ x in s, (((f x) ^ 2 / g x - (2 * r) * f x) + r ^ 2 * g x) ∂μ := by
      refine setIntegral_congr_fun hs (fun x hx => ?_)
      have hg0 : g x ≠ 0 := (hg_pos x hx).ne'
      field_simp [hg0]; ring
    rw [hcongr] at hnonneg
    have hint1 : IntegrableOn (fun x => (f x) ^ 2 / g x - (2 * r) * f x) s μ :=
      hfg.sub (hf.const_mul (2 * r))
    have hint2 : IntegrableOn (fun x => r ^ 2 * g x) s μ :=
      hg.const_mul (r ^ 2)
    rw [integral_add hint1 hint2, integral_sub hfg (hf.const_mul (2 * r)),
      integral_const_mul, integral_const_mul] at hnonneg
    dsimp [A, B, C]
    linarith
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero, add_zero] at hq
      have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp [hBne]
      linarith
    dsimp [A, B] at hA0 hB0
    rw [hB0, ← hA0]; norm_num
  · have hq := hquad (B / A)
    have hmul := mul_le_mul_of_nonneg_left hq hA_pos.le
    rw [mul_zero] at hmul
    have hident : A * (C - 2 * (B / A) * B + (B / A) ^ 2 * A) = A * C - B ^ 2 := by
      field_simp [hA_pos.ne']; ring
    rw [hident] at hmul
    dsimp [A, B, C] at hmul
    linarith

/-- Unweighted `L^2` Cauchy-Schwarz inequality `(∫_s u v)^2 ≤ (∫_s u^2) (∫_s v^2)` valid for
arbitrary (possibly sign-changing) square-integrable functions `u, v`. -/
lemma sq_setIntegral_mul_le_mul_setIntegral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s)
    {u v : α → ℝ} (hu : IntegrableOn (fun x => (u x) ^ 2) s μ)
    (hv : IntegrableOn (fun x => (v x) ^ 2) s μ)
    (huv : IntegrableOn (fun x => u x * v x) s μ) :
    (∫ x in s, u x * v x ∂μ) ^ 2 ≤
      (∫ x in s, (u x) ^ 2 ∂μ) * (∫ x in s, (v x) ^ 2 ∂μ) := by
  let A : ℝ := ∫ x in s, (u x) ^ 2 ∂μ
  let B : ℝ := ∫ x in s, u x * v x ∂μ
  let C : ℝ := ∫ x in s, (v x) ^ 2 ∂μ
  have hA_nonneg : 0 ≤ A := setIntegral_nonneg hs (fun _ _ => sq_nonneg _)
  have hquad : ∀ r : ℝ, 0 ≤ C - 2 * r * B + r ^ 2 * A := by
    intro r
    have hnonneg : 0 ≤ ∫ x in s, (v x - r * u x) ^ 2 ∂μ :=
      setIntegral_nonneg hs (fun _ _ => sq_nonneg _)
    have hcongr : ∫ x in s, (v x - r * u x) ^ 2 ∂μ =
        ∫ x in s, (((v x) ^ 2 - (2 * r) * (u x * v x)) + r ^ 2 * (u x) ^ 2) ∂μ := by
      refine setIntegral_congr_fun hs (fun _ _ => by ring)
    rw [hcongr] at hnonneg
    have hint1 : IntegrableOn (fun x => (v x) ^ 2 - (2 * r) * (u x * v x)) s μ :=
      hv.sub (huv.const_mul (2 * r))
    have hint2 : IntegrableOn (fun x => r ^ 2 * (u x) ^ 2) s μ :=
      hu.const_mul (r ^ 2)
    rw [integral_add hint1 hint2, integral_sub hv (huv.const_mul (2 * r)),
      integral_const_mul, integral_const_mul] at hnonneg
    dsimp [A, B, C]
    linarith
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero, add_zero] at hq
      have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp [hBne]
      linarith
    dsimp [A, B] at hA0 hB0
    rw [hB0, ← hA0]; norm_num
  · have hq := hquad (B / A)
    have hmul := mul_le_mul_of_nonneg_left hq hA_pos.le
    rw [mul_zero] at hmul
    have hident : A * (C - 2 * (B / A) * B + (B / A) ^ 2 * A) = A * C - B ^ 2 := by
      field_simp [hA_pos.ne']; ring
    rw [hident] at hmul
    dsimp [A, B, C] at hmul
    linarith

lemma sq_intervalIntegral_le_mul_intervalIntegral_div {b : ℝ} (hb : 0 ≤ b)
    {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 b)
    (hg : IntervalIntegrable g volume 0 b)
    (hfg : IntervalIntegrable (fun u => (f u) ^ 2 / g u) volume 0 b)
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) b, 0 < g u) :
    (∫ u in (0 : ℝ)..b, f u) ^ 2 ≤
      (∫ u in (0 : ℝ)..b, g u) * (∫ u in (0 : ℝ)..b, (f u) ^ 2 / g u) := by
  rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_of_le hb]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb] at hf hg hfg
  exact sq_setIntegral_le_mul_setIntegral_div measurableSet_Ioc hf hg hfg
    (fun u hu => hg_pos u (Set.Ioc_subset_Icc_self hu))

/-- Fubini extraction on `activeTubeSet scale trunc i`: any `IntegrableOn` function `G` on the tube
has almost-everywhere `IntervalIntegrable` fibers AND an `IntegrableOn` marginal fiber integral over
`dilatedSimplex k trunc`. -/
lemma fubini_fiber_activeTubeSet {k : ℕ}
    {scale trunc : ℝ} (htrunc : trunc ≤ scale) (i : Fin (k + 1))
    {G : (Fin (k + 1) → ℝ) → ℝ}
    (hInt : IntegrableOn G (activeTubeSet scale trunc i) volume) :
    (∀ᵐ s ∂(volume.restrict (dilatedSimplex k trunc)),
      IntervalIntegrable (fun u => G (i.insertNth u s)) volume 0 (scale - ∑ j : Fin k, s j)) ∧
    IntegrableOn (fun s => ∫ u in (0 : ℝ)..(scale - ∑ j : Fin k, s j), G (i.insertNth u s))
      (dilatedSimplex k trunc) volume := by
  let e : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
  let T : Set (ℝ × (Fin k → ℝ)) :=
    {p | p.2 ∈ dilatedSimplex k trunc ∧ p.1 ∈ Set.Icc (0 : ℝ) (scale - ∑ j : Fin k, p.2 j)}
  have hsymm_eq : ∀ p : ℝ × (Fin k → ℝ), e.symm p = i.insertNth p.1 p.2 := fun _ => rfl
  have hpre : e ⁻¹' T = activeTubeSet scale trunc i := by
    ext t
    have hrt : i.insertNth (e t).1 (e t).2 = t := by
      rw [← hsymm_eq (e t), e.symm_apply_apply]
    change (e t ∈ T) ↔ t ∈ activeTubeSet scale trunc i
    conv_rhs => rw [← hrt]
    exact (insertNth_mem_activeTubeSet_iff scale trunc htrunc i (e t).1 (e t).2).symm
  have hG_comp : ((fun p : ℝ × (Fin k → ℝ) => G (e.symm p)) ∘ e) = G := by
    funext t; simp [Function.comp]
  have hT_meas : MeasurableSet T := by
    have hbase : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.2 ∈ dilatedSimplex k trunc} :=
      (measurableSet_dilatedSimplex k trunc).preimage measurable_snd
    have hlo : MeasurableSet {p : ℝ × (Fin k → ℝ) | (0 : ℝ) ≤ p.1} :=
      measurableSet_le measurable_const measurable_fst
    have hhi : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.1 ≤ scale - ∑ j : Fin k, p.2 j} :=
      measurableSet_le measurable_fst
        (measurable_const.sub (Finset.measurable_sum Finset.univ
          (fun j _ => (measurable_pi_apply j).comp measurable_snd)))
    have hTeq : T = {p : ℝ × (Fin k → ℝ) | p.2 ∈ dilatedSimplex k trunc} ∩
        ({p : ℝ × (Fin k → ℝ) | (0 : ℝ) ≤ p.1} ∩
          {p : ℝ × (Fin k → ℝ) | p.1 ≤ scale - ∑ j : Fin k, p.2 j}) := by
      ext p; simp [T, Set.Icc]
    rw [hTeq]
    exact hbase.inter (hlo.inter hhi)
  have hIntT : IntegrableOn (fun p : ℝ × (Fin k → ℝ) => G (e.symm p)) T volume := by
    rw [← hpre, ← hG_comp] at hInt
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp hInt
  have hInd : Integrable (T.indicator (fun p : ℝ × (Fin k → ℝ) => G (e.symm p)))
      (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using (integrable_indicator_iff hT_meas).mpr hIntT
  constructor
  · have hae_all := hInd.prod_left_ae
    rw [ae_restrict_iff' (measurableSet_dilatedSimplex k trunc)]
    filter_upwards [hae_all] with s hs_int hs
    have hb : 0 ≤ scale - ∑ j : Fin k, s j := by have := hs.2; linarith
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    have hIcc_eq : (Set.Icc (0 : ℝ) (scale - ∑ j : Fin k, s j)).indicator
        (fun u => G (i.insertNth u s)) =
        fun u => T.indicator (fun p => G (e.symm p)) (u, s) := by
      ext u
      by_cases hu : u ∈ Set.Icc (0 : ℝ) (scale - ∑ j : Fin k, s j)
      · have hm : (u, s) ∈ T := ⟨hs, hu⟩
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hm, hsymm_eq]
      · have hm : (u, s) ∉ T := fun h => hu h.2
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hm]
    have hIntIcc : IntegrableOn (fun u => G (i.insertNth u s))
        (Set.Icc (0 : ℝ) (scale - ∑ j : Fin k, s j)) volume := by
      rw [← integrable_indicator_iff measurableSet_Icc, hIcc_eq]
      exact hs_int
    exact hIntIcc.mono_set Set.Ioc_subset_Icc_self
  · have hbase_all := hInd.integral_prod_right
    refine (hbase_all.integrableOn).congr_fun ?_ (measurableSet_dilatedSimplex k trunc)
    intro s hs
    dsimp only
    have hb : (0 : ℝ) ≤ scale - ∑ j : Fin k, s j := by have := hs.2; linarith
    rw [intervalIntegral.integral_of_le hb, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    dsimp only
    by_cases hu : u ∈ Set.Icc (0 : ℝ) (scale - ∑ j : Fin k, s j)
    · have hm : (u, s) ∈ T := ⟨hs, hu⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hu, hsymm_eq]
    · have hm : (u, s) ∉ T := fun h => hu h.2
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hu]

/-- Non-emptiness of admissible simplex test functions on `scale • R_{k+1}` for `scale > 0`. -/
lemma exists_admissibleSimplexTest (k : ℕ) {scale : ℝ} (hscale : 0 < scale) :
    ∃ F : (Fin (k + 1) → ℝ) → ℝ, IsAdmissibleSimplexTest (k + 1) scale F := by
  refine ⟨fun _ => (1 : ℝ), ?_⟩
  have hK := isCompact_dilatedSimplex (k + 1) hscale.le
  refine ⟨continuousOn_const.integrableOn_compact hK,
    continuousOn_const.integrableOn_compact hK, ?_⟩
  unfold simplexEnergy
  let c : ℝ := scale / ((k : ℝ) + 1)
  have hc_pos : 0 < c := div_pos hscale (by positivity)
  let box : Set (Fin (k + 1) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) c)
  have hbox_sub : box ⊆ dilatedSimplex (k + 1) scale := by
    intro t ht
    refine ⟨fun i => (ht i trivial).1, ?_⟩
    calc ∑ i : Fin (k + 1), t i
        ≤ ∑ _i : Fin (k + 1), c := Finset.sum_le_sum (fun i _ => (ht i trivial).2)
      _ = ((k : ℝ) + 1) * c := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = scale := mul_div_cancel₀ scale (by positivity)
  have hvol_box : volume box = (ENNReal.ofReal c) ^ (k + 1) := by
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Icc]
  have hbox_pos : 0 < ∫ _t in box, (1 : ℝ) ^ 2 := by
    simp only [one_pow, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, hvol_box]
    have hne0 : (ENNReal.ofReal c) ^ (k + 1) ≠ 0 :=
      pow_ne_zero (k + 1) ((ENNReal.ofReal_pos.mpr hc_pos).ne')
    have hne_top : (ENNReal.ofReal c) ^ (k + 1) ≠ ⊤ :=
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.toReal_pos hne0 hne_top
  refine lt_of_lt_of_le hbox_pos ?_
  exact setIntegral_mono_set (continuousOn_const.integrableOn_compact hK)
    (Filter.Eventually.of_forall (fun _ => by positivity))
    (Filter.Eventually.of_forall hbox_sub)

/-! ## Section 3: Polymath8b Lemma 6.1 Dual Cauchy-Schwarz Bound on `R_{k+1}` -/

/-- **General Dual Cauchy-Schwarz Upper Bound on `M_{k+1}` (Polymath8b Lemma 6.1)**:
Given strictly positive continuous coordinate weights `G : Fin (k + 1) → (Fin (k + 1) → ℝ) → ℝ`
on `R_{k+1}` and continuous marginal upper bounds `M : Fin (k + 1) → (Fin k → ℝ) → ℝ` on `R_k`
satisfying `∫_0^{1 - ∑ s} G_i(insertNth i u s) du ≤ M_i(s)` on `R_k` and
`∑_{i=1}^{k+1} M_i(t_{-i}) / G_i(t) ≤ B` on `R_{k+1}`, every admissible test function `F`
satisfies `(∑_i J_i(F)) / I(F) ≤ B`, hence `M_{k+1} ≤ B`. -/
theorem standardMaynardConstant_le_of_dualWeights {k : ℕ} {B : ℝ}
    (G : Fin (k + 1) → (Fin (k + 1) → ℝ) → ℝ)
    (M : Fin (k + 1) → (Fin k → ℝ) → ℝ)
    (hG_cont : ∀ i : Fin (k + 1), ContinuousOn (G i) (standardSimplex (k + 1)))
    (hG_pos : ∀ i : Fin (k + 1), ∀ t ∈ standardSimplex (k + 1), 0 < G i t)
    (hM_cont : ∀ i : Fin (k + 1), ContinuousOn (M i) (standardSimplex k))
    (hM_fiber : ∀ i : Fin (k + 1), ∀ s ∈ standardSimplex k,
      marginalFiberIntegral 1 i (G i) s ≤ M i s)
    (hpointwise : ∀ t ∈ standardSimplex (k + 1),
      ∑ i : Fin (k + 1), M i (deletedCoord i t) / G i t ≤ B) :
    standardMaynardConstant k ≤ B := by
  rcases exists_admissibleSimplexTest k zero_lt_one with ⟨F₀, hF₀⟩
  unfold standardMaynardConstant
  refine csSup_le ⟨_, ⟨F₀, hF₀, rfl⟩⟩ ?_
  rintro r ⟨F, ⟨hF2, hF1, hFpos⟩, rfl⟩
  unfold standardSimplexEnergy
  rw [div_le_iff₀ hFpos]
  unfold totalStandardMarginalEnergy totalTruncatedMarginalEnergy truncatedMarginalEnergy
    simplexEnergy
  simp only [sub_zero, add_zero]
  have hK1 := isCompact_standardSimplex (k + 1)
  have hdel_maps : ∀ (i : Fin (k + 1)) {t : Fin (k + 1) → ℝ},
      t ∈ standardSimplex (k + 1) → deletedCoord i t ∈ standardSimplex k := by
    intro i t ht
    refine ⟨fun j => ht.1 (i.succAbove j), ?_⟩
    have hsum := ht.2
    have hti := ht.1 i
    rw [sum_eq_add_deletedSum i t] at hsum
    unfold deletedSum at hsum
    linarith
  have hMG_int : ∀ i : Fin (k + 1),
      IntegrableOn (fun t => (M i (deletedCoord i t) / G i t) * (F t) ^ 2)
        (dilatedSimplex (k + 1) 1) volume := by
    intro i
    have hdel_cont : Continuous (deletedCoord i) :=
      continuous_pi (fun j => continuous_apply (i.succAbove j))
    have hMc : ContinuousOn (fun t => M i (deletedCoord i t)) (dilatedSimplex (k + 1) 1) :=
      (hM_cont i).comp hdel_cont.continuousOn (fun t ht => hdel_maps i ht)
    have hM_comp_cont : ContinuousOn (fun t => M i (deletedCoord i t) / G i t)
        (dilatedSimplex (k + 1) 1) :=
      hMc.div (hG_cont i) (fun t ht => (hG_pos i t ht).ne')
    exact hF2.continuousOn_mul hM_comp_cont hK1
  have hterm_le : ∀ i : Fin (k + 1),
      (∫ s in dilatedSimplex k 1, (marginalFiberIntegral 1 i F s) ^ 2) ≤
        ∫ t in dilatedSimplex (k + 1) 1,
          (M i (deletedCoord i t) / G i t) * (F t) ^ 2 := by
    intro i
    have htube_eq : activeTubeSet 1 1 i = dilatedSimplex (k + 1) 1 := by
      ext t
      simp only [activeTubeSet, Set.mem_sep_iff, and_iff_left_iff_imp]
      exact fun ht => (hdel_maps i ht).2
    have hG_inv_cont : ContinuousOn (fun t => (G i t)⁻¹) (dilatedSimplex (k + 1) 1) :=
      (hG_cont i).inv₀ (fun t ht => (hG_pos i t ht).ne')
    have hF2_div_int : IntegrableOn (fun t => (F t) ^ 2 / G i t)
        (dilatedSimplex (k + 1) 1) volume := by
      have : (fun t => (F t) ^ 2 / G i t) = fun t => (G i t)⁻¹ * (F t) ^ 2 := by
        ext t; ring
      rw [this]
      exact hF2.continuousOn_mul hG_inv_cont hK1
    rw [setIntegral_dilatedSimplex_eq_iterated 1 i _ (hMG_int i)]
    have hF_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i (G := F)
      (by rwa [htube_eq])
    have hFG_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i
      (G := fun t => (F t) ^ 2 / G i t) (by rwa [htube_eq])
    have hMG_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i
      (G := fun t => (M i (deletedCoord i t) / G i t) * (F t) ^ 2) (by rw [htube_eq]; exact hMG_int i)
    have hae_bound : ∀ᵐ s ∂(volume.restrict (dilatedSimplex k 1)),
        (marginalFiberIntegral 1 i F s) ^ 2 ≤
          ∫ u in (0 : ℝ)..(1 - ∑ j : Fin k, s j),
            (M i (deletedCoord i (i.insertNth u s)) / G i (i.insertNth u s)) *
              (F (i.insertNth u s)) ^ 2 := by
      have hae_F := hF_fub.1
      have hae_FG := hFG_fub.1
      rw [ae_restrict_iff' (measurableSet_dilatedSimplex k 1)] at hae_F hae_FG ⊢
      filter_upwards [hae_F, hae_FG] with s hFi hFGi hs
      have hb : 0 ≤ 1 - ∑ j : Fin k, s j := by have := hs.2; linarith
      have hins_cont : Continuous (fun u : ℝ => i.insertNth (α := fun _ => ℝ) u s) :=
        continuous_insertNth_left i s
      have hGi_cont : ContinuousOn (fun u => G i (i.insertNth u s))
          (Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, s j)) :=
        (hG_cont i).comp hins_cont.continuousOn (fun u hu => by
          unfold standardSimplex
          rw [insertNth_mem_dilatedSimplex_iff]
          exact ⟨⟨hu.1, hs.1⟩, by linarith [hu.2]⟩)
      have hGi_int : IntervalIntegrable (fun u => G i (i.insertNth u s))
          volume 0 (1 - ∑ j : Fin k, s j) :=
        hGi_cont.intervalIntegrable_of_Icc hb
      have hGi_pos : ∀ u ∈ Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, s j),
          0 < G i (i.insertNth u s) := fun u hu =>
        hG_pos i _ (by
          unfold standardSimplex
          rw [insertNth_mem_dilatedSimplex_iff]
          exact ⟨⟨hu.1, hs.1⟩, by linarith [hu.2]⟩)
      have hcs := sq_intervalIntegral_le_mul_intervalIntegral_div hb (hFi hs) hGi_int (hFGi hs) hGi_pos
      have hD_nonneg : 0 ≤ ∫ u in (0 : ℝ)..(1 - ∑ j : Fin k, s j),
          (F (i.insertNth u s)) ^ 2 / G i (i.insertNth u s) :=
        intervalIntegral.integral_nonneg hb (fun u hu =>
          div_nonneg (sq_nonneg _) (hGi_pos u hu).le)
      have hle_M := mul_le_mul_of_nonneg_right (hM_fiber i s hs) hD_nonneg
      have hrw : M i s * (∫ u in (0 : ℝ)..(1 - ∑ j : Fin k, s j),
            (F (i.insertNth u s)) ^ 2 / G i (i.insertNth u s)) =
          ∫ u in (0 : ℝ)..(1 - ∑ j : Fin k, s j),
            (M i (deletedCoord i (i.insertNth u s)) / G i (i.insertNth u s)) *
              (F (i.insertNth u s)) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun u _ => ?_)
        rw [deletedCoord_insertNth]; ring
      unfold marginalFiberIntegral at hle_M ⊢
      linarith
    have hF_sq_meas : AEStronglyMeasurable (fun s => (marginalFiberIntegral 1 i F s) ^ 2)
        (volume.restrict (dilatedSimplex k 1)) :=
      (continuous_pow 2).comp_aestronglyMeasurable hF_fub.2.aestronglyMeasurable
    have hF_sq_int : IntegrableOn (fun s => (marginalFiberIntegral 1 i F s) ^ 2)
        (dilatedSimplex k 1) volume := by
      refine Integrable.mono' hMG_fub.2 hF_sq_meas ?_
      filter_upwards [hae_bound] with s hs_le
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hs_le
    exact integral_mono_ae hF_sq_int hMG_fub.2 hae_bound
  calc ∑ i : Fin (k + 1), ∫ s in dilatedSimplex k 1, (marginalFiberIntegral 1 i F s) ^ 2
      ≤ ∑ i : Fin (k + 1), ∫ t in dilatedSimplex (k + 1) 1,
          (M i (deletedCoord i t) / G i t) * (F t) ^ 2 :=
        Finset.sum_le_sum (fun i _ => hterm_le i)
    _ = ∫ t in dilatedSimplex (k + 1) 1,
          ∑ i : Fin (k + 1), (M i (deletedCoord i t) / G i t) * (F t) ^ 2 := by
        rw [← integral_finsetSum]
        exact fun i _ => hMG_int i
    _ ≤ ∫ t in dilatedSimplex (k + 1) 1, B * (F t) ^ 2 := by
        refine setIntegral_mono_on
          (integrable_finsetSum Finset.univ (fun i _ => hMG_int i))
          (hF2.const_mul B)
          (measurableSet_dilatedSimplex (k + 1) 1) (fun t ht => ?_)
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hpointwise t ht) (sq_nonneg _)
    _ = B * ∫ t in dilatedSimplex (k + 1) 1, (F t) ^ 2 := integral_const_mul B _

/-! ## Section 4: Active-tube fiber identities and universal Collatz-Wielandt upper bound -/

/-- Unclipped sum of active-tube terms `∑_{j=1}^{m+2} activeTubeTerm δ φ j t`. -/
noncomputable def activeTubeSum {m : ℕ} (delta : ℝ)
    (φ : (Fin (m + 1) → ℝ) → ℝ) (t : Fin (m + 2) → ℝ) : ℝ :=
  ∑ j : Fin (m + 2), activeTubeTerm delta φ j t

lemma measurable_activeTubeTerm {m : ℕ} (delta : ℝ)
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ : Continuous φ) (j : Fin (m + 2)) :
    Measurable (activeTubeTerm delta φ j) := by
  unfold activeTubeTerm
  have hcond : MeasurableSet {t : Fin (m + 2) → ℝ | deletedSum j t ≤ delta} :=
    measurableSet_le
      (Finset.measurable_sum Finset.univ (fun r _ => measurable_pi_apply (j.succAbove r)))
      measurable_const
  have hval : Measurable (fun t : Fin (m + 2) → ℝ => φ (fun r => deletedCoord j t r / delta)) := by
    dsimp only [deletedCoord, Fin.removeNth]
    simp_rw [div_eq_mul_inv]
    have hpi : Continuous (fun t : Fin (m + 2) → ℝ => fun r : Fin (m + 1) => t (j.succAbove r) * delta⁻¹) :=
      continuous_pi (fun r => (continuous_apply (j.succAbove r)).mul continuous_const)
    exact (hφ.comp hpi).measurable
  exact Measurable.ite hcond hval measurable_const

lemma measurable_activeTubeSum {m : ℕ} (delta : ℝ)
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ : Continuous φ) :
    Measurable (activeTubeSum delta φ) :=
  Finset.measurable_sum Finset.univ (fun j _ => measurable_activeTubeTerm delta hφ j)

lemma measurable_activeTubeLift {m : ℕ} (delta : ℝ)
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ : Continuous φ) :
    Measurable (activeTubeLift delta φ) :=
  (measurable_activeTubeSum delta hφ).indicator (measurableSet_dilatedSimplex (m + 2) (2 - delta))

/-- Clipped step-function 1D integral:
for `0 < δ`, `0 ≤ c`, `0 ≤ b`, and continuous `g`,
- if `δ * c ≤ b`, then `∫_0^b (if u ≤ δ * c then g(u / δ) else 0) du = δ * ∫_0^c g(w) dw`;
- if `g ≥ 0` on `[0, c]`, then for all `b ≥ 0`,
  `∫_0^b (if u ≤ δ * c then g(u / δ) else 0) du ≤ δ * ∫_0^c g(w) dw`. -/
lemma intervalIntegral_ite_le_rescaled_eq {delta c b : ℝ}
    (hdelta : 0 < delta) (hc : 0 ≤ c) (_hb : 0 ≤ b) (hac_le : delta * c ≤ b)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ u in (0 : ℝ)..b, (if u ≤ delta * c then g (u / delta) else 0)) =
      delta * ∫ w in (0 : ℝ)..c, g w := by
  let a : ℝ := delta * c
  have ha : 0 ≤ a := mul_nonneg hdelta.le hc
  let f : ℝ → ℝ := fun u => if u ≤ a then g (u / delta) else 0
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Iic
      ((hg.comp (continuous_id.div_const delta)).measurable) measurable_const
  have hf_int : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → IntervalIntegrable f volume x y := by
    intro x y hx hxy
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    rcases isCompact_Icc.exists_bound_of_continuousOn
      ((hg.comp (continuous_id.div_const delta)).continuousOn (s := Set.Icc x y)) with ⟨M, hM⟩
    refine (integrableOn_of_measurable_bounded_on_compact isCompact_Icc measurableSet_Icc
      hf_meas (C := max M 0) ?_).mono_set Set.Ioc_subset_Icc_self
    intro u hu
    dsimp [f]
    split_ifs
    · exact (hM u hu).trans (le_max_left M 0)
    · simp [le_max_right M 0]
  change (∫ u in (0 : ℝ)..b, f u) = delta * ∫ w in (0 : ℝ)..c, g w
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf_int le_rfl ha) (hf_int ha hac_le)]
  have hleft : (∫ u in (0 : ℝ)..a, f u) = ∫ u in (0 : ℝ)..a, g (u / delta) := by
    rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    dsimp [f]
    exact ite_eq_left_of_eq_true _ _ (eq_true hu.2)
  have hright : (∫ u in a..b, f u) = 0 := by
    rw [intervalIntegral.integral_of_le hac_le]
    have hzero : ∀ u ∈ Set.Ioc a b, f u = 0 := by
      intro u hu
      dsimp [f]
      exact ite_eq_right_of_eq_false _ _ (eq_false (not_le_of_gt hu.1))
    rw [setIntegral_congr_fun measurableSet_Ioc hzero]; simp
  rw [hleft, hright, add_zero]
  rw [intervalIntegral.integral_comp_div (f := g) hdelta.ne']
  dsimp [a]
  rw [zero_div, mul_div_cancel_left₀ c hdelta.ne']

lemma intervalIntegral_ite_le_rescaled_le {delta c b : ℝ}
    (hdelta : 0 < delta) (hc : 0 ≤ c) (hb : 0 ≤ b)
    {g : ℝ → ℝ} (hg : Continuous g) (hg_nonneg : ∀ w ∈ Set.Icc (0 : ℝ) c, 0 ≤ g w) :
    (∫ u in (0 : ℝ)..b, (if u ≤ delta * c then g (u / delta) else 0)) ≤
      delta * ∫ w in (0 : ℝ)..c, g w := by
  by_cases hac : delta * c ≤ b
  · exact (intervalIntegral_ite_le_rescaled_eq hdelta hc hb hac hg).le
  · push Not at hac
    let a : ℝ := delta * c
    have ha : 0 ≤ a := mul_nonneg hdelta.le hc
    have hlhs : (∫ u in (0 : ℝ)..b, (if u ≤ a then g (u / delta) else 0)) =
        ∫ u in (0 : ℝ)..b, g (u / delta) := by
      rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb]
      refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
      have hua : u ≤ a := hu.2.trans hac.le
      exact ite_eq_left_of_eq_true _ _ (eq_true hua)
    change (∫ u in (0 : ℝ)..b, (if u ≤ a then g (u / delta) else 0)) ≤ _
    rw [hlhs]
    have hgd : Continuous (fun u : ℝ => g (u / delta)) :=
      hg.comp (continuous_id.div_const delta)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hgd.intervalIntegrable (μ := volume) 0 b) (hgd.intervalIntegrable (μ := volume) b a)
    have htail_nonneg : 0 ≤ ∫ u in b..a, g (u / delta) := by
      refine intervalIntegral.integral_nonneg hac.le (fun u hu => ?_)
      refine hg_nonneg (u / delta) ⟨div_nonneg (hb.trans hu.1) hdelta.le, ?_⟩
      exact (div_le_iff₀ hdelta).mpr (by simpa [a, mul_comm] using hu.2)
    have hfull : (∫ u in (0 : ℝ)..a, g (u / delta)) =
        delta * ∫ w in (0 : ℝ)..c, g w := by
      rw [intervalIntegral.integral_comp_div (f := g) hdelta.ne']
      dsimp [a]
      rw [zero_div, mul_div_cancel_left₀ c hdelta.ne']
    linarith

/-- Exact active-tube marginal fiber formula when `δ ≤ 2 / 3` (`1 / 3 ≤ ε < 1`):
for every `s ∈ δ • R_{m+1}` and `i : Fin (m + 2)`,
`∫_0^{2 - δ - ∑ s} activeTubeLift δ φ (insertNth i u s) du = 2 φ(s/δ) - δ (A_{m+2} φ)(s/δ)`. -/
lemma activeTubeLift_fiber_integral_eq {m : ℕ} {delta : ℝ}
    (hdelta_pos : 0 < delta) (hdelta_hi : delta ≤ 2 / 3)
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ_cont : Continuous φ) (hφ_symm : IsCoordSymmetric φ)
    (i : Fin (m + 2)) {s : Fin (m + 1) → ℝ} (hs : s ∈ dilatedSimplex (m + 1) delta) :
    marginalFiberIntegral (2 - delta) i (activeTubeLift delta φ) s =
      2 * φ (fun r => s r / delta) -
        delta * boundaryDefectOp φ (fun r => s r / delta) := by
  let v : Fin (m + 1) → ℝ := fun r => s r / delta
  have hv : v ∈ standardSimplex (m + 1) := by
    refine ⟨fun r => div_nonneg (hs.1 r) hdelta_pos.le, ?_⟩
    dsimp [v]
    rw [← Finset.sum_div]
    exact (div_le_iff₀ hdelta_pos).mpr (by linarith [hs.2])
  let b : ℝ := 2 - delta - ∑ r : Fin (m + 1), s r
  have hb_eq : b = 2 - delta - delta * ∑ r : Fin (m + 1), v r := by
    dsimp [b, v]
    rw [← Finset.sum_div, mul_div_cancel₀ _ hdelta_pos.ne']
  have hb_nonneg : 0 ≤ b := by
    have := hs.2; dsimp [b]; linarith
  -- On `[0, b]`, `i.insertNth u s ∈ dilatedSimplex (m + 2) (2 - delta)`, so indicator = 1.
  unfold marginalFiberIntegral
  change (∫ u in (0 : ℝ)..b, activeTubeLift delta φ (i.insertNth u s)) =
    2 * φ v - delta * boundaryDefectOp φ v
  have hind_eq : (∫ u in (0 : ℝ)..b, activeTubeLift delta φ (i.insertNth u s)) =
      ∫ u in (0 : ℝ)..b, ∑ j : Fin (m + 2), activeTubeTerm delta φ j (i.insertNth u s) := by
    rw [intervalIntegral.integral_of_le hb_nonneg, intervalIntegral.integral_of_le hb_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    have hmem : i.insertNth u s ∈ dilatedSimplex (m + 2) (2 - delta) := by
      rw [insertNth_mem_dilatedSimplex_iff]
      exact ⟨⟨hu.1.le, hs.1⟩, by dsimp [b] at hu; linarith [hu.2]⟩
    unfold activeTubeLift
    exact Set.indicator_of_mem hmem _
  rw [hind_eq]
  have hterm_int : ∀ j : Fin (m + 2),
      IntervalIntegrable (fun u => activeTubeTerm delta φ j (i.insertNth u s)) volume 0 b := by
    intro j
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb_nonneg]
    have hins_cont : Continuous (fun u : ℝ => i.insertNth (α := fun _ => ℝ) u s) :=
      continuous_insertNth_left i s
    have hmeas : Measurable (fun u : ℝ => activeTubeTerm delta φ j (i.insertNth u s)) :=
      (measurable_activeTubeTerm delta hφ_cont j).comp hins_cont.measurable
    have hval_cont : Continuous (fun u : ℝ =>
        φ (fun r => deletedCoord j (i.insertNth u s) r / delta)) :=
      hφ_cont.comp (continuous_pi (fun r =>
        ((continuous_apply (j.succAbove r)).comp hins_cont).div_const delta))
    rcases isCompact_Icc.exists_bound_of_continuousOn
      (hval_cont.continuousOn (s := Set.Icc 0 b)) with ⟨M, hM⟩
    refine (integrableOn_of_measurable_bounded_on_compact isCompact_Icc measurableSet_Icc
      hmeas (C := max M 0) ?_).mono_set Set.Ioc_subset_Icc_self
    intro u hu
    dsimp [activeTubeTerm]
    split_ifs
    · exact (hM u hu).trans (le_max_left M 0)
    · simp [le_max_right M 0]
  rw [intervalIntegral.integral_finsetSum (fun j _ => hterm_int j)]
  rw [Fin.sum_univ_succAbove _ i]
  -- `j = i` term: constant `φ v` along `[0, b]`.
  have hself : (∫ u in (0 : ℝ)..b, activeTubeTerm delta φ i (i.insertNth u s)) = b * φ v := by
    have hcongr : ∀ u : ℝ, activeTubeTerm delta φ i (i.insertNth u s) = φ v := by
      intro u
      unfold activeTubeTerm
      rw [deletedSum_insertNth, deletedCoord_insertNth]
      exact ite_eq_left_of_eq_true _ _ (eq_true hs.2)
    simp_rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  -- `j = i.succAbove k` terms: exact unclipped cross-tube integrals since `δ ≤ 2 / 3`.
  have hother : ∀ k : Fin (m + 1),
      (∫ u in (0 : ℝ)..b, activeTubeTerm delta φ (i.succAbove k) (i.insertNth u s)) =
        delta * marginalFiberIntegral 1 k φ (deletedCoord k v) := by
    intro k
    let c : ℝ := 1 - deletedSum k v
    have hvk_nonneg : 0 ≤ v k := hv.1 k
    have hsum_v : ∑ r : Fin (m + 1), v r = v k + deletedSum k v :=
      sum_eq_add_deletedSum k v
    have hc_nonneg : 0 ≤ c := by
      have := hv.2; dsimp [c]; linarith
    have hac_le : delta * c ≤ b := by
      have hvk_le1 : v k ≤ 1 := by
        have hdel_nonneg : 0 ≤ deletedSum k v :=
          Finset.sum_nonneg (fun l _ => hv.1 (k.succAbove l))
        linarith [hv.2]
      rw [hb_eq, hsum_v]
      dsimp [c]
      nlinarith
    have hdel_s : deletedSum k s = delta * deletedSum k v := by
      unfold deletedSum deletedCoord
      dsimp [v]
      simp_rw [Fin.removeNth_apply]
      rw [← Finset.sum_div, mul_div_cancel₀ _ hdelta_pos.ne']
    have hdel_coord : (fun l => deletedCoord k s l / delta) = deletedCoord k v := rfl
    have hfun_eq : (fun u : ℝ => activeTubeTerm delta φ (i.succAbove k) (i.insertNth u s)) =
        fun u : ℝ => if u ≤ delta * c then
          φ (k.insertNth (u / delta) (deletedCoord k v)) else 0 := by
      ext u
      unfold activeTubeTerm
      rw [deletedSum_succAbove_insertNth, hdel_s,
        coordSymmetric_deletedCoord_succAbove_insertNth_div hφ_symm, hdel_coord]
      have hiff : (u + delta * deletedSum k v ≤ delta) ↔ (u ≤ delta * c) := by
        dsimp [c]; constructor <;> intro h <;> linarith
      by_cases hu : u ≤ delta * c
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hu)),
          ite_eq_left_of_eq_true _ _ (eq_true hu)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hu (hiff.mp h))),
          ite_eq_right_of_eq_false _ _ (eq_false hu)]
    have hg_cont : Continuous (fun w : ℝ => φ (k.insertNth w (deletedCoord k v))) :=
      hφ_cont.comp (continuous_insertNth_left k (deletedCoord k v))
    rw [hfun_eq, intervalIntegral_ite_le_rescaled_eq hdelta_pos hc_nonneg hb_nonneg hac_le hg_cont]
    unfold marginalFiberIntegral deletedSum at *
    rfl
  rw [hself]
  simp_rw [hother, ← Finset.mul_sum]
  rw [hb_eq]
  unfold boundaryDefectOp maynardSimplexOp
  ring

/-- Universal clipped active-tube fiber inequality for **all** `0 < δ ≤ 1` (`0 ≤ ε < 1`) whenever
`φ ≥ 0` on `R_{m+1}`:
`∫_0^{2 - δ - ∑ s} activeTubeSum δ φ (insertNth i u s) du ≤ 2 φ(s/δ) - δ (A_{m+2} φ)(s/δ)`. -/
lemma activeTubeSum_fiber_integral_le {m : ℕ} {delta : ℝ}
    (hdelta_pos : 0 < delta) (hdelta_le1 : delta ≤ 1)
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ_cont : Continuous φ) (hφ_symm : IsCoordSymmetric φ)
    (hφ_nonneg : ∀ u ∈ standardSimplex (m + 1), 0 ≤ φ u)
    (i : Fin (m + 2)) {s : Fin (m + 1) → ℝ} (hs : s ∈ dilatedSimplex (m + 1) delta) :
    (∫ u in (0 : ℝ)..(2 - delta - ∑ r : Fin (m + 1), s r),
      activeTubeSum delta φ (i.insertNth u s)) ≤
      2 * φ (fun r => s r / delta) -
        delta * boundaryDefectOp φ (fun r => s r / delta) := by
  let v : Fin (m + 1) → ℝ := fun r => s r / delta
  have hv : v ∈ standardSimplex (m + 1) := by
    refine ⟨fun r => div_nonneg (hs.1 r) hdelta_pos.le, ?_⟩
    dsimp [v]
    rw [← Finset.sum_div]
    exact (div_le_iff₀ hdelta_pos).mpr (by linarith [hs.2])
  let b : ℝ := 2 - delta - ∑ r : Fin (m + 1), s r
  have hb_eq : b = 2 - delta - delta * ∑ r : Fin (m + 1), v r := by
    dsimp [b, v]
    rw [← Finset.sum_div, mul_div_cancel₀ _ hdelta_pos.ne']
  have hb_nonneg : 0 ≤ b := by
    have := hs.2; dsimp [b]; linarith
  change (∫ u in (0 : ℝ)..b, ∑ j : Fin (m + 2), activeTubeTerm delta φ j (i.insertNth u s)) ≤
    2 * φ v - delta * boundaryDefectOp φ v
  have hterm_int : ∀ j : Fin (m + 2),
      IntervalIntegrable (fun u => activeTubeTerm delta φ j (i.insertNth u s)) volume 0 b := by
    intro j
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb_nonneg]
    have hins_cont : Continuous (fun u : ℝ => i.insertNth (α := fun _ => ℝ) u s) :=
      continuous_insertNth_left i s
    have hmeas : Measurable (fun u : ℝ => activeTubeTerm delta φ j (i.insertNth u s)) :=
      (measurable_activeTubeTerm delta hφ_cont j).comp hins_cont.measurable
    have hval_cont : Continuous (fun u : ℝ =>
        φ (fun r => deletedCoord j (i.insertNth u s) r / delta)) :=
      hφ_cont.comp (continuous_pi (fun r =>
        ((continuous_apply (j.succAbove r)).comp hins_cont).div_const delta))
    rcases isCompact_Icc.exists_bound_of_continuousOn
      (hval_cont.continuousOn (s := Set.Icc 0 b)) with ⟨M, hM⟩
    refine (integrableOn_of_measurable_bounded_on_compact isCompact_Icc measurableSet_Icc
      hmeas (C := max M 0) ?_).mono_set Set.Ioc_subset_Icc_self
    intro u hu
    dsimp [activeTubeTerm]
    split_ifs
    · exact (hM u hu).trans (le_max_left M 0)
    · simp [le_max_right M 0]
  rw [intervalIntegral.integral_finsetSum (fun j _ => hterm_int j)]
  rw [Fin.sum_univ_succAbove _ i]
  have hself : (∫ u in (0 : ℝ)..b, activeTubeTerm delta φ i (i.insertNth u s)) = b * φ v := by
    have hcongr : ∀ u : ℝ, activeTubeTerm delta φ i (i.insertNth u s) = φ v := by
      intro u
      unfold activeTubeTerm
      rw [deletedSum_insertNth, deletedCoord_insertNth]
      exact ite_eq_left_of_eq_true _ _ (eq_true hs.2)
    simp_rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hother : ∀ k : Fin (m + 1),
      (∫ u in (0 : ℝ)..b, activeTubeTerm delta φ (i.succAbove k) (i.insertNth u s)) ≤
        delta * marginalFiberIntegral 1 k φ (deletedCoord k v) := by
    intro k
    let c : ℝ := 1 - deletedSum k v
    have hsum_v : ∑ r : Fin (m + 1), v r = v k + deletedSum k v :=
      sum_eq_add_deletedSum k v
    have hc_nonneg : 0 ≤ c := by
      have := hv.1 k; have := hv.2; dsimp [c]; linarith
    have hdel_s : deletedSum k s = delta * deletedSum k v := by
      unfold deletedSum deletedCoord
      dsimp [v]
      simp_rw [Fin.removeNth_apply]
      rw [← Finset.sum_div, mul_div_cancel₀ _ hdelta_pos.ne']
    have hfun_eq : (fun u : ℝ => activeTubeTerm delta φ (i.succAbove k) (i.insertNth u s)) =
        fun u : ℝ => if u ≤ delta * c then
          φ (k.insertNth (u / delta) (deletedCoord k v)) else 0 := by
      ext u
      unfold activeTubeTerm
      have hdel_coord : (fun l => deletedCoord k s l / delta) = deletedCoord k v := rfl
      rw [deletedSum_succAbove_insertNth, hdel_s,
        coordSymmetric_deletedCoord_succAbove_insertNth_div hφ_symm, hdel_coord]
      have hiff : (u + delta * deletedSum k v ≤ delta) ↔ (u ≤ delta * c) := by
        dsimp [c]; constructor <;> intro h <;> linarith
      by_cases hu : u ≤ delta * c
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hu)),
          ite_eq_left_of_eq_true _ _ (eq_true hu)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hu (hiff.mp h))),
          ite_eq_right_of_eq_false _ _ (eq_false hu)]
    have hg_cont : Continuous (fun w : ℝ => φ (k.insertNth w (deletedCoord k v))) :=
      hφ_cont.comp (continuous_insertNth_left k (deletedCoord k v))
    have hg_nonneg : ∀ w ∈ Set.Icc (0 : ℝ) c,
        0 ≤ φ (k.insertNth w (deletedCoord k v)) := by
      intro w hw
      refine hφ_nonneg _ ?_
      unfold standardSimplex
      rw [insertNth_mem_dilatedSimplex_iff]
      refine ⟨⟨hw.1, fun l => hv.1 (k.succAbove l)⟩, ?_⟩
      dsimp [c] at hw
      unfold deletedSum at hw
      linarith [hw.2]
    rw [hfun_eq]
    exact intervalIntegral_ite_le_rescaled_le hdelta_pos hc_nonneg hb_nonneg hg_cont hg_nonneg
  have hsum_other : (∑ k : Fin (m + 1),
      ∫ u in (0 : ℝ)..b, activeTubeTerm delta φ (i.succAbove k) (i.insertNth u s)) ≤
      delta * maynardSimplexOp φ v := by
    calc (∑ k : Fin (m + 1),
          ∫ u in (0 : ℝ)..b, activeTubeTerm delta φ (i.succAbove k) (i.insertNth u s))
        ≤ ∑ k : Fin (m + 1), delta * marginalFiberIntegral 1 k φ (deletedCoord k v) :=
          Finset.sum_le_sum (fun k _ => hother k)
      _ = delta * maynardSimplexOp φ v := by
          rw [← Finset.mul_sum]; rfl
  have hself_eq : b * φ v = (2 - delta - delta * ∑ r : Fin (m + 1), v r) * φ v := by
    rw [hb_eq]
  rw [hself, hself_eq]
  unfold boundaryDefectOp
  linarith

/-- Per-function active-tube Collatz-Wielandt inequality across **all** `0 ≤ ε < 1`:
if `φ > 0` is continuous and coordinate-symmetric with `(A_{m+2} φ)(u) ≥ μ φ(u)` on `R_{m+1}` and
`μ * (1 - ε) ≤ 2`, then every admissible test function `F` on `(1 + ε) • R_{m+2}` satisfies
`totalTruncatedMarginalEnergy ε F ≤ (2 - μ (1 - ε)) · simplexEnergy (m + 2) (1 + ε) F`. -/
theorem totalTruncatedMarginalEnergy_le_of_collatzWielandt {m : ℕ} {eps mu : ℝ}
    (heps_lo : 0 ≤ eps) (heps_hi : eps < 1)
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ_cont : Continuous φ) (hφ_symm : IsCoordSymmetric φ)
    (hφ_pos : ∀ u ∈ standardSimplex (m + 1), 0 < φ u)
    (hCW : ∀ u ∈ standardSimplex (m + 1), mu * φ u ≤ boundaryDefectOp φ u)
    (hmu_le : mu * (1 - eps) ≤ 2)
    {F : (Fin (m + 2) → ℝ) → ℝ} (hF : IsAdmissibleSimplexTest (m + 2) (1 + eps) F) :
    totalTruncatedMarginalEnergy eps F ≤
      (2 - mu * (1 - eps)) * simplexEnergy (m + 2) (1 + eps) F := by
  rcases hF with ⟨hF2, hF1, _⟩
  let delta : ℝ := 1 - eps
  have hdelta_pos : 0 < delta := by dsimp [delta]; linarith
  have hdelta_le1 : delta ≤ 1 := by dsimp [delta]; linarith
  have hscale_eq : 1 + eps = 2 - delta := by dsimp [delta]; ring
  have htrunc_le : delta ≤ 2 - delta := by linarith
  -- Positive minimum `c_min > 0` and maximum `C_max` of `φ` on compact `standardSimplex (m + 1)`.
  have hK_std := isCompact_standardSimplex (m + 1)
  have hstd_ne : (standardSimplex (m + 1)).Nonempty :=
    ⟨fun _ => 0, fun _ => le_rfl, by simp⟩
  rcases hK_std.exists_isMinOn hstd_ne hφ_cont.continuousOn with ⟨u_min, hu_min_mem, hu_min⟩
  let c_min : ℝ := φ u_min
  have hc_min_pos : 0 < c_min := hφ_pos u_min hu_min_mem
  rcases hK_std.exists_bound_of_continuousOn hφ_cont.continuousOn with ⟨C_max, hC_max⟩
  let G : (Fin (m + 2) → ℝ) → ℝ := activeTubeSum delta φ
  have hG_meas : Measurable G := measurable_activeTubeSum delta hφ_cont
  -- On `(2 - δ) • R_{m+2}`, every `activeTubeTerm` is in `[0, max C_max 0]`, and on `activeTubeSet_i`
  -- the `i`-th term is at least `c_min > 0`.
  have hterm_nonneg : ∀ (j : Fin (m + 2)) {t : Fin (m + 2) → ℝ},
      t ∈ dilatedSimplex (m + 2) (2 - delta) → 0 ≤ activeTubeTerm delta φ j t := by
    intro j t ht
    unfold activeTubeTerm
    split_ifs with hdel
    · refine (hφ_pos _ ⟨fun r => div_nonneg (ht.1 (j.succAbove r)) hdelta_pos.le, ?_⟩).le
      rw [← Finset.sum_div]
      exact (div_le_iff₀ hdelta_pos).mpr (by dsimp only [deletedSum, deletedCoord, Fin.removeNth] at *; linarith)
    · exact le_rfl
  have hterm_ge_min : ∀ (i : Fin (m + 2)) {t : Fin (m + 2) → ℝ},
      t ∈ activeTubeSet (2 - delta) delta i → c_min ≤ activeTubeTerm delta φ i t := by
    intro i t ht
    unfold activeTubeTerm
    rw [ite_eq_left_of_eq_true _ _ (eq_true ht.2)]
    refine hu_min ⟨fun r => div_nonneg (ht.1.1 (i.succAbove r)) hdelta_pos.le, ?_⟩
    rw [← Finset.sum_div]
    exact (div_le_iff₀ hdelta_pos).mpr (by have h2 := ht.2; dsimp only [deletedSum, deletedCoord, Fin.removeNth] at *; linarith)
  have hG_ge_min : ∀ (i : Fin (m + 2)) {t : Fin (m + 2) → ℝ},
      t ∈ activeTubeSet (2 - delta) delta i → c_min ≤ G t := by
    intro i t ht
    calc c_min ≤ activeTubeTerm delta φ i t := hterm_ge_min i ht
      _ ≤ G t := Finset.single_le_sum
          (fun j _ => hterm_nonneg j ht.1) (Finset.mem_univ i)
  have hterm_le_max : ∀ (j : Fin (m + 2)) {t : Fin (m + 2) → ℝ},
      t ∈ dilatedSimplex (m + 2) (2 - delta) →
        ‖activeTubeTerm delta φ j t‖ ≤ max C_max 0 := by
    intro j t ht
    unfold activeTubeTerm
    split_ifs with hdel
    · have hv_mem : (fun r => deletedCoord j t r / delta) ∈ standardSimplex (m + 1) := by
        refine ⟨fun r => div_nonneg (ht.1 (j.succAbove r)) hdelta_pos.le, ?_⟩
        rw [← Finset.sum_div]
        exact (div_le_iff₀ hdelta_pos).mpr (by dsimp only [deletedSum, deletedCoord, Fin.removeNth] at *; linarith)
      exact (hC_max _ hv_mem).trans (le_max_left C_max 0)
    · simp [le_max_right C_max 0]
  have hF2_scaled : IntegrableOn (fun t => (F t) ^ 2)
      (dilatedSimplex (m + 2) (2 - delta)) volume := by
    rwa [← hscale_eq]
  have hF1_scaled : IntegrableOn F
      (dilatedSimplex (m + 2) (2 - delta)) volume := by
    rwa [← hscale_eq]
  let U : Set (Fin (m + 2) → ℝ) := activeTubeUnion (m + 1) (2 - delta) delta
  have hU_sub : U ⊆ dilatedSimplex (m + 2) (2 - delta) := fun _ ht => ht.1
  have hU_meas : MeasurableSet U := measurableSet_activeTubeUnion (m + 1) (2 - delta) delta
  have htube_sub_U : ∀ i : Fin (m + 2), activeTubeSet (2 - delta) delta i ⊆ U :=
    fun i _ ht => ⟨ht.1, ⟨i, ht.2⟩⟩
  -- For each `i`, bound `truncatedMarginalEnergy eps i F`.
  have hweight_int_U : ∀ i : Fin (m + 2),
      IntegrableOn (fun t => (activeTubeTerm delta φ i t / G t) * (F t) ^ 2) U volume := by
    intro i
    have hF2_U : IntegrableOn (fun t => (F t) ^ 2) U volume := hF2_scaled.mono_set hU_sub
    have hratio_meas : Measurable (fun t => activeTubeTerm delta φ i t / G t) :=
      (measurable_activeTubeTerm delta hφ_cont i).div hG_meas
    refine hF2_U.bdd_mul (c := 1) hratio_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem hU_meas (fun t ht => ?_))
    rcases ht with ⟨ht_simp, ⟨j₀, hj₀⟩⟩
    have hG_pos_t : 0 < G t := lt_of_lt_of_le hc_min_pos (hG_ge_min j₀ ⟨ht_simp, hj₀⟩)
    have h0 : 0 ≤ activeTubeTerm delta φ i t / G t :=
      div_nonneg (hterm_nonneg i ht_simp) hG_pos_t.le
    have h1 : activeTubeTerm delta φ i t / G t ≤ 1 := by
      rw [div_le_iff₀ hG_pos_t, one_mul]
      exact Finset.single_le_sum (fun j _ => hterm_nonneg j ht_simp) (Finset.mem_univ i)
    rw [Real.norm_of_nonneg h0]
    exact h1
  have hterm_bound : ∀ i : Fin (m + 2),
      truncatedMarginalEnergy eps i F ≤
        (2 - mu * delta) *
          ∫ t in U, (activeTubeTerm delta φ i t / G t) * (F t) ^ 2 := by
    intro i
    unfold truncatedMarginalEnergy
    have heps_rw : 1 - eps = delta := rfl
    rw [heps_rw, hscale_eq]
    have htube_sub : activeTubeSet (2 - delta) delta i ⊆
        dilatedSimplex (m + 2) (2 - delta) := fun _ ht => ht.1
    have htube_meas : MeasurableSet (activeTubeSet (2 - delta) delta i) :=
      measurableSet_activeTubeSet (2 - delta) delta i
    have hF_tube : IntegrableOn F (activeTubeSet (2 - delta) delta i) volume :=
      hF1_scaled.mono_set htube_sub
    have hF2_tube : IntegrableOn (fun t => (F t) ^ 2) (activeTubeSet (2 - delta) delta i) volume :=
      hF2_scaled.mono_set htube_sub
    have hFG_tube : IntegrableOn (fun t => (F t) ^ 2 / G t)
        (activeTubeSet (2 - delta) delta i) volume := by
      have hrw : (fun t => (F t) ^ 2 / G t) = fun t => (G t)⁻¹ * (F t) ^ 2 := by
        ext t; ring
      rw [hrw]
      refine hF2_tube.bdd_mul (c := c_min⁻¹) hG_meas.inv.aestronglyMeasurable
        (ae_restrict_of_forall_mem htube_meas (fun t ht => ?_))
      have hGt : c_min ≤ G t := hG_ge_min i ht
      have hGpos : 0 < G t := lt_of_lt_of_le hc_min_pos hGt
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hGpos.le)]
      exact inv_anti₀ hc_min_pos hGt
    have hW_tube : IntegrableOn
        (fun t => ((2 - mu * delta) * (activeTubeTerm delta φ i t / G t)) * (F t) ^ 2)
        (activeTubeSet (2 - delta) delta i) volume := by
      show Integrable _ _
      simpa only [mul_assoc] using
        ((hweight_int_U i).mono_set (htube_sub_U i)).const_mul (2 - mu * delta)
    have hF_fub := fubini_fiber_activeTubeSet htrunc_le i hF_tube
    have hFG_fub := fubini_fiber_activeTubeSet htrunc_le i hFG_tube
    have hW_fub := fubini_fiber_activeTubeSet htrunc_le i hW_tube
    have hae_le : ∀ᵐ s ∂(volume.restrict (dilatedSimplex (m + 1) delta)),
        (marginalFiberIntegral (2 - delta) i F s) ^ 2 ≤
          ∫ u in (0 : ℝ)..(2 - delta - ∑ r : Fin (m + 1), s r),
            ((2 - mu * delta) *
              (activeTubeTerm delta φ i (i.insertNth u s) / G (i.insertNth u s))) *
              (F (i.insertNth u s)) ^ 2 := by
      have hae_F := hF_fub.1
      have hae_FG := hFG_fub.1
      rw [ae_restrict_iff' (measurableSet_dilatedSimplex (m + 1) delta)] at hae_F hae_FG ⊢
      filter_upwards [hae_F, hae_FG] with s hFi hFGi hs
      let b : ℝ := 2 - delta - ∑ r : Fin (m + 1), s r
      have hb : 0 ≤ b := by have := hs.2; dsimp [b]; linarith
      have hins_cont : Continuous (fun u : ℝ => i.insertNth (α := fun _ => ℝ) u s) :=
        continuous_insertNth_left i s
      have hG_fiber_int : IntervalIntegrable (fun u => G (i.insertNth u s)) volume 0 b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
        refine (integrableOn_of_measurable_bounded_on_compact isCompact_Icc measurableSet_Icc
          (hG_meas.comp hins_cont.measurable)
          (C := ((m : ℝ) + 2) * max C_max 0) ?_).mono_set Set.Ioc_subset_Icc_self
        intro u hu
        have ht_mem : i.insertNth u s ∈ dilatedSimplex (m + 2) (2 - delta) := by
          rw [insertNth_mem_dilatedSimplex_iff]
          exact ⟨⟨hu.1, hs.1⟩, by dsimp [b] at hu; linarith [hu.2]⟩
        calc ‖G (i.insertNth u s)‖
            ≤ ∑ j : Fin (m + 2), ‖activeTubeTerm delta φ j (i.insertNth u s)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _j : Fin (m + 2), max C_max 0 :=
              Finset.sum_le_sum (fun j _ => hterm_le_max j ht_mem)
          _ = ((m : ℝ) + 2) * max C_max 0 := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hG_fiber_pos : ∀ u ∈ Set.Icc (0 : ℝ) b, 0 < G (i.insertNth u s) := by
        intro u hu
        have ht_tube : i.insertNth u s ∈ activeTubeSet (2 - delta) delta i := by
          rw [insertNth_mem_activeTubeSet_iff (2 - delta) delta htrunc_le i u s]
          exact ⟨hs, hu⟩
        exact lt_of_lt_of_le hc_min_pos (hG_ge_min i ht_tube)
      have hcs := sq_intervalIntegral_le_mul_intervalIntegral_div hb (hFi hs) hG_fiber_int (hFGi hs)
        hG_fiber_pos
      have hG_fiber_le : (∫ u in (0 : ℝ)..b, G (i.insertNth u s)) ≤
          (2 - mu * delta) * φ (fun r => s r / delta) := by
        have h1 := activeTubeSum_fiber_integral_le hdelta_pos hdelta_le1 hφ_cont hφ_symm
          (fun u hu => (hφ_pos u hu).le) i hs
        have hv_mem : (fun r => s r / delta) ∈ standardSimplex (m + 1) := by
          refine ⟨fun r => div_nonneg (hs.1 r) hdelta_pos.le, ?_⟩
          rw [← Finset.sum_div]
          exact (div_le_iff₀ hdelta_pos).mpr (by linarith [hs.2])
        have h2 := mul_le_mul_of_nonneg_left (hCW _ hv_mem) hdelta_pos.le
        dsimp [G, b]
        linarith
      have hD_nonneg : 0 ≤ ∫ u in (0 : ℝ)..b,
          (F (i.insertNth u s)) ^ 2 / G (i.insertNth u s) :=
        intervalIntegral.integral_nonneg hb (fun u hu =>
          div_nonneg (sq_nonneg _) (hG_fiber_pos u hu).le)
      have hmul := mul_le_mul_of_nonneg_right hG_fiber_le hD_nonneg
      have hrw : ((2 - mu * delta) * φ (fun r => s r / delta)) *
          (∫ u in (0 : ℝ)..b, (F (i.insertNth u s)) ^ 2 / G (i.insertNth u s)) =
          ∫ u in (0 : ℝ)..b,
            ((2 - mu * delta) *
              (activeTubeTerm delta φ i (i.insertNth u s) / G (i.insertNth u s))) *
              (F (i.insertNth u s)) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun u _ => ?_)
        have hterm_i : activeTubeTerm delta φ i (i.insertNth u s) =
            φ (fun r => s r / delta) := by
          unfold activeTubeTerm
          rw [deletedSum_insertNth, deletedCoord_insertNth]
          exact ite_eq_left_of_eq_true _ _ (eq_true hs.2)
        rw [hterm_i]; ring
      unfold marginalFiberIntegral
      change (∫ u in (0 : ℝ)..b, F (i.insertNth u s)) ^ 2 ≤ _
      linarith
    have hF_sq_meas : AEStronglyMeasurable
        (fun s => (marginalFiberIntegral (2 - delta) i F s) ^ 2)
        (volume.restrict (dilatedSimplex (m + 1) delta)) :=
      (continuous_pow 2).comp_aestronglyMeasurable hF_fub.2.aestronglyMeasurable
    have hF_sq_int : IntegrableOn
        (fun s => (marginalFiberIntegral (2 - delta) i F s) ^ 2)
        (dilatedSimplex (m + 1) delta) volume := by
      refine Integrable.mono' hW_fub.2 hF_sq_meas ?_
      filter_upwards [hae_le] with s hs_le
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hs_le
    calc ∫ s in dilatedSimplex (m + 1) delta, (marginalFiberIntegral (2 - delta) i F s) ^ 2
        ≤ ∫ s in dilatedSimplex (m + 1) delta,
            ∫ u in (0 : ℝ)..(2 - delta - ∑ r : Fin (m + 1), s r),
              ((2 - mu * delta) *
                (activeTubeTerm delta φ i (i.insertNth u s) / G (i.insertNth u s))) *
                (F (i.insertNth u s)) ^ 2 :=
          integral_mono_ae hF_sq_int hW_fub.2 hae_le
      _ = ∫ t in activeTubeSet (2 - delta) delta i,
            ((2 - mu * delta) * (activeTubeTerm delta φ i t / G t)) * (F t) ^ 2 :=
          (setIntegral_activeTubeSet_eq_iterated (2 - delta) delta htrunc_le i _ hW_tube).symm
      _ = (2 - mu * delta) * ∫ t in activeTubeSet (2 - delta) delta i,
            (activeTubeTerm delta φ i t / G t) * (F t) ^ 2 := by
          simp_rw [mul_assoc]
          exact integral_const_mul (2 - mu * delta) _
      _ ≤ (2 - mu * delta) * ∫ t in U,
            (activeTubeTerm delta φ i t / G t) * (F t) ^ 2 := by
          have hc_nonneg : 0 ≤ 2 - mu * delta := by dsimp [delta]; linarith
          refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
          refine setIntegral_mono_set (hweight_int_U i)
            (ae_restrict_of_forall_mem hU_meas (fun t ht => ?_))
            (Filter.Eventually.of_forall (htube_sub_U i))
          rcases ht with ⟨ht_simp, ⟨j₀, hj₀⟩⟩
          have hGpos : 0 < G t := lt_of_lt_of_le hc_min_pos (hG_ge_min j₀ ⟨ht_simp, hj₀⟩)
          exact mul_nonneg (div_nonneg (hterm_nonneg i ht_simp) hGpos.le) (sq_nonneg _)
  -- Sum over `i : Fin (m + 2)` so the partition of unity `∑_i activeTubeTerm_i / G = 1` on `U`
  -- collapses cleanly.
  unfold totalTruncatedMarginalEnergy simplexEnergy
  rw [hscale_eq]
  calc ∑ i : Fin (m + 2), truncatedMarginalEnergy eps i F
      ≤ ∑ i : Fin (m + 2), (2 - mu * delta) *
          ∫ t in U, (activeTubeTerm delta φ i t / G t) * (F t) ^ 2 :=
        Finset.sum_le_sum (fun i _ => hterm_bound i)
    _ = (2 - mu * delta) * ∫ t in U,
          ∑ i : Fin (m + 2), (activeTubeTerm delta φ i t / G t) * (F t) ^ 2 := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hweight_int_U i)]
    _ = (2 - mu * delta) * ∫ t in U, (F t) ^ 2 := by
        congr 1
        refine setIntegral_congr_fun hU_meas (fun t ht => ?_)
        rcases ht with ⟨ht_simp, ⟨j₀, hj₀⟩⟩
        have hGpos : 0 < G t := lt_of_lt_of_le hc_min_pos (hG_ge_min j₀ ⟨ht_simp, hj₀⟩)
        rw [← Finset.sum_mul, ← Finset.sum_div]
        change (G t / G t) * (F t) ^ 2 = (F t) ^ 2
        rw [div_self hGpos.ne', one_mul]
    _ ≤ (2 - mu * delta) * ∫ t in dilatedSimplex (m + 2) (2 - delta), (F t) ^ 2 := by
        have hc_nonneg : 0 ≤ 2 - mu * delta := by dsimp [delta]; linarith
        refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
        exact setIntegral_mono_set hF2_scaled
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
          (Filter.Eventually.of_forall hU_sub)

/-- Universal boundedness above of the `M_{m+2, ε}` Rayleigh-quotient set for all `0 ≤ ε < 1`,
obtained by instantiating `totalTruncatedMarginalEnergy_le_of_collatzWielandt` at `φ ≡ 1`
with `μ = -m`. -/
lemma bddAbove_enlargedMaynardSet (m : ℕ) {eps : ℝ}
    (heps_lo : 0 ≤ eps) (heps_hi : eps < 1) :
    BddAbove {r : ℝ | ∃ F : (Fin (m + 2) → ℝ) → ℝ,
      IsAdmissibleSimplexTest (m + 2) (1 + eps) F ∧
        r = totalTruncatedMarginalEnergy eps F / simplexEnergy (m + 2) (1 + eps) F} := by
  refine ⟨2 - (-(m : ℝ)) * (1 - eps), ?_⟩
  rintro r ⟨F, hF, rfl⟩
  rw [div_le_iff₀ hF.2.2]
  refine totalTruncatedMarginalEnergy_le_of_collatzWielandt heps_lo heps_hi
    continuous_const (fun _ _ => rfl) (fun _ _ => zero_lt_one) ?_ ?_ hF
  · intro u hu
    unfold boundaryDefectOp maynardSimplexOp marginalFiberIntegral
    simp only [mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hsum_del : ∑ j : Fin (m + 1), (1 - ∑ l : Fin m, deletedCoord j u l) =
        ((m : ℝ) + 1) - (m : ℝ) * ∑ j : Fin (m + 1), u j := by
      have hterm : ∀ j : Fin (m + 1),
          1 - ∑ l : Fin m, deletedCoord j u l = 1 - (∑ r : Fin (m + 1), u r - u j) := by
        intro j
        have := sum_eq_add_deletedSum j u
        unfold deletedSum at this
        linarith
      simp_rw [hterm, sub_sub_eq_add_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_del]
    have hsum_nonneg : 0 ≤ ∑ j : Fin (m + 1), u j :=
      Finset.sum_nonneg (fun j _ => hu.1 j)
    nlinarith
  · have : 0 ≤ (m : ℝ) * (1 - eps) := mul_nonneg (Nat.cast_nonneg m) (by linarith)
    linarith

/-- **Universal Active-Tube Collatz-Wielandt Upper Bound on `M_{m+2, ε}` for all `0 ≤ ε < 1`**:
If `φ > 0` is continuous and coordinate-symmetric on `ℝ^{m+1}` with `(A_{m+2} φ)(u) ≥ μ φ(u)` on
`R_{m+1}` and `μ * (1 - ε) ≤ 2`, then `M_{m+2, ε} ≤ 2 - μ (1 - ε)`. -/
theorem enlargedMaynardConstant_le_of_collatzWielandt {m : ℕ} {eps mu : ℝ}
    (heps_lo : 0 ≤ eps) (heps_hi : eps < 1)
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ_cont : Continuous φ) (hφ_symm : IsCoordSymmetric φ)
    (hφ_pos : ∀ u ∈ standardSimplex (m + 1), 0 < φ u)
    (hCW : ∀ u ∈ standardSimplex (m + 1), mu * φ u ≤ boundaryDefectOp φ u)
    (hmu_le : mu * (1 - eps) ≤ 2) :
    enlargedMaynardConstant (m + 1) eps ≤ 2 - mu * (1 - eps) := by
  have hscale : 0 < 1 + eps := by linarith
  rcases exists_admissibleSimplexTest (m + 1) hscale with ⟨F₀, hF₀⟩
  unfold enlargedMaynardConstant
  refine csSup_le ⟨_, ⟨F₀, hF₀, rfl⟩⟩ ?_
  rintro r ⟨F, hF, rfl⟩
  rw [div_le_iff₀ hF.2.2]
  exact totalTruncatedMarginalEnergy_le_of_collatzWielandt heps_lo heps_hi
    hφ_cont hφ_symm hφ_pos hCW hmu_le hF

/-! ## Section 5: Exact `(m + 1)`-dimensional active-tube reduction and Rayleigh lower bound -/

lemma continuous_maynardSimplexOp_meas_bounded {m : ℕ}
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ_cont : Continuous φ) :
    AEStronglyMeasurable (maynardSimplexOp φ) (volume.restrict (standardSimplex (m + 1))) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ standardSimplex (m + 1), ‖maynardSimplexOp φ u‖ ≤ M := by
  have hK := isCompact_standardSimplex (m + 1)
  rcases hK.exists_bound_of_continuousOn hφ_cont.continuousOn with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hterm_meas : ∀ j : Fin (m + 1),
      AEStronglyMeasurable (fun u => marginalFiberIntegral 1 j φ (deletedCoord j u))
        (volume.restrict (standardSimplex (m + 1))) := by
    intro j
    let T : Set (ℝ × (Fin (m + 1) → ℝ)) :=
      {p | p.2 ∈ standardSimplex (m + 1) ∧ p.1 ∈ Set.Icc (0 : ℝ) (1 - deletedSum j p.2)}
    have hT_closed : IsClosed T := by
      have h1 : IsClosed {p : ℝ × (Fin (m + 1) → ℝ) | p.2 ∈ standardSimplex (m + 1)} :=
        (isClosed_dilatedSimplex (m + 1) 1).preimage continuous_snd
      have h2 : IsClosed {p : ℝ × (Fin (m + 1) → ℝ) | (0 : ℝ) ≤ p.1} :=
        isClosed_le continuous_const continuous_fst
      have h3 : IsClosed {p : ℝ × (Fin (m + 1) → ℝ) | p.1 ≤ 1 - deletedSum j p.2} :=
        isClosed_le continuous_fst
          (continuous_const.sub (continuous_finsetSum Finset.univ
            (fun l _ => (continuous_apply (j.succAbove l)).comp continuous_snd)))
      have hTeq : T = {p : ℝ × (Fin (m + 1) → ℝ) | p.2 ∈ standardSimplex (m + 1)} ∩
          ({p : ℝ × (Fin (m + 1) → ℝ) | (0 : ℝ) ≤ p.1} ∩
            {p : ℝ × (Fin (m + 1) → ℝ) | p.1 ≤ 1 - deletedSum j p.2}) := by
        ext p; simp [T, Set.Icc]
      rw [hTeq]; exact h1.inter (h2.inter h3)
    have hT_compact : IsCompact T := by
      refine ((isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).prod hK).of_isClosed_subset hT_closed ?_
      rintro ⟨w, u⟩ ⟨hu, hw⟩
      refine ⟨⟨hw.1, ?_⟩, hu⟩
      have hdel_nonneg : 0 ≤ deletedSum j u :=
        Finset.sum_nonneg (fun l _ => hu.1 (j.succAbove l))
      linarith [hw.2]
    have hH_cont : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) =>
        φ (j.insertNth p.1 (deletedCoord j p.2))) :=
      hφ_cont.comp (continuous_pi (fun r => by
        induction r using j.succAboveCases with
        | x =>
          change Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) => j.insertNth (α := fun _ => ℝ) p.1 (deletedCoord j p.2) j)
          simp only [Fin.insertNth_apply_same]
          exact continuous_fst
        | p l =>
          change Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) => j.insertNth (α := fun _ => ℝ) p.1 (deletedCoord j p.2) (j.succAbove l))
          simp only [Fin.insertNth_apply_succAbove, deletedCoord, Fin.removeNth]
          exact (continuous_apply (j.succAbove l)).comp continuous_snd))
    have hIntT : IntegrableOn (fun p : ℝ × (Fin (m + 1) → ℝ) =>
        φ (j.insertNth p.1 (deletedCoord j p.2))) T (volume.prod volume) :=
      hH_cont.continuousOn.integrableOn_compact hT_compact
    have hInd : Integrable (T.indicator (fun p : ℝ × (Fin (m + 1) → ℝ) =>
        φ (j.insertNth p.1 (deletedCoord j p.2)))) (volume.prod volume) :=
      (integrable_indicator_iff hT_closed.measurableSet).mpr hIntT
    have hbase := (hInd.integral_prod_right).integrableOn (s := standardSimplex (m + 1))
    refine hbase.aestronglyMeasurable.congr ?_
    change ∀ᵐ u ∂(volume.restrict (standardSimplex (m + 1))), _
    rw [ae_restrict_iff' (measurableSet_standardSimplex (m + 1))]
    refine Filter.Eventually.of_forall (fun u hu => ?_)
    dsimp only
    unfold marginalFiberIntegral
    have hb : 0 ≤ 1 - ∑ l : Fin m, deletedCoord j u l := by
      have := sum_eq_add_deletedSum j u
      unfold deletedSum at this
      linarith [hu.1 j, hu.2]
    rw [intervalIntegral.integral_of_le hb, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun w => ?_))
    dsimp only
    have hdel_rw : 1 - deletedSum j u = 1 - ∑ l : Fin m, deletedCoord j u l := rfl
    by_cases hw : w ∈ Set.Icc (0 : ℝ) (1 - ∑ l : Fin m, deletedCoord j u l)
    · have hm : (w, u) ∈ T := ⟨hu, by rwa [hdel_rw]⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hw]
    · have hm : (w, u) ∉ T := fun h => hw (by rw [← hdel_rw]; exact h.2)
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hw]
  refine ⟨Finset.aestronglyMeasurable_fun_sum Finset.univ (fun j _ => hterm_meas j),
    ⟨((m : ℝ) + 1) * C', by positivity, fun u hu => ?_⟩⟩
  unfold maynardSimplexOp
  calc ‖∑ j : Fin (m + 1), marginalFiberIntegral 1 j φ (deletedCoord j u)‖
      ≤ ∑ j : Fin (m + 1), ‖marginalFiberIntegral 1 j φ (deletedCoord j u)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : Fin (m + 1), C' := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        unfold marginalFiberIntegral
        let b_j : ℝ := 1 - ∑ l : Fin m, deletedCoord j u l
        have hb_j : 0 ≤ b_j := by
          have := sum_eq_add_deletedSum j u
          unfold deletedSum at this
          dsimp [b_j]; linarith [hu.1 j, hu.2]
        have hb_le1 : b_j ≤ 1 := by
          have : 0 ≤ ∑ l : Fin m, deletedCoord j u l :=
            Finset.sum_nonneg (fun l _ => hu.1 (j.succAbove l))
          dsimp [b_j]; linarith
        have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := b_j) (C := C')
          (f := fun w => φ (j.insertNth w (deletedCoord j u))) (fun w hw => by
            rw [Set.uIoc_of_le hb_j] at hw
            have hmem : j.insertNth w (deletedCoord j u) ∈ standardSimplex (m + 1) := by
              unfold standardSimplex
              rw [insertNth_mem_dilatedSimplex_iff]
              exact ⟨⟨hw.1.le, fun l => hu.1 (j.succAbove l)⟩, by dsimp [b_j] at hw; linarith [hw.2]⟩
            exact (hC _ hmem).trans (le_max_left C 0))
        calc ‖∫ w in (0 : ℝ)..b_j, φ (j.insertNth w (deletedCoord j u))‖
            ≤ C' * |b_j - 0| := hnorm_le
          _ = C' * b_j := by rw [sub_zero, abs_of_nonneg hb_j]
          _ ≤ C' * 1 := mul_le_mul_of_nonneg_left hb_le1 hC'_nonneg
          _ = C' := mul_one C'
    _ = ((m : ℝ) + 1) * C' := by simp [Finset.sum_const, nsmul_eq_mul]

lemma aEStronglyMeasurable_and_bounded_boundaryDefectOp {m : ℕ}
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ_cont : Continuous φ) :
    AEStronglyMeasurable (boundaryDefectOp φ) (volume.restrict (standardSimplex (m + 1))) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ standardSimplex (m + 1), ‖boundaryDefectOp φ u‖ ≤ M := by
  rcases continuous_maynardSimplexOp_meas_bounded hφ_cont with ⟨hL_meas, ⟨M_L, hML_pos, hML⟩⟩
  have hK := isCompact_standardSimplex (m + 1)
  rcases hK.exists_bound_of_continuousOn
    (((continuous_const.add (continuous_finsetSum Finset.univ
      (fun j _ => continuous_apply j))).mul hφ_cont).continuousOn) with ⟨M_1, hM_1⟩
  have h1_meas : AEStronglyMeasurable
      (fun u : Fin (m + 1) → ℝ => (1 + ∑ j : Fin (m + 1), u j) * φ u)
      (volume.restrict (standardSimplex (m + 1))) :=
    ((continuous_const.add (continuous_finsetSum Finset.univ
      (fun j _ => continuous_apply j))).mul hφ_cont).aestronglyMeasurable
  refine ⟨h1_meas.sub hL_meas, ⟨max M_1 0 + M_L, by positivity, fun u hu => ?_⟩⟩
  unfold boundaryDefectOp
  calc ‖(1 + ∑ j : Fin (m + 1), u j) * φ u - maynardSimplexOp φ u‖
      ≤ ‖(1 + ∑ j : Fin (m + 1), u j) * φ u‖ + ‖maynardSimplexOp φ u‖ := norm_sub_le _ _
    _ ≤ max M_1 0 + M_L := add_le_add ((hM_1 u hu).trans (le_max_left _ _)) (hML u hu)

/-- **Exact Active-Tube `(m + 1)`-Dimensional Numerator and Denominator Reduction**:
For every `ε ∈ [1 / 3, 1)` (`δ = 1 - ε ∈ (0, 2 / 3]`) and every coordinate-symmetric continuous
profile `φ` on `ℝ^{m+1}`, the `(m + 2)`-dimensional active-tube lift `F = activeTubeLift δ φ`
satisfies the exact dimensional reductions
- `totalTruncatedMarginalEnergy ε F = (m + 2) δ^{m+1} ∫_{R_{m+1}} (2 φ(u) - δ (A_{m+2} φ)(u))^2 du`,
- `simplexEnergy (m + 2) (1 + ε) F = (m + 2) δ^{m+1} ∫_{R_{m+1}} φ(u) (2 φ(u) - δ (A_{m+2} φ)(u)) du`. -/
theorem activeTubeLift_numerator_and_denominator_eq {m : ℕ} {eps : ℝ}
    (heps_lo : (1 : ℝ) / 3 ≤ eps) (heps_hi : eps < 1)
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ_cont : Continuous φ) (hφ_symm : IsCoordSymmetric φ) :
    let delta := 1 - eps
    let F := activeTubeLift delta φ
    IntegrableOn (fun t => (F t) ^ 2) (dilatedSimplex (m + 2) (1 + eps)) volume ∧
    IntegrableOn F (dilatedSimplex (m + 2) (1 + eps)) volume ∧
    totalTruncatedMarginalEnergy eps F =
      ((m : ℝ) + 2) * delta ^ (m + 1) *
        ∫ u in standardSimplex (m + 1), (2 * φ u - delta * boundaryDefectOp φ u) ^ 2 ∧
    simplexEnergy (m + 2) (1 + eps) F =
      ((m : ℝ) + 2) * delta ^ (m + 1) *
        ∫ u in standardSimplex (m + 1),
          φ u * (2 * φ u - delta * boundaryDefectOp φ u) := by
  intro delta F
  have hdelta_pos : 0 < delta := by dsimp [delta]; linarith
  have hdelta_hi : delta ≤ 2 / 3 := by dsimp [delta]; linarith
  have hscale_eq : 1 + eps = 2 - delta := by dsimp [delta]; ring
  have htrunc_le : delta ≤ 2 - delta := by linarith
  have hK_std := isCompact_standardSimplex (m + 1)
  rcases hK_std.exists_bound_of_continuousOn hφ_cont.continuousOn with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hF_meas : Measurable F := measurable_activeTubeLift delta hφ_cont
  have hF_bound : ∀ t ∈ dilatedSimplex (m + 2) (2 - delta), ‖F t‖ ≤ ((m : ℝ) + 2) * C' := by
    intro t ht
    dsimp [F]
    unfold activeTubeLift
    rw [Set.indicator_of_mem ht]
    calc ‖∑ i : Fin (m + 2), activeTubeTerm delta φ i t‖
        ≤ ∑ i : Fin (m + 2), ‖activeTubeTerm delta φ i t‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (m + 2), C' := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          unfold activeTubeTerm
          split_ifs with hdel
          · have hv : (fun r => deletedCoord i t r / delta) ∈ standardSimplex (m + 1) := by
              refine ⟨fun r => div_nonneg (ht.1 (i.succAbove r)) hdelta_pos.le, ?_⟩
              rw [← Finset.sum_div]
              exact (div_le_iff₀ hdelta_pos).mpr (by dsimp only [deletedSum, deletedCoord, Fin.removeNth] at *; linarith)
            exact (hC _ hv).trans (le_max_left C 0)
          · simp [C', le_max_right C 0]
      _ = ((m : ℝ) + 2) * C' := by simp [Finset.sum_const, nsmul_eq_mul]
  have hK_big := isCompact_dilatedSimplex (m + 2) (scale := 2 - delta) (by linarith)
  have hKm_big := measurableSet_dilatedSimplex (m + 2) (2 - delta)
  have hF1_int : IntegrableOn F (dilatedSimplex (m + 2) (2 - delta)) volume :=
    integrableOn_of_measurable_bounded_on_compact hK_big hKm_big hF_meas hF_bound
  have hF2_int : IntegrableOn (fun t => (F t) ^ 2)
      (dilatedSimplex (m + 2) (2 - delta)) volume :=
    integrableOn_of_measurable_bounded_on_compact hK_big hKm_big
      ((continuous_pow 2).measurable.comp hF_meas) (C := (((m : ℝ) + 2) * C') ^ 2) (fun t ht => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (hF_bound t ht) 2)
  refine ⟨by rwa [hscale_eq], by rwa [hscale_eq], ?_, ?_⟩
  · -- Numerator identity
    unfold totalTruncatedMarginalEnergy truncatedMarginalEnergy
    have hterm : ∀ i : Fin (m + 2),
        (∫ s in dilatedSimplex (m + 1) (1 - eps), (marginalFiberIntegral (1 + eps) i F s) ^ 2) =
          delta ^ (m + 1) *
            ∫ u in standardSimplex (m + 1), (2 * φ u - delta * boundaryDefectOp φ u) ^ 2 := by
      intro i
      change (∫ s in dilatedSimplex (m + 1) delta,
          (marginalFiberIntegral (1 + eps) i F s) ^ 2) = _
      rw [hscale_eq]
      have hcongr : (∫ s in dilatedSimplex (m + 1) delta,
          (marginalFiberIntegral (2 - delta) i F s) ^ 2) =
          ∫ s in dilatedSimplex (m + 1) delta,
            (2 * φ (fun r => s r / delta) -
              delta * boundaryDefectOp φ (fun r => s r / delta)) ^ 2 := by
        refine setIntegral_congr_fun (measurableSet_dilatedSimplex (m + 1) delta) (fun s hs => ?_)
        rw [activeTubeLift_fiber_integral_eq hdelta_pos hdelta_hi hφ_cont hφ_symm i hs]
      rw [hcongr]
      exact setIntegral_dilatedSimplex_div_of_pos (m + 1) hdelta_pos
        (fun u => (2 * φ u - delta * boundaryDefectOp φ u) ^ 2)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  · -- Denominator identity
    unfold simplexEnergy
    rw [hscale_eq]
    have hF2_decomp : (∫ t in dilatedSimplex (m + 2) (2 - delta), (F t) ^ 2) =
        ∫ t in dilatedSimplex (m + 2) (2 - delta),
          ∑ i : Fin (m + 2), activeTubeTerm delta φ i t * F t := by
      refine setIntegral_congr_fun hKm_big (fun t ht => ?_)
      have hFt : F t = ∑ i : Fin (m + 2), activeTubeTerm delta φ i t := by
        dsimp [F]; unfold activeTubeLift; exact Set.indicator_of_mem ht _
      calc (F t) ^ 2 = (∑ i : Fin (m + 2), activeTubeTerm delta φ i t) * F t := by
            rw [sq, ← hFt]
        _ = ∑ i : Fin (m + 2), activeTubeTerm delta φ i t * F t := Finset.sum_mul _ _ _
    have hterm_prod_int : ∀ i : Fin (m + 2),
        IntegrableOn (fun t => activeTubeTerm delta φ i t * F t)
          (dilatedSimplex (m + 2) (2 - delta)) volume := by
      intro i
      refine hF1_int.bdd_mul (c := C')
        (measurable_activeTubeTerm delta hφ_cont i).aestronglyMeasurable
        (ae_restrict_of_forall_mem hKm_big (fun t ht => ?_))
      unfold activeTubeTerm
      split_ifs with hdel
      · have hv : (fun r => deletedCoord i t r / delta) ∈ standardSimplex (m + 1) := by
          refine ⟨fun r => div_nonneg (ht.1 (i.succAbove r)) hdelta_pos.le, ?_⟩
          rw [← Finset.sum_div]
          exact (div_le_iff₀ hdelta_pos).mpr (by dsimp only [deletedSum, deletedCoord, Fin.removeNth] at *; linarith)
        exact (hC _ hv).trans (le_max_left C 0)
      · simp [C', le_max_right C 0]
    rw [hF2_decomp, integral_finsetSum _ (fun i _ => hterm_prod_int i)]
    have hterm_i : ∀ i : Fin (m + 2),
        (∫ t in dilatedSimplex (m + 2) (2 - delta), activeTubeTerm delta φ i t * F t) =
          delta ^ (m + 1) *
            ∫ u in standardSimplex (m + 1),
              φ u * (2 * φ u - delta * boundaryDefectOp φ u) := by
      intro i
      -- Restrict from `dilatedSimplex` to `activeTubeSet_i` since `activeTubeTerm` vanishes outside.
      have htube_sub : activeTubeSet (2 - delta) delta i ⊆
          dilatedSimplex (m + 2) (2 - delta) := fun _ ht => ht.1
      have htube_meas := measurableSet_activeTubeSet (2 - delta) delta i
      have hrestr : (∫ t in dilatedSimplex (m + 2) (2 - delta),
          activeTubeTerm delta φ i t * F t) =
          ∫ t in activeTubeSet (2 - delta) delta i, activeTubeTerm delta φ i t * F t := by
        rw [← integral_indicator hKm_big, ← integral_indicator htube_meas]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
        by_cases ht : t ∈ dilatedSimplex (m + 2) (2 - delta)
        · by_cases hdel : deletedSum i t ≤ delta
          · have hm : t ∈ activeTubeSet (2 - delta) delta i := ⟨ht, hdel⟩
            rw [Set.indicator_of_mem ht, Set.indicator_of_mem hm]
          · have hm : t ∉ activeTubeSet (2 - delta) delta i := fun h => hdel h.2
            rw [Set.indicator_of_mem ht, Set.indicator_of_notMem hm]
            unfold activeTubeTerm
            rw [ite_eq_right_of_eq_false _ _ (eq_false hdel), zero_mul]
        · have hm : t ∉ activeTubeSet (2 - delta) delta i := fun h => ht h.1
          rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hm]
      rw [hrestr, setIntegral_activeTubeSet_eq_iterated (2 - delta) delta htrunc_le i _
        ((hterm_prod_int i).mono_set htube_sub)]
      have hbase_congr : (∫ s in dilatedSimplex (m + 1) delta,
          ∫ u in (0 : ℝ)..(2 - delta - ∑ r : Fin (m + 1), s r),
            activeTubeTerm delta φ i (i.insertNth u s) * F (i.insertNth u s)) =
          ∫ s in dilatedSimplex (m + 1) delta,
            φ (fun r => s r / delta) *
              (2 * φ (fun r => s r / delta) -
                delta * boundaryDefectOp φ (fun r => s r / delta)) := by
        refine setIntegral_congr_fun (measurableSet_dilatedSimplex (m + 1) delta) (fun s hs => ?_)
        have hpull : (∫ u in (0 : ℝ)..(2 - delta - ∑ r : Fin (m + 1), s r),
            activeTubeTerm delta φ i (i.insertNth u s) * F (i.insertNth u s)) =
            φ (fun r => s r / delta) * marginalFiberIntegral (2 - delta) i F s := by
          unfold marginalFiberIntegral
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr (fun u _ => ?_)
          unfold activeTubeTerm
          rw [deletedSum_insertNth, deletedCoord_insertNth,
            ite_eq_left_of_eq_true _ _ (eq_true hs.2)]
        rw [hpull, activeTubeLift_fiber_integral_eq hdelta_pos hdelta_hi hφ_cont hφ_symm i hs]
      rw [hbase_congr]
      exact setIntegral_dilatedSimplex_div_of_pos (m + 1) hdelta_pos
        (fun u => φ u * (2 * φ u - delta * boundaryDefectOp φ u))
    simp_rw [hterm_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

/-- **Active-Tube Rayleigh Lower Bound on `M_{m+2, ε}` for all `1 / 3 ≤ ε < 1`**:
For every coordinate-symmetric continuous profile `φ` on `ℝ^{m+1}` (including sign-changing
profiles) with `∫_{R_{m+1}} φ^2 > 0` and upper Rayleigh bound
`∫_{R_{m+1}} φ · (A_{m+2} φ) ≤ μ_bar · ∫_{R_{m+1}} φ^2` satisfying `μ_bar * (1 - ε) < 2`,
one has `2 - μ_bar * (1 - ε) ≤ M_{m+2, ε}`. -/
theorem enlargedMaynardConstant_ge_of_activeTubeRayleigh {m : ℕ} {eps mu_bar : ℝ}
    (heps_lo : (1 : ℝ) / 3 ≤ eps) (heps_hi : eps < 1)
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ_cont : Continuous φ) (hφ_symm : IsCoordSymmetric φ)
    (hφ_pos_energy : 0 < standardSimplexEnergy (m + 1) φ)
    (hRayleigh : (∫ u in standardSimplex (m + 1), φ u * boundaryDefectOp φ u) ≤
      mu_bar * standardSimplexEnergy (m + 1) φ)
    (hmu_lt : mu_bar * (1 - eps) < 2) :
    2 - mu_bar * (1 - eps) ≤ enlargedMaynardConstant (m + 1) eps := by
  let delta : ℝ := 1 - eps
  have hdelta_pos : 0 < delta := by dsimp [delta]; linarith
  have heps_nonneg : 0 ≤ eps := by linarith
  rcases activeTubeLift_numerator_and_denominator_eq heps_lo heps_hi hφ_cont hφ_symm with
    ⟨hF2, hF1, hNum, hDen⟩
  let F := activeTubeLift delta φ
  -- Integrability on `standardSimplex (m + 1)` of `φ^2`, `φ * A φ`, and `(2 φ - δ A φ)^2`.
  have hK := isCompact_standardSimplex (m + 1)
  have hKm := measurableSet_standardSimplex (m + 1)
  rcases aEStronglyMeasurable_and_bounded_boundaryDefectOp hφ_cont with
    ⟨hA_meas, ⟨M_A, _, hMA⟩⟩
  have hφ2_int : IntegrableOn (fun u => (φ u) ^ 2) (standardSimplex (m + 1)) volume :=
    ((continuous_pow 2).comp hφ_cont).continuousOn.integrableOn_compact hK
  have hφ1_int : IntegrableOn φ (standardSimplex (m + 1)) volume :=
    hφ_cont.continuousOn.integrableOn_compact hK
  have hφA_int : IntegrableOn (fun u => φ u * boundaryDefectOp φ u)
      (standardSimplex (m + 1)) volume :=
    hφ1_int.mul_bdd hA_meas (ae_restrict_of_forall_mem hKm hMA)
  let ψ : (Fin (m + 1) → ℝ) → ℝ := fun u => 2 * φ u - delta * boundaryDefectOp φ u
  have hψ_meas : AEStronglyMeasurable ψ (volume.restrict (standardSimplex (m + 1))) :=
    (hφ_cont.const_mul 2).aestronglyMeasurable.sub (hA_meas.const_mul delta)
  rcases hK.exists_bound_of_continuousOn hφ_cont.continuousOn with ⟨C_φ, hC_φ⟩
  let M_ψ : ℝ := 2 * max C_φ 0 + delta * M_A
  have hψ_bound : ∀ u ∈ standardSimplex (m + 1), ‖ψ u‖ ≤ M_ψ := by
    intro u hu
    dsimp [ψ, M_ψ]
    calc ‖2 * φ u - delta * boundaryDefectOp φ u‖
        ≤ ‖2 * φ u‖ + ‖delta * boundaryDefectOp φ u‖ := norm_sub_le _ _
      _ = 2 * ‖φ u‖ + delta * ‖boundaryDefectOp φ u‖ := by
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num),
            Real.norm_of_nonneg hdelta_pos.le]
      _ ≤ 2 * max C_φ 0 + delta * M_A := add_le_add
          (mul_le_mul_of_nonneg_left ((hC_φ u hu).trans (le_max_left _ _)) (by norm_num))
          (mul_le_mul_of_nonneg_left (hMA u hu) hdelta_pos.le)
  have hconst_int : IntegrableOn (fun _ : Fin (m + 1) → ℝ => (1 : ℝ))
      (standardSimplex (m + 1)) volume :=
    continuousOn_const.integrableOn_compact hK
  have hψ2_int : IntegrableOn (fun u => (ψ u) ^ 2) (standardSimplex (m + 1)) volume := by
    have hmeas2 : AEStronglyMeasurable (fun u => (ψ u) ^ 2)
        (volume.restrict (standardSimplex (m + 1))) :=
      (continuous_pow 2).comp_aestronglyMeasurable hψ_meas
    show Integrable _ _
    simpa only [mul_one] using hconst_int.bdd_mul (c := M_ψ ^ 2) hmeas2
      (ae_restrict_of_forall_mem hKm (fun u hu => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (hψ_bound u hu) 2))
  have hφψ_int : IntegrableOn (fun u => φ u * ψ u) (standardSimplex (m + 1)) volume :=
    hφ1_int.mul_bdd hψ_meas (ae_restrict_of_forall_mem hKm hψ_bound)
  -- Express `∫ φ * ψ` linearly as `2 I_0 - δ Q_A`.
  let I_zero : ℝ := standardSimplexEnergy (m + 1) φ
  let Q_A : ℝ := ∫ u in standardSimplex (m + 1), φ u * boundaryDefectOp φ u
  let R_A : ℝ := ∫ u in standardSimplex (m + 1), (ψ u) ^ 2
  have hφψ_eq : (∫ u in standardSimplex (m + 1), φ u * ψ u) =
      2 * I_zero - delta * Q_A := by
    have hcongr : (∫ u in standardSimplex (m + 1), φ u * ψ u) =
        ∫ u in standardSimplex (m + 1),
          (2 * (φ u) ^ 2 - delta * (φ u * boundaryDefectOp φ u)) :=
      setIntegral_congr_fun hKm (fun u _ => by dsimp [ψ]; ring)
    rw [hcongr, integral_sub (hφ2_int.const_mul 2) (hφA_int.const_mul delta),
      integral_const_mul, integral_const_mul]
    rfl
  have hdenom_inner_ge : (2 - mu_bar * delta) * I_zero ≤ 2 * I_zero - delta * Q_A := by
    have := mul_le_mul_of_nonneg_left hRayleigh hdelta_pos.le
    linarith
  have hdenom_inner_pos : 0 < 2 * I_zero - delta * Q_A := by
    have hpos : 0 < (2 - mu_bar * delta) * I_zero :=
      mul_pos (by dsimp [delta]; linarith) hφ_pos_energy
    linarith
  have hscale_factor_pos : 0 < ((m : ℝ) + 2) * delta ^ (m + 1) :=
    mul_pos (by positivity) (pow_pos hdelta_pos (m + 1))
  have hDen_eq' : simplexEnergy (m + 2) (1 + eps) F =
      ((m : ℝ) + 2) * delta ^ (m + 1) * (2 * I_zero - delta * Q_A) := by
    change simplexEnergy (m + 2) (1 + eps) (activeTubeLift (1 - eps) φ) = _
    rw [hDen]
    change ((m : ℝ) + 2) * delta ^ (m + 1) *
      (∫ u in standardSimplex (m + 1), φ u * ψ u) = _
    rw [hφψ_eq]
  have hNum_eq' : totalTruncatedMarginalEnergy eps F =
      ((m : ℝ) + 2) * delta ^ (m + 1) * R_A := hNum
  have hF_adm : IsAdmissibleSimplexTest (m + 2) (1 + eps) F :=
    ⟨hF2, hF1, by rw [hDen_eq']; exact mul_pos hscale_factor_pos hdenom_inner_pos⟩
  -- Apply `L^2` Cauchy-Schwarz `(∫ φ ψ)^2 ≤ (∫ φ^2) (∫ ψ^2)`.
  have hcs := sq_setIntegral_mul_le_mul_setIntegral_sq hKm hφ2_int hψ2_int hφψ_int
  change (∫ u in standardSimplex (m + 1), φ u * ψ u) ^ 2 ≤ I_zero * R_A at hcs
  rw [hφψ_eq] at hcs
  have hquot_ge : 2 - mu_bar * delta ≤
      totalTruncatedMarginalEnergy eps F / simplexEnergy (m + 2) (1 + eps) F := by
    rw [hNum_eq', hDen_eq', mul_div_mul_left _ _ hscale_factor_pos.ne']
    rw [le_div_iff₀ hdenom_inner_pos]
    have h1 : (2 - mu_bar * delta) * I_zero * (2 * I_zero - delta * Q_A) ≤
        (2 * I_zero - delta * Q_A) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hdenom_inner_ge hdenom_inner_pos.le
    have h2 : (2 - mu_bar * delta) * (2 * I_zero - delta * Q_A) * I_zero ≤
        I_zero * R_A := by linarith
    exact le_of_mul_le_mul_left (by linarith) hφ_pos_energy
  refine le_trans hquot_ge ?_
  unfold enlargedMaynardConstant
  exact le_csSup (bddAbove_enlargedMaynardSet m heps_nonneg heps_hi) ⟨F, hF_adm, rfl⟩

end TruthMines.TwinPrimeActiveTubeBounds
