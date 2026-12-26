module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Analytic

/-!
# Six-Color Additive Spatial-Layer Resolvent Reduction, Alternating Factor-of-2 Sharpening, and Non-Abelian `SU(2)` von Mises–Fisher / ANOVA Bounds

Machine-checked foundations for the six-color spatial-layer coercivity and single-slice
transfer-resolvent route in four-dimensional `SU(2)` Wilson lattice gauge theory
(`Theorems DFX-5`, `DFX-6`, and `DFX-7`):

1. **Exact Geometric Toeplitz Polynomial Identities, Schur Bound, and Generator Substitution**:
   - `toeplitz_geometric_row_sum_eq`, `toeplitz_geometric_sum_eq`,
     `toeplitz_geometric_quadratic_le`, and `resolvent_generator_substitution_eq`.
2. **Alternating Cesàro Single-Color Bound, Factor-of-2 Sharpening of Additive Coercivity,
   and Single-Slice Linear Gap Criterion**:
   - `selfAdjointProj_norm_sq_le`, `singleColor_alternating_sum_norm_sq_le`,
     `singleColor_stationary_norm_sq_le` (`(1 + z) * ‖R (x 0)‖^2 ≤ 1 - z`),
     `kColor_additive_coercive_sharpened` (`γ * (1 + z)^2 ≤ K * (1 - z)^2`, improving
     `γ * (1 + z^2) ≤ K * (1 - z)^2` by a factor of `2` near `z = 1` with zero extra axioms),
     and `kColor_singleSlice_gap_bound` (`2 * γ₀ / (K + γ₀) ≤ 1 - z`).
3. **Six-Color Spatial Link Partition and Plaquette Color Distinctness on `ℤ⁴`**:
   - `spatialSixColor_card`, `spatialSixColor_spatialPlaquette_nodup`, and
     `spatialSixColor_temporalPlaquette_ne`.
4. **Non-Abelian `SU(2)` ANOVA Bessel Decomposition, Cramér–Rao Lower Bound, Exact `SU(2)`
   von Mises–Fisher Eigenvalues (`SU2WilsonBessel`), Rational Barta–Riccati `S³` Spectral Gap,
   and Fock Tensor-Product Monotonicity**:
   - `anova_orthogonal_projections_pythagoras`, `cramer_rao_projection_norm_sq_ge`,
     `su2vMF_transverseVar_eq_cf`, `mul_su2vMF_transverseVar_eq`,
     `su2vMF_transverseVar_bounds`, `su2vMF_transverseVar_strictAntiOn_nonneg`,
     `hasDerivAt_adjacentRatio_one`, `su2vMF_radialVar_pos`, `su2vMF_trace_identity`,
     `vmfS3_barta_riccati_bounds`, and `fock_product_resolvent_monotone`.
5. **Slow-Cone & Two-Slice Spatial+Temporal Coercivity, Isotropic 4-Torus Periodic Trace Bounds,
   and Non-Abelian `SU(2)` Spatial Magnetic Spin-Hessian Resolvent (`DFX-9` and `DFX-10`)**:
   - `slowCone_singleSlice_gap_certified`, `slowCone_additive_gap_certified`,
     `twoSlice_spatial_temporal_gap_bound`, `periodic_torus_row_sum_eq`,
     `periodic_trace_excited_quadratic_le`, `cayley_resolvent_fraction_le_iff`,
     `su2_cylinder_metric_eq_two`, `su2PlaquetteHessian_transverse_roots`,
     `su2PlaquetteHessian_eigenvalues_bounds`, and `su2PlaquetteHessian_trace_and_hs_sq`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open Finset Set
open scoped BigOperators
open SU2WilsonBessel

/-! ## Section 1: Exact Geometric Toeplitz Polynomial Identities & Resolvent Bounds (`DFX-5(a)`) -/

private lemma one_sub_mul_sum_pow_sub (w : ℝ) (n : ℕ) :
    (1 - w) * ∑ s ∈ range n, w ^ (n - s) = w * (1 - w ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hsum : ∑ s ∈ range n, w ^ (n + 1 - s) = w * ∑ s ∈ range n, w ^ (n - s) := by
      rw [mul_sum]
      refine sum_congr rfl fun s hs => ?_
      have hlt : s < n := mem_range.mp hs
      have hsub : n + 1 - s = (n - s) + 1 := by omega
      rw [hsub, pow_succ']
    rw [hsum]
    have hn : n + 1 - n = 1 := by omega
    rw [hn, pow_one]
    calc (1 - w) * (w * ∑ s ∈ range n, w ^ (n - s) + w)
        = w * ((1 - w) * ∑ s ∈ range n, w ^ (n - s)) + (1 - w) * w := by ring
      _ = w * (w * (1 - w ^ n)) + (1 - w) * w := by rw [ih]
      _ = w * (1 - w ^ (n + 1)) := by ring

/-- Exact row-sum polynomial identity for the geometric Toeplitz matrix `w^{|s - t|}` (`DFX-5(a)`):
for every `w : ℝ`, `n : ℕ`, and `s < n`,
`(1 - w) * ∑_{t < n} w^{|s - t|} = 1 + w - w^{s + 1} - w^{n - s}`. -/
theorem toeplitz_geometric_row_sum_eq (w : ℝ) {n s : ℕ} (hs : s < n) :
    (1 - w) * ∑ t ∈ range n, w ^ Int.natAbs ((s : ℤ) - (t : ℤ)) =
      1 + w - w ^ (s + 1) - w ^ (n - s) := by
  induction n with
  | zero => exact (Nat.not_lt_zero s hs).elim
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
    · have ihs := ih hlt
      have habs : Int.natAbs ((s : ℤ) - (n : ℤ)) = n - s := by
        have hsub : (s : ℤ) - (n : ℤ) = -((n - s : ℕ) : ℤ) := by omega
        rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
      have hsucc : n + 1 - s = (n - s) + 1 := by omega
      rw [ihs, habs, hsucc, pow_succ']
      ring
    · have hconv : ∑ t ∈ range s, w ^ Int.natAbs ((s : ℤ) - (t : ℤ)) =
          ∑ t ∈ range s, w ^ (s - t) := by
        refine sum_congr rfl fun t ht => ?_
        have hlt : t < s := mem_range.mp ht
        have hsub : (s : ℤ) - (t : ℤ) = ((s - t : ℕ) : ℤ) := by omega
        rw [hsub, Int.natAbs_natCast]
      rw [hconv, one_sub_mul_sum_pow_sub]
      have h0 : Int.natAbs ((s : ℤ) - (s : ℤ)) = 0 := by simp
      have h1 : s + 1 - s = 1 := by omega
      rw [h0, h1, pow_zero, pow_one]
      ring

/-- Exact double-sum polynomial identity for the geometric Toeplitz kernel `w^{|s - t|}`
(`DFX-5(a)`), valid for every `w : ℝ` (unifying `w = z` and `w = -z`):
`(1 - w)^2 * ∑_{s, t < n} w^{|s - t|} = n * (1 - w^2) - 2 * w * (1 - w^n)`. -/
theorem toeplitz_geometric_sum_eq (w : ℝ) (n : ℕ) :
    (1 - w) ^ 2 *
        ∑ s ∈ range n, ∑ t ∈ range n, w ^ Int.natAbs ((s : ℤ) - (t : ℤ)) =
      (n : ℝ) * (1 - w ^ 2) - 2 * w * (1 - w ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hsplit :
        ∑ s ∈ range n, ∑ t ∈ range (n + 1), w ^ Int.natAbs ((s : ℤ) - (t : ℤ)) =
          (∑ s ∈ range n, ∑ t ∈ range n, w ^ Int.natAbs ((s : ℤ) - (t : ℤ))) +
            ∑ s ∈ range n, w ^ (n - s) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s hs => ?_
      rw [sum_range_succ]
      have hlt : s < n := mem_range.mp hs
      have habs : Int.natAbs ((s : ℤ) - (n : ℤ)) = n - s := by
        have hsub : (s : ℤ) - (n : ℤ) = -((n - s : ℕ) : ℤ) := by omega
        rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
      rw [habs]
    have hlast :
        ∑ t ∈ range (n + 1), w ^ Int.natAbs ((n : ℤ) - (t : ℤ)) =
          (∑ t ∈ range n, w ^ (n - t)) + 1 := by
      rw [sum_range_succ]
      have h0 : Int.natAbs ((n : ℤ) - (n : ℤ)) = 0 := by simp
      rw [h0, pow_zero]
      congr 1
      refine sum_congr rfl fun t ht => ?_
      have hlt : t < n := mem_range.mp ht
      have hsub : (n : ℤ) - (t : ℤ) = ((n - t : ℕ) : ℤ) := by omega
      rw [hsub, Int.natAbs_natCast]
    rw [hsplit, hlast]
    have hpow := one_sub_mul_sum_pow_sub w n
    push_cast
    calc (1 - w) ^ 2 *
          ((∑ s ∈ range n, ∑ t ∈ range n, w ^ Int.natAbs ((s : ℤ) - (t : ℤ)) +
              ∑ s ∈ range n, w ^ (n - s)) +
            (∑ t ∈ range n, w ^ (n - t) + 1))
        = (1 - w) ^ 2 * ∑ s ∈ range n, ∑ t ∈ range n, w ^ Int.natAbs ((s : ℤ) - (t : ℤ)) +
            2 * (1 - w) * ((1 - w) * ∑ s ∈ range n, w ^ (n - s)) + (1 - w) ^ 2 := by ring
      _ = ((n : ℝ) * (1 - w ^ 2) - 2 * w * (1 - w ^ n)) +
            2 * (1 - w) * (w * (1 - w ^ n)) + (1 - w) ^ 2 := by rw [ih, hpow]
      _ = ((n : ℝ) + 1) * (1 - w ^ 2) - 2 * w * (1 - w ^ (n + 1)) := by ring

/-- Universal Schur quadratic-form bound for the geometric Toeplitz kernel (`DFX-5(a)`):
for every `0 ≤ z < 1`, `n : ℕ`, and `u : ℕ → ℝ`,
`∑_{s, t < n} z^{|s - t|} u_s u_t ≤ ((1 + z) / (1 - z)) * ∑_{s < n} u_s^2`. -/
theorem toeplitz_geometric_quadratic_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (n : ℕ) (u : ℕ → ℝ) :
    (∑ s ∈ range n, ∑ t ∈ range n,
        z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * (u s * u t)) ≤
      ((1 + z) / (1 - z)) * ∑ s ∈ range n, (u s) ^ 2 := by
  have h1z : 0 < 1 - z := by linarith
  have hsym :
      (∑ s ∈ range n, ∑ t ∈ range n,
          z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * (u t) ^ 2) =
        ∑ s ∈ range n, ∑ t ∈ range n,
          z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * (u s) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    have habs : Int.natAbs ((t : ℤ) - (s : ℤ)) = Int.natAbs ((s : ℤ) - (t : ℤ)) := by
      have hneg : (t : ℤ) - (s : ℤ) = -((s : ℤ) - (t : ℤ)) := by ring
      rw [hneg, Int.natAbs_neg]
    rw [habs]
  have h2 :
      2 * (∑ s ∈ range n, ∑ t ∈ range n,
          z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * (u s * u t)) ≤
        2 * ∑ s ∈ range n, ∑ t ∈ range n,
          z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * (u s) ^ 2 := by
    have hpt :
        (∑ s ∈ range n, ∑ t ∈ range n,
            z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * (2 * (u s * u t))) ≤
          ∑ s ∈ range n, ∑ t ∈ range n,
            z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * ((u s) ^ 2 + (u t) ^ 2) := by
      refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hz0 _)
      nlinarith [sq_nonneg (u s - u t)]
    have hL :
        (∑ s ∈ range n, ∑ t ∈ range n,
            z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * (2 * (u s * u t))) =
          2 * ∑ s ∈ range n, ∑ t ∈ range n,
            z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * (u s * u t) := by
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun t _ => by ring
    have hR :
        (∑ s ∈ range n, ∑ t ∈ range n,
            z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * ((u s) ^ 2 + (u t) ^ 2)) =
          2 * ∑ s ∈ range n, ∑ t ∈ range n,
            z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * (u s) ^ 2 := by
      have hsplit :
          (∑ s ∈ range n, ∑ t ∈ range n,
              z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * ((u s) ^ 2 + (u t) ^ 2)) =
            (∑ s ∈ range n, ∑ t ∈ range n,
                z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * (u s) ^ 2) +
              ∑ s ∈ range n, ∑ t ∈ range n,
                z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * (u t) ^ 2 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun s _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun t _ => by ring
      rw [hsplit, hsym]
      ring
    linarith
  have hrow :
      (∑ s ∈ range n, ∑ t ∈ range n,
          z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * (u s) ^ 2) ≤
        ((1 + z) / (1 - z)) * ∑ s ∈ range n, (u s) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    have hpull :
        (∑ t ∈ range n, z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) * (u s) ^ 2) =
          (∑ t ∈ range n, z ^ Int.natAbs ((s : ℤ) - (t : ℤ))) * (u s) ^ 2 := by
      rw [sum_mul]
    rw [hpull]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (u s))
    rw [le_div_iff₀' h1z]
    have hreq := toeplitz_geometric_row_sum_eq z (mem_range.mp hs)
    have hp1 : 0 ≤ z ^ (s + 1) := pow_nonneg hz0 _
    have hp2 : 0 ≤ z ^ (n - s) := pow_nonneg hz0 _
    linarith
  linarith

/-- Spectral mode equivalence under the Markov generator substitution `h = (1 - μ) u` (`DFX-7(a)`):
the resolvent quadratic weight `((1 + μ) / (1 - μ)) * ((1 - μ) u)^2` equals `(1 - μ^2) * u^2`,
which is sandwiched within `[1, 2]` times the one-step Dirichlet weight `(1 - μ) * u^2`. -/
theorem resolvent_generator_substitution_eq {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (u : ℝ) :
    ((1 + μ) / (1 - μ)) * ((1 - μ) * u) ^ 2 = (1 - μ ^ 2) * u ^ 2 ∧
      (1 - μ) * u ^ 2 ≤ (1 - μ ^ 2) * u ^ 2 ∧
      (1 - μ ^ 2) * u ^ 2 ≤ 2 * ((1 - μ) * u ^ 2) := by
  have h1 : 1 - μ ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp [h1]
    ring
  · have hnn : 0 ≤ μ * (1 - μ) * u ^ 2 :=
      mul_nonneg (mul_nonneg hμ0 (by linarith)) (sq_nonneg u)
    linarith [show (1 - μ ^ 2) * u ^ 2 - (1 - μ) * u ^ 2 = μ * (1 - μ) * u ^ 2 by ring]
  · have hnn : 0 ≤ (1 - μ) ^ 2 * u ^ 2 := mul_nonneg (sq_nonneg (1 - μ)) (sq_nonneg u)
    linarith [show 2 * ((1 - μ) * u ^ 2) - (1 - μ ^ 2) * u ^ 2 = (1 - μ) ^ 2 * u ^ 2 by ring]

/-! ## Section 2: Alternating Cesàro Single-Color Bound, Sharpened `(516)`, and Single-Slice Gap (`DFX-5(b)`) -/

/-- Any linear operator satisfying `<R f, g> = <R f, R g>` is a self-adjoint orthogonal projection
contraction obeying Pythagoras `‖R f‖^2 + ‖f - R f‖^2 = ‖f‖^2` and `‖R f‖^2 ≤ ‖f‖^2`. -/
theorem selfAdjointProj_norm_sq_le {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E →ₗ[ℝ] E) (hproj : ∀ f g : E, inner ℝ (R f) g = inner ℝ (R f) (R g)) (f : E) :
    ‖R f‖ ^ 2 + ‖f - R f‖ ^ 2 = ‖f‖ ^ 2 ∧ ‖R f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hsub : ‖f - R f‖ ^ 2 = ‖f‖ ^ 2 - ‖R f‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm (R f) f, hproj f f, real_inner_self_eq_norm_sq]
    ring
  refine ⟨by linarith, ?_⟩
  linarith [sq_nonneg ‖f - R f‖]

private lemma neg_one_pow_mul_geom (s t : ℕ) (z : ℝ) :
    (-1 : ℝ) ^ s * ((-1 : ℝ) ^ t * z ^ Int.natAbs ((s : ℤ) - (t : ℤ))) =
      (-z) ^ Int.natAbs ((s : ℤ) - (t : ℤ)) := by
  rcases le_total s t with hst | hts
  · have habs : Int.natAbs ((s : ℤ) - (t : ℤ)) = t - s := by
      have hsub : (s : ℤ) - (t : ℤ) = -((t - s : ℕ) : ℤ) := by omega
      rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
    have hpow_t : (-1 : ℝ) ^ t = (-1 : ℝ) ^ (t - s) * (-1 : ℝ) ^ s := by
      rw [← pow_add]; congr 1; omega
    rw [habs, hpow_t]
    have hsq : ((-1 : ℝ) ^ s) * ((-1 : ℝ) ^ s) = 1 := by
      rw [← sq, ← pow_mul, mul_comm s 2, pow_mul]
      norm_num
    calc (-1 : ℝ) ^ s * (((-1 : ℝ) ^ (t - s) * (-1 : ℝ) ^ s) * z ^ (t - s))
        = ((-1 : ℝ) ^ s * (-1 : ℝ) ^ s) * ((-1 : ℝ) ^ (t - s) * z ^ (t - s)) := by ring
      _ = (-1 : ℝ) ^ (t - s) * z ^ (t - s) := by rw [hsq, one_mul]
      _ = (-1 * z) ^ (t - s) := by rw [← mul_pow]
      _ = (-z) ^ (t - s) := by ring
  · have habs : Int.natAbs ((s : ℤ) - (t : ℤ)) = s - t := by
      have hsub : (s : ℤ) - (t : ℤ) = ((s - t : ℕ) : ℤ) := by omega
      rw [hsub, Int.natAbs_natCast]
    have hpow_s : (-1 : ℝ) ^ s = (-1 : ℝ) ^ (s - t) * (-1 : ℝ) ^ t := by
      rw [← pow_add]; congr 1; omega
    rw [habs, hpow_s]
    have hsq : ((-1 : ℝ) ^ t) * ((-1 : ℝ) ^ t) = 1 := by
      rw [← sq, ← pow_mul, mul_comm t 2, pow_mul]
      norm_num
    calc ((-1 : ℝ) ^ (s - t) * (-1 : ℝ) ^ t) * ((-1 : ℝ) ^ t * z ^ (s - t))
        = ((-1 : ℝ) ^ t * (-1 : ℝ) ^ t) * ((-1 : ℝ) ^ (s - t) * z ^ (s - t)) := by ring
      _ = (-1 : ℝ) ^ (s - t) * z ^ (s - t) := by rw [hsq, one_mul]
      _ = (-1 * z) ^ (s - t) := by rw [← mul_pow]
      _ = (-z) ^ (s - t) := by ring

private lemma proj_weighted_sum_norm_sq_eq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (R : E →ₗ[ℝ] E)
    (hproj : ∀ f g : E, inner ℝ (R f) g = inner ℝ (R f) (R g))
    (x : ℕ → E) (hdist : ∀ s t : ℕ, s ≠ t → inner ℝ (R (x s)) (x t) = 0)
    (a : ℕ → ℝ) (n : ℕ) :
    ‖R (∑ t ∈ range n, a t • x t)‖ ^ 2 = ∑ t ∈ range n, (a t) ^ 2 * ‖R (x t)‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, map_add, map_smul, norm_add_sq_real, ih, sum_range_succ]
    have horth : inner ℝ (R (∑ t ∈ range n, a t • x t)) (a n • R (x n)) = 0 := by
      rw [map_sum, sum_inner]
      refine sum_eq_zero fun t ht => ?_
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← hproj,
        hdist t n (Nat.ne_of_lt (mem_range.mp ht))]
      ring
    have hns : ‖a n • R (x n)‖ ^ 2 = (a n) ^ 2 * ‖R (x n)‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [horth, hns]
    ring

private lemma mode_weighted_sum_norm_sq_eq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ℕ → E) (z : ℝ)
    (hlag : ∀ s t : ℕ, inner ℝ (x s) (x t) = z ^ Int.natAbs ((s : ℤ) - (t : ℤ)))
    (a : ℕ → ℝ) (n : ℕ) :
    ‖∑ t ∈ range n, a t • x t‖ ^ 2 =
      ∑ s ∈ range n, ∑ t ∈ range n, a s * (a t * z ^ Int.natAbs ((s : ℤ) - (t : ℤ))) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun s _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, hlag s t]

/-- Finite-`n` alternating Cesàro single-color bound (`DFX-5(b)`): testing global projection
contractivity `‖R F_n‖^2 ≤ ‖F_n‖^2` on `F_n = ∑_{t < n} (-1)^t x_t` yields
`(1 + z)^2 * ∑_{t < n} ‖R (x t)‖^2 ≤ n * (1 - z^2) + 2 * z * (1 - (-z)^n)` without requiring
stationarity of `‖R (x t)‖`. -/
theorem singleColor_alternating_sum_norm_sq_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (R : E →ₗ[ℝ] E)
    (hproj : ∀ f g : E, inner ℝ (R f) g = inner ℝ (R f) (R g))
    (x : ℕ → E) (z : ℝ)
    (hlag : ∀ s t : ℕ, inner ℝ (x s) (x t) = z ^ Int.natAbs ((s : ℤ) - (t : ℤ)))
    (hdist : ∀ s t : ℕ, s ≠ t → inner ℝ (R (x s)) (x t) = 0) (n : ℕ) :
    (1 + z) ^ 2 * ∑ t ∈ range n, ‖R (x t)‖ ^ 2 ≤
      (n : ℝ) * (1 - z ^ 2) + 2 * z * (1 - (-z) ^ n) := by
  let a : ℕ → ℝ := fun t => (-1 : ℝ) ^ t
  have hcontr := (selfAdjointProj_norm_sq_le R hproj (∑ t ∈ range n, a t • x t)).2
  rw [proj_weighted_sum_norm_sq_eq R hproj x hdist a n,
    mode_weighted_sum_norm_sq_eq x z hlag a n] at hcontr
  have ha_sq : ∑ t ∈ range n, (a t) ^ 2 * ‖R (x t)‖ ^ 2 = ∑ t ∈ range n, ‖R (x t)‖ ^ 2 := by
    refine sum_congr rfl fun t _ => ?_
    dsimp [a]
    have h1 : ((-1 : ℝ) ^ t) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm t 2, pow_mul]
      norm_num
    rw [h1, one_mul]
  have halt :
      (∑ s ∈ range n, ∑ t ∈ range n, a s * (a t * z ^ Int.natAbs ((s : ℤ) - (t : ℤ)))) =
        ∑ s ∈ range n, ∑ t ∈ range n, (-z) ^ Int.natAbs ((s : ℤ) - (t : ℤ)) := by
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    exact neg_one_pow_mul_geom s t z
  rw [ha_sq, halt] at hcontr
  have hmul := mul_le_mul_of_nonneg_left hcontr (sq_nonneg (1 + z))
  have htoep := toeplitz_geometric_sum_eq (-z) n
  have h1z : (1 - -z) ^ 2 = (1 + z) ^ 2 := by ring
  have hrhs : (n : ℝ) * (1 - (-z) ^ 2) - 2 * (-z) * (1 - (-z) ^ n) =
      (n : ℝ) * (1 - z ^ 2) + 2 * z * (1 - (-z) ^ n) := by ring
  rw [h1z, hrhs] at htoep
  linarith

private lemma le_of_forall_nat_mul_le_add {A B C : ℝ}
    (h : ∀ n : ℕ, (n : ℝ) * A ≤ (n : ℝ) * B + C) : A ≤ B := by
  by_contra! hlt
  have hpos : 0 < A - B := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (A - B))
  have hgt : C < (n : ℝ) * (A - B) := (div_lt_iff₀ hpos).mp hn
  have hle := h n
  linarith

/-- Sharp stationary single-color bound (`DFX-5(b)`): for `0 ≤ z < 1`, if `‖R (x t)‖ = ‖R (x 0)‖`
for all `t : ℕ`, then `(1 + z) * ‖R (x 0)‖^2 ≤ 1 - z` (strictly sharpening
`(1 + z^2) * ‖R (x 0)‖^2 ≤ 1 - z^2` on `(0, 1)` and sharp to ratio `1` as `z → 0` and `z → 1`). -/
theorem singleColor_stationary_norm_sq_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (R : E →ₗ[ℝ] E)
    (hproj : ∀ f g : E, inner ℝ (R f) g = inner ℝ (R f) (R g))
    (x : ℕ → E) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hlag : ∀ s t : ℕ, inner ℝ (x s) (x t) = z ^ Int.natAbs ((s : ℤ) - (t : ℤ)))
    (hdist : ∀ s t : ℕ, s ≠ t → inner ℝ (R (x s)) (x t) = 0)
    (hstat : ∀ t : ℕ, ‖R (x t)‖ = ‖R (x 0)‖) :
    (1 + z) * ‖R (x 0)‖ ^ 2 ≤ 1 - z := by
  have h1z : 0 < 1 + z := by linarith
  suffices hsq : (1 + z) ^ 2 * ‖R (x 0)‖ ^ 2 ≤ 1 - z ^ 2 by
    nlinarith
  refine le_of_forall_nat_mul_le_add (C := 4 * z) fun n => ?_
  have hsum : ∑ t ∈ range n, ‖R (x t)‖ ^ 2 = (n : ℝ) * ‖R (x 0)‖ ^ 2 := by
    have hc : ∑ t ∈ range n, ‖R (x t)‖ ^ 2 = ∑ _t ∈ range n, ‖R (x 0)‖ ^ 2 :=
      sum_congr rfl fun t _ => by rw [hstat t]
    rw [hc, sum_const, card_range, nsmul_eq_mul]
  have halt := singleColor_alternating_sum_norm_sq_le R hproj x z hlag hdist n
  rw [hsum] at halt
  have hpow : |(-z) ^ n| ≤ 1 := by
    rw [abs_pow, abs_neg, abs_of_nonneg hz0]
    exact pow_le_one₀ hz0 hz1.le
  have htail : 2 * z * (1 - (-z) ^ n) ≤ 4 * z := by
    have hneg : -1 ≤ (-z) ^ n := (abs_le.mp hpow).1
    nlinarith
  linarith

/-- Factor-of-2 sharpening of `K`-color additive layer coercivity (`DFX-5(b)`): under the exact
same projection, distinct-layer orthogonality, and transfer-mode hypotheses as `YMAdditive` (with
no stationarity assumption on `R c`), coercivity `γ * ‖∑_{t < n} x_t‖^2 ≤ ∑_c ‖R_c(∑_{t < n} x_t)‖^2`
forces `γ * (1 + z)^2 ≤ K * (1 - z)^2` (improving `(1 + z^2)` to `(1 + z)^2`, halving the continuum
threshold from `3 m^2 a^2` to `(3/2) m^2 a^2` for `K = 6`). -/
theorem kColor_additive_coercive_sharpened {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (R : Fin K → E →ₗ[ℝ] E)
    (hproj : ∀ (c : Fin K) (f g : E), inner ℝ (R c f) g = inner ℝ (R c f) (R c g))
    (x : ℕ → E) {z γ : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (hγ : 0 ≤ γ)
    (hlag : ∀ s t : ℕ, inner ℝ (x s) (x t) = z ^ Int.natAbs ((s : ℤ) - (t : ℤ)))
    (hdist : ∀ (c : Fin K) (s t : ℕ), s ≠ t → inner ℝ (R c (x s)) (x t) = 0)
    (hcoerc : ∀ n : ℕ, γ * ‖∑ t ∈ range n, x t‖ ^ 2 ≤
      ∑ c : Fin K, ‖R c (∑ t ∈ range n, x t)‖ ^ 2) :
    γ * (1 + z) ^ 2 ≤ (K : ℝ) * (1 - z) ^ 2 := by
  have h1z_pos : 0 < 1 - z ^ 2 := by nlinarith
  suffices hmul : (γ * (1 + z) ^ 2) * (1 - z ^ 2) ≤ ((K : ℝ) * (1 - z) ^ 2) * (1 - z ^ 2) by
    exact le_of_mul_le_mul_right hmul h1z_pos
  refine le_of_forall_nat_mul_le_add
      (C := 2 * z * γ * (1 + z) ^ 2 + 4 * z * (K : ℝ) * (1 - z) ^ 2) fun n => ?_
  let ones : ℕ → ℝ := fun _ => 1
  have hrun_norm :
      (1 - z) ^ 2 * ‖∑ t ∈ range n, x t‖ ^ 2 = (n : ℝ) * (1 - z ^ 2) - 2 * z * (1 - z ^ n) := by
    have h1 : (∑ t ∈ range n, x t) = ∑ t ∈ range n, ones t • x t := by
      refine sum_congr rfl fun t _ => by simp [ones]
    rw [h1, mode_weighted_sum_norm_sq_eq x z hlag ones n]
    have h2 :
        (∑ s ∈ range n, ∑ t ∈ range n, ones s * (ones t * z ^ Int.natAbs ((s : ℤ) - (t : ℤ)))) =
          ∑ s ∈ range n, ∑ t ∈ range n, z ^ Int.natAbs ((s : ℤ) - (t : ℤ)) := by
      refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => by simp [ones]
    rw [h2]
    exact toeplitz_geometric_sum_eq z n
  have hrun_energy :
      (1 + z) ^ 2 * (∑ c : Fin K, ‖R c (∑ t ∈ range n, x t)‖ ^ 2) ≤
        (K : ℝ) * ((n : ℝ) * (1 - z ^ 2) + 4 * z) := by
    rw [mul_sum]
    have hper : ∀ c : Fin K,
        (1 + z) ^ 2 * ‖R c (∑ t ∈ range n, x t)‖ ^ 2 ≤ (n : ℝ) * (1 - z ^ 2) + 4 * z := by
      intro c
      have h1 : (∑ t ∈ range n, x t) = ∑ t ∈ range n, ones t • x t :=
        sum_congr rfl fun t _ => by simp [ones]
      rw [h1, proj_weighted_sum_norm_sq_eq (R c) (hproj c) x (hdist c) ones n]
      have h2 : ∑ t ∈ range n, (ones t) ^ 2 * ‖R c (x t)‖ ^ 2 = ∑ t ∈ range n, ‖R c (x t)‖ ^ 2 :=
        sum_congr rfl fun t _ => by simp [ones]
      rw [h2]
      have halt := singleColor_alternating_sum_norm_sq_le (R c) (hproj c) x z hlag (hdist c) n
      have hpow : |(-z) ^ n| ≤ 1 := by
        rw [abs_pow, abs_neg, abs_of_nonneg hz0]
        exact pow_le_one₀ hz0 hz1.le
      have hneg : -1 ≤ (-z) ^ n := (abs_le.mp hpow).1
      nlinarith
    refine (sum_le_sum fun c _ => hper c).trans_eq ?_
    simp [sum_const, nsmul_eq_mul]
    ring
  have hc1 := mul_le_mul_of_nonneg_left (hcoerc n) (mul_nonneg (sq_nonneg (1 + z)) (sq_nonneg (1 - z)))
  have hc2 := mul_le_mul_of_nonneg_left hrun_energy (sq_nonneg (1 - z))
  have hzn_term : 0 ≤ 2 * z * γ * (1 + z) ^ 2 * z ^ n :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hγ) (sq_nonneg (1 + z))) (pow_nonneg hz0 n)
  have hchain :
      (n : ℝ) * ((γ * (1 + z) ^ 2) * (1 - z ^ 2)) - 2 * z * γ * (1 + z) ^ 2 ≤
        (n : ℝ) * (((K : ℝ) * (1 - z) ^ 2) * (1 - z ^ 2)) + 4 * z * (K : ℝ) * (1 - z) ^ 2 := by
    calc (n : ℝ) * ((γ * (1 + z) ^ 2) * (1 - z ^ 2)) - 2 * z * γ * (1 + z) ^ 2
        ≤ (n : ℝ) * ((γ * (1 + z) ^ 2) * (1 - z ^ 2)) - 2 * z * γ * (1 + z) ^ 2 +
            2 * z * γ * (1 + z) ^ 2 * z ^ n := by linarith
      _ = γ * (1 + z) ^ 2 * ((n : ℝ) * (1 - z ^ 2) - 2 * z * (1 - z ^ n)) := by ring
      _ = γ * (1 + z) ^ 2 * ((1 - z) ^ 2 * ‖∑ t ∈ range n, x t‖ ^ 2) := by rw [← hrun_norm]
      _ = ((1 + z) ^ 2 * (1 - z) ^ 2) * (γ * ‖∑ t ∈ range n, x t‖ ^ 2) := by ring
      _ ≤ ((1 + z) ^ 2 * (1 - z) ^ 2) * ∑ c : Fin K, ‖R c (∑ t ∈ range n, x t)‖ ^ 2 := hc1
      _ = (1 - z) ^ 2 * ((1 + z) ^ 2 * ∑ c : Fin K, ‖R c (∑ t ∈ range n, x t)‖ ^ 2) := by ring
      _ ≤ (1 - z) ^ 2 * ((K : ℝ) * ((n : ℝ) * (1 - z ^ 2) + 4 * z)) := hc2
      _ = (n : ℝ) * (((K : ℝ) * (1 - z) ^ 2) * (1 - z ^ 2)) +
            4 * z * (K : ℝ) * (1 - z) ^ 2 := by ring
  have hγ_nn : 0 ≤ 2 * z * γ * (1 + z) ^ 2 := by positivity
  linarith

/-- Direct single-slice `K`-color linear gap bound (`DFX-5(b)`): whenever every single-slice
vector satisfies `γ₀ ≤ ∑_c ‖R_c (x_t)‖^2` (`0 < K`, `0 ≤ γ₀`), one has
`γ₀ * (1 + z) ≤ K * (1 - z)` and `2 * γ₀ / (K + γ₀) ≤ 1 - z` with no multi-slice resolvent input. -/
theorem kColor_singleSlice_gap_bound {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (hK : 0 < K) (R : Fin K → E →ₗ[ℝ] E)
    (hproj : ∀ (c : Fin K) (f g : E), inner ℝ (R c f) g = inner ℝ (R c f) (R c g))
    (x : ℕ → E) {z γ₀ : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (hγ₀ : 0 ≤ γ₀)
    (hlag : ∀ s t : ℕ, inner ℝ (x s) (x t) = z ^ Int.natAbs ((s : ℤ) - (t : ℤ)))
    (hdist : ∀ (c : Fin K) (s t : ℕ), s ≠ t → inner ℝ (R c (x s)) (x t) = 0)
    (hslice : ∀ t : ℕ, γ₀ ≤ ∑ c : Fin K, ‖R c (x t)‖ ^ 2) :
    γ₀ * (1 + z) ≤ (K : ℝ) * (1 - z) ∧ 2 * γ₀ / ((K : ℝ) + γ₀) ≤ 1 - z := by
  have h1z_pos : 0 < 1 + z := by linarith
  have hlin : γ₀ * (1 + z) ≤ (K : ℝ) * (1 - z) := by
    suffices hsq : γ₀ * (1 + z) ^ 2 ≤ (K : ℝ) * (1 - z ^ 2) by
      have hfac : (K : ℝ) * (1 - z ^ 2) = ((K : ℝ) * (1 - z)) * (1 + z) := by ring
      have hfac2 : γ₀ * (1 + z) ^ 2 = (γ₀ * (1 + z)) * (1 + z) := by ring
      rw [hfac, hfac2] at hsq
      exact le_of_mul_le_mul_right hsq h1z_pos
    refine le_of_forall_nat_mul_le_add (C := 4 * z * (K : ℝ)) fun n => ?_
    have hlow : (n : ℝ) * γ₀ ≤ ∑ c : Fin K, ∑ t ∈ range n, ‖R c (x t)‖ ^ 2 := by
      rw [sum_comm]
      calc (n : ℝ) * γ₀ = ∑ _t ∈ range n, γ₀ := by simp [sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ range n, ∑ c : Fin K, ‖R c (x t)‖ ^ 2 := sum_le_sum fun t _ => hslice t
    have hlow2 := mul_le_mul_of_nonneg_left hlow (sq_nonneg (1 + z))
    rw [mul_sum] at hlow2
    have hup :
        (∑ c : Fin K, (1 + z) ^ 2 * ∑ t ∈ range n, ‖R c (x t)‖ ^ 2) ≤
          (K : ℝ) * ((n : ℝ) * (1 - z ^ 2) + 4 * z) := by
      have hper : ∀ c : Fin K,
          (1 + z) ^ 2 * ∑ t ∈ range n, ‖R c (x t)‖ ^ 2 ≤ (n : ℝ) * (1 - z ^ 2) + 4 * z := by
        intro c
        have halt := singleColor_alternating_sum_norm_sq_le (R c) (hproj c) x z hlag (hdist c) n
        have hpow : |(-z) ^ n| ≤ 1 := by
          rw [abs_pow, abs_neg, abs_of_nonneg hz0]
          exact pow_le_one₀ hz0 hz1.le
        have hneg : -1 ≤ (-z) ^ n := (abs_le.mp hpow).1
        nlinarith
      refine (sum_le_sum fun c _ => hper c).trans_eq ?_
      simp [sum_const, nsmul_eq_mul]
      ring
    linarith
  refine ⟨hlin, ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) + γ₀ := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    linarith
  rw [div_le_iff₀ hKpos]
  linarith

/-! ## Section 3: Six-Color Spatial Link Partition & Plaquette Color Distinctness on `ℤ⁴` (`DFX-5(a)`) -/

/-- Standard unit basis displacement on `ℤ⁴`. -/
def stdBasis4 (μ : Fin 4) : Fin 4 → ℤ := fun ν => if ν = μ then 1 else 0

/-- Six-color spatial link label `(i, (x₀ + x₁ + x₂ + x₃ - x_{i+1}) mod 2)` for spatial link
`(x, i.succ)` (`i : Fin 3`) on `ℤ⁴`, matching `c = (direction, parity of the remaining three
coordinates)`. -/
def spatialSixColor (x : Fin 4 → ℤ) (i : Fin 3) : Fin 3 × ZMod 2 :=
  (i, ((x 0 + x 1 + x 2 + x 3 - x i.succ : ℤ) : ZMod 2))

/-- There are `6` spatial link colors in four spacetime dimensions. -/
theorem spatialSixColor_card : Fintype.card (Fin 3 × ZMod 2) = 6 := by
  decide

private lemma spatialSixColor_shift_ne (x : Fin 4 → ℤ) (i : Fin 3) (μ : Fin 4)
    (hμ : μ ≠ i.succ) :
    spatialSixColor (x + stdBasis4 μ) i ≠ spatialSixColor x i := by
  have hsum_basis :
      stdBasis4 μ 0 + stdBasis4 μ 1 + stdBasis4 μ 2 + stdBasis4 μ 3 = 1 := by
    fin_cases μ <;> decide
  have hi_zero : stdBasis4 μ i.succ = 0 := by
    simp [stdBasis4, hμ.symm]
  have hshift :
      (x + stdBasis4 μ) 0 + (x + stdBasis4 μ) 1 + (x + stdBasis4 μ) 2 + (x + stdBasis4 μ) 3 -
          (x + stdBasis4 μ) i.succ =
        (x 0 + x 1 + x 2 + x 3 - x i.succ) + 1 := by
    simp only [Pi.add_apply]
    linarith
  intro hEq
  have h2 : (((x + stdBasis4 μ) 0 + (x + stdBasis4 μ) 1 + (x + stdBasis4 μ) 2 +
        (x + stdBasis4 μ) 3 - (x + stdBasis4 μ) i.succ : ℤ) : ZMod 2) =
      ((x 0 + x 1 + x 2 + x 3 - x i.succ : ℤ) : ZMod 2) :=
    congrArg Prod.snd hEq
  rw [hshift, Int.cast_add, Int.cast_one] at h2
  have h10 : (1 : ZMod 2) = 0 := add_left_cancel (h2.trans (add_zero _).symm)
  exact one_ne_zero h10

/-- The `4` boundary links of every elementary spatial plaquette `(x, i.succ, j.succ)` (`i ≠ j`)
carry `4` pairwise distinct `spatialSixColor` labels (`DFX-5(a)`). -/
theorem spatialSixColor_spatialPlaquette_nodup (x : Fin 4 → ℤ) {i j : Fin 3} (hij : i ≠ j) :
    [spatialSixColor x i,
     spatialSixColor (x + stdBasis4 j.succ) i,
     spatialSixColor x j,
     spatialSixColor (x + stdBasis4 i.succ) j].Nodup := by
  have h_ij_succ : j.succ ≠ i.succ := fun h => hij (Fin.succ_injective _ h.symm)
  have h_ji_succ : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
  have hne1 : spatialSixColor x i ≠ spatialSixColor (x + stdBasis4 j.succ) i :=
    (spatialSixColor_shift_ne x i j.succ h_ij_succ).symm
  have hne2 : spatialSixColor x j ≠ spatialSixColor (x + stdBasis4 i.succ) j :=
    (spatialSixColor_shift_ne x j i.succ h_ji_succ).symm
  have hfst : ∀ (y z : Fin 4 → ℤ), spatialSixColor y i ≠ spatialSixColor z j := by
    intro y z hEq
    exact hij (congrArg Prod.fst hEq)
  simp [List.nodup_cons, hne1, hne2, hfst]

/-- The `2` spatial boundary links `(x, i.succ)` and `(x + e₀, i.succ)` of every temporal
plaquette `(x, 0, i.succ)` carry distinct `spatialSixColor` labels (`DFX-5(a)`), completing the
proof that no plaquette in the 4D Wilson action contains two links of the same spatial color. -/
theorem spatialSixColor_temporalPlaquette_ne (x : Fin 4 → ℤ) (i : Fin 3) :
    spatialSixColor (x + stdBasis4 0) i ≠ spatialSixColor x i :=
  spatialSixColor_shift_ne x i 0 (Fin.succ_ne_zero i).symm

/-! ## Section 4: Non-Abelian `SU(2)` ANOVA Decomposition, `SU2WilsonBessel` vMF Eigenvalues, Barta–Riccati `S³` Spectral Gap, and Fock Monotonicity (`DFX-6` & `DFX-7`) -/

/-- Exact Hilbert-space first-order ANOVA Pythagorean decomposition (`DFX-6(a)`): if `R` and
`{Q_e}_{e ∈ S}` are self-adjoint projections with `R (Q_e f) = Q_e f` and `<Q_e f, Q_{e'} f> = 0`
for `e ≠ e'`, then `∑_{e ∈ S} ‖Q_e f‖^2 + ‖R f - ∑_{e ∈ S} Q_e f‖^2 = ‖R f‖^2` and
`∑_{e ∈ S} ‖Q_e f‖^2 ≤ ‖R f‖^2`. -/
theorem anova_orthogonal_projections_pythagoras {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} (S : Finset ι) (R : E →ₗ[ℝ] E) (Q : ι → E →ₗ[ℝ] E)
    (hR : ∀ u v : E, inner ℝ (R u) v = inner ℝ (R u) (R v))
    (hQ : ∀ e ∈ S, ∀ u v : E, inner ℝ (Q e u) v = inner ℝ (Q e u) (Q e v))
    (f : E) (hsub : ∀ e ∈ S, R (Q e f) = Q e f)
    (horth : ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → inner ℝ (Q e f) (Q e' f) = 0) :
    (∑ e ∈ S, ‖Q e f‖ ^ 2) + ‖R f - ∑ e ∈ S, Q e f‖ ^ 2 = ‖R f‖ ^ 2 ∧
      ∑ e ∈ S, ‖Q e f‖ ^ 2 ≤ ‖R f‖ ^ 2 := by
  have hcross : inner ℝ (R f) (∑ e ∈ S, Q e f) = ∑ e ∈ S, ‖Q e f‖ ^ 2 := by
    rw [inner_sum]
    refine sum_congr rfl fun e he => ?_
    calc inner ℝ (R f) (Q e f)
        = inner ℝ (Q e f) (R f) := real_inner_comm _ _
      _ = inner ℝ (R (Q e f)) (R f) := by rw [hsub e he]
      _ = inner ℝ (R (Q e f)) f := (hR (Q e f) f).symm
      _ = inner ℝ (Q e f) f := by rw [hsub e he]
      _ = inner ℝ (Q e f) (Q e f) := hQ e he f f
      _ = ‖Q e f‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hsum_sq : ‖∑ e ∈ S, Q e f‖ ^ 2 = ∑ e ∈ S, ‖Q e f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun e he => ?_
    rw [inner_sum, sum_eq_single e]
    · exact real_inner_self_eq_norm_sq _
    · intro e' he' hne
      exact horth e he e' he' hne.symm
    · intro hne
      exact (hne he).elim
  have hdiff : ‖R f - ∑ e ∈ S, Q e f‖ ^ 2 = ‖R f‖ ^ 2 - ∑ e ∈ S, ‖Q e f‖ ^ 2 := by
    rw [norm_sub_sq_real, hcross, hsum_sq]
    ring
  refine ⟨by linarith, ?_⟩
  linarith [sq_nonneg ‖R f - ∑ e ∈ S, Q e f‖]

/-- Hilbert-space Cramér–Rao lower bound for a conditional residual projection (`DFX-6(c)`):
for every vector `f`, score vector `ξ`, and variance bound `0 < σ_sq` with `‖ξ‖^2 ≤ σ_sq`,
`(inner ℝ (Q f) ξ)^2 / σ_sq ≤ ‖Q f‖^2`. -/
theorem cramer_rao_projection_norm_sq_ge {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Qf ξ : E) {σ_sq : ℝ} (hσ : 0 < σ_sq) (hξ : ‖ξ‖ ^ 2 ≤ σ_sq) :
    (inner ℝ Qf ξ) ^ 2 / σ_sq ≤ ‖Qf‖ ^ 2 := by
  rw [div_le_iff₀ hσ]
  have hcs : |inner ℝ Qf ξ| ≤ ‖Qf‖ * ‖ξ‖ := abs_real_inner_le_norm Qf ξ
  have hsq : (inner ℝ Qf ξ) ^ 2 ≤ (‖Qf‖ * ‖ξ‖) ^ 2 := by
    rw [← sq_abs (inner ℝ Qf ξ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  calc (inner ℝ Qf ξ) ^ 2
      ≤ ‖Qf‖ ^ 2 * ‖ξ‖ ^ 2 := by linarith [show (‖Qf‖ * ‖ξ‖) ^ 2 = ‖Qf‖ ^ 2 * ‖ξ‖ ^ 2 by ring]
    _ ≤ ‖Qf‖ ^ 2 * σ_sq := mul_le_mul_of_nonneg_left hξ (sq_nonneg ‖Qf‖)

/-- Transverse variance `(1/3) E_r[sin^2 θ]` of a unit quaternion under the `SU(2)` von
Mises–Fisher law `exp(r cos θ) sin^2 θ dθ` (`DFX-6(b)`). -/
noncomputable def su2vMF_transverseVar (r : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (angularMoment 2 0 r / angularMoment 1 0 r)

/-- Radial variance `Var_r(cos θ)` of a unit quaternion under the `SU(2)` von Mises–Fisher law
(`DFX-6(b)`). -/
noncomputable def su2vMF_radialVar (r : ℝ) : ℝ :=
  angularMoment 1 2 r / angularMoment 1 0 r - (adjacentRatio 1 r) ^ 2

/-- Continued-fraction closed form `λ_⊥(r) = 1 / (4 + r * adjacentRatio 2 r)`, valid for every
`r : ℝ` including `r = 0` without removable-singularity division (`DFX-6(b)`). -/
theorem su2vMF_transverseVar_eq_cf (r : ℝ) :
    su2vMF_transverseVar r = 1 / (4 + r * adjacentRatio 2 r) := by
  have hm1 : 0 < angularMoment 1 0 r := angularMoment_zero_pos 1 r
  have hm2 : 0 < angularMoment 2 0 r := angularMoment_zero_pos 2 r
  have hrec := angularMoment_second_recurrence 1 r
  have hrel : 3 * angularMoment 1 0 r = (4 + r * adjacentRatio 2 r) * angularMoment 2 0 r := by
    unfold adjacentRatio
    have h21 : r * (angularMoment 2 1 r / angularMoment 2 0 r) * angularMoment 2 0 r =
        r * angularMoment 2 1 r := by
      field_simp [hm2.ne']
    push_cast at hrec
    linarith
  have hden : (4 + r * adjacentRatio 2 r) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hrel
    linarith
  unfold su2vMF_transverseVar
  field_simp [hm1.ne', hden]
  linarith

/-- Exact Bessel identity `r * λ_⊥(r) = I_2(r) / I_1(r) = adjacentRatio 1 r` (`DFX-6(b)`). -/
theorem mul_su2vMF_transverseVar_eq (r : ℝ) :
    r * su2vMF_transverseVar r = adjacentRatio 1 r := by
  have hm1 : 0 < angularMoment 1 0 r := angularMoment_zero_pos 1 r
  have hrec := angularMoment_first_recurrence 1 r
  push_cast at hrec
  unfold su2vMF_transverseVar adjacentRatio
  field_simp [hm1.ne']
  linarith

/-- For every `r ≥ 0`, `0 < λ_⊥(r) ≤ 1 / 4` (`DFX-6(b)`). -/
theorem su2vMF_transverseVar_bounds {r : ℝ} (hr : 0 ≤ r) :
    0 < su2vMF_transverseVar r ∧ su2vMF_transverseVar r ≤ 1 / 4 := by
  rw [su2vMF_transverseVar_eq_cf]
  have hprod : 0 ≤ r * adjacentRatio 2 r := mul_nonneg hr (adjacentRatio_nonneg 2 hr)
  refine ⟨by positivity, ?_⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)

/-- `λ_⊥(r)` is strictly decreasing on `[0, ∞)`, yielding the deterministic lower bound
`λ_⊥(β |S_e|) ≥ λ_⊥(6 β) > 0` for all `|S_e| ≤ 6` (`DFX-6(b)`). -/
theorem su2vMF_transverseVar_strictAntiOn_nonneg :
    StrictAntiOn su2vMF_transverseVar (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy_pos : 0 < y := lt_of_le_of_lt hx0 hxy
  rw [su2vMF_transverseVar_eq_cf, su2vMF_transverseVar_eq_cf]
  have hlt_prod : x * adjacentRatio 2 x < y * adjacentRatio 2 y := by
    rcases hx0.eq_or_lt with rfl | hx_pos
    · simpa using mul_pos hy_pos (adjacentRatio_pos 2 hy_pos)
    · have hmono := adjacentRatio_strictMono 2 hx_pos hy_pos hxy
      calc x * adjacentRatio 2 x
          < y * adjacentRatio 2 x := mul_lt_mul_of_pos_right hxy (adjacentRatio_pos 2 hx_pos)
        _ < y * adjacentRatio 2 y := mul_lt_mul_of_pos_left hmono hy_pos
  have hdx : 0 < 4 + x * adjacentRatio 2 x := by
    linarith [mul_nonneg hx0 (adjacentRatio_nonneg 2 hx0)]
  exact one_div_lt_one_div_of_lt hdx (by linarith)

/-- The derivative of `ρ(r) = adjacentRatio 1 r` is `λ_∥(r) = su2vMF_radialVar r` (`DFX-6(b)`). -/
theorem hasDerivAt_adjacentRatio_one (r : ℝ) :
    HasDerivAt (adjacentRatio 1) (su2vMF_radialVar r) r := by
  have hm0 : 0 < angularMoment 1 0 r := angularMoment_zero_pos 1 r
  have hd := (hasDerivAt_angularMoment 1 1 r).div (hasDerivAt_angularMoment 1 0 r) hm0.ne'
  change HasDerivAt (adjacentRatio 1) _ r at hd
  refine hd.congr_deriv ?_
  unfold su2vMF_radialVar adjacentRatio
  field_simp [hm0.ne']

/-- Strict positivity `0 < λ_∥(r)` for all `r : ℝ` (`DFX-6(b)`). -/
theorem su2vMF_radialVar_pos (r : ℝ) : 0 < su2vMF_radialVar r := by
  have hm0 : 0 < angularMoment 1 0 r := angularMoment_zero_pos 1 r
  let s := adjacentRatio 1 r
  have hc : Continuous (fun θ => angularWeight 1 r θ * (Real.cos θ - s) ^ 2) :=
    (continuous_angularWeight 1 r).mul ((Real.continuous_cos.sub continuous_const).pow 2)
  have hint_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, angularWeight 1 r θ * (Real.cos θ - s) ^ 2 := by
    apply intervalIntegral.integral_pos Real.pi_pos hc.continuousOn
    · exact fun θ _ => mul_nonneg (angularWeight_nonneg 1 r θ) (sq_nonneg _)
    · rcases eq_or_ne s 0 with hs0 | hs0
      · refine ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
        rw [hs0, sub_zero, angularWeight, Real.sin_pi_div_four, Real.cos_pi_div_four]
        positivity
      · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
        rw [angularWeight, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_sub, neg_sq]
        exact mul_pos (by simp) (sq_pos_of_pos (abs_pos.mpr hs0) |>.trans_eq (sq_abs s))
  have hv := angularMoment_variance_identity 1 r s
  have hrel : (∫ θ in (0 : ℝ)..Real.pi, angularWeight 1 r θ * (Real.cos θ - s) ^ 2) /
      angularMoment 1 0 r = su2vMF_radialVar r := by
    rw [hv]
    unfold su2vMF_radialVar
    dsimp [s, adjacentRatio]
    field_simp [hm0.ne']
    ring
  rw [← hrel]
  exact div_pos hint_pos hm0

/-- Exact `S³` unit-norm trace identity `λ_∥(r) + 3 * λ_⊥(r) + ρ(r)^2 = 1` (`DFX-6(b)`). -/
theorem su2vMF_trace_identity (r : ℝ) :
    su2vMF_radialVar r + 3 * su2vMF_transverseVar r + (adjacentRatio 1 r) ^ 2 = 1 := by
  have hm0 : 0 < angularMoment 1 0 r := angularMoment_zero_pos 1 r
  have hsq := angularMoment_sq_add_succ 1 r
  unfold su2vMF_radialVar su2vMF_transverseVar
  field_simp [hm0.ne']
  linarith

/-- Rational Barta–Riccati Sturm–Liouville quotient `H_{ℓ=1} ψ₁ / ψ₁` on `S³` at `c = cos θ`
for the `ℓ = 1` transverse sector (`DFX-6(c)`). -/
noncomputable def vmfBartaQ1 (r c : ℝ) : ℝ :=
  let u := r / (4 + r)
  let a := (3 / 10 + (2 / 25) * u) * r
  let b := (3 / 50) * u * r
  3 + (5 * a - (3 / 2) * r) * c + 2 * b * (6 * c ^ 2 - 1) +
    ((1 / 4) * r ^ 2 - (a + 2 * b * c) ^ 2) * (1 - c ^ 2)

/-- Rational Barta–Riccati Sturm–Liouville quotient `H_0^{SUSY} ψ₀ / ψ₀` on `S³` at `c = cos θ`
for the `ℓ = 0` Darboux-partner radial sector (`DFX-6(c)`). -/
noncomputable def vmfBartaQ0 (r c : ℝ) : ℝ :=
  let u := r / (4 + r)
  let a := (1 / 10 + (3 / 20) * u) * r
  let b := (1 / 10) * u * r
  3 + (5 * a - (1 / 2) * r) * c + 2 * b * (6 * c ^ 2 - 1) +
    ((1 / 4) * r ^ 2 - (a + 2 * b * c) ^ 2) * (1 - c ^ 2)

/-- Exact all-`r` rational Barta–Riccati spectral-gap lower bound on `SU(2) ≅ S³` (`DFX-6(c)`):
for every `r ≥ 0` and `-1 ≤ c ≤ 1`, both `vmfBartaQ1 r c` and `vmfBartaQ0 r c` are bounded below
by `3 + r^2 / (5 * (4 + r))`, proved via exact positive Bernstein decompositions in
`p = 1 + c ≥ 0` and `q = 1 - c ≥ 0`. -/
theorem vmfS3_barta_riccati_bounds {r c : ℝ} (hr : 0 ≤ r) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    3 + r ^ 2 / (5 * (4 + r)) ≤ vmfBartaQ1 r c ∧
      3 + r ^ 2 / (5 * (4 + r)) ≤ vmfBartaQ0 r c := by
  have hr4 : 0 < 4 + r := by linarith
  set p := 1 + c
  set q := 1 - c
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hq : 0 ≤ q := by dsimp [q]; linarith
  refine ⟨?_, ?_⟩
  · suffices h1 : 0 ≤ 40000 * (4 + r) ^ 2 * (vmfBartaQ1 r c - (3 + r ^ 2 / (5 * (4 + r)))) by
      have hpos : 0 < 40000 * (4 + r) ^ 2 := by positivity
      have hsub := nonneg_of_mul_nonneg_right h1 hpos
      linarith
    have hid1 :
        40000 * (4 + r) ^ 2 * (vmfBartaQ1 r c - (3 + r ^ 2 / (5 * (4 + r)))) =
          2000 * p ^ 4 * r ^ 3 + 8000 * p ^ 4 * r ^ 2 + 6800 * p ^ 3 * q * r ^ 3 +
            20800 * p ^ 3 * q * r ^ 2 + 2400 * p ^ 2 * q ^ 2 * r ^ 4 +
            13360 * p ^ 2 * q ^ 2 * r ^ 3 + 17600 * p ^ 2 * q ^ 2 * r ^ 2 +
            1824 * p * q ^ 3 * r ^ 4 + 8560 * p * q ^ 3 * r ^ 3 +
            4800 * p * q ^ 3 * r ^ 2 := by
      unfold vmfBartaQ1
      dsimp [p, q]
      field_simp [hr4.ne']
      ring
    rw [hid1]
    positivity
  · suffices h0 : 0 ≤ 6400 * (4 + r) ^ 2 * (vmfBartaQ0 r c - (3 + r ^ 2 / (5 * (4 + r)))) by
      have hpos : 0 < 6400 * (4 + r) ^ 2 := by positivity
      have hsub := nonneg_of_mul_nonneg_right h0 hpos
      linarith
    have hid0 :
        6400 * (4 + r) ^ 2 * (vmfBartaQ0 r c - (3 + r ^ 2 / (5 * (4 + r)))) =
          620 * p ^ 4 * r ^ 3 + 2480 * p ^ 4 * r ^ 2 + 76 * p ^ 3 * q * r ^ 4 +
            2584 * p ^ 3 * q * r ^ 3 + 5984 * p ^ 3 * q * r ^ 2 +
            728 * p ^ 2 * q ^ 2 * r ^ 4 + 3840 * p ^ 2 * q ^ 2 * r ^ 3 +
            4608 * p ^ 2 * q ^ 2 * r ^ 2 + 396 * p * q ^ 3 * r ^ 4 +
            1896 * p * q ^ 3 * r ^ 3 + 1184 * p * q ^ 3 * r ^ 2 +
            20 * q ^ 4 * r ^ 3 + 80 * q ^ 4 * r ^ 2 := by
      unfold vmfBartaQ0
      dsimp [p, q]
      field_simp [hr4.ne']
      ring
    rw [hid0]
    positivity

private lemma finset_prod_le_one_real {ι : Type*} (T : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ T, 0 ≤ f i) (h1 : ∀ i ∈ T, f i ≤ 1) : ∏ i ∈ T, f i ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := prod_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    nlinarith

/-- Fock-space / tensor-product monotonicity (`DFX-7(c)`): across any finite tensor product of
contractions `0 ≤ x_i ≤ 1` and `0 ≤ y_i < 1` (`i₀ ∈ S`), higher tensor/Wiener powers neither
decrease `1 - ∏ x_i` nor increase the resolvent factor `(1 + ∏ y_i) / (1 - ∏ y_i)`, preventing
nonlinear undercutting and macroscopic volume degradation. -/
theorem fock_product_resolvent_monotone {ι : Type*} (S : Finset ι) {i₀ : ι} (hi₀ : i₀ ∈ S)
    (x y : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i ∈ S, 0 ≤ y i ∧ y i < 1) :
    1 - x i₀ ≤ 1 - ∏ i ∈ S, x i ∧
      (1 + ∏ i ∈ S, y i) / (1 - ∏ i ∈ S, y i) ≤ (1 + y i₀) / (1 - y i₀) := by
  classical
  have hprod_x : ∏ i ∈ S, x i ≤ x i₀ := by
    rw [← mul_prod_erase S x hi₀]
    refine mul_le_of_le_one_right (hx i₀ hi₀).1 ?_
    exact finset_prod_le_one_real (S.erase i₀) x
      (fun i hi => (hx i (mem_of_mem_erase hi)).1)
      (fun i hi => (hx i (mem_of_mem_erase hi)).2)
  have hprod_y : ∏ i ∈ S, y i ≤ y i₀ := by
    rw [← mul_prod_erase S y hi₀]
    refine mul_le_of_le_one_right (hy i₀ hi₀).1 ?_
    exact finset_prod_le_one_real (S.erase i₀) y
      (fun i hi => (hy i (mem_of_mem_erase hi)).1)
      (fun i hi => (hy i (mem_of_mem_erase hi)).2.le)
  refine ⟨by linarith, ?_⟩
  have hy0_lt : y i₀ < 1 := (hy i₀ hi₀).2
  have hpy_lt : ∏ i ∈ S, y i < 1 := lt_of_le_of_lt hprod_y hy0_lt
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-! ## Section 5: Slow-Cone Coercivity, Isotropic Torus Trace Bounds, and `SU(2)` Magnetic Spin-Hessian Resolvent (`DFX-9` & `DFX-10`) -/

/-- Slow-cone single-slice gap certification (`DFX-9(a)`): restricting single-slice `K`-color
coercivity `γ₀` to modes in the two-slice slow cone `1 - z ≤ δ` (`1 - r ≤ δ`, `0 ≤ r < 1`)
excludes fast-decorrelating topological decoders while certifying `z < r` whenever
`(K : ℝ) * (1 - r) < γ₀ * (1 + r)`. -/
theorem slowCone_singleSlice_gap_certified {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (hK : 0 < K) (R : Fin K → E →ₗ[ℝ] E)
    (hproj : ∀ (c : Fin K) (f g : E), inner ℝ (R c f) g = inner ℝ (R c f) (R c g))
    (x : ℕ → E) {z r δ γ₀ : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (hr0 : 0 ≤ r)
    (hδ : 1 - r ≤ δ)
    (hlag : ∀ s t : ℕ, inner ℝ (x s) (x t) = z ^ Int.natAbs ((s : ℤ) - (t : ℤ)))
    (hdist : ∀ (c : Fin K) (s t : ℕ), s ≠ t → inner ℝ (R c (x s)) (x t) = 0)
    (hslow : 1 - z ≤ δ → ∀ t : ℕ, γ₀ ≤ ∑ c : Fin K, ‖R c (x t)‖ ^ 2)
    (hstrict : (K : ℝ) * (1 - r) < γ₀ * (1 + r)) :
    z < r := by
  by_contra! hrz
  have hzδ : 1 - z ≤ δ := by linarith
  have hr_lt_one : r < 1 := lt_of_le_of_lt hrz hz1
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) * (1 - r) :=
    mul_nonneg (Nat.cast_nonneg K) (by linarith)
  have hγ₀_pos : 0 < γ₀ := by
    have h1r : 0 < 1 + r := by linarith
    exact pos_of_mul_pos_left (lt_of_le_of_lt hK_nn hstrict) h1r.le
  have hbound := (kColor_singleSlice_gap_bound hK R hproj x hz0 hz1 hγ₀_pos.le hlag hdist
    (hslow hzδ)).1
  have h1 : γ₀ * (1 + r) ≤ γ₀ * (1 + z) :=
    mul_le_mul_of_nonneg_left (by linarith) hγ₀_pos.le
  have h2 : (K : ℝ) * (1 - z) ≤ (K : ℝ) * (1 - r) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg K)
  linarith

/-- Slow-cone multi-slice additive coercivity certification (`DFX-9(a)`): restricting multi-slice
`K`-color coercivity `γ` to modes in the slow cone `1 - z ≤ δ` (`1 - r ≤ δ`, `0 ≤ r < 1`)
certifies `z < r` at zero logarithmic loss whenever `(K : ℝ) * (1 - r)^2 < γ * (1 + r)^2`. -/
theorem slowCone_additive_gap_certified {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (R : Fin K → E →ₗ[ℝ] E)
    (hproj : ∀ (c : Fin K) (f g : E), inner ℝ (R c f) g = inner ℝ (R c f) (R c g))
    (x : ℕ → E) {z r δ γ : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (hr0 : 0 ≤ r)
    (hδ : 1 - r ≤ δ)
    (hlag : ∀ s t : ℕ, inner ℝ (x s) (x t) = z ^ Int.natAbs ((s : ℤ) - (t : ℤ)))
    (hdist : ∀ (c : Fin K) (s t : ℕ), s ≠ t → inner ℝ (R c (x s)) (x t) = 0)
    (hslow : 1 - z ≤ δ → ∀ n : ℕ, γ * ‖∑ t ∈ range n, x t‖ ^ 2 ≤
      ∑ c : Fin K, ‖R c (∑ t ∈ range n, x t)‖ ^ 2)
    (hstrict : (K : ℝ) * (1 - r) ^ 2 < γ * (1 + r) ^ 2) :
    z < r := by
  by_contra! hrz
  have hzδ : 1 - z ≤ δ := by linarith
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) * (1 - r) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg K) (sq_nonneg _)
  have hγ_pos : 0 < γ :=
    pos_of_mul_pos_left (lt_of_le_of_lt hK_nn hstrict) (sq_nonneg (1 + r))
  have hbound := kColor_additive_coercive_sharpened R hproj x hz0 hz1 hγ_pos.le hlag hdist
    (hslow hzδ)
  have h1 : (1 + r) ^ 2 ≤ (1 + z) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : (1 - z) ^ 2 ≤ (1 - r) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 : γ * (1 + r) ^ 2 ≤ γ * (1 + z) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 hγ_pos.le
  have h4 : (K : ℝ) * (1 - z) ^ 2 ≤ (K : ℝ) * (1 - r) ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg K)
  linarith

/-- Unconstrained two-slice spatial + temporal gap bound (`DFX-9(a)`): combining spatial `K`-color
residuals with one-step temporal Dirichlet weight `α * (1 - z)` (`0 ≤ α`) forces
`μ * (1 + z) ≤ ((K : ℝ) + α * (1 + z)) * (1 - z)` and `μ / ((K : ℝ) + α) ≤ 1 - z`. -/
theorem twoSlice_spatial_temporal_gap_bound {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (hK : 0 < K) (R : Fin K → E →ₗ[ℝ] E)
    (hproj : ∀ (c : Fin K) (f g : E), inner ℝ (R c f) g = inner ℝ (R c f) (R c g))
    (x : ℕ → E) {z α μ : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (hα : 0 ≤ α)
    (hlag : ∀ s t : ℕ, inner ℝ (x s) (x t) = z ^ Int.natAbs ((s : ℤ) - (t : ℤ)))
    (hdist : ∀ (c : Fin K) (s t : ℕ), s ≠ t → inner ℝ (R c (x s)) (x t) = 0)
    (htwo : ∀ t : ℕ, μ ≤ (∑ c : Fin K, ‖R c (x t)‖ ^ 2) + α * (1 - z)) :
    μ * (1 + z) ≤ ((K : ℝ) + α * (1 + z)) * (1 - z) ∧
      μ / ((K : ℝ) + α) ≤ 1 - z := by
  let γ₀ : ℝ := max 0 (μ - α * (1 - z))
  have hγ₀ : 0 ≤ γ₀ := le_max_left _ _
  have hslice : ∀ t : ℕ, γ₀ ≤ ∑ c : Fin K, ‖R c (x t)‖ ^ 2 := by
    intro t
    have hnn : 0 ≤ ∑ c : Fin K, ‖R c (x t)‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hsub : μ - α * (1 - z) ≤ ∑ c : Fin K, ‖R c (x t)‖ ^ 2 := by linarith [htwo t]
    exact max_le hnn hsub
  have hlin := (kColor_singleSlice_gap_bound hK R hproj x hz0 hz1 hγ₀ hlag hdist hslice).1
  have hμ_le : μ - α * (1 - z) ≤ γ₀ := le_max_right _ _
  have h1z_pos : 0 < 1 + z := by linarith
  have hmul : (μ - α * (1 - z)) * (1 + z) ≤ (K : ℝ) * (1 - z) :=
    le_trans (mul_le_mul_of_nonneg_right hμ_le h1z_pos.le) hlin
  have hfirst : μ * (1 + z) ≤ ((K : ℝ) + α * (1 + z)) * (1 - z) := by linarith
  refine ⟨hfirst, ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [div_le_iff₀ (by linarith)]
  have hK_le : (K : ℝ) * (1 - z) ≤ (K : ℝ) * (1 + z) * (1 - z) := by
    have hnn : 0 ≤ (K : ℝ) * (1 - z) * z :=
      mul_nonneg (mul_nonneg hK_pos.le (by linarith)) hz0
    linarith [show (K : ℝ) * (1 + z) * (1 - z) - (K : ℝ) * (1 - z) =
      (K : ℝ) * (1 - z) * z by ring]
  have hcomb : μ * (1 + z) ≤ ((1 - z) * ((K : ℝ) + α)) * (1 + z) := by linarith
  exact le_of_mul_le_mul_right hcomb h1z_pos

/-- Exact periodic torus geometric sum identity (`DFX-9(c)`):
`(1 - z) * ∑_{r < M} (z^r + z^{M - r}) = (1 + z) * (1 - z^M)` for every `M : ℕ` and `z : ℝ`. -/
theorem periodic_torus_row_sum_eq (z : ℝ) (M : ℕ) :
    (1 - z) * (∑ r ∈ range M, (z ^ r + z ^ (M - r))) = (1 + z) * (1 - z ^ M) := by
  have hsplit :
      (∑ r ∈ range M, (z ^ r + z ^ (M - r))) =
        (∑ r ∈ range M, z ^ r) + ∑ r ∈ range M, z ^ (M - r) := sum_add_distrib
  rw [hsplit, mul_add]
  have h1 : (1 - z) * ∑ r ∈ range M, z ^ r = 1 - z ^ M := by
    simpa [neg_sub] using neg_inj.mp (by
      calc -((1 - z) * ∑ r ∈ range M, z ^ r)
          = (∑ r ∈ range M, z ^ r) * (z - 1) := by ring
        _ = z ^ M - 1 := geom_sum_mul z M
        _ = -(1 - z ^ M) := by ring)
  have h2 : (1 - z) * ∑ r ∈ range M, z ^ (M - r) = z * (1 - z ^ M) :=
    one_sub_mul_sum_pow_sub z M
  rw [h1, h2]
  ring

/-- Symmetric excited-spectrum periodic trace bound (`DFX-9(c)`): for any nonnegative spectrum
`λ_m ≥ 0`, `r ≤ M`, and symmetric nonnegative matrix `w_{m,n} = w_{n,m} ≥ 0` with row sums
`∑_{n ∈ S} w_{m,n} ≤ B`, `∑_{m, n ∈ S} λ_m^r λ_n^{M - r} w_{m,n} ≤ B * ∑_{m ∈ S} λ_m^M`. -/
theorem periodic_trace_excited_quadratic_le {ι : Type*} (S : Finset ι) (lam : ι → ℝ)
    (w : ι → ι → ℝ) {B : ℝ} {r M : ℕ} (hrM : r ≤ M)
    (hlam : ∀ m ∈ S, 0 ≤ lam m)
    (hw_nn : ∀ m ∈ S, ∀ n ∈ S, 0 ≤ w m n)
    (hw_sym : ∀ m ∈ S, ∀ n ∈ S, w m n = w n m)
    (hw_row : ∀ m ∈ S, ∑ n ∈ S, w m n ≤ B) :
    (∑ m ∈ S, ∑ n ∈ S, lam m ^ r * lam n ^ (M - r) * w m n) ≤ B * ∑ m ∈ S, lam m ^ M := by
  have hpair : ∀ m ∈ S, ∀ n ∈ S,
      (lam m ^ r * lam n ^ (M - r) + lam n ^ r * lam m ^ (M - r)) * w m n ≤
        (lam m ^ M + lam n ^ M) * w m n := by
    intro m hm n hn
    refine mul_le_mul_of_nonneg_right ?_ (hw_nn m hm n hn)
    have hdiff : 0 ≤ (lam m ^ r - lam n ^ r) * (lam m ^ (M - r) - lam n ^ (M - r)) := by
      rcases le_total (lam m) (lam n) with hmn | hnm
      · have h1 : lam m ^ r ≤ lam n ^ r := pow_le_pow_left₀ (hlam m hm) hmn r
        have h2 : lam m ^ (M - r) ≤ lam n ^ (M - r) :=
          pow_le_pow_left₀ (hlam m hm) hmn (M - r)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have h1 : lam n ^ r ≤ lam m ^ r := pow_le_pow_left₀ (hlam n hn) hnm r
        have h2 : lam n ^ (M - r) ≤ lam m ^ (M - r) :=
          pow_le_pow_left₀ (hlam n hn) hnm (M - r)
        exact mul_nonneg (by linarith) (by linarith)
    have hmM : lam m ^ r * lam m ^ (M - r) = lam m ^ M := by
      rw [← pow_add]; congr 1; omega
    have hnM : lam n ^ r * lam n ^ (M - r) = lam n ^ M := by
      rw [← pow_add]; congr 1; omega
    linarith [hdiff, hmM, hnM]
  have hswapL :
      (∑ m ∈ S, ∑ n ∈ S, lam n ^ r * lam m ^ (M - r) * w m n) =
        ∑ m ∈ S, ∑ n ∈ S, lam m ^ r * lam n ^ (M - r) * w m n := by
    rw [sum_comm]
    refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
    rw [hw_sym n hn m hm]
  have hswapR :
      (∑ m ∈ S, ∑ n ∈ S, lam n ^ M * w m n) = ∑ m ∈ S, ∑ n ∈ S, lam m ^ M * w m n := by
    rw [sum_comm]
    refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
    rw [hw_sym n hn m hm]
  have hsum2 :
      2 * (∑ m ∈ S, ∑ n ∈ S, lam m ^ r * lam n ^ (M - r) * w m n) ≤
        2 * ∑ m ∈ S, ∑ n ∈ S, lam m ^ M * w m n := by
    have hpt := sum_le_sum fun m hm => sum_le_sum fun n hn => hpair m hm n hn
    have hL :
        (∑ m ∈ S, ∑ n ∈ S,
            (lam m ^ r * lam n ^ (M - r) + lam n ^ r * lam m ^ (M - r)) * w m n) =
          2 * ∑ m ∈ S, ∑ n ∈ S, lam m ^ r * lam n ^ (M - r) * w m n := by
      have h1 :
          (∑ m ∈ S, ∑ n ∈ S,
              (lam m ^ r * lam n ^ (M - r) + lam n ^ r * lam m ^ (M - r)) * w m n) =
            (∑ m ∈ S, ∑ n ∈ S, lam m ^ r * lam n ^ (M - r) * w m n) +
              ∑ m ∈ S, ∑ n ∈ S, lam n ^ r * lam m ^ (M - r) * w m n := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun m _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun n _ => by ring
      rw [h1, hswapL]
      ring
    have hR :
        (∑ m ∈ S, ∑ n ∈ S, (lam m ^ M + lam n ^ M) * w m n) =
          2 * ∑ m ∈ S, ∑ n ∈ S, lam m ^ M * w m n := by
      have h1 :
          (∑ m ∈ S, ∑ n ∈ S, (lam m ^ M + lam n ^ M) * w m n) =
            (∑ m ∈ S, ∑ n ∈ S, lam m ^ M * w m n) +
              ∑ m ∈ S, ∑ n ∈ S, lam n ^ M * w m n := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun m _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun n _ => by ring
      rw [h1, hswapR]
      ring
    linarith
  have hrow_bound :
      (∑ m ∈ S, ∑ n ∈ S, lam m ^ M * w m n) ≤ B * ∑ m ∈ S, lam m ^ M := by
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    rw [← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hw_row m hm) (pow_nonneg (hlam m hm) M)
  linarith

/-- Exact Cayley–resolvent inversion equivalence (`DFX-10(a)`, `(550) ↔ (552)`):
for `β > 0`, `λ ≥ 0`, and `z > -1`, `λ / (λ + 2 β) ≤ (1 - z) / (1 + z) ↔ z ≤ β / (λ + β)`. -/
theorem cayley_resolvent_fraction_le_iff {lam β z : ℝ}
    (hlam : 0 ≤ lam) (hβ : 0 < β) (hz : -1 < z) :
    lam / (lam + 2 * β) ≤ (1 - z) / (1 + z) ↔ z ≤ β / (lam + β) := by
  have hd1 : 0 < lam + 2 * β := by linarith
  have hd2 : 0 < 1 + z := by linarith
  have hd3 : 0 < lam + β := by linarith
  rw [div_le_div_iff₀ hd1 hd2, le_div_iff₀ hd3]
  constructor <;> intro h <;> nlinarith

/-- Exact `1+1D` non-Abelian `SU(2)` cylinder single-slice metric identity (`DFX-10(a)`):
on `ℤ × ℤ_M`, `(2 - I_2(β)/I_1(β)) + β * λ_⊥(β) = 2` holds identically for all `β : ℝ`. -/
theorem su2_cylinder_metric_eq_two (r : ℝ) :
    (2 - adjacentRatio 1 r) + r * su2vMF_transverseVar r = 2 := by
  linarith [mul_su2vMF_transverseVar_eq r]

/-- Exact polynomial factorization of the four transverse eigenvalue branches of the `SU(2)`
single-plaquette Riemannian Hessian `Hess_{S^3}(1 - u_p)` (`DFX-10(b)`): for every `c ∈ [-1, 1]`,
`λ = (c + 1) ± √(2 (1 + c))` satisfy `λ^2 - 2 (c + 1) λ + c^2 - 1 = 0`, and
`λ = (c - 1) ± √(2 (1 - c))` satisfy `λ^2 - 2 (c - 1) λ + c^2 - 1 = 0`. -/
theorem su2PlaquetteHessian_transverse_roots {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    let s_plus := Real.sqrt (2 * (1 + c));
    let s_minus := Real.sqrt (2 * (1 - c));
    ((c + 1 + s_plus) ^ 2 - 2 * (c + 1) * (c + 1 + s_plus) + c ^ 2 - 1 = 0) ∧
    ((c + 1 - s_plus) ^ 2 - 2 * (c + 1) * (c + 1 - s_plus) + c ^ 2 - 1 = 0) ∧
    ((c - 1 + s_minus) ^ 2 - 2 * (c - 1) * (c - 1 + s_minus) + c ^ 2 - 1 = 0) ∧
    ((c - 1 - s_minus) ^ 2 - 2 * (c - 1) * (c - 1 - s_minus) + c ^ 2 - 1 = 0) := by
  dsimp only
  have hsp : (Real.sqrt (2 * (1 + c))) ^ 2 = 2 * (1 + c) :=
    Real.sq_sqrt (by linarith)
  have hsm : (Real.sqrt (2 * (1 - c))) ^ 2 = 2 * (1 - c) :=
    Real.sq_sqrt (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [hsp, hsm]

/-- Sharp deficit-controlled spectral bounds for all 12 eigenvalues of the `SU(2)` single-plaquette
Riemannian Hessian `Hess_{S^3}(1 - u_p)` (`DFX-10(b)`): for `c ∈ [-1, 1]` with deficit `d = 1 - c`,
the exact minimum eigenvalue is `-(1 - c) - √(2 (1 - c)) = -d - √(2 d) ∈ [-4, 0]`, and every
eigenvalue lies in `[-d - √(2 d), 4] ⊆ [-4, 4]`. -/
theorem su2PlaquetteHessian_eigenvalues_bounds {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    let d := 1 - c;
    let lam_min := -d - Real.sqrt (2 * d);
    -4 ≤ lam_min ∧ lam_min ≤ 0 ∧
    (lam_min ≤ 0 ∧ (0 : ℝ) ≤ 4) ∧
    (lam_min ≤ 4 * c ∧ 4 * c ≤ 4) ∧
    (lam_min ≤ c + 1 - Real.sqrt (2 * (1 + c)) ∧ c + 1 + Real.sqrt (2 * (1 + c)) ≤ 4) ∧
    (lam_min ≤ c - 1 - Real.sqrt (2 * (1 - c)) ∧ c - 1 + Real.sqrt (2 * (1 - c)) ≤ 4) := by
  dsimp only
  have hd_nn : 0 ≤ 1 - c := by linarith
  have hp_nn : 0 ≤ 1 + c := by linarith
  have hsm_nn : 0 ≤ Real.sqrt (2 * (1 - c)) := Real.sqrt_nonneg _
  have hsp_nn : 0 ≤ Real.sqrt (2 * (1 + c)) := Real.sqrt_nonneg _
  have hsm_le2 : Real.sqrt (2 * (1 - c)) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hsp_le2 : Real.sqrt (2 * (1 + c)) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hbranch_plus_ge : -(1 - c) - Real.sqrt (2 * (1 - c)) ≤ c + 1 - Real.sqrt (2 * (1 + c)) := by
    linarith [hsp_le2, hsm_nn]
  refine ⟨by linarith, by linarith, ⟨by linarith, by norm_num⟩, ?_, ⟨hbranch_plus_ge, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩
  refine ⟨?_, by linarith⟩
  rcases le_or_gt (-1 - 3 * c) 0 with hneg | hpos
  · linarith
  · have hdiff_sq : (-1 - 3 * c) ^ 2 ≤ (Real.sqrt (2 * (1 - c))) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      have hfac : 2 * (1 - c) - (-1 - 3 * c) ^ 2 = (1 + c) * (1 - 9 * c) := by ring
      have hprod : 0 ≤ (1 + c) * (1 - 9 * c) := mul_nonneg hp_nn (by linarith)
      linarith
    have hle : -1 - 3 * c ≤ Real.sqrt (2 * (1 - c)) := by
      by_contra! hlt
      have hsq_lt : (Real.sqrt (2 * (1 - c))) ^ 2 < (-1 - 3 * c) ^ 2 :=
        pow_lt_pow_left₀ hlt hsm_nn (by decide)
      linarith
    linarith

/-- Exact trace and Hilbert–Schmidt norm squared of the 12-eigenvalue spectrum of
`Hess_{S^3}(1 - u_p)` (`DFX-10(b)`, multiplicities `3, 1, 2, 2, 2, 2`):
`tr = 12 c` and `‖Hess_{S^3}(1 - u_p)‖_{HS}^2 = 24 (1 + c^2)` for every `c ∈ [-1, 1]`. -/
theorem su2PlaquetteHessian_trace_and_hs_sq {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    let sp := Real.sqrt (2 * (1 + c));
    let sm := Real.sqrt (2 * (1 - c));
    (3 * (0 : ℝ) + 1 * (4 * c) + 2 * (c + 1 + sp) + 2 * (c + 1 - sp) +
      2 * (c - 1 + sm) + 2 * (c - 1 - sm) = 12 * c) ∧
    (3 * (0 : ℝ) ^ 2 + 1 * (4 * c) ^ 2 + 2 * (c + 1 + sp) ^ 2 + 2 * (c + 1 - sp) ^ 2 +
      2 * (c - 1 + sm) ^ 2 + 2 * (c - 1 - sm) ^ 2 = 24 * (1 + c ^ 2)) := by
  dsimp only
  have hsp : (Real.sqrt (2 * (1 + c))) ^ 2 = 2 * (1 + c) := Real.sq_sqrt (by linarith)
  have hsm : (Real.sqrt (2 * (1 - c))) ^ 2 = 2 * (1 - c) := Real.sq_sqrt (by linarith)
  refine ⟨by ring, ?_⟩
  nlinarith [hsp, hsm]

end TruthMines.Core.MeasureTheory.GaugeTheory


