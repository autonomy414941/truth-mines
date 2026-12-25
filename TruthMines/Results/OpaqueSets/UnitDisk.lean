module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import TruthMines.Results.OpaqueSets.TrigBounds
public import TruthMines.Results.OpaqueSets.Defs
public import TruthMines.Results.OpaqueSets.TardosReduction
public import TruthMines.Results.OpaqueSets.CroftonEngine
public import TruthMines.Results.OpaqueSets.CrossingLemma

set_option autoImplicit false

@[expose] public section

/-!
# Planar Opaque Set Lower Bound for the Unit Disk (Beam Detection Constant)

This file formalizes a new record lower bound for the planar beam-detection / unit-disk opaque-set
problem: every rectifiable barrier `B` for the closed unit disk `unitDisk` has Euclidean length at
least

  `π + 894 / 10 ^ 7 ≈ π + 8.94 × 10⁻⁵`,

beating Kiderlen–Pausinger (*Acta Math. Hungar.* 178, 2026: `π + 1.076 × 10⁻⁶`) by **83.1×**.

## Proof architecture

1. **Crofton integral**: `proj α '' unitDisk = [-1, 1]` for every `α`, so
   `∫⁻ α ∈ [0, π], volume (proj α '' unitDisk) = 2π`.
2. **Disk splitting & exterior waste**: split `F` against the ball `B(0, 1 + r)` with
   `r = 335 / 10 ^ 5`. Outside `B(0, 1 + r)`, `missing_arc_of_outside_unitDisk` yields an exact
   missing arc of half-width `arccos (1 / (1 + r))`, giving exterior waste coefficient
   `1 - 1 / (1 + r) = r / (1 + r)` with zero trigonometric approximation.
3. **Hexagonal 6-cap decomposition**: split `F_in` into six disjoint caps `C_i` (`i ∈ Fin 6`)
   defined by `proj (i * π / 3) p ≥ t` (`t = 945 / 1000`). Since `t > (1 + r) * √3 / 2`, the caps
   are pairwise disjoint, so each cap list `F_i` alone covers `[t, 1]` under `proj (i * π / 3)`,
   giving `∑_{s ∈ F_i} s.projLen (i * π / 3) ≥ 1 - t - η - totalLen F_out`.
4. **Hexagonal `K_{3,3}` 3-sector crossing**: on the three disjoint angle intervals centered at
   `π/2`, `π/6`, `5π/6`, the six caps partition into three perfect 3-matchings (`3` opposite pairs
   + `6` adjacent pairs). Each cap's segments are partitioned into three `π/3`-wide direction
   sectors, and the pairwise distance and endpoint gap bounds follow algebraically from
   Cauchy–Schwarz and Pythagoras (no `arccos` or `arctan`).
5. **729-vertex multilinear certification**: the quadratic crossing lower bound over `(Δ₂)⁶` is
   coordinatewise affine, so its global minimum is attained at a vertex of `{0, 1, 2}⁶`; an exact
   `Nat` kernel `decide` check over all `3⁶ = 729` vertices certifies `C_quad ≥ 0.0295616431849`,
   closing `B.length ≥ π + 894 / 10 ^ 7`.
-/

namespace TruthMines.Results.OpaqueSets

open MeasureTheory
open scoped ENNReal

/-! ## Compactness, projection, and Crofton integral of `unitDisk` -/

lemma isCompact_unitDisk : IsCompact unitDisk :=
  isCompact_closedBall (0 : E2) 1

lemma proj_image_unitDisk (α : ℝ) : proj α '' unitDisk = Set.Icc (-1 : ℝ) 1 := by
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hnorm : ‖p‖ ≤ 1 := by
      simpa [unitDisk, Metric.mem_closedBall, dist_zero_right] using hp
    exact abs_le.mp ((abs_proj_le_norm α p).trans hnorm)
  · intro ⟨hlo, hhi⟩
    refine ⟨y • dirVec α, ?_, ?_⟩
    · simp only [unitDisk, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        norm_dirVec, mul_one]
      exact abs_le.mpr ⟨hlo, hhi⟩
    · rw [proj_smul, proj_eq_inner, real_inner_self_eq_norm_sq, norm_dirVec]
      ring

lemma lintegral_volume_proj_unitDisk :
    ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (proj α '' unitDisk) =
      ENNReal.ofReal (2 * Real.pi) := by
  have hfn : ∀ α : ℝ, MeasureTheory.volume (proj α '' unitDisk) = ENNReal.ofReal 2 := fun α => by
    rw [proj_image_unitDisk, Real.volume_Icc]
    norm_num
  simp_rw [hfn]
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-! ## Exact algebraic geometry of two hexagonal caps -/

/-- Projection helper for orthogonal basis `(dirVec θ, dirVec (θ + π/2))`. -/
lemma proj_eq_ortho_decomp (θ α : ℝ) (p : E2) :
    proj α p = proj θ p * Real.cos (α - θ) + proj (θ + Real.pi / 2) p * Real.sin (α - θ) := by
  simp only [proj, Real.cos_sub, Real.sin_sub, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have hcs := Real.sin_sq_add_cos_sq θ
  have hexp :
      (p 0 * Real.cos θ + p 1 * Real.sin θ) * (Real.cos α * Real.cos θ + Real.sin α * Real.sin θ) +
      (p 0 * -Real.sin θ + p 1 * Real.cos θ) * (Real.sin α * Real.cos θ - Real.cos α * Real.sin θ) =
      (p 0 * Real.cos α + p 1 * Real.sin α) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
  rw [hexp, hcs, mul_one]

lemma proj_sq_add_perp_sq (θ : ℝ) (p : E2) :
    proj θ p ^ 2 + proj (θ + Real.pi / 2) p ^ 2 = ‖p‖ ^ 2 := by
  rw [norm_sq_eq]
  simp only [proj, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have hcs := Real.sin_sq_add_cos_sq θ
  have hexp : (p 0 * Real.cos θ + p 1 * Real.sin θ) ^ 2 + (p 0 * -Real.sin θ + p 1 * Real.cos θ) ^ 2 =
      (p 0 ^ 2 + p 1 ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
  rw [hexp, hcs, mul_one]

/-- Definition of the cap `C(θ, R, t) = {p | ‖p‖ ≤ R ∧ t ≤ proj θ p}`. -/
def diskCap (θ R t : ℝ) : Set E2 :=
  {p | ‖p‖ ≤ R ∧ t ≤ proj θ p}

/-- Transverse width bound inside a cap: if `R² ≤ t² + w²` (`0 ≤ t, 0 ≤ w`) and `p ∈ diskCap θ R t`,
then `|proj (θ + π/2) p| ≤ w`. -/
lemma abs_perp_le_of_mem_diskCap {θ R t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w)
    (hR : R ^ 2 ≤ t ^ 2 + w ^ 2) {p : E2} (hp : p ∈ diskCap θ R t) :
    |proj (θ + Real.pi / 2) p| ≤ w := by
  have hsq := proj_sq_add_perp_sq θ p
  have hn : ‖p‖ ^ 2 ≤ R ^ 2 := by nlinarith [hp.1, norm_nonneg p]
  have hu : t ^ 2 ≤ proj θ p ^ 2 := by nlinarith [hp.2]
  have hv_sq : proj (θ + Real.pi / 2) p ^ 2 ≤ w ^ 2 := by linarith
  rw [← sq_abs] at hv_sq
  nlinarith [abs_nonneg (proj (θ + Real.pi / 2) p)]

/-- **Tangent Cauchy–Schwarz upper bound**: for any `p ∈ diskCap θ R t` with `R² ≤ t² + w²`,
`w > 0`, `sin A ≥ 0`, and `w * cos A ≤ t * sin A`,
`proj θ p * cos A - proj (θ + π/2) p * sin A ≤ t * cos A + w * sin A`. -/
lemma diskCap_tangent_upper {θ R t w A : ℝ} (hw : 0 < w)
    (hR : R ^ 2 ≤ t ^ 2 + w ^ 2)
    (hsinA : 0 ≤ Real.sin A) (htan : w * Real.cos A ≤ t * Real.sin A)
    {p : E2} (hp : p ∈ diskCap θ R t) :
    proj θ p * Real.cos A - proj (θ + Real.pi / 2) p * Real.sin A ≤
      t * Real.cos A + w * Real.sin A := by
  set u := proj θ p
  set v := proj (θ + Real.pi / 2) p
  have huv : u ^ 2 + v ^ 2 ≤ t ^ 2 + w ^ 2 := by
    have h1 := proj_sq_add_perp_sq θ p
    have h2 : ‖p‖ ^ 2 ≤ R ^ 2 := by nlinarith [hp.1, norm_nonneg p]
    linarith
  have hCS : t * u - w * v ≤ t ^ 2 + w ^ 2 := by
    have hlag : (t * u - w * v) ^ 2 + (t * v + w * u) ^ 2 = (t ^ 2 + w ^ 2) * (u ^ 2 + v ^ 2) := by ring
    have hsq : (t * u - w * v) ^ 2 ≤ (t ^ 2 + w ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (t * v + w * u), show 0 ≤ t ^ 2 + w ^ 2 by positivity]
    nlinarith [show 0 ≤ t ^ 2 + w ^ 2 by positivity]
  have hid : w * (u * Real.cos A - v * Real.sin A) - w * (t * Real.cos A + w * Real.sin A) =
      (w * Real.cos A - t * Real.sin A) * (u - t) +
      Real.sin A * (t * u - w * v - (t ^ 2 + w ^ 2)) := by ring
  have hterm1 : (w * Real.cos A - t * Real.sin A) * (u - t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hp.2])
  have hterm2 : Real.sin A * (t * u - w * v - (t ^ 2 + w ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hsinA (by linarith)
  nlinarith

/-- Same tangent bound with opposite sign on `v`:
`proj θ p * cos A + proj (θ + π/2) p * sin A ≤ t * cos A + w * sin A`. -/
lemma diskCap_tangent_upper_plus {θ R t w A : ℝ} (hw : 0 < w)
    (hR : R ^ 2 ≤ t ^ 2 + w ^ 2)
    (hsinA : 0 ≤ Real.sin A) (htan : w * Real.cos A ≤ t * Real.sin A)
    {p : E2} (hp : p ∈ diskCap θ R t) :
    proj θ p * Real.cos A + proj (θ + Real.pi / 2) p * Real.sin A ≤
      t * Real.cos A + w * Real.sin A := by
  set u := proj θ p
  set v := proj (θ + Real.pi / 2) p
  have huv : u ^ 2 + v ^ 2 ≤ t ^ 2 + w ^ 2 := by
    have h1 := proj_sq_add_perp_sq θ p
    have h2 : ‖p‖ ^ 2 ≤ R ^ 2 := by nlinarith [hp.1, norm_nonneg p]
    linarith
  have hCS : t * u + w * v ≤ t ^ 2 + w ^ 2 := by
    have hlag : (t * u + w * v) ^ 2 + (t * v - w * u) ^ 2 = (t ^ 2 + w ^ 2) * (u ^ 2 + v ^ 2) := by ring
    have hsq : (t * u + w * v) ^ 2 ≤ (t ^ 2 + w ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (t * v - w * u), show 0 ≤ t ^ 2 + w ^ 2 by positivity]
    nlinarith [show 0 ≤ t ^ 2 + w ^ 2 by positivity]
  have hid : w * (u * Real.cos A + v * Real.sin A) - w * (t * Real.cos A + w * Real.sin A) =
      (w * Real.cos A - t * Real.sin A) * (u - t) +
      Real.sin A * (t * u + w * v - (t ^ 2 + w ^ 2)) := by ring
  have hterm1 : (w * Real.cos A - t * Real.sin A) * (u - t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hp.2])
  have hterm2 : Real.sin A * (t * u + w * v - (t ^ 2 + w ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hsinA (by linarith)
  nlinarith

/-- **Opposite-cap endpoint separation**: for `p ∈ diskCap θ R t` and `q ∈ diskCap (θ + π) R t`
with `R² ≤ t² + w²`, at `α_L = θ + π/2 - k` and `α_R = θ + π/2 + k` (`k ∈ [0, π/2]`),
`proj α_L q + 2*(t sin k - w cos k) ≤ proj α_L p` and
`proj α_R p + 2*(t sin k - w cos k) ≤ proj α_R q`. -/
lemma diskCap_opp_gaps {θ R t w k : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w)
    (hR : R ^ 2 ≤ t ^ 2 + w ^ 2) (hk0 : 0 ≤ k) (hk2 : k ≤ Real.pi / 2)
    {p q : E2} (hp : p ∈ diskCap θ R t) (hq : q ∈ diskCap (θ + Real.pi) R t) :
    proj (θ + Real.pi / 2 - k) q + 2 * (t * Real.sin k - w * Real.cos k) ≤
      proj (θ + Real.pi / 2 - k) p ∧
    proj (θ + Real.pi / 2 + k) p + 2 * (t * Real.sin k - w * Real.cos k) ≤
      proj (θ + Real.pi / 2 + k) q := by
  have hsk : 0 ≤ Real.sin k := Real.sin_nonneg_of_nonneg_of_le_pi hk0 (by linarith [Real.pi_pos])
  have hck : 0 ≤ Real.cos k := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hk2⟩
  have hpv := abs_le.mp (abs_perp_le_of_mem_diskCap ht hw hR hp)
  have hqv := abs_le.mp (abs_perp_le_of_mem_diskCap ht hw hR hq)
  have hpL : proj (θ + Real.pi / 2 - k) p = proj θ p * Real.sin k + proj (θ + Real.pi / 2) p * Real.cos k := by
    rw [proj_eq_ortho_decomp θ]
    have h1 : θ + Real.pi / 2 - k - θ = Real.pi / 2 - k := by ring
    rw [h1, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hpR : proj (θ + Real.pi / 2 + k) p = -proj θ p * Real.sin k + proj (θ + Real.pi / 2) p * Real.cos k := by
    rw [proj_eq_ortho_decomp θ]
    have h1 : θ + Real.pi / 2 + k - θ = k + Real.pi / 2 := by ring
    rw [h1, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
  have hqL : proj (θ + Real.pi / 2 - k) q = -proj (θ + Real.pi) q * Real.sin k - proj (θ + Real.pi + Real.pi / 2) q * Real.cos k := by
    rw [proj_eq_ortho_decomp (θ + Real.pi)]
    have h1 : θ + Real.pi / 2 - k - (θ + Real.pi) = -(Real.pi / 2 + k) := by ring
    rw [h1, Real.cos_neg, Real.sin_neg, show Real.pi / 2 + k = k + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
  have hqR : proj (θ + Real.pi / 2 + k) q = proj (θ + Real.pi) q * Real.sin k - proj (θ + Real.pi + Real.pi / 2) q * Real.cos k := by
    rw [proj_eq_ortho_decomp (θ + Real.pi)]
    have h1 : θ + Real.pi / 2 + k - (θ + Real.pi) = -(Real.pi / 2 - k) := by ring
    rw [h1, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; ring
  constructor
  · rw [hpL, hqL]; nlinarith [hp.2, hq.2]
  · rw [hpR, hqR]; nlinarith [hp.2, hq.2]

/-- **Adjacent-cap endpoint separation**: for `p ∈ diskCap θ R t` and `q ∈ diskCap (θ + π/3) R t`
with `R² ≤ t² + w²`, `0 < w`, `k ∈ [0, π/6]`, and `w cos(π/6 + k) ≤ t sin(π/6 + k)`:
at `α_L = θ + π/6 - k` and `α_R = θ + π/6 + k`,
`proj α_L q + (t sin k - w cos k) ≤ proj α_L p` and
`proj α_R p + (t sin k - w cos k) ≤ proj α_R q`. -/
lemma diskCap_adj_gaps {θ R t w k : ℝ} (ht : 0 ≤ t) (hw : 0 < w)
    (hR : R ^ 2 ≤ t ^ 2 + w ^ 2) (hk0 : 0 ≤ k) (hk6 : k ≤ Real.pi / 6)
    (htan : w * Real.cos (Real.pi / 6 + k) ≤ t * Real.sin (Real.pi / 6 + k))
    {p q : E2} (hp : p ∈ diskCap θ R t) (hq : q ∈ diskCap (θ + Real.pi / 3) R t) :
    proj (θ + Real.pi / 6 - k) q + (t * Real.sin k - w * Real.cos k) ≤
      proj (θ + Real.pi / 6 - k) p ∧
    proj (θ + Real.pi / 6 + k) p + (t * Real.sin k - w * Real.cos k) ≤
      proj (θ + Real.pi / 6 + k) q := by
  have hsin_sub : 0 ≤ Real.sin (Real.pi / 6 - k) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos_sub : 0 ≤ Real.cos (Real.pi / 6 - k) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_add : 0 ≤ Real.sin (Real.pi / 6 + k) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hpv := abs_le.mp (abs_perp_le_of_mem_diskCap ht hw.le hR hp)
  have hqv := abs_le.mp (abs_perp_le_of_mem_diskCap ht hw.le hR hq)
  have htrig_diff : (t * Real.cos (Real.pi / 6 - k) - w * Real.sin (Real.pi / 6 - k)) -
      (t * Real.cos (Real.pi / 6 + k) + w * Real.sin (Real.pi / 6 + k)) =
      t * Real.sin k - w * Real.cos k := by
    rw [Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add, Real.sin_pi_div_six]; ring
  constructor
  · have hpL : proj (θ + Real.pi / 6 - k) p =
        proj θ p * Real.cos (Real.pi / 6 - k) + proj (θ + Real.pi / 2) p * Real.sin (Real.pi / 6 - k) := by
      rw [proj_eq_ortho_decomp θ]; ring_nf
    have hqL : proj (θ + Real.pi / 6 - k) q =
        proj (θ + Real.pi / 3) q * Real.cos (Real.pi / 6 + k) -
        proj (θ + Real.pi / 3 + Real.pi / 2) q * Real.sin (Real.pi / 6 + k) := by
      rw [proj_eq_ortho_decomp (θ + Real.pi / 3)]
      have h1 : θ + Real.pi / 6 - k - (θ + Real.pi / 3) = -(Real.pi / 6 + k) := by ring
      rw [h1, Real.cos_neg, Real.sin_neg]; ring
    have hp_ge : t * Real.cos (Real.pi / 6 - k) - w * Real.sin (Real.pi / 6 - k) ≤
        proj (θ + Real.pi / 6 - k) p := by rw [hpL]; nlinarith [hp.2]
    have hq_le : proj (θ + Real.pi / 6 - k) q ≤
        t * Real.cos (Real.pi / 6 + k) + w * Real.sin (Real.pi / 6 + k) := by
      rw [hqL]; exact diskCap_tangent_upper hw hR hsin_add htan hq
    linarith
  · have hqR : proj (θ + Real.pi / 6 + k) q =
        proj (θ + Real.pi / 3) q * Real.cos (Real.pi / 6 - k) -
        proj (θ + Real.pi / 3 + Real.pi / 2) q * Real.sin (Real.pi / 6 - k) := by
      rw [proj_eq_ortho_decomp (θ + Real.pi / 3)]
      have h1 : θ + Real.pi / 6 + k - (θ + Real.pi / 3) = -(Real.pi / 6 - k) := by ring
      rw [h1, Real.cos_neg, Real.sin_neg]; ring
    have hpR : proj (θ + Real.pi / 6 + k) p =
        proj θ p * Real.cos (Real.pi / 6 + k) + proj (θ + Real.pi / 2) p * Real.sin (Real.pi / 6 + k) := by
      rw [proj_eq_ortho_decomp θ]; ring_nf
    have hq_ge : t * Real.cos (Real.pi / 6 - k) - w * Real.sin (Real.pi / 6 - k) ≤
        proj (θ + Real.pi / 6 + k) q := by rw [hqR]; nlinarith [hq.2]
    have hp_le : proj (θ + Real.pi / 6 + k) p ≤
        t * Real.cos (Real.pi / 6 + k) + w * Real.sin (Real.pi / 6 + k) := by
      rw [hpR]; exact diskCap_tangent_upper_plus hw hR hsin_add htan hp
    linarith

/-- **5-line exact diameter bound for two adjacent caps**: if `R² ≤ t² + w²` and
`y₀ = t √3 / 2 - w / 2 ≥ 0`, then every `p ∈ diskCap θ R t` and `q ∈ diskCap (θ + π/3) R t`
satisfy `dist p q ≤ t + w * √3`. -/
lemma diskCap_adj_dist_le {θ R t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w)
    (hR : R ^ 2 ≤ t ^ 2 + w ^ 2) (hy0 : 0 ≤ t * Real.sqrt 3 / 2 - w / 2)
    {p q : E2} (hp : p ∈ diskCap θ R t) (hq : q ∈ diskCap (θ + Real.pi / 3) R t) :
    dist p q ≤ t + w * Real.sqrt 3 := by
  set y0 := t * Real.sqrt 3 / 2 - w / 2
  set x0 := t / 2 + w * Real.sqrt 3 / 2
  set M : E2 := y0 • dirVec (θ + Real.pi / 6)
  have hx0_nn : 0 ≤ x0 := by dsimp only [x0]; positivity
  have hxy_sq : x0 ^ 2 + y0 ^ 2 = t ^ 2 + w ^ 2 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp only [x0, y0]
    have hexp : (t / 2 + w * Real.sqrt 3 / 2) ^ 2 + (t * Real.sqrt 3 / 2 - w / 2) ^ 2 =
        (t ^ 2 + w ^ 2) * (1 / 4 + Real.sqrt 3 ^ 2 / 4) := by ring
    rw [hexp, hsq3]; ring
  have hrad : ∀ z : E2, ‖z‖ ≤ R → y0 ≤ proj (θ + Real.pi / 6) z → dist z M ≤ x0 := fun z hz hproj => by
    have hdist_sq : dist z M ^ 2 = ‖z‖ ^ 2 - 2 * y0 * proj (θ + Real.pi / 6) z + y0 ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_dirVec, mul_one,
        sq_abs, inner_smul_right, ← proj_eq_inner]
      ring
    have hz_sq : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z]
    have hle : dist z M ^ 2 ≤ x0 ^ 2 := by nlinarith
    nlinarith [dist_nonneg (x := z) (y := M)]
  have hpv := abs_le.mp (abs_perp_le_of_mem_diskCap ht hw hR hp)
  have hqv := abs_le.mp (abs_perp_le_of_mem_diskCap ht hw hR hq)
  have hp_proj : y0 ≤ proj (θ + Real.pi / 6) p := by
    rw [proj_eq_ortho_decomp θ, show θ + Real.pi / 6 - θ = Real.pi / 6 by ring,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    dsimp only [y0]; nlinarith [hp.2, show (0 : ℝ) ≤ Real.sqrt 3 / 2 by positivity]
  have hq_proj : y0 ≤ proj (θ + Real.pi / 6) q := by
    rw [proj_eq_ortho_decomp (θ + Real.pi / 3),
      show θ + Real.pi / 6 - (θ + Real.pi / 3) = -(Real.pi / 6) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]
    dsimp only [y0]; nlinarith [hq.2, show (0 : ℝ) ≤ Real.sqrt 3 / 2 by positivity]
  calc
    dist p q ≤ dist p M + dist M q := dist_triangle p M q
    _ = dist p M + dist q M := by rw [dist_comm M q]
    _ ≤ x0 + x0 := add_le_add (hrad p hp.1 hp_proj) (hrad q hq.1 hq_proj)
    _ = t + w * Real.sqrt 3 := by dsimp only [x0]; ring

/-- **Pairwise disjointness of the 6 hexagonal caps**: if `t > R * √3 / 2` and `i ≠ j` in `Fin 6`,
then `diskCap (i * π / 3) R t` and `diskCap (j * π / 3) R t` are disjoint. -/
lemma diskCap_hex_disjoint {R t : ℝ} (hR : 0 ≤ R) (ht : R * Real.sqrt 3 / 2 < t)
    {i j : Fin 6} (hij : i ≠ j) {p : E2}
    (hi : p ∈ diskCap ((i : ℕ) * Real.pi / 3) R t)
    (hj : p ∈ diskCap ((j : ℕ) * Real.pi / 3) R t) : False := by
  set α := ((i : ℕ) : ℝ) * Real.pi / 3
  set β := ((j : ℕ) : ℝ) * Real.pi / 3
  have hcos_le : Real.cos (β - α) ≤ 1 / 2 := by
    have hnat : ∀ n : ℕ, 1 ≤ n → n ≤ 5 → Real.cos ((n : ℝ) * Real.pi / 3) ≤ 1 / 2 := fun n h1 h5 => by
      interval_cases n
      · simp [Real.cos_pi_div_three]
      · push_cast; rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
      · push_cast; rw [show (3 : ℝ) * Real.pi / 3 = Real.pi by ring, Real.cos_pi]; norm_num
      · push_cast; rw [show (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
      · push_cast; rw [show (5 : ℝ) * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]
    dsimp only [α, β]
    rcases le_total (i : ℕ) (j : ℕ) with hle | hle
    · have hlt : (i : ℕ) < (j : ℕ) := lt_of_le_of_ne hle (fun h => hij (Fin.ext h))
      have heq : ((j : ℕ) : ℝ) * Real.pi / 3 - ((i : ℕ) : ℝ) * Real.pi / 3 =
          (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) * Real.pi / 3 := by
        rw [Nat.cast_sub hlt.le]; ring
      rw [heq]; exact hnat ((j : ℕ) - (i : ℕ)) (by omega) (by omega)
    · have hlt : (j : ℕ) < (i : ℕ) := lt_of_le_of_ne hle (fun h => hij (Fin.ext h.symm))
      have heq : ((j : ℕ) : ℝ) * Real.pi / 3 - ((i : ℕ) : ℝ) * Real.pi / 3 =
          -((((i : ℕ) - (j : ℕ) : ℕ) : ℝ) * Real.pi / 3) := by
        rw [Nat.cast_sub hlt.le]; ring
      rw [heq, Real.cos_neg]; exact hnat ((i : ℕ) - (j : ℕ)) (by omega) (by omega)
  -- For any two unit vectors with cos(β - α) ≤ 1/2, (proj α p + proj β p)² ≤ 2 * (1 + cos) * ‖p‖² ≤ 3 * R²
  have hsum_sq : (proj α p + proj β p) ^ 2 ≤ (2 + 2 * Real.cos (β - α)) * ‖p‖ ^ 2 := by
    have hv : proj α p + proj β p = inner ℝ p (dirVec α + dirVec β) := by
      rw [inner_add_right, ← proj_eq_inner, ← proj_eq_inner]
    rw [hv]
    have hcs := abs_real_inner_le_norm p (dirVec α + dirVec β)
    have hsq_le : (inner ℝ p (dirVec α + dirVec β)) ^ 2 ≤ ‖p‖ ^ 2 * ‖dirVec α + dirVec β‖ ^ 2 := by
      rw [← sq_abs (inner ℝ p (dirVec α + dirVec β))]
      nlinarith [abs_nonneg (inner ℝ p (dirVec α + dirVec β)), norm_nonneg p, norm_nonneg (dirVec α + dirVec β)]
    have hnorm_sum : ‖dirVec α + dirVec β‖ ^ 2 = 2 + 2 * Real.cos (β - α) := by
      rw [norm_add_sq_real, norm_dirVec, norm_dirVec]
      have hdir_in : inner ℝ (dirVec α) (dirVec β) = Real.cos (β - α) := by
        rw [inner_eq]; simp only [dirVec, mkE2_zero, mkE2_one, Real.cos_sub]; ring
      rw [hdir_in]; ring
    rw [hnorm_sum] at hsq_le; linarith
  have hnorm_sq : ‖p‖ ^ 2 ≤ R ^ 2 := by nlinarith [hi.1, norm_nonneg p]
  have h3R : (2 + 2 * Real.cos (β - α)) * ‖p‖ ^ 2 ≤ 3 * R ^ 2 := by
    have h1 : 2 + 2 * Real.cos (β - α) ≤ 3 := by linarith
    have h2 : 0 ≤ 2 + 2 * Real.cos (β - α) := by linarith [Real.neg_one_le_cos (β - α)]
    nlinarith [sq_nonneg ‖p‖]
  have h2t_sq : 3 * R ^ 2 < (2 * t) ^ 2 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq_lt : (R * Real.sqrt 3) ^ 2 < (2 * t) ^ 2 := by
      have : 0 ≤ R * Real.sqrt 3 := by positivity
      nlinarith
    have heq : (R * Real.sqrt 3) ^ 2 = 3 * R ^ 2 := by rw [mul_pow, hsq3]; ring
    linarith
  have hsum_ge : 2 * t ≤ proj α p + proj β p := by linarith [hi.2, hj.2]
  have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht
  nlinarith

/-! ## 3-sector angular partition on each cap -/

/-- Exact trichotomy of `angDistModPi` across three directions spaced by `π / 3`:
for any `θ, α₀ : ℝ`, at least one of `{α₀, α₀ - π/3, α₀ + π/3}` is within `π/6` of `θ` (mod `π`),
and whenever one is within `π/6`, the other two are at distance `≥ π/6`. -/
lemma angDistModPi_tri_cover (θ α₀ : ℝ) :
    angDistModPi θ α₀ ≤ Real.pi / 6 ∨
    angDistModPi θ (α₀ - Real.pi / 3) ≤ Real.pi / 6 ∨
    angDistModPi θ (α₀ + Real.pi / 3) ≤ Real.pi / 6 := by
  set d := angDistModPi θ α₀
  have hd0 : 0 ≤ d := angDistModPi_nonneg θ α₀
  have hd2 : d ≤ Real.pi / 2 := angDistModPi_le_pi_div_two θ α₀
  by_cases h0 : d ≤ Real.pi / 6
  · exact Or.inl h0
  · push Not at h0
    -- Write θ - α₀ = k*π + r with r ∈ (-π/2, π/2]
    set x := (θ - α₀) / Real.pi
    set k : ℤ := round x
    set r := (θ - α₀) - (k : ℝ) * Real.pi
    have hr_abs : |r| ≤ Real.pi / 2 := by
      have h1 := abs_sub_round x
      have hpi : 0 < Real.pi := Real.pi_pos
      have heq : r = Real.pi * (x - (k : ℝ)) := by dsimp only [r, x, k]; field_simp [hpi.ne']
      rw [heq, abs_mul, abs_of_pos hpi]; nlinarith
    have hd_eq : d = |r| := by
      have hcos : Real.cos d = Real.cos |r| := by
        rw [cos_angDistModPi, Real.cos_abs]
        have hsub : θ - α₀ = r + (k : ℝ) * Real.pi := by dsimp only [r]; ring
        rw [hsub, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
          abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨(abs_le.mp hr_abs).1, (abs_le.mp hr_abs).2⟩)]
      exact Real.injOn_cos ⟨hd0, hd2.trans (by linarith [Real.pi_pos])⟩
        ⟨abs_nonneg r, hr_abs.trans (by linarith [Real.pi_pos])⟩ hcos
    rcases le_total 0 r with hr_nn | hr_np
    · right; right
      have hr_lo : Real.pi / 6 < r := by rw [abs_of_nonneg hr_nn] at hd_eq; linarith
      have hr_hi : r ≤ Real.pi / 2 := (abs_le.mp hr_abs).2
      have hdiff_abs : |r - Real.pi / 3| ≤ Real.pi / 6 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hcos_ge : Real.cos (Real.pi / 6) ≤ Real.cos (angDistModPi θ (α₀ + Real.pi / 3)) := by
        rw [cos_angDistModPi]
        have hsub : θ - (α₀ + Real.pi / 3) = (r - Real.pi / 3) + (k : ℝ) * Real.pi := by dsimp only [r]; ring
        rw [hsub, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
          abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hdiff_abs).1, Real.pi_pos],
            by linarith [(abs_le.mp hdiff_abs).2, Real.pi_pos]⟩), ← Real.cos_abs (r - Real.pi / 3)]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, hdiff_abs.trans (by linarith [Real.pi_pos])⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hdiff_abs
      by_contra hgt; push Not at hgt
      have hlt := Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨angDistModPi_nonneg _ _, (angDistModPi_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩ hgt
      linarith
    · right; left
      have hr_hi : r < -(Real.pi / 6) := by rw [abs_of_nonpos hr_np] at hd_eq; linarith
      have hr_lo : -(Real.pi / 2) ≤ r := (abs_le.mp hr_abs).1
      have hdiff_abs : |r + Real.pi / 3| ≤ Real.pi / 6 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hcos_ge : Real.cos (Real.pi / 6) ≤ Real.cos (angDistModPi θ (α₀ - Real.pi / 3)) := by
        rw [cos_angDistModPi]
        have hsub : θ - (α₀ - Real.pi / 3) = (r + Real.pi / 3) + (k : ℝ) * Real.pi := by dsimp only [r]; ring
        rw [hsub, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
          abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hdiff_abs).1, Real.pi_pos],
            by linarith [(abs_le.mp hdiff_abs).2, Real.pi_pos]⟩), ← Real.cos_abs (r + Real.pi / 3)]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, hdiff_abs.trans (by linarith [Real.pi_pos])⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hdiff_abs
      by_contra hgt; push Not at hgt
      have hlt := Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨angDistModPi_nonneg _ _, (angDistModPi_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩ hgt
      linarith

/-- If `angDistModPi θ α ≤ π / 6`, then `angDistModPi θ (α + π / 3) ≥ π / 6` and
`angDistModPi θ (α - π / 3) ≥ π / 6`. -/
lemma angDistModPi_ge_pi_div_six_of_shift {θ α : ℝ} (h : angDistModPi θ α ≤ Real.pi / 6) :
    Real.pi / 6 ≤ angDistModPi θ (α + Real.pi / 3) ∧
    Real.pi / 6 ≤ angDistModPi θ (α - Real.pi / 3) := by
  have hcos_ge : Real.sqrt 3 / 2 ≤ |Real.cos (θ - α)| := by
    rw [← cos_angDistModPi, ← Real.cos_pi_div_six]
    exact Real.strictAntiOn_cos.antitoneOn ⟨angDistModPi_nonneg _ _, h.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_nn : 0 ≤ Real.sqrt 3 / 2 := by positivity
  have hsin_le : |Real.sin (θ - α)| ≤ 1 / 2 := by
    have hcs := Real.sin_sq_add_cos_sq (θ - α)
    have hc_sq : 3 / 4 ≤ Real.cos (θ - α) ^ 2 := by
      have h1 : (Real.sqrt 3 / 2) ^ 2 ≤ |Real.cos (θ - α)| ^ 2 := by
        simpa [sq] using mul_self_le_mul_self hsq3_nn hcos_ge
      rw [sq_abs] at h1
      have h2 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, hsq3]; norm_num
      linarith
    have hs_sq : |Real.sin (θ - α)| ^ 2 ≤ (1 / 2) ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (Real.sin (θ - α))]
  have hstep : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → Real.pi / 6 ≤ angDistModPi θ (α + σ * (Real.pi / 3)) :=
    fun σ hσ => by
      have hcos_le : |Real.cos (θ - (α + σ * (Real.pi / 3)))| ≤ Real.sqrt 3 / 2 := by
        have hsub : θ - (α + σ * (Real.pi / 3)) = (θ - α) - σ * (Real.pi / 3) := by ring
        rw [hsub, Real.cos_sub]
        have hcs : Real.cos (σ * (Real.pi / 3)) = 1 / 2 := by
          rcases hσ with rfl | rfl <;> simp [Real.cos_pi_div_three]
        have hss : |Real.sin (σ * (Real.pi / 3))| = Real.sqrt 3 / 2 := by
          rcases hσ with rfl | rfl <;> simp [Real.sin_pi_div_three, abs_of_pos (by positivity : 0 < Real.sqrt 3 / 2)]
        rw [hcs]
        set c := |Real.cos (θ - α)|
        set s := |Real.sin (θ - α)|
        have htri : |Real.cos (θ - α) * (1 / 2) + Real.sin (θ - α) * Real.sin (σ * (Real.pi / 3))| ≤
            c * (1 / 2) + s * (Real.sqrt 3 / 2) := by
          calc
            |Real.cos (θ - α) * (1 / 2) + Real.sin (θ - α) * Real.sin (σ * (Real.pi / 3))|
                ≤ |Real.cos (θ - α) * (1 / 2)| + |Real.sin (θ - α) * Real.sin (σ * (Real.pi / 3))| := abs_add_le _ _
            _ = c * (1 / 2) + s * (Real.sqrt 3 / 2) := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hss]
        -- Exact algebraic identity: 3/4 * (c^2 + s^2) - (c/2 + (√3/2)*s)^2 = (1/2) * c * (c - √3 * s) ≥ 0
        have hcs_abs : c ^ 2 + s ^ 2 = 1 := by
          dsimp only [c, s]; rw [sq_abs, sq_abs, add_comm]; exact Real.sin_sq_add_cos_sq _
        have hdiff_id : 3 / 4 * (c ^ 2 + s ^ 2) - (c * (1 / 2) + s * (Real.sqrt 3 / 2)) ^ 2 =
            (1 / 2) * c * (c - Real.sqrt 3 * s) := by
          have hexp : 3 / 4 * (c ^ 2 + s ^ 2) - (c * (1 / 2) + s * (Real.sqrt 3 / 2)) ^ 2 =
              (1 / 2) * c ^ 2 + (3 / 4 - Real.sqrt 3 ^ 2 / 4) * s ^ 2 - (1 / 2) * c * (Real.sqrt 3 * s) := by ring
          rw [hexp, hsq3]; ring
        have hcs_ge : Real.sqrt 3 * s ≤ c := by
          have : Real.sqrt 3 * s ≤ Real.sqrt 3 * (1 / 2) :=
            mul_le_mul_of_nonneg_left hsin_le (by positivity)
          linarith
        have hprod_nn : 0 ≤ (1 / 2) * c * (c - Real.sqrt 3 * s) :=
          mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (by linarith)
        have hsq_bound : (c * (1 / 2) + s * (Real.sqrt 3 / 2)) ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
          have h34 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, hsq3]; norm_num
          rw [hcs_abs, mul_one] at hdiff_id
          linarith
        have hlin_bound : c * (1 / 2) + s * (Real.sqrt 3 / 2) ≤ Real.sqrt 3 / 2 := by
          have hnn : 0 ≤ c * (1 / 2) + s * (Real.sqrt 3 / 2) := by positivity [abs_nonneg (Real.cos (θ - α)), abs_nonneg (Real.sin (θ - α))]
          nlinarith
        exact htri.trans hlin_bound
      rw [← cos_angDistModPi, ← Real.cos_pi_div_six] at hcos_le
      by_contra hlt; push Not at hlt
      have hgt := Real.strictAntiOn_cos ⟨angDistModPi_nonneg _ _, hlt.le.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
      linarith
  exact ⟨by simpa using hstep 1 (Or.inl rfl), by simpa [sub_eq_add_neg] using hstep (-1) (Or.inr rfl)⟩

/-- Deterministic 3-sector classifier relative to `α₀`:
- sector `0`: `angDistModPi θ α₀ ≤ π / 6`
- sector `1`: not sector `0` and `angDistModPi θ (α₀ - π / 3) ≤ π / 6`
- sector `2`: otherwise (guarantees `angDistModPi θ (α₀ + π / 3) ≤ π / 6`). -/
noncomputable def sector3 (α₀ θ : ℝ) : Fin 3 :=
  if angDistModPi θ α₀ ≤ Real.pi / 6 then 0
  else if angDistModPi θ (α₀ - Real.pi / 3) ≤ Real.pi / 6 then 1
  else 2

/-- Core sector-to-crossing-weight lower bounds for a single segment `s` in cap `α₀`:
letting `p := s.projLen α₀`,
- opposite weight `w_o(s) := s.len * max 0 (sin (angDistModPi s.angle α₀ - k_opp))` satisfies
  `w_o(s) ≥ (if sec = 0 then 0 else 2 / √3) * sin (π/6 - k_opp) * p`,
- forward-adjacent weight `w_+(s) := s.len * max 0 (sin (angDistModPi s.angle (α₀ - π/3) - k_adj))` satisfies
  `w_+(s) ≥ (if sec = 0 then 1 else if sec = 1 then 0 else 2 / √3) * sin (π/6 - k_adj) * p`,
- backward-adjacent weight `w_-(s) := s.len * max 0 (sin (angDistModPi s.angle (α₀ + π/3) - k_adj))` satisfies
  `w_-(s) ≥ (if sec = 0 then 1 else if sec = 1 then 2 / √3 else 0) * sin (π/6 - k_adj) * p`. -/
lemma sector3_seg_bounds {α₀ k_opp k_adj : ℝ}
    (hko0 : 0 ≤ k_opp) (hko6 : k_opp ≤ Real.pi / 6)
    (hka0 : 0 ≤ k_adj) (hka6 : k_adj ≤ Real.pi / 6) (s : Seg) :
    let sec := sector3 α₀ s.angle
    let p := s.projLen α₀
    let inv3 := 2 / Real.sqrt 3
    (match sec with | 0 => 0 | 1 => inv3 | 2 => inv3) * Real.sin (Real.pi / 6 - k_opp) * p ≤
      s.len * max 0 (Real.sin (angDistModPi s.angle α₀ - k_opp)) ∧
    (match sec with | 0 => 1 | 1 => 0 | 2 => inv3) * Real.sin (Real.pi / 6 - k_adj) * p ≤
      s.len * max 0 (Real.sin (angDistModPi s.angle (α₀ - Real.pi / 3) - k_adj)) ∧
    (match sec with | 0 => 1 | 1 => inv3 | 2 => 0) * Real.sin (Real.pi / 6 - k_adj) * p ≤
      s.len * max 0 (Real.sin (angDistModPi s.angle (α₀ + Real.pi / 3) - k_adj)) := by
  have hsin_o : ∀ d : ℝ, Real.pi / 6 ≤ d → d ≤ Real.pi / 2 →
      Real.sin (Real.pi / 6 - k_opp) ≤ max 0 (Real.sin (d - k_opp)) := fun d h1 h2 =>
    (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)).trans (le_max_right _ _)
  have hsin_a : ∀ d : ℝ, Real.pi / 6 ≤ d → d ≤ Real.pi / 2 →
      Real.sin (Real.pi / 6 - k_adj) ≤ max 0 (Real.sin (d - k_adj)) := fun d h1 h2 =>
    (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)).trans (le_max_right _ _)
  have hsin_o_nn : 0 ≤ Real.sin (Real.pi / 6 - k_opp) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_a_nn : 0 ≤ Real.sin (Real.pi / 6 - k_adj) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hp_le_len : s.projLen α₀ ≤ s.len := by
    rw [s.projLen_eq]
    calc s.len * |Real.cos (α₀ - s.angle)| ≤ s.len * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) s.len_nonneg
      _ = s.len := mul_one _
  have hp_le_sqrt3 : Real.pi / 6 ≤ angDistModPi s.angle α₀ →
      (2 / Real.sqrt 3) * s.projLen α₀ ≤ s.len := fun hge => by
    rw [s.projLen_eq]
    have hcos_le : |Real.cos (α₀ - s.angle)| ≤ Real.sqrt 3 / 2 := by
      rw [← Real.cos_neg (α₀ - s.angle), neg_sub, ← cos_angDistModPi, ← Real.cos_pi_div_six]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨angDistModPi_nonneg _ _, (angDistModPi_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩ hge
    have hsq3_pos : 0 < Real.sqrt 3 := by positivity
    calc
      (2 / Real.sqrt 3) * (s.len * |Real.cos (α₀ - s.angle)|)
          ≤ (2 / Real.sqrt 3) * (s.len * (Real.sqrt 3 / 2)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos_le s.len_nonneg) (by positivity)
      _ = s.len := by field_simp [hsq3_pos.ne']
  have hshift_eq : ∀ x : ℝ, angDistModPi s.angle (x + Real.pi) = angDistModPi s.angle x := fun x => by
    have hcos : Real.cos (angDistModPi s.angle (x + Real.pi)) = Real.cos (angDistModPi s.angle x) := by
      rw [cos_angDistModPi, cos_angDistModPi, show s.angle - (x + Real.pi) = (s.angle - x) - Real.pi by ring,
        Real.cos_sub_pi, abs_neg]
    exact Real.injOn_cos ⟨angDistModPi_nonneg _ _, (angDistModPi_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩
      ⟨angDistModPi_nonneg _ _, (angDistModPi_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩ hcos
  dsimp only [sector3]
  split_ifs with h0 h1
  · have hsh := angDistModPi_ge_pi_div_six_of_shift h0
    refine ⟨by simp [mul_nonneg s.len_nonneg (le_max_left _ _)], ?_, ?_⟩
    · simp only [one_mul]
      calc Real.sin (Real.pi / 6 - k_adj) * s.projLen α₀
            ≤ Real.sin (Real.pi / 6 - k_adj) * s.len := mul_le_mul_of_nonneg_left hp_le_len hsin_a_nn
        _ = s.len * Real.sin (Real.pi / 6 - k_adj) := mul_comm _ _
        _ ≤ s.len * max 0 (Real.sin (angDistModPi s.angle (α₀ - Real.pi / 3) - k_adj)) :=
          mul_le_mul_of_nonneg_left (hsin_a _ hsh.2 (angDistModPi_le_pi_div_two _ _)) s.len_nonneg
    · simp only [one_mul]
      calc Real.sin (Real.pi / 6 - k_adj) * s.projLen α₀
            ≤ Real.sin (Real.pi / 6 - k_adj) * s.len := mul_le_mul_of_nonneg_left hp_le_len hsin_a_nn
        _ = s.len * Real.sin (Real.pi / 6 - k_adj) := mul_comm _ _
        _ ≤ s.len * max 0 (Real.sin (angDistModPi s.angle (α₀ + Real.pi / 3) - k_adj)) :=
          mul_le_mul_of_nonneg_left (hsin_a _ hsh.1 (angDistModPi_le_pi_div_two _ _)) s.len_nonneg
  · have hsh := angDistModPi_ge_pi_div_six_of_shift h1
    have hd0_ge : Real.pi / 6 ≤ angDistModPi s.angle α₀ := by
      have := hsh.1; rwa [show α₀ - Real.pi / 3 + Real.pi / 3 = α₀ by ring] at this
    have hdm_ge : Real.pi / 6 ≤ angDistModPi s.angle (α₀ + Real.pi / 3) := by
      have := hsh.2
      rw [show α₀ - Real.pi / 3 - Real.pi / 3 = (α₀ + Real.pi / 3) - Real.pi by ring] at this
      have heq : angDistModPi s.angle (α₀ + Real.pi / 3 - Real.pi) = angDistModPi s.angle (α₀ + Real.pi / 3) := by
        simpa [sub_add_cancel] using (hshift_eq (α₀ + Real.pi / 3 - Real.pi)).symm
      rwa [heq] at this
    have hlen_lb := hp_le_sqrt3 hd0_ge
    refine ⟨?_, by simp [mul_nonneg s.len_nonneg (le_max_left _ _)], ?_⟩
    · calc (2 / Real.sqrt 3) * Real.sin (Real.pi / 6 - k_opp) * s.projLen α₀
            = ((2 / Real.sqrt 3) * s.projLen α₀) * Real.sin (Real.pi / 6 - k_opp) := by ring
        _ ≤ s.len * Real.sin (Real.pi / 6 - k_opp) := mul_le_mul_of_nonneg_right hlen_lb hsin_o_nn
        _ ≤ s.len * max 0 (Real.sin (angDistModPi s.angle α₀ - k_opp)) :=
          mul_le_mul_of_nonneg_left (hsin_o _ hd0_ge (angDistModPi_le_pi_div_two _ _)) s.len_nonneg
    · calc (2 / Real.sqrt 3) * Real.sin (Real.pi / 6 - k_adj) * s.projLen α₀
            = ((2 / Real.sqrt 3) * s.projLen α₀) * Real.sin (Real.pi / 6 - k_adj) := by ring
        _ ≤ s.len * Real.sin (Real.pi / 6 - k_adj) := mul_le_mul_of_nonneg_right hlen_lb hsin_a_nn
        _ ≤ s.len * max 0 (Real.sin (angDistModPi s.angle (α₀ + Real.pi / 3) - k_adj)) :=
          mul_le_mul_of_nonneg_left (hsin_a _ hdm_ge (angDistModPi_le_pi_div_two _ _)) s.len_nonneg
  · have h2 : angDistModPi s.angle (α₀ + Real.pi / 3) ≤ Real.pi / 6 := by
      rcases angDistModPi_tri_cover s.angle α₀ with ha | hb | hc
      · exact absurd ha h0
      · exact absurd hb h1
      · exact hc
    have hsh := angDistModPi_ge_pi_div_six_of_shift h2
    have hd0_ge : Real.pi / 6 ≤ angDistModPi s.angle α₀ := by
      have := hsh.2; rwa [show α₀ + Real.pi / 3 - Real.pi / 3 = α₀ by ring] at this
    have hdp_ge : Real.pi / 6 ≤ angDistModPi s.angle (α₀ - Real.pi / 3) := by
      have := hsh.1
      rw [show α₀ + Real.pi / 3 + Real.pi / 3 = (α₀ - Real.pi / 3) + Real.pi by ring, hshift_eq] at this
      exact this
    have hlen_lb := hp_le_sqrt3 hd0_ge
    refine ⟨?_, ?_, by simp [mul_nonneg s.len_nonneg (le_max_left _ _)]⟩
    · calc (2 / Real.sqrt 3) * Real.sin (Real.pi / 6 - k_opp) * s.projLen α₀
            = ((2 / Real.sqrt 3) * s.projLen α₀) * Real.sin (Real.pi / 6 - k_opp) := by ring
        _ ≤ s.len * Real.sin (Real.pi / 6 - k_opp) := mul_le_mul_of_nonneg_right hlen_lb hsin_o_nn
        _ ≤ s.len * max 0 (Real.sin (angDistModPi s.angle α₀ - k_opp)) :=
          mul_le_mul_of_nonneg_left (hsin_o _ hd0_ge (angDistModPi_le_pi_div_two _ _)) s.len_nonneg
    · calc (2 / Real.sqrt 3) * Real.sin (Real.pi / 6 - k_adj) * s.projLen α₀
            = ((2 / Real.sqrt 3) * s.projLen α₀) * Real.sin (Real.pi / 6 - k_adj) := by ring
        _ ≤ s.len * Real.sin (Real.pi / 6 - k_adj) := mul_le_mul_of_nonneg_right hlen_lb hsin_a_nn
        _ ≤ s.len * max 0 (Real.sin (angDistModPi s.angle (α₀ - Real.pi / 3) - k_adj)) :=
          mul_le_mul_of_nonneg_left (hsin_a _ hdp_ge (angDistModPi_le_pi_div_two _ _)) s.len_nonneg

/-! ## Multilinear minimum on `(Δ₂)⁶` + exact 729-vertex `decide` certificate -/

/-- A function `f : ℝ → ℝ → ℝ → ℝ` that is affine on the 2-simplex `x + y + z = 1, x,y,z ≥ 0`
satisfies `min(f(1,0,0), f(0,1,0), f(0,0,1)) ≤ f(x, y, z)`. -/
private lemma simplex3_min {a b c x y z m : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1)
    (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) :
    m ≤ a * x + b * y + c * z := by
  have h1 : m * (x + y + z) = m := by rw [hsum, mul_one]
  nlinarith

/-- Scaled integer coefficients for the 729-vertex `K_{3,3}` kernel check:
- `inv_int = 1154700` (`inv_int / 10^6 ≤ 2 / √3`)
- `Ko_int = 7578634` (`Ko_int / 10^9 ≤ K_opp`)
- `Ka_int = 9370667` (`Ka_int / 10^9 ≤ K_adj`). -/
private def diskMo (c : Fin 3) : ℕ :=
  match c with | 0 => 0 | 1 => 1154700 | 2 => 1154700

private def diskMp (c : Fin 3) : ℕ :=
  match c with | 0 => 1000000 | 1 => 0 | 2 => 1154700

private def diskMm (c : Fin 3) : ℕ :=
  match c with | 0 => 1000000 | 1 => 1154700 | 2 => 0

private def diskVertVal (c0 c1 c2 c3 c4 c5 : Fin 3) : ℕ :=
  7578634 * (diskMo c0 * diskMo c3 + diskMo c1 * diskMo c4 + diskMo c2 * diskMo c5) +
  9370667 * (diskMp c0 * diskMm c1 + diskMp c1 * diskMm c2 + diskMp c2 * diskMm c3 +
             diskMp c3 * diskMm c4 + diskMp c4 * diskMm c5 + diskMp c5 * diskMm c0)

/-- Exact kernel `decide` certification over all `3⁶ = 729` vertices of `(Δ₂)⁶`:
every vertex evaluates to at least `29561643184900000000`, i.e., `C_quad ≥ 0.0295616431849`. -/
private lemma diskVertVal_ge :
    ∀ c0 c1 c2 c3 c4 c5 : Fin 3, 29561643184900000000 ≤ diskVertVal c0 c1 c2 c3 c4 c5 := by
  decide

/-- Real-valued version of the 6-simplex multilinear quadratic form, matching `diskVertVal`. -/
private noncomputable def diskMoR (x : Fin 3 → ℝ) : ℝ :=
  (1154700 / 10 ^ 6 : ℝ) * (x 1 + x 2)

private noncomputable def diskMpR (x : Fin 3 → ℝ) : ℝ :=
  x 0 + (1154700 / 10 ^ 6 : ℝ) * x 2

private noncomputable def diskMmR (x : Fin 3 → ℝ) : ℝ :=
  x 0 + (1154700 / 10 ^ 6 : ℝ) * x 1

private noncomputable def diskQuadR (x : Fin 6 → Fin 3 → ℝ) : ℝ :=
  (7578634 / 10 ^ 9 : ℝ) * (diskMoR (x 0) * diskMoR (x 3) +
    diskMoR (x 1) * diskMoR (x 4) + diskMoR (x 2) * diskMoR (x 5)) +
  (9370667 / 10 ^ 9 : ℝ) * (diskMpR (x 0) * diskMmR (x 1) + diskMpR (x 1) * diskMmR (x 2) +
    diskMpR (x 2) * diskMmR (x 3) + diskMpR (x 3) * diskMmR (x 4) +
    diskMpR (x 4) * diskMmR (x 5) + diskMpR (x 5) * diskMmR (x 0))

private def basis3 (c : Fin 3) : Fin 3 → ℝ :=
  fun j => if j = c then 1 else 0

private lemma diskQuadR_basis (c0 c1 c2 c3 c4 c5 : Fin 3) :
    (29561643184900000000 : ℝ) / 10 ^ 21 ≤
      diskQuadR ![basis3 c0, basis3 c1, basis3 c2, basis3 c3, basis3 c4, basis3 c5] := by
  have hnat := diskVertVal_ge c0 c1 c2 c3 c4 c5
  have hreal : (29561643184900000000 : ℝ) ≤ (diskVertVal c0 c1 c2 c3 c4 c5 : ℝ) := by
    exact_mod_cast hnat
  have hmo : ∀ c : Fin 3, diskMoR (basis3 c) = (diskMo c : ℝ) / 10 ^ 6 := fun c => by
    fin_cases c <;> simp [diskMoR, basis3, diskMo]
  have hmp : ∀ c : Fin 3, diskMpR (basis3 c) = (diskMp c : ℝ) / 10 ^ 6 := fun c => by
    fin_cases c <;> (simp [diskMpR, basis3, diskMp]; try norm_num)
  have hmm : ∀ c : Fin 3, diskMmR (basis3 c) = (diskMm c : ℝ) / 10 ^ 6 := fun c => by
    fin_cases c <;> (simp [diskMmR, basis3, diskMm]; try norm_num)
  have heq : diskQuadR ![basis3 c0, basis3 c1, basis3 c2, basis3 c3, basis3 c4, basis3 c5] =
      (diskVertVal c0 c1 c2 c3 c4 c5 : ℝ) / 10 ^ 21 := by
    simp only [diskQuadR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hmo, hmp, hmm, diskVertVal]
    push_cast
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right hreal (by norm_num)

/-- Coordinatewise multilinear minimum over `(Δ₂)⁶`: peel off coordinates `x 0, ..., x 5` one by
one using `simplex3_min` to reduce to the 729 vertices proved by `diskQuadR_basis`. -/
private lemma diskQuadR_ge_of_simplex (x : Fin 6 → Fin 3 → ℝ)
    (hnn : ∀ i j, 0 ≤ x i j) (hsum : ∀ i, x i 0 + x i 1 + x i 2 = 1) :
    (29561643184900000000 : ℝ) / 10 ^ 21 ≤ diskQuadR x := by
  have hlin0 : ∀ (u : Fin 3 → ℝ) (v1 v2 v3 v4 v5 : Fin 3 → ℝ), u 0 + u 1 + u 2 = 1 →
      diskQuadR ![u, v1, v2, v3, v4, v5] =
        diskQuadR ![basis3 0, v1, v2, v3, v4, v5] * u 0 +
        diskQuadR ![basis3 1, v1, v2, v3, v4, v5] * u 1 +
        diskQuadR ![basis3 2, v1, v2, v3, v4, v5] * u 2 := fun u v1 v2 v3 v4 v5 hu => by
    simp only [diskQuadR, diskMoR, diskMpR, diskMmR, basis3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have h1 : u 0 = 1 - u 1 - u 2 := by linarith
    rw [h1]; ring
  have hlin1 : ∀ (v0 u v2 v3 v4 v5 : Fin 3 → ℝ), u 0 + u 1 + u 2 = 1 →
      diskQuadR ![v0, u, v2, v3, v4, v5] =
        diskQuadR ![v0, basis3 0, v2, v3, v4, v5] * u 0 +
        diskQuadR ![v0, basis3 1, v2, v3, v4, v5] * u 1 +
        diskQuadR ![v0, basis3 2, v2, v3, v4, v5] * u 2 := fun v0 u v2 v3 v4 v5 hu => by
    simp only [diskQuadR, diskMoR, diskMpR, diskMmR, basis3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have h1 : u 0 = 1 - u 1 - u 2 := by linarith
    rw [h1]; ring
  have hlin2 : ∀ (v0 v1 u v3 v4 v5 : Fin 3 → ℝ), u 0 + u 1 + u 2 = 1 →
      diskQuadR ![v0, v1, u, v3, v4, v5] =
        diskQuadR ![v0, v1, basis3 0, v3, v4, v5] * u 0 +
        diskQuadR ![v0, v1, basis3 1, v3, v4, v5] * u 1 +
        diskQuadR ![v0, v1, basis3 2, v3, v4, v5] * u 2 := fun v0 v1 u v3 v4 v5 hu => by
    simp only [diskQuadR, diskMoR, diskMpR, diskMmR, basis3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have h1 : u 0 = 1 - u 1 - u 2 := by linarith
    rw [h1]; ring
  have hlin3 : ∀ (v0 v1 v2 u v4 v5 : Fin 3 → ℝ), u 0 + u 1 + u 2 = 1 →
      diskQuadR ![v0, v1, v2, u, v4, v5] =
        diskQuadR ![v0, v1, v2, basis3 0, v4, v5] * u 0 +
        diskQuadR ![v0, v1, v2, basis3 1, v4, v5] * u 1 +
        diskQuadR ![v0, v1, v2, basis3 2, v4, v5] * u 2 := fun v0 v1 v2 u v4 v5 hu => by
    simp only [diskQuadR, diskMoR, diskMpR, diskMmR, basis3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have h1 : u 0 = 1 - u 1 - u 2 := by linarith
    rw [h1]; ring
  have hlin4 : ∀ (v0 v1 v2 v3 u v5 : Fin 3 → ℝ), u 0 + u 1 + u 2 = 1 →
      diskQuadR ![v0, v1, v2, v3, u, v5] =
        diskQuadR ![v0, v1, v2, v3, basis3 0, v5] * u 0 +
        diskQuadR ![v0, v1, v2, v3, basis3 1, v5] * u 1 +
        diskQuadR ![v0, v1, v2, v3, basis3 2, v5] * u 2 := fun v0 v1 v2 v3 u v5 hu => by
    simp only [diskQuadR, diskMoR, diskMpR, diskMmR, basis3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have h1 : u 0 = 1 - u 1 - u 2 := by linarith
    rw [h1]; ring
  have hlin5 : ∀ (v0 v1 v2 v3 v4 u : Fin 3 → ℝ), u 0 + u 1 + u 2 = 1 →
      diskQuadR ![v0, v1, v2, v3, v4, u] =
        diskQuadR ![v0, v1, v2, v3, v4, basis3 0] * u 0 +
        diskQuadR ![v0, v1, v2, v3, v4, basis3 1] * u 1 +
        diskQuadR ![v0, v1, v2, v3, v4, basis3 2] * u 2 := fun v0 v1 v2 v3 v4 u hu => by
    simp only [diskQuadR, diskMoR, diskMpR, diskMmR, basis3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have h1 : u 0 = 1 - u 1 - u 2 := by linarith
    rw [h1]; ring
  have hx_eq : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    ext i j; fin_cases i <;> rfl
  rw [hx_eq]
  have step5 : ∀ c0 c1 c2 c3 c4 : Fin 3,
      (29561643184900000000 : ℝ) / 10 ^ 21 ≤
        diskQuadR ![basis3 c0, basis3 c1, basis3 c2, basis3 c3, basis3 c4, x 5] := fun c0 c1 c2 c3 c4 => by
    rw [hlin5 _ _ _ _ _ _ (hsum 5)]; exact simplex3_min (hnn 5 0) (hnn 5 1) (hnn 5 2) (hsum 5)
      (diskQuadR_basis c0 c1 c2 c3 c4 0) (diskQuadR_basis c0 c1 c2 c3 c4 1) (diskQuadR_basis c0 c1 c2 c3 c4 2)
  have step4 : ∀ c0 c1 c2 c3 : Fin 3,
      (29561643184900000000 : ℝ) / 10 ^ 21 ≤
        diskQuadR ![basis3 c0, basis3 c1, basis3 c2, basis3 c3, x 4, x 5] := fun c0 c1 c2 c3 => by
    rw [hlin4 _ _ _ _ _ _ (hsum 4)]; exact simplex3_min (hnn 4 0) (hnn 4 1) (hnn 4 2) (hsum 4)
      (step5 c0 c1 c2 c3 0) (step5 c0 c1 c2 c3 1) (step5 c0 c1 c2 c3 2)
  have step3 : ∀ c0 c1 c2 : Fin 3,
      (29561643184900000000 : ℝ) / 10 ^ 21 ≤
        diskQuadR ![basis3 c0, basis3 c1, basis3 c2, x 3, x 4, x 5] := fun c0 c1 c2 => by
    rw [hlin3 _ _ _ _ _ _ (hsum 3)]; exact simplex3_min (hnn 3 0) (hnn 3 1) (hnn 3 2) (hsum 3)
      (step4 c0 c1 c2 0) (step4 c0 c1 c2 1) (step4 c0 c1 c2 2)
  have step2 : ∀ c0 c1 : Fin 3,
      (29561643184900000000 : ℝ) / 10 ^ 21 ≤
        diskQuadR ![basis3 c0, basis3 c1, x 2, x 3, x 4, x 5] := fun c0 c1 => by
    rw [hlin2 _ _ _ _ _ _ (hsum 2)]; exact simplex3_min (hnn 2 0) (hnn 2 1) (hnn 2 2) (hsum 2)
      (step3 c0 c1 0) (step3 c0 c1 1) (step3 c0 c1 2)
  have step1 : ∀ c0 : Fin 3,
      (29561643184900000000 : ℝ) / 10 ^ 21 ≤
        diskQuadR ![basis3 c0, x 1, x 2, x 3, x 4, x 5] := fun c0 => by
    rw [hlin1 _ _ _ _ _ _ (hsum 1)]; exact simplex3_min (hnn 1 0) (hnn 1 1) (hnn 1 2) (hsum 1)
      (step2 c0 0) (step2 c0 1) (step2 c0 2)
  rw [hlin0 _ _ _ _ _ _ (hsum 0)]
  exact simplex3_min (hnn 0 0) (hnn 0 1) (hnn 0 2) (hsum 0) (step1 0) (step1 1) (step1 2)

/-! ## Interval-lifting and projection-budget helpers -/

/-- Lift a crossing waste inequality from a measurable subinterval `J ⊆ I` to `I` by adding the
trivial subadditivity bound on `I \ J`. -/
private lemma crossing_lift_subset {J I : Set ℝ} {F_A F_B : List Seg} {S : ℝ}
    (hJ_meas : MeasurableSet J) (hJI : J ⊆ I)
    (hcross : (∫⁻ α in J, MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
        ENNReal.ofReal S ≤
      (F_A.map fun s => ∫⁻ α in J, ENNReal.ofReal (s.projLen α)).sum +
      (F_B.map fun s => ∫⁻ α in J, ENNReal.ofReal (s.projLen α)).sum) :
    (∫⁻ α in I, MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
        ENNReal.ofReal S ≤
      (F_A.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
      (F_B.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum := by
  have hI_eq : I = (I \ J) ∪ J := (Set.sdiff_union_of_subset hJI).symm
  have hdisj : Disjoint (I \ J) J := disjoint_sdiff_self_left
  have hsum_union : ∀ L : List Seg,
      (L.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum =
      (L.map fun s => ∫⁻ α in (I \ J), ENNReal.ofReal (s.projLen α)).sum +
      (L.map fun s => ∫⁻ α in J, ENNReal.ofReal (s.projLen α)).sum := fun L => by
    induction L with
    | nil => simp
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hs : ∫⁻ α in I, ENNReal.ofReal (s.projLen α) =
          (∫⁻ α in (I \ J), ENNReal.ofReal (s.projLen α)) +
          (∫⁻ α in J, ENNReal.ofReal (s.projLen α)) := by
        conv_lhs => rw [hI_eq]
        exact lintegral_union hJ_meas hdisj
      rw [hs, ih]; ac_rfl
  have hrest : ∫⁻ α in (I \ J), MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α) ≤
      (F_A.map fun s => ∫⁻ α in (I \ J), ENNReal.ofReal (s.projLen α)).sum +
      (F_B.map fun s => ∫⁻ α in (I \ J), ENNReal.ofReal (s.projLen α)).sum := by
    have heq : (fun α => MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) =
        fun α => MeasureTheory.volume (unionProj (F_A ++ F_B) α) := by
      ext α; rw [unionProj_append]
    rw [heq]
    simpa [List.map_append, List.sum_append] using lintegral_unionProj_le (I \ J) (F_A ++ F_B)
  rw [hsum_union F_A, hsum_union F_B]
  conv_lhs => rw [hI_eq, lintegral_union hJ_meas hdisj]
  calc
    ((∫⁻ α in (I \ J), MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
      (∫⁻ α in J, MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α))) + ENNReal.ofReal S
        = (∫⁻ α in (I \ J), MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
          ((∫⁻ α in J, MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) + ENNReal.ofReal S) := by
      rw [add_assoc]
    _ ≤ ((F_A.map fun s => ∫⁻ α in (I \ J), ENNReal.ofReal (s.projLen α)).sum +
          (F_B.map fun s => ∫⁻ α in (I \ J), ENNReal.ofReal (s.projLen α)).sum) +
        ((F_A.map fun s => ∫⁻ α in J, ENNReal.ofReal (s.projLen α)).sum +
          (F_B.map fun s => ∫⁻ α in J, ENNReal.ofReal (s.projLen α)).sum) :=
      add_le_add hrest hcross
    _ = _ := by ac_rfl

/-- Transfer `sumWeight` additivity to `∫⁻_I projLen` sums for `I ⊆ [0, π]`. -/
private lemma disk_sum_lintegral_eq_sumWeight {I : Set ℝ} (hI : I ⊆ Set.Icc (0 : ℝ) Real.pi)
    (L : List Seg) :
    (L.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum =
      ENNReal.ofReal (sumWeight (fun θ => (∫⁻ α in I, ENNReal.ofReal |Real.cos (α - θ)|).toReal) L) := by
  induction L with
  | nil => simp [sumWeight]
  | cons s tl ih =>
    have hfin_s : (∫⁻ α in I, ENNReal.ofReal |Real.cos (α - s.angle)|) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((lintegral_mono_set hI).trans (lintegral_abs_cos_sub _).le)
    have hs_eq : (∫⁻ α in I, ENNReal.ofReal (s.projLen α)) =
        ENNReal.ofReal (s.len * (∫⁻ α in I, ENNReal.ofReal |Real.cos (α - s.angle)|).toReal) := by
      have h1 : (fun α => ENNReal.ofReal (s.projLen α)) =
          fun α => ENNReal.ofReal s.len * ENNReal.ofReal |Real.cos (α - s.angle)| := by
        ext α; rw [s.projLen_eq, ENNReal.ofReal_mul s.len_nonneg]
      rw [h1, lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_mul s.len_nonneg,
        ENNReal.ofReal_toReal hfin_s]
    have htl_nn : 0 ≤ sumWeight (fun θ => (∫⁻ α in I, ENNReal.ofReal |Real.cos (α - θ)|).toReal) tl :=
      sumWeight_nonneg tl (fun _ => ENNReal.toReal_nonneg)
    simp only [List.map_cons, List.sum_cons]
    rw [hs_eq, ih, ← ENNReal.ofReal_add (mul_nonneg s.len_nonneg ENNReal.toReal_nonneg) htl_nn]
    simp only [sumWeight, List.map_cons, List.sum_cons]

/-! ## Hexagonal 6-cap decomposition of `F_in` -/

/-- Sequentially splits `F_in` (contained in `B(0, R)`) along the six hexagonal half-planes
`proj (i * π / 3) p ≥ t` (`i : Fin 6`), yielding 6 disjoint cap lists `F_i` plus remainder `F_rem`,
together with cap containment, weight additivity, union coverage, and strip-cover lower bounds. -/
private lemma hex_cap_decomp {F F_in F_out : List Seg} {η R t : ℝ}
    (hop : AlmostOpaque unitDisk F η) (hη : 0 ≤ η)
    (hR_nn : 0 ≤ R) (ht_disj : R * Real.sqrt 3 / 2 < t) (ht_le1 : t ≤ 1)
    (hcov : ∀ α, unionProj F α ⊆ unionProj F_in α ∪ unionProj F_out α)
    (hFin_norm : ∀ s ∈ F_in, ∀ p ∈ s.toSet, ‖p‖ ≤ R) :
    ∃ (Fc : Fin 6 → List Seg) (Frem : List Seg),
      (∀ i : Fin 6, ∀ s ∈ Fc i, s.toSet ⊆ diskCap ((i : ℕ) * Real.pi / 3) R t) ∧
      (∀ w : ℝ → ℝ, (∑ i : Fin 6, sumWeight w (Fc i)) + sumWeight w Frem = sumWeight w F_in) ∧
      (∀ α : ℝ, unionProj F_in α = (⋃ i : Fin 6, unionProj (Fc i) α) ∪ unionProj Frem α) ∧
      (∀ i : Fin 6, 1 - t - η - totalLen F_out ≤
        ((Fc i).map fun s => s.projLen ((i : ℕ) * Real.pi / 3)).sum) := by
  -- 6 sequential half-plane splits along dirVec (i * π / 3)
  rcases hsp0 : splitListHalfPlane (dirVec (0 * Real.pi / 3)) t F_in with ⟨G0, C0⟩
  rcases hsp1 : splitListHalfPlane (dirVec (1 * Real.pi / 3)) t G0 with ⟨G1, C1⟩
  rcases hsp2 : splitListHalfPlane (dirVec (2 * Real.pi / 3)) t G1 with ⟨G2, C2⟩
  rcases hsp3 : splitListHalfPlane (dirVec (3 * Real.pi / 3)) t G2 with ⟨G3, C3⟩
  rcases hsp4 : splitListHalfPlane (dirVec (4 * Real.pi / 3)) t G3 with ⟨G4, C4⟩
  rcases hsp5 : splitListHalfPlane (dirVec (5 * Real.pi / 3)) t G4 with ⟨G5, C5⟩
  have hs0 := splitListHalfPlane_spec (dirVec (0 * Real.pi / 3)) t F_in; rw [hsp0] at hs0
  have hs1 := splitListHalfPlane_spec (dirVec (1 * Real.pi / 3)) t G0; rw [hsp1] at hs1
  have hs2 := splitListHalfPlane_spec (dirVec (2 * Real.pi / 3)) t G1; rw [hsp2] at hs2
  have hs3 := splitListHalfPlane_spec (dirVec (3 * Real.pi / 3)) t G2; rw [hsp3] at hs3
  have hs4 := splitListHalfPlane_spec (dirVec (4 * Real.pi / 3)) t G3; rw [hsp4] at hs4
  have hs5 := splitListHalfPlane_spec (dirVec (5 * Real.pi / 3)) t G4; rw [hsp5] at hs5
  -- Inheritance of containment in F_in (hence ‖p‖ ≤ R) and in earlier G_k
  have inh : ∀ {A B : List Seg}, (∀ s ∈ A, ∃ s' ∈ B, s.toSet ⊆ s'.toSet) →
      (∀ s ∈ B, ∀ p ∈ s.toSet, ‖p‖ ≤ R) → ∀ s ∈ A, ∀ p ∈ s.toSet, ‖p‖ ≤ R :=
    fun hAB hB s hs p hp => by obtain ⟨s', hs', hsub⟩ := hAB s hs; exact hB s' hs' p (hsub hp)
  have hG0_n := inh (fun s hs => (hs0.2.2.1 s hs).1) hFin_norm
  have hC0_n := inh (fun s hs => (hs0.2.2.2 s hs).1) hFin_norm
  have hG1_n := inh (fun s hs => (hs1.2.2.1 s hs).1) hG0_n
  have hC1_n := inh (fun s hs => (hs1.2.2.2 s hs).1) hG0_n
  have hG2_n := inh (fun s hs => (hs2.2.2.1 s hs).1) hG1_n
  have hC2_n := inh (fun s hs => (hs2.2.2.2 s hs).1) hG1_n
  have hG3_n := inh (fun s hs => (hs3.2.2.1 s hs).1) hG2_n
  have hC3_n := inh (fun s hs => (hs3.2.2.2 s hs).1) hG2_n
  have hG4_n := inh (fun s hs => (hs4.2.2.1 s hs).1) hG3_n
  have hC4_n := inh (fun s hs => (hs4.2.2.2 s hs).1) hG3_n
  have hG5_n := inh (fun s hs => (hs5.2.2.1 s hs).1) hG4_n
  have hC5_n := inh (fun s hs => (hs5.2.2.2 s hs).1) hG4_n
  -- Upper bound inheritance for G5: every p on every s ∈ G5 satisfies proj (i*π/3) p ≤ t for all i
  have inhP : ∀ {A B : List Seg} {P : E2 → Prop},
      (∀ s ∈ A, ∃ s' ∈ B, s.toSet ⊆ s'.toSet) →
      (∀ s ∈ B, ∀ p ∈ s.toSet, P p) → ∀ s ∈ A, ∀ p ∈ s.toSet, P p :=
    fun hAB hB s hs p hp => by obtain ⟨s', hs', hsub⟩ := hAB s hs; exact hB s' hs' p (hsub hp)
  have hG0_u0 : ∀ s ∈ G0, ∀ p ∈ s.toSet, proj (0 * Real.pi / 3) p ≤ t := fun s hs p hp => by
    rw [proj_eq_inner]; exact (hs0.2.2.1 s hs).2 p hp
  have hG1_u1 : ∀ s ∈ G1, ∀ p ∈ s.toSet, proj (1 * Real.pi / 3) p ≤ t := fun s hs p hp => by
    rw [proj_eq_inner]; exact (hs1.2.2.1 s hs).2 p hp
  have hG2_u2 : ∀ s ∈ G2, ∀ p ∈ s.toSet, proj (2 * Real.pi / 3) p ≤ t := fun s hs p hp => by
    rw [proj_eq_inner]; exact (hs2.2.2.1 s hs).2 p hp
  have hG3_u3 : ∀ s ∈ G3, ∀ p ∈ s.toSet, proj (3 * Real.pi / 3) p ≤ t := fun s hs p hp => by
    rw [proj_eq_inner]; exact (hs3.2.2.1 s hs).2 p hp
  have hG4_u4 : ∀ s ∈ G4, ∀ p ∈ s.toSet, proj (4 * Real.pi / 3) p ≤ t := fun s hs p hp => by
    rw [proj_eq_inner]; exact (hs4.2.2.1 s hs).2 p hp
  have hG5_u5 : ∀ s ∈ G5, ∀ p ∈ s.toSet, proj (5 * Real.pi / 3) p ≤ t := fun s hs p hp => by
    rw [proj_eq_inner]; exact (hs5.2.2.1 s hs).2 p hp
  have hG5_all : ∀ i : Fin 6, ∀ s ∈ G5, ∀ p ∈ s.toSet, proj ((i : ℕ) * Real.pi / 3) p ≤ t := by
    have h40 := inhP (fun s hs => (hs4.2.2.1 s hs).1)
      (inhP (fun s hs => (hs3.2.2.1 s hs).1)
        (inhP (fun s hs => (hs2.2.2.1 s hs).1)
          (inhP (fun s hs => (hs1.2.2.1 s hs).1) hG0_u0)))
    have h50 := inhP (fun s hs => (hs5.2.2.1 s hs).1) h40
    have h51 := inhP (fun s hs => (hs5.2.2.1 s hs).1)
      (inhP (fun s hs => (hs4.2.2.1 s hs).1)
        (inhP (fun s hs => (hs3.2.2.1 s hs).1)
          (inhP (fun s hs => (hs2.2.2.1 s hs).1) hG1_u1)))
    have h52 := inhP (fun s hs => (hs5.2.2.1 s hs).1)
      (inhP (fun s hs => (hs4.2.2.1 s hs).1)
        (inhP (fun s hs => (hs3.2.2.1 s hs).1) hG2_u2))
    have h53 := inhP (fun s hs => (hs5.2.2.1 s hs).1)
      (inhP (fun s hs => (hs4.2.2.1 s hs).1) hG3_u3)
    have h54 := inhP (fun s hs => (hs5.2.2.1 s hs).1) hG4_u4
    intro i
    fin_cases i
    · simpa using h50
    · simpa using h51
    · simpa using h52
    · simpa using h53
    · simpa using h54
    · simpa using hG5_u5
  let Fc : Fin 6 → List Seg := ![C0, C1, C2, C3, C4, C5]
  have hFc_cap : ∀ i : Fin 6, ∀ s ∈ Fc i, s.toSet ⊆ diskCap ((i : ℕ) * Real.pi / 3) R t := by
    intro i s hs p hp
    fin_cases i
    · exact ⟨hC0_n s hs p hp, by rw [proj_eq_inner]; simpa using (hs0.2.2.2 s hs).2.1 p hp⟩
    · exact ⟨hC1_n s hs p hp, by rw [proj_eq_inner]; simpa using (hs1.2.2.2 s hs).2.1 p hp⟩
    · exact ⟨hC2_n s hs p hp, by rw [proj_eq_inner]; simpa using (hs2.2.2.2 s hs).2.1 p hp⟩
    · exact ⟨hC3_n s hs p hp, by rw [proj_eq_inner]; simpa using (hs3.2.2.2 s hs).2.1 p hp⟩
    · exact ⟨hC4_n s hs p hp, by rw [proj_eq_inner]; simpa using (hs4.2.2.2 s hs).2.1 p hp⟩
    · exact ⟨hC5_n s hs p hp, by rw [proj_eq_inner]; simpa using (hs5.2.2.2 s hs).2.1 p hp⟩
  have hw_add : ∀ w : ℝ → ℝ, (∑ i : Fin 6, sumWeight w (Fc i)) + sumWeight w G5 = sumWeight w F_in := fun w => by
    rw [Fin.sum_univ_six]
    simp only [Fc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [hs0.1 w, hs1.1 w, hs2.1 w, hs3.1 w, hs4.1 w, hs5.1 w]
  have hcov_in : ∀ α : ℝ, unionProj F_in α = (⋃ i : Fin 6, unionProj (Fc i) α) ∪ unionProj G5 α := fun α => by
    have h0 := hs0.2.1 α; have h1 := hs1.2.1 α; have h2 := hs2.2.1 α
    have h3 := hs3.2.1 α; have h4 := hs4.2.1 α; have h5 := hs5.2.1 α
    rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ, Fin.isValue,
      Fc, Matrix.cons_val_zero, IsEmpty.exists_iff, or_false]
    tauto
  -- Strip cover for each cap i: all other caps Fc j (j ≠ i) and G5 lie in {proj (i*π/3) ≤ t}
  -- (strictly < t for j ≠ i by diskCap_hex_disjoint!)
  have hcov_cap : ∀ i : Fin 6, 1 - t - η - totalLen F_out ≤
      ((Fc i).map fun s => s.projLen ((i : ℕ) * Real.pi / 3)).sum := fun i => by
    let others : List Seg := (List.finRange 6).flatMap (fun j => if j = i then [] else Fc j) ++ G5
    have hsub_u : unionProj F ((i : ℕ) * Real.pi / 3) ⊆
        (unionProj (Fc i) ((i : ℕ) * Real.pi / 3) ∪ unionProj F_out ((i : ℕ) * Real.pi / 3)) ∪
          unionProj others ((i : ℕ) * Real.pi / 3) := fun x hx => by
      rcases hcov _ hx with hin | hout'
      · rw [hcov_in] at hin
        rcases hin with hcap | hrem
        · rw [Set.mem_iUnion] at hcap
          obtain ⟨j, hj⟩ := hcap
          by_cases hji : j = i
          · subst hji; exact Or.inl (Or.inl hj)
          · right
            rw [unionProj_append]; left
            simp only [unionProj, Set.mem_iUnion] at hj ⊢
            obtain ⟨s, hs, hxs⟩ := hj
            refine ⟨s, ?_, hxs⟩
            rw [List.mem_flatMap]
            exact ⟨j, List.mem_finRange j, by simpa [hji] using hs⟩
        · right; rw [unionProj_append]; exact Or.inr hrem
      · exact Or.inl (Or.inr hout')
    have hdisj : ∀ s ∈ others, Disjoint (s.projInterval ((i : ℕ) * Real.pi / 3)) (Set.Ioo t 1) := fun s hs => by
      rw [Set.disjoint_left]; intro x hx1 hx2
      rw [← Seg.proj_image_toSet] at hx1
      obtain ⟨p, hp, rfl⟩ := hx1
      rw [List.mem_append] at hs
      rcases hs with hflat | hrem
      · rw [List.mem_flatMap] at hflat
        obtain ⟨j, _, hsj⟩ := hflat
        by_cases hji : j = i
        · simp [hji] at hsj
        · simp only [hji, ↓reduceIte] at hsj
          have hpj := hFc_cap j s hsj hp
          exact diskCap_hex_disjoint hR_nn ht_disj (Ne.symm hji) ⟨hpj.1, hx2.1.le⟩ hpj
      · linarith [hG5_all i s hrem p hp, hx2.1]
    have hstrip := strip_cover_of_almostOpaque (K := unitDisk) (F := F) (F_reg := Fc i)
      (F_out := F_out) (F_rest := others) (α := (i : ℕ) * Real.pi / 3) (u := t) (v := 1)
      hop hη ht_le1
      (by rw [proj_image_unitDisk]; intro x hx; exact ⟨by linarith [hx.1, ht_disj, show (0 : ℝ) ≤ R * Real.sqrt 3 / 2 by positivity], hx.2⟩)
      hsub_u hdisj
    linarith
  exact ⟨Fc, G5, hFc_cap, hw_add, hcov_in, hcov_cap⟩

/-! ## Pure numerical certificates for `r = 335 / 10^5`, `t = 945 / 1000` -/

private lemma disk_trig_enclosures :
    (3412980 : ℝ) / 10 ^ 7 < Real.sin (3483 / 10000) ∧
    Real.cos (3483 / 10000) < (9399552 : ℝ) / 10 ^ 7 ∧
    (3461816 : ℝ) / 10 ^ 7 < Real.sin (3535 / 10000) ∧
    Real.cos (3535 / 10000) < (9381676 : ℝ) / 10 ^ 7 ∧
    (1744021 : ℝ) / 10 ^ 7 < Real.sin (Real.pi / 6 - 3483 / 10000) ∧
    Real.sin (Real.pi / 6 - 3483 / 10000) < (1744040 : ℝ) / 10 ^ 7 ∧
    (1692795 : ℝ) / 10 ^ 7 < Real.sin (Real.pi / 6 - 3535 / 10000) ∧
    Real.sin (Real.pi / 6 - 3535 / 10000) < (1692820 : ℝ) / 10 ^ 7 ∧
    (768870 : ℝ) / 10 ^ 6 < Real.sin (Real.pi / 6 + 3535 / 10000) ∧
    Real.cos (Real.pi / 6 + 3535 / 10000) < (639400 : ℝ) / 10 ^ 6 := by
  have hpi_lo : (3141592 : ℝ) / 10 ^ 6 < Real.pi := by have h := Real.pi_gt_d6; norm_num at h ⊢; exact h
  have hpi_hi : Real.pi < (3141593 : ℝ) / 10 ^ 6 := by have h := Real.pi_lt_d6; norm_num at h ⊢; exact h
  have h1 : (3412980 : ℝ) / 10 ^ 7 < Real.sin (3483 / 10000) := by
    have := sin_ge_poly7 (x := (3483 : ℝ) / 10000) (by norm_num); norm_num at this; linarith
  have h2 : Real.cos (3483 / 10000) < (9399552 : ℝ) / 10 ^ 7 := by
    have := cos_le_poly8 (x := (3483 : ℝ) / 10000); norm_num at this; linarith
  have h3 : (3461816 : ℝ) / 10 ^ 7 < Real.sin (3535 / 10000) := by
    have := sin_ge_poly7 (x := (3535 : ℝ) / 10000) (by norm_num); norm_num at this; linarith
  have h4 : Real.cos (3535 / 10000) < (9381676 : ℝ) / 10 ^ 7 := by
    have := cos_le_poly8 (x := (3535 : ℝ) / 10000); norm_num at this; linarith
  have hdko_lo : (1752986 : ℝ) / 10 ^ 7 < Real.pi / 6 - 3483 / 10000 := by linarith
  have hdko_hi : Real.pi / 6 - 3483 / 10000 < (1752989 : ℝ) / 10 ^ 7 := by linarith
  have h5 : (1744021 : ℝ) / 10 ^ 7 < Real.sin (Real.pi / 6 - 3483 / 10000) := by
    have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hdko_lo.le
    have hp := sin_ge_poly7 (x := (1752986 : ℝ) / 10 ^ 7) (by norm_num)
    have hnum : (1744021 : ℝ) / 10 ^ 7 < (1752986 / 10 ^ 7) - (1752986 / 10 ^ 7) ^ 3 / 6 +
        (1752986 / 10 ^ 7) ^ 5 / 120 - (1752986 / 10 ^ 7) ^ 7 / 5040 := by norm_num
    linarith
  have h6 : Real.sin (Real.pi / 6 - 3483 / 10000) < (1744040 : ℝ) / 10 ^ 7 := by
    have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hdko_hi.le
    have hp := sin_le_poly5 (x := (1752989 : ℝ) / 10 ^ 7) (by norm_num)
    have hnum : (1752989 / 10 ^ 7 : ℝ) - (1752989 / 10 ^ 7) ^ 3 / 6 +
        (1752989 / 10 ^ 7) ^ 5 / 120 < 1744040 / 10 ^ 7 := by norm_num
    linarith
  have hdka_lo : (1700986 : ℝ) / 10 ^ 7 < Real.pi / 6 - 3535 / 10000 := by linarith
  have hdka_hi : Real.pi / 6 - 3535 / 10000 < (1700989 : ℝ) / 10 ^ 7 := by linarith
  have h7 : (1692795 : ℝ) / 10 ^ 7 < Real.sin (Real.pi / 6 - 3535 / 10000) := by
    have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hdka_lo.le
    have hp := sin_ge_poly7 (x := (1700986 : ℝ) / 10 ^ 7) (by norm_num)
    have hnum : (1692795 : ℝ) / 10 ^ 7 < (1700986 / 10 ^ 7) - (1700986 / 10 ^ 7) ^ 3 / 6 +
        (1700986 / 10 ^ 7) ^ 5 / 120 - (1700986 / 10 ^ 7) ^ 7 / 5040 := by norm_num
    linarith
  have h8 : Real.sin (Real.pi / 6 - 3535 / 10000) < (1692820 : ℝ) / 10 ^ 7 := by
    have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hdka_hi.le
    have hp := sin_le_poly5 (x := (1700989 : ℝ) / 10 ^ 7) (by norm_num)
    have hnum : (1700989 / 10 ^ 7 : ℝ) - (1700989 / 10 ^ 7) ^ 3 / 6 +
        (1700989 / 10 ^ 7) ^ 5 / 120 < 1692820 / 10 ^ 7 := by norm_num
    linarith
  have hA_lo : (877098 : ℝ) / 10 ^ 6 < Real.pi / 6 + 3535 / 10000 := by linarith
  have h9 : (768870 : ℝ) / 10 ^ 6 < Real.sin (Real.pi / 6 + 3535 / 10000) := by
    have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hA_lo.le
    have hp := sin_ge_poly7 (x := (877098 : ℝ) / 10 ^ 6) (by norm_num)
    have hnum : (768870 : ℝ) / 10 ^ 6 < (877098 / 10 ^ 6) - (877098 / 10 ^ 6) ^ 3 / 6 +
        (877098 / 10 ^ 6) ^ 5 / 120 - (877098 / 10 ^ 6) ^ 7 / 5040 := by norm_num
    linarith
  have h10 : Real.cos (Real.pi / 6 + 3535 / 10000) < (639400 : ℝ) / 10 ^ 6 := by
    have hm := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩ hA_lo.le
    have hp := cos_le_poly8 (x := (877098 : ℝ) / 10 ^ 6)
    have hnum : 1 - (877098 / 10 ^ 6 : ℝ) ^ 2 / 2 + (877098 / 10 ^ 6) ^ 4 / 24 -
        (877098 / 10 ^ 6) ^ 6 / 720 + (877098 / 10 ^ 6) ^ 8 / 40320 < 639400 / 10 ^ 6 := by norm_num
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private lemma disk_num_checks :
    ((1 + 335 / 10 ^ 5 : ℝ) ^ 2 ≤ (945 / 1000) ^ 2 + (337174 / 10 ^ 6) ^ 2) ∧
    ((1 + 335 / 10 ^ 5 : ℝ) * (17320509 / 10 ^ 7) / 2 < 945 / 1000) ∧
    ((0 : ℝ) ≤ (945 / 1000) * (17320508 / 10 ^ 7) / 2 - (337174 / 10 ^ 6) / 2) ∧
    ((337174 / 10 ^ 6 : ℝ) * (639400 / 10 ^ 6) ≤ (945 / 1000) * (768870 / 10 ^ 6)) ∧
    ((1154700 / 10 ^ 6 : ℝ) * (17320509 / 10 ^ 7) ≤ 2) ∧
    ((2 / (17320508 / 10 ^ 7 : ℝ)) * (1 - 945 / 1000) * (1744040 / 10 ^ 7) ≤
      2 * ((945 / 1000) * (3412980 / 10 ^ 7) - (337174 / 10 ^ 6) * (9399552 / 10 ^ 7))) ∧
    ((2 / (17320508 / 10 ^ 7 : ℝ)) * (1 - 945 / 1000) * (1692820 / 10 ^ 7) ≤
      (945 / 1000) * (3461816 / 10 ^ 7) - (337174 / 10 ^ 6) * (9381676 / 10 ^ 7)) ∧
    ((7578634 / 10 ^ 9 : ℝ) ≤ ((1744021 / 10 ^ 7 : ℝ) ^ 2) / (4 * (1 + 335 / 10 ^ 5))) ∧
    ((9370667 / 10 ^ 9 : ℝ) ≤ ((1692795 / 10 ^ 7 : ℝ) ^ 2) /
      (2 * (945 / 1000 + (337174 / 10 ^ 6) * (17320509 / 10 ^ 7)))) ∧
    (2 * ((29561643184900000000 : ℝ) / 10 ^ 21) * (1 - 945 / 1000 - 1 / 10 ^ 9) <
      (335 / 10 ^ 5) / (1 + 335 / 10 ^ 5)) ∧
    ((894 : ℝ) / 10 ^ 7 < ((29561643184900000000 : ℝ) / 10 ^ 21) * (1 - 945 / 1000 - 1 / 10 ^ 9) ^ 2 -
      (3141593 / 10 ^ 6) / 2 * (1 / 10 ^ 9)) ∧
    ((894 : ℝ) / 10 ^ 7 < ((335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5)) * (1 - 945 / 1000 - 1 / 10 ^ 9) -
      (3141593 / 10 ^ 6) / 2 * (1 / 10 ^ 9)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Pair crossing helpers for the 3 opposite and 6 adjacent pairs -/

/-- Opposite pair crossing lifted from `[β_c - k_opp, β_c + k_opp]` to `[β_c - k_adj, β_c + k_adj]`.
Handles all 3 opposite pairs `(C_i, C_{i+3})` with `β_c ≡ α_i + π/2 (mod π)`. -/
private lemma hex_opp_pair_crossing {F_A F_B : List Seg} {α_i β_c : ℝ}
    (hβ_mod : ∃ m : ℤ, β_c = α_i + Real.pi / 2 + (m : ℝ) * Real.pi)
    (hFA : ∀ s ∈ F_A, s.toSet ⊆ diskCap α_i (1 + 335 / 10 ^ 5) (945 / 1000))
    (hFB : ∀ s ∈ F_B, s.toSet ⊆ diskCap (α_i + Real.pi) (1 + 335 / 10 ^ 5) (945 / 1000))
    (w_A w_B : Seg → ℝ)
    (hwA : ∀ s ∈ F_A, w_A s = s.len * max 0 (Real.sin (angDistModPi s.angle α_i - 3483 / 10000)))
    (hwB : ∀ s ∈ F_B, w_B s = s.len * max 0 (Real.sin (angDistModPi s.angle (α_i + Real.pi) - 3483 / 10000))) :
    let gap_o := 2 * ((945 / 1000 : ℝ) * Real.sin (3483 / 10000) - (337174 / 10 ^ 6) * Real.cos (3483 / 10000))
    (∫⁻ α in Set.Icc (β_c - 3535 / 10000) (β_c + 3535 / 10000),
        MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
      ENNReal.ofReal (min (F_A.map w_A).sum gap_o * min (F_B.map w_B).sum gap_o / (2 * (1 + 335 / 10 ^ 5))) ≤
    (F_A.map fun s => ∫⁻ α in Set.Icc (β_c - 3535 / 10000) (β_c + 3535 / 10000), ENNReal.ofReal (s.projLen α)).sum +
    (F_B.map fun s => ∫⁻ α in Set.Icc (β_c - 3535 / 10000) (β_c + 3535 / 10000), ENNReal.ofReal (s.projLen α)).sum := by
  intro gap_o
  obtain ⟨m, hm⟩ := hβ_mod
  obtain ⟨hR_le, _, _, _, _, _, _, _, _, _, _, _⟩ := disk_num_checks
  obtain ⟨hsin_ko, hcos_ko, _, _, _, _, _, _, _, _⟩ := disk_trig_enclosures
  have hpi_lo : (3141592 : ℝ) / 10 ^ 6 < Real.pi := by have h := Real.pi_gt_d6; norm_num at h ⊢; exact h
  have hgap_nn : 0 ≤ gap_o := by dsimp only [gap_o]; linarith
  have hsub_I : Set.Icc (β_c - 3483 / 10000) (β_c + 3483 / 10000) ⊆
      Set.Icc (β_c - 3535 / 10000) (β_c + 3535 / 10000) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine crossing_lift_subset measurableSet_Icc hsub_I ?_
  have hw_cos : ∀ (s : Seg) (α₀ : ℝ) (hmod : ∃ n : ℤ, β_c = α₀ + Real.pi / 2 + (n : ℝ) * Real.pi),
      ∀ α ∈ Set.Icc (β_c - 3483 / 10000) (β_c + 3483 / 10000),
      s.len * max 0 (Real.sin (angDistModPi s.angle α₀ - 3483 / 10000)) ≤ s.projLen α :=
    fun s α₀ ⟨n, hn⟩ α hα => by
      rw [s.projLen_eq]
      refine mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) ?_) s.len_nonneg
      have hcos_eq : |Real.cos (α - s.angle)| = |Real.cos ((α - (n : ℝ) * Real.pi) - s.angle)| := by
        rw [show α - (n : ℝ) * Real.pi - s.angle = (α - s.angle) + ((-n : ℤ) : ℝ) * Real.pi by push_cast; ring,
          Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rw [hcos_eq]
      exact abs_cos_ge_sin_angDistModPi_sub
        (abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩)
        (by norm_num) (by linarith)
  -- Check parity of m: if Even m then proj(β_c ± k) = proj(α_i + π/2 ± k), so F_B is left and F_A is right;
  -- if Odd m then proj(β_c ± k) = -proj(α_i + π/2 ± k), so F_A is left and F_B is right!
  have hproj_shift : ∀ (γ : ℝ) (p : E2), proj (γ + (m : ℝ) * Real.pi) p = (-1 : ℝ) ^ m * proj γ p := fun γ p => by
    simp only [proj, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]; ring
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hsign : ((-1 : ℝ) ^ (k + k)) = 1 := by
      rw [show (k + k : ℤ) = 2 * k by ring, zpow_mul]; norm_num
    have hcross := asymmetric_weighted_crossing_of_dist (F_A := F_B) (F_B := F_A)
      (R_A := diskCap (α_i + Real.pi) (1 + 335 / 10 ^ 5) (945 / 1000))
      (R_B := diskCap α_i (1 + 335 / 10 ^ 5) (945 / 1000))
      (w_A := w_B) (w_B := w_A) (α_L := β_c - 3483 / 10000) (α_R := β_c + 3483 / 10000)
      (gap := gap_o) (D := 2 * (1 + 335 / 10 ^ 5)) (by linarith) hgap_nn (by norm_num) hFB hFA
      (fun s hs => ⟨by rw [hwB s hs]; exact mul_nonneg s.len_nonneg (le_max_left _ _),
        fun α hα => by rw [hwB s hs]; exact hw_cos s (α_i + Real.pi) ⟨k + k - 1, by push_cast at hm ⊢; linarith⟩ α hα⟩)
      (fun s hs => ⟨by rw [hwA s hs]; exact mul_nonneg s.len_nonneg (le_max_left _ _),
        fun α hα => by rw [hwA s hs]; exact hw_cos s α_i ⟨k + k, hm⟩ α hα⟩)
      (fun p hp q hq => by
        rw [show β_c - 3483 / 10000 = (α_i + Real.pi / 2 - 3483 / 10000) + ((k + k : ℤ) : ℝ) * Real.pi by linarith,
          hproj_shift, hproj_shift, hsign, one_mul, one_mul]
        exact (diskCap_opp_gaps (w := 337174 / 10 ^ 6) (k := 3483 / 10000) (by norm_num) (by norm_num) hR_le (by norm_num) (by linarith) hq hp).1)
      (fun p hp q hq => by
        rw [show β_c + 3483 / 10000 = (α_i + Real.pi / 2 + 3483 / 10000) + ((k + k : ℤ) : ℝ) * Real.pi by linarith,
          hproj_shift, hproj_shift, hsign, one_mul, one_mul]
        exact (diskCap_opp_gaps (w := 337174 / 10 ^ 6) (k := 3483 / 10000) (by norm_num) (by norm_num) hR_le (by norm_num) (by linarith) hq hp).2)
      (fun p hp q hq => by
        calc dist p q ≤ dist p 0 + dist 0 q := dist_triangle p 0 q
          _ = ‖p‖ + ‖q‖ := by rw [dist_zero_right, dist_zero_left]
          _ ≤ 2 * (1 + 335 / 10 ^ 5) := by linarith [hp.1, hq.1])
    have hu : (fun α => MeasureTheory.volume (unionProj F_B α ∪ unionProj F_A α)) =
        fun α => MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α) := by ext α; rw [Set.union_comm]
    rw [hu, mul_comm (min (F_B.map w_B).sum gap_o), add_comm ((F_B.map _).sum)] at hcross
    exact hcross
  · have hsign : ((-1 : ℝ) ^ (2 * k + 1)) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
    exact asymmetric_weighted_crossing_of_dist (F_A := F_A) (F_B := F_B)
      (R_A := diskCap α_i (1 + 335 / 10 ^ 5) (945 / 1000))
      (R_B := diskCap (α_i + Real.pi) (1 + 335 / 10 ^ 5) (945 / 1000))
      (w_A := w_A) (w_B := w_B) (α_L := β_c - 3483 / 10000) (α_R := β_c + 3483 / 10000)
      (gap := gap_o) (D := 2 * (1 + 335 / 10 ^ 5)) (by linarith) hgap_nn (by norm_num) hFA hFB
      (fun s hs => ⟨by rw [hwA s hs]; exact mul_nonneg s.len_nonneg (le_max_left _ _),
        fun α hα => by rw [hwA s hs]; exact hw_cos s α_i ⟨2 * k + 1, hm⟩ α hα⟩)
      (fun s hs => ⟨by rw [hwB s hs]; exact mul_nonneg s.len_nonneg (le_max_left _ _),
        fun α hα => by rw [hwB s hs]; exact hw_cos s (α_i + Real.pi) ⟨2 * k, by push_cast at hm ⊢; linarith⟩ α hα⟩)
      (fun p hp q hq => by
        rw [show β_c - 3483 / 10000 = (α_i + Real.pi / 2 - 3483 / 10000) + ((2 * k + 1 : ℤ) : ℝ) * Real.pi by linarith,
          hproj_shift, hproj_shift, hsign]
        dsimp only [gap_o]
        linarith [(diskCap_opp_gaps (w := 337174 / 10 ^ 6) (k := 3483 / 10000) (by norm_num) (by norm_num) hR_le (by norm_num) (by linarith) hp hq).1])
      (fun p hp q hq => by
        rw [show β_c + 3483 / 10000 = (α_i + Real.pi / 2 + 3483 / 10000) + ((2 * k + 1 : ℤ) : ℝ) * Real.pi by linarith,
          hproj_shift, hproj_shift, hsign]
        dsimp only [gap_o]
        linarith [(diskCap_opp_gaps (w := 337174 / 10 ^ 6) (k := 3483 / 10000) (by norm_num) (by norm_num) hR_le (by norm_num) (by linarith) hp hq).2])
      (fun p hp q hq => by
        calc dist p q ≤ dist p 0 + dist 0 q := dist_triangle p 0 q
          _ = ‖p‖ + ‖q‖ := by rw [dist_zero_right, dist_zero_left]
          _ ≤ 2 * (1 + 335 / 10 ^ 5) := by linarith [hp.1, hq.1])

/-- Adjacent pair crossing on `[β_c - k_adj, β_c + k_adj]`.
Handles all 6 adjacent pairs `(C_i, C_{i+1})` with `β_c ≡ α_i + π/6 (mod π)`. -/
private lemma hex_adj_pair_crossing {F_A F_B : List Seg} {α_i β_c : ℝ}
    (hβ_mod : ∃ m : ℤ, β_c = α_i + Real.pi / 6 + (m : ℝ) * Real.pi)
    (hFA : ∀ s ∈ F_A, s.toSet ⊆ diskCap α_i (1 + 335 / 10 ^ 5) (945 / 1000))
    (hFB : ∀ s ∈ F_B, s.toSet ⊆ diskCap (α_i + Real.pi / 3) (1 + 335 / 10 ^ 5) (945 / 1000))
    (w_A w_B : Seg → ℝ)
    (hwA : ∀ s ∈ F_A, w_A s = s.len * max 0 (Real.sin (angDistModPi s.angle (α_i - Real.pi / 3) - 3535 / 10000)))
    (hwB : ∀ s ∈ F_B, w_B s = s.len * max 0 (Real.sin (angDistModPi s.angle (α_i + Real.pi / 3 + Real.pi / 3) - 3535 / 10000))) :
    let gap_a := (945 / 1000 : ℝ) * Real.sin (3535 / 10000) - (337174 / 10 ^ 6) * Real.cos (3535 / 10000)
    let D_a := (945 / 1000 : ℝ) + (337174 / 10 ^ 6) * Real.sqrt 3
    (∫⁻ α in Set.Icc (β_c - 3535 / 10000) (β_c + 3535 / 10000),
        MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
      ENNReal.ofReal (min (F_A.map w_A).sum gap_a * min (F_B.map w_B).sum gap_a / D_a) ≤
    (F_A.map fun s => ∫⁻ α in Set.Icc (β_c - 3535 / 10000) (β_c + 3535 / 10000), ENNReal.ofReal (s.projLen α)).sum +
    (F_B.map fun s => ∫⁻ α in Set.Icc (β_c - 3535 / 10000) (β_c + 3535 / 10000), ENNReal.ofReal (s.projLen α)).sum := by
  intro gap_a D_a
  obtain ⟨m, hm⟩ := hβ_mod
  obtain ⟨hR_le, _, hy0_num, htan_num, _, _, _, _, _, _, _, _⟩ := disk_num_checks
  obtain ⟨_, _, hsin_ka, hcos_ka, _, _, _, _, hsinA_lo, hcosA_hi⟩ := disk_trig_enclosures
  have hpi_lo : (3141592 : ℝ) / 10 ^ 6 < Real.pi := by have h := Real.pi_gt_d6; norm_num at h ⊢; exact h
  have hsq3_lo := sqrt_three_gt
  have hgap_nn : 0 ≤ gap_a := by dsimp only [gap_a]; linarith
  have hD_pos : 0 < D_a := by dsimp only [D_a]; positivity
  have hy0_nn : 0 ≤ (945 / 1000 : ℝ) * Real.sqrt 3 / 2 - (337174 / 10 ^ 6) / 2 := by nlinarith
  have htan : (337174 / 10 ^ 6 : ℝ) * Real.cos (Real.pi / 6 + 3535 / 10000) ≤
      (945 / 1000 : ℝ) * Real.sin (Real.pi / 6 + 3535 / 10000) := by nlinarith
  have hw_cos : ∀ (s : Seg) (α₀ : ℝ) (hmod : ∃ n : ℤ, β_c = α₀ + Real.pi / 2 + (n : ℝ) * Real.pi),
      ∀ α ∈ Set.Icc (β_c - 3535 / 10000) (β_c + 3535 / 10000),
      s.len * max 0 (Real.sin (angDistModPi s.angle α₀ - 3535 / 10000)) ≤ s.projLen α :=
    fun s α₀ ⟨n, hn⟩ α hα => by
      rw [s.projLen_eq]
      refine mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) ?_) s.len_nonneg
      have hcos_eq : |Real.cos (α - s.angle)| = |Real.cos ((α - (n : ℝ) * Real.pi) - s.angle)| := by
        rw [show α - (n : ℝ) * Real.pi - s.angle = (α - s.angle) + ((-n : ℤ) : ℝ) * Real.pi by push_cast; ring,
          Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rw [hcos_eq]
      exact abs_cos_ge_sin_angDistModPi_sub
        (abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩)
        (by norm_num) (by linarith)
  have hproj_shift : ∀ (γ : ℝ) (p : E2), proj (γ + (m : ℝ) * Real.pi) p = (-1 : ℝ) ^ m * proj γ p := fun γ p => by
    simp only [proj, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]; ring
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hsign : ((-1 : ℝ) ^ (k + k)) = 1 := by
      rw [show (k + k : ℤ) = 2 * k by ring, zpow_mul]; norm_num
    have hcross := asymmetric_weighted_crossing_of_dist (F_A := F_B) (F_B := F_A)
      (R_A := diskCap (α_i + Real.pi / 3) (1 + 335 / 10 ^ 5) (945 / 1000))
      (R_B := diskCap α_i (1 + 335 / 10 ^ 5) (945 / 1000))
      (w_A := w_B) (w_B := w_A) (α_L := β_c - 3535 / 10000) (α_R := β_c + 3535 / 10000)
      (gap := gap_a) (D := D_a) (by linarith) hgap_nn hD_pos hFB hFA
      (fun s hs => ⟨by rw [hwB s hs]; exact mul_nonneg s.len_nonneg (le_max_left _ _),
        fun α hα => by rw [hwB s hs]; exact hw_cos s (α_i + Real.pi / 3 + Real.pi / 3) ⟨k + k - 1, by push_cast at hm ⊢; linarith⟩ α hα⟩)
      (fun s hs => ⟨by rw [hwA s hs]; exact mul_nonneg s.len_nonneg (le_max_left _ _),
        fun α hα => by rw [hwA s hs]; exact hw_cos s (α_i - Real.pi / 3) ⟨k + k, by linarith⟩ α hα⟩)
      (fun p hp q hq => by
        rw [show β_c - 3535 / 10000 = (α_i + Real.pi / 6 - 3535 / 10000) + ((k + k : ℤ) : ℝ) * Real.pi by linarith,
          hproj_shift, hproj_shift, hsign, one_mul, one_mul]
        exact (diskCap_adj_gaps (w := 337174 / 10 ^ 6) (k := 3535 / 10000) (by norm_num) (by norm_num) hR_le (by norm_num) (by linarith) htan hq hp).1)
      (fun p hp q hq => by
        rw [show β_c + 3535 / 10000 = (α_i + Real.pi / 6 + 3535 / 10000) + ((k + k : ℤ) : ℝ) * Real.pi by linarith,
          hproj_shift, hproj_shift, hsign, one_mul, one_mul]
        exact (diskCap_adj_gaps (w := 337174 / 10 ^ 6) (k := 3535 / 10000) (by norm_num) (by norm_num) hR_le (by norm_num) (by linarith) htan hq hp).2)
      (fun p hp q hq => by
        rw [dist_comm]; exact diskCap_adj_dist_le (w := 337174 / 10 ^ 6) (by norm_num) (by norm_num) hR_le hy0_nn hq hp)
    have hu : (fun α => MeasureTheory.volume (unionProj F_B α ∪ unionProj F_A α)) =
        fun α => MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α) := by ext α; rw [Set.union_comm]
    rw [hu, mul_comm (min (F_B.map w_B).sum gap_a), add_comm ((F_B.map _).sum)] at hcross
    exact hcross
  · have hsign : ((-1 : ℝ) ^ (2 * k + 1)) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
    exact asymmetric_weighted_crossing_of_dist (F_A := F_A) (F_B := F_B)
      (R_A := diskCap α_i (1 + 335 / 10 ^ 5) (945 / 1000))
      (R_B := diskCap (α_i + Real.pi / 3) (1 + 335 / 10 ^ 5) (945 / 1000))
      (w_A := w_A) (w_B := w_B) (α_L := β_c - 3535 / 10000) (α_R := β_c + 3535 / 10000)
      (gap := gap_a) (D := D_a) (by linarith) hgap_nn hD_pos hFA hFB
      (fun s hs => ⟨by rw [hwA s hs]; exact mul_nonneg s.len_nonneg (le_max_left _ _),
        fun α hα => by rw [hwA s hs]; exact hw_cos s (α_i - Real.pi / 3) ⟨2 * k + 1, by linarith⟩ α hα⟩)
      (fun s hs => ⟨by rw [hwB s hs]; exact mul_nonneg s.len_nonneg (le_max_left _ _),
        fun α hα => by rw [hwB s hs]; exact hw_cos s (α_i + Real.pi / 3 + Real.pi / 3) ⟨2 * k, by push_cast at hm ⊢; linarith⟩ α hα⟩)
      (fun p hp q hq => by
        rw [show β_c - 3535 / 10000 = (α_i + Real.pi / 6 - 3535 / 10000) + ((2 * k + 1 : ℤ) : ℝ) * Real.pi by linarith,
          hproj_shift, hproj_shift, hsign]
        dsimp only [gap_a]
        linarith [(diskCap_adj_gaps (w := 337174 / 10 ^ 6) (k := 3535 / 10000) (by norm_num) (by norm_num) hR_le (by norm_num) (by linarith) htan hp hq).1])
      (fun p hp q hq => by
        rw [show β_c + 3535 / 10000 = (α_i + Real.pi / 6 + 3535 / 10000) + ((2 * k + 1 : ℤ) : ℝ) * Real.pi by linarith,
          hproj_shift, hproj_shift, hsign]
        dsimp only [gap_a]
        linarith [(diskCap_adj_gaps (w := 337174 / 10 ^ 6) (k := 3535 / 10000) (by norm_num) (by norm_num) hR_le (by norm_num) (by linarith) htan hp hq).2])
      (fun p hp q hq => diskCap_adj_dist_le (w := 337174 / 10 ^ 6) (by norm_num) (by norm_num) hR_le hy0_nn hp hq)

/-! ## Sector probability simplex extraction for each cap -/

/-- Given a cap list `L` with projection sum `P := ∑ s ∈ L, s.projLen α₀ ≥ R_cap ≥ 0`,
there exists a probability vector `x : Fin 3 → ℝ` on the 2-simplex such that:
- `diskMoR x * sin(π/6 - k_opp) * R_cap ≤ min (∑ w_o) gap_o`,
- `diskMpR x * sin(π/6 - k_adj) * R_cap ≤ min (∑ w_+) gap_a`,
- `diskMmR x * sin(π/6 - k_adj) * R_cap ≤ min (∑ w_-) gap_a`. -/
private lemma cap_sector_simplex_weights {L : List Seg} {α₀ R_cap : ℝ}
    (hR0 : 0 ≤ R_cap) (hR_ub : R_cap ≤ 1 - 945 / 1000)
    (hP_ge : R_cap ≤ (L.map fun s => s.projLen α₀).sum) :
    let gap_o := 2 * ((945 / 1000 : ℝ) * Real.sin (3483 / 10000) - (337174 / 10 ^ 6) * Real.cos (3483 / 10000))
    let gap_a := (945 / 1000 : ℝ) * Real.sin (3535 / 10000) - (337174 / 10 ^ 6) * Real.cos (3535 / 10000)
    ∃ x : Fin 3 → ℝ, (∀ j, 0 ≤ x j) ∧ x 0 + x 1 + x 2 = 1 ∧
      diskMoR x * Real.sin (Real.pi / 6 - 3483 / 10000) * R_cap ≤
        min (L.map fun s => s.len * max 0 (Real.sin (angDistModPi s.angle α₀ - 3483 / 10000))).sum gap_o ∧
      diskMpR x * Real.sin (Real.pi / 6 - 3535 / 10000) * R_cap ≤
        min (L.map fun s => s.len * max 0 (Real.sin (angDistModPi s.angle (α₀ - Real.pi / 3) - 3535 / 10000))).sum gap_a ∧
      diskMmR x * Real.sin (Real.pi / 6 - 3535 / 10000) * R_cap ≤
        min (L.map fun s => s.len * max 0 (Real.sin (angDistModPi s.angle (α₀ + Real.pi / 3) - 3535 / 10000))).sum gap_a := by
  intro gap_o gap_a
  have hpi_lo : (3141592 : ℝ) / 10 ^ 6 < Real.pi := by have h := Real.pi_gt_d6; norm_num at h ⊢; exact h
  have hsq3_lo := sqrt_three_gt
  have hsq3_hi := sqrt_three_lt
  obtain ⟨hsin_ko, hcos_ko, hsin_ka, hcos_ka, hsdo_lo, hsdo_hi, hsda_lo, hsda_hi, _, _⟩ := disk_trig_enclosures
  obtain ⟨_, _, _, _, hinv_le, hclamp_o, hclamp_a, _, _, _, _, _⟩ := disk_num_checks
  have hinv_real : (1154700 / 10 ^ 6 : ℝ) ≤ 2 / Real.sqrt 3 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hinv_ub : (2 / Real.sqrt 3 : ℝ) ≤ 2 / (17320508 / 10 ^ 7) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq3_lo.le
  have hgap_o_lb : (2 / (17320508 / 10 ^ 7 : ℝ)) * (1 - 945 / 1000) * (1744040 / 10 ^ 7) ≤ gap_o := by
    dsimp only [gap_o]; linarith
  have hgap_a_lb : (2 / (17320508 / 10 ^ 7 : ℝ)) * (1 - 945 / 1000) * (1692820 / 10 ^ 7) ≤ gap_a := by
    dsimp only [gap_a]; linarith
  have hgap_o_nn : 0 ≤ gap_o := by linarith [show (0 : ℝ) ≤ (2 / (17320508 / 10 ^ 7 : ℝ)) * (1 - 945 / 1000) * (1744040 / 10 ^ 7) by positivity]
  have hgap_a_nn : 0 ≤ gap_a := by linarith [show (0 : ℝ) ≤ (2 / (17320508 / 10 ^ 7 : ℝ)) * (1 - 945 / 1000) * (1692820 / 10 ^ 7) by positivity]
  -- Total projection sums per sector j ∈ Fin 3
  let Psec : Fin 3 → ℝ := fun j =>
    (L.map fun s => if sector3 α₀ s.angle = j then s.projLen α₀ else 0).sum
  have hPsec_nn : ∀ j, 0 ≤ Psec j := fun j => List.sum_nonneg fun x hx => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    split_ifs; exact s.projLen_nonneg α₀; exact le_rfl
  have hPsec_sum_all : ∀ L' : List Seg,
      (L'.map fun s => if sector3 α₀ s.angle = 0 then s.projLen α₀ else 0).sum +
      (L'.map fun s => if sector3 α₀ s.angle = 1 then s.projLen α₀ else 0).sum +
      (L'.map fun s => if sector3 α₀ s.angle = 2 then s.projLen α₀ else 0).sum =
      (L'.map fun s => s.projLen α₀).sum := fun L' => by
    induction L' with
    | nil => simp
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hfin : (if sector3 α₀ s.angle = 0 then s.projLen α₀ else 0) +
          (if sector3 α₀ s.angle = 1 then s.projLen α₀ else 0) +
          (if sector3 α₀ s.angle = 2 then s.projLen α₀ else 0) = s.projLen α₀ := by
        generalize sector3 α₀ s.angle = c
        fin_cases c <;> simp
      linarith
  have hPsec_sum : Psec 0 + Psec 1 + Psec 2 = (L.map fun s => s.projLen α₀).sum := hPsec_sum_all L
  -- Sum the single-segment sector bounds over L
  have hsum_sec_all : ∀ L' : List Seg,
      ((1154700 / 10 ^ 6 : ℝ) *
        ((L'.map fun s => if sector3 α₀ s.angle = 1 then s.projLen α₀ else 0).sum +
         (L'.map fun s => if sector3 α₀ s.angle = 2 then s.projLen α₀ else 0).sum)) *
          Real.sin (Real.pi / 6 - 3483 / 10000) ≤
        (L'.map fun s => s.len * max 0 (Real.sin (angDistModPi s.angle α₀ - 3483 / 10000))).sum ∧
      ((L'.map fun s => if sector3 α₀ s.angle = 0 then s.projLen α₀ else 0).sum +
        (1154700 / 10 ^ 6 : ℝ) *
          (L'.map fun s => if sector3 α₀ s.angle = 2 then s.projLen α₀ else 0).sum) *
          Real.sin (Real.pi / 6 - 3535 / 10000) ≤
        (L'.map fun s => s.len * max 0 (Real.sin (angDistModPi s.angle (α₀ - Real.pi / 3) - 3535 / 10000))).sum ∧
      ((L'.map fun s => if sector3 α₀ s.angle = 0 then s.projLen α₀ else 0).sum +
        (1154700 / 10 ^ 6 : ℝ) *
          (L'.map fun s => if sector3 α₀ s.angle = 1 then s.projLen α₀ else 0).sum) *
          Real.sin (Real.pi / 6 - 3535 / 10000) ≤
        (L'.map fun s => s.len * max 0 (Real.sin (angDistModPi s.angle (α₀ + Real.pi / 3) - 3535 / 10000))).sum := fun L' => by
    induction L' with
    | nil => simp
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hseg := sector3_seg_bounds (α₀ := α₀) (by norm_num : (0 : ℝ) ≤ 3483 / 10000)
        (by linarith) (by norm_num : (0 : ℝ) ≤ 3535 / 10000) (by linarith) s
      have hsp_nn := s.projLen_nonneg α₀
      have hso_nn : 0 ≤ Real.sin (Real.pi / 6 - 3483 / 10000) := by linarith
      have hsa_nn : 0 ≤ Real.sin (Real.pi / 6 - 3535 / 10000) := by linarith
      rcases hseg with ⟨hso, hsp, hsm⟩
      have hinv_so : (1154700 / 10 ^ 6 : ℝ) * Real.sin (Real.pi / 6 - 3483 / 10000) * s.projLen α₀ ≤
          (2 / Real.sqrt 3) * Real.sin (Real.pi / 6 - 3483 / 10000) * s.projLen α₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_real hso_nn) hsp_nn
      have hinv_sa : (1154700 / 10 ^ 6 : ℝ) * Real.sin (Real.pi / 6 - 3535 / 10000) * s.projLen α₀ ≤
          (2 / Real.sqrt 3) * Real.sin (Real.pi / 6 - 3535 / 10000) * s.projLen α₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_real hsa_nn) hsp_nn
      have h012 : sector3 α₀ s.angle = 0 ∨ sector3 α₀ s.angle = 1 ∨ sector3 α₀ s.angle = 2 := by
        generalize sector3 α₀ s.angle = c; fin_cases c <;> simp
      rcases h012 with hsec | hsec | hsec
      · simp only [hsec, ↓reduceIte, Fin.isValue, Fin.reduceEq] at hso hsp hsm ⊢
        refine ⟨by linarith only [ih.1, mul_nonneg s.len_nonneg (le_max_left (0 : ℝ) (Real.sin (angDistModPi s.angle α₀ - 3483 / 10000)))],
          by linarith only [ih.2.1, hsp], by linarith only [ih.2.2, hsm]⟩
      · simp only [hsec, ↓reduceIte, Fin.isValue, Fin.reduceEq] at hso hsp hsm ⊢
        refine ⟨by linarith only [ih.1, hso, hinv_so],
          by linarith only [ih.2.1, mul_nonneg s.len_nonneg (le_max_left (0 : ℝ) (Real.sin (angDistModPi s.angle (α₀ - Real.pi / 3) - 3535 / 10000)))],
          by linarith only [ih.2.2, hsm, hinv_sa]⟩
      · simp only [hsec, ↓reduceIte, Fin.isValue, Fin.reduceEq] at hso hsp hsm ⊢
        refine ⟨by linarith only [ih.1, hso, hinv_so],
          by linarith only [ih.2.1, hsp, hinv_sa],
          by linarith only [ih.2.2, mul_nonneg s.len_nonneg (le_max_left (0 : ℝ) (Real.sin (angDistModPi s.angle (α₀ + Real.pi / 3) - 3535 / 10000)))]⟩
  have hsum_sec := hsum_sec_all L
  -- Define simplex point x: if P = 0 (so R_cap = 0), pick (1, 0, 0); else x_j = Psec j / P
  set P := (L.map fun s => s.projLen α₀).sum
  by_cases hP0 : P = 0
  · have hR_zero : R_cap = 0 := le_antisymm (by linarith only [hP_ge, hP0]) hR0
    refine ⟨basis3 0, fun j => by fin_cases j <;> simp [basis3], by simp [basis3], ?_, ?_, ?_⟩
    · rw [hR_zero, mul_zero]; exact le_min (List.sum_nonneg fun x hx => by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact mul_nonneg s.len_nonneg (le_max_left _ _)) hgap_o_nn
    · rw [hR_zero, mul_zero]; exact le_min (List.sum_nonneg fun x hx => by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact mul_nonneg s.len_nonneg (le_max_left _ _)) hgap_a_nn
    · rw [hR_zero, mul_zero]; exact le_min (List.sum_nonneg fun x hx => by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact mul_nonneg s.len_nonneg (le_max_left _ _)) hgap_a_nn
  · have hP_pos : 0 < P := lt_of_le_of_ne (by linarith only [hPsec_nn 0, hPsec_nn 1, hPsec_nn 2, hPsec_sum]) (Ne.symm hP0)
    let x : Fin 3 → ℝ := fun j => Psec j / P
    have hx_nn : ∀ j, 0 ≤ x j := fun j => div_nonneg (hPsec_nn j) hP_pos.le
    have hx_sum : x 0 + x 1 + x 2 = 1 := by
      dsimp only [x]; field_simp [hP_pos.ne']; linarith only [hPsec_sum]
    have hinv_num : (1154700 / 10 ^ 6 : ℝ) ≤ 2 / (17320508 / 10 ^ 7) := by norm_num
    have hmo_le : diskMoR x ≤ 2 / (17320508 / 10 ^ 7) := by
      dsimp only [diskMoR]
      have hx12 : x 1 + x 2 ≤ 1 := by linarith only [hx_nn 0, hx_sum]
      have h1 : (1154700 / 10 ^ 6 : ℝ) * (x 1 + x 2) ≤ 1154700 / 10 ^ 6 := by linarith only [hx12]
      linarith only [h1, hinv_num]
    have hmp_le : diskMpR x ≤ 2 / (17320508 / 10 ^ 7) := by
      dsimp only [diskMpR]
      have h1 : x 0 + (1154700 / 10 ^ 6 : ℝ) * x 2 ≤ (1154700 / 10 ^ 6) * (x 0 + x 1 + x 2) := by
        linarith only [hx_nn 0, hx_nn 1, hx_nn 2]
      rw [hx_sum, mul_one] at h1; linarith only [h1, hinv_num]
    have hmm_le : diskMmR x ≤ 2 / (17320508 / 10 ^ 7) := by
      dsimp only [diskMmR]
      have h1 : x 0 + (1154700 / 10 ^ 6 : ℝ) * x 1 ≤ (1154700 / 10 ^ 6) * (x 0 + x 1 + x 2) := by
        linarith only [hx_nn 0, hx_nn 1, hx_nn 2]
      rw [hx_sum, mul_one] at h1; linarith only [h1, hinv_num]
    have hmo_nn : 0 ≤ diskMoR x := by dsimp only [diskMoR]; linarith only [hx_nn 1, hx_nn 2]
    have hmp_nn : 0 ≤ diskMpR x := by dsimp only [diskMpR]; linarith only [hx_nn 0, hx_nn 2]
    have hmm_nn : 0 ≤ diskMmR x := by dsimp only [diskMmR]; linarith only [hx_nn 0, hx_nn 1]
    have hso_nn : 0 ≤ Real.sin (Real.pi / 6 - 3483 / 10000) := by linarith only [hsdo_lo]
    have hsa_nn : 0 ≤ Real.sin (Real.pi / 6 - 3535 / 10000) := by linarith only [hsda_lo]
    refine ⟨x, hx_nn, hx_sum, le_min ?_ ?_, le_min ?_ ?_, le_min ?_ ?_⟩
    · have h1 : diskMoR x * R_cap ≤ (1154700 / 10 ^ 6 : ℝ) * (Psec 1 + Psec 2) := by
        have h1a := mul_le_mul_of_nonneg_left hP_ge hmo_nn
        have h1b : diskMoR x * P = (1154700 / 10 ^ 6 : ℝ) * (Psec 1 + Psec 2) := by
          dsimp only [diskMoR, x]; field_simp [hP_pos.ne']
        linarith only [h1a, h1b]
      have h2 := (mul_le_mul_of_nonneg_right h1 hso_nn).trans hsum_sec.1
      linarith only [h2]
    · have h1 := mul_le_mul hmo_le hsdo_hi.le hso_nn (by positivity)
      have h2 := mul_le_mul h1 hR_ub hR0 (by positivity)
      linarith only [h2, hgap_o_lb]
    · have h1 : diskMpR x * R_cap ≤ Psec 0 + (1154700 / 10 ^ 6 : ℝ) * Psec 2 := by
        have h1a := mul_le_mul_of_nonneg_left hP_ge hmp_nn
        have h1b : diskMpR x * P = Psec 0 + (1154700 / 10 ^ 6 : ℝ) * Psec 2 := by
          dsimp only [diskMpR, x]; field_simp [hP_pos.ne']
        linarith only [h1a, h1b]
      have h2 := (mul_le_mul_of_nonneg_right h1 hsa_nn).trans hsum_sec.2.1
      linarith only [h2]
    · have h1 := mul_le_mul hmp_le hsda_hi.le hsa_nn (by positivity)
      have h2 := mul_le_mul h1 hR_ub hR0 (by positivity)
      linarith only [h2, hgap_a_lb]
    · have h1 : diskMmR x * R_cap ≤ Psec 0 + (1154700 / 10 ^ 6 : ℝ) * Psec 1 := by
        have h1a := mul_le_mul_of_nonneg_left hP_ge hmm_nn
        have h1b : diskMmR x * P = Psec 0 + (1154700 / 10 ^ 6 : ℝ) * Psec 1 := by
          dsimp only [diskMmR, x]; field_simp [hP_pos.ne']
        linarith only [h1a, h1b]
      have h2 := (mul_le_mul_of_nonneg_right h1 hsa_nn).trans hsum_sec.2.2
      linarith only [h2]
    · have h1 := mul_le_mul hmm_le hsda_hi.le hsa_nn (by positivity)
      have h2 := mul_le_mul h1 hR_ub hR0 (by positivity)
      linarith only [h2, hgap_a_lb]

/-! ## Helper for assembling each 3-pair matching on `I_0`, `I_1`, `I_2` -/

/-- Direct 3-pair interval waste combiner: combines 3 crossing-pair inequalities plus a remainder
`Frem` on a measurable interval `I ⊆ [0, π]` into a single saving `s1 + s2 + s3` for `F_in`,
without relying on equality of segment lists. -/
private lemma three_pair_interval_waste {I : Set ℝ} (hI : I ⊆ Set.Icc (0 : ℝ) Real.pi)
    {F_in Frem : List Seg} {Fc : Fin 6 → List Seg}
    (hw : ∀ w : ℝ → ℝ, (∑ i : Fin 6, sumWeight w (Fc i)) + sumWeight w Frem = sumWeight w F_in)
    (hcov : ∀ α : ℝ, unionProj F_in α = (⋃ i : Fin 6, unionProj (Fc i) α) ∪ unionProj Frem α)
    (a1 b1 a2 b2 a3 b3 : Fin 6)
    (hperm : ∀ f : Fin 6 → ℝ, f a1 + f b1 + f a2 + f b2 + f a3 + f b3 = ∑ i : Fin 6, f i)
    (hsurj : ∀ i : Fin 6, i = a1 ∨ i = b1 ∨ i = a2 ∨ i = b2 ∨ i = a3 ∨ i = b3)
    {s1 s2 s3 : ℝ} (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hs3 : 0 ≤ s3)
    (hp1 : (∫⁻ α in I, MeasureTheory.volume (unionProj (Fc a1) α ∪ unionProj (Fc b1) α)) +
        ENNReal.ofReal s1 ≤
      ((Fc a1).map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
      ((Fc b1).map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum)
    (hp2 : (∫⁻ α in I, MeasureTheory.volume (unionProj (Fc a2) α ∪ unionProj (Fc b2) α)) +
        ENNReal.ofReal s2 ≤
      ((Fc a2).map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
      ((Fc b2).map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum)
    (hp3 : (∫⁻ α in I, MeasureTheory.volume (unionProj (Fc a3) α ∪ unionProj (Fc b3) α)) +
        ENNReal.ofReal s3 ≤
      ((Fc a3).map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
      ((Fc b3).map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum) :
    (∫⁻ α in I, MeasureTheory.volume (unionProj F_in α)) + ENNReal.ofReal (s1 + s2 + s3) ≤
      (F_in.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum := by
  have hmeas_pair : ∀ A B : List Seg, Measurable fun α => MeasureTheory.volume (unionProj A α ∪ unionProj B α) :=
    fun A B => by
      have heq : (fun α => MeasureTheory.volume (unionProj A α ∪ unionProj B α)) =
          fun α => MeasureTheory.volume (unionProj (A ++ B) α) := by ext α; rw [unionProj_append]
      rw [heq]; exact measurable_volume_unionProj (A ++ B)
  have hpt : ∀ α : ℝ, MeasureTheory.volume (unionProj F_in α) ≤
      MeasureTheory.volume (unionProj Frem α) +
      MeasureTheory.volume (unionProj (Fc a1) α ∪ unionProj (Fc b1) α) +
      MeasureTheory.volume (unionProj (Fc a2) α ∪ unionProj (Fc b2) α) +
      MeasureTheory.volume (unionProj (Fc a3) α ∪ unionProj (Fc b3) α) := fun α => by
    have hsub : unionProj F_in α ⊆ unionProj Frem α ∪
        ((unionProj (Fc a1) α ∪ unionProj (Fc b1) α) ∪
         ((unionProj (Fc a2) α ∪ unionProj (Fc b2) α) ∪
          (unionProj (Fc a3) α ∪ unionProj (Fc b3) α))) := fun x hx => by
      rw [hcov] at hx
      rcases hx with hcap | hrem
      · right; rw [Set.mem_iUnion] at hcap; obtain ⟨i, hi⟩ := hcap
        rcases hsurj i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr hi)
        · exact Or.inr (Or.inl (Or.inl hi))
        · exact Or.inr (Or.inl (Or.inr hi))
        · exact Or.inr (Or.inr (Or.inl hi))
        · exact Or.inr (Or.inr (Or.inr hi))
      · exact Or.inl hrem
    calc
      MeasureTheory.volume (unionProj F_in α)
          ≤ MeasureTheory.volume (unionProj Frem α ∪
              ((unionProj (Fc a1) α ∪ unionProj (Fc b1) α) ∪
               ((unionProj (Fc a2) α ∪ unionProj (Fc b2) α) ∪
                (unionProj (Fc a3) α ∪ unionProj (Fc b3) α)))) := measure_mono hsub
      _ ≤ MeasureTheory.volume (unionProj Frem α) +
          (MeasureTheory.volume (unionProj (Fc a1) α ∪ unionProj (Fc b1) α) +
           (MeasureTheory.volume (unionProj (Fc a2) α ∪ unionProj (Fc b2) α) +
            MeasureTheory.volume (unionProj (Fc a3) α ∪ unionProj (Fc b3) α))) :=
        (measure_union_le _ _).trans (add_le_add le_rfl
          ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))))
      _ = _ := by ac_rfl
  have hint_le : ∫⁻ α in I, MeasureTheory.volume (unionProj F_in α) ≤
      (∫⁻ α in I, MeasureTheory.volume (unionProj Frem α)) +
      (∫⁻ α in I, MeasureTheory.volume (unionProj (Fc a1) α ∪ unionProj (Fc b1) α)) +
      (∫⁻ α in I, MeasureTheory.volume (unionProj (Fc a2) α ∪ unionProj (Fc b2) α)) +
      (∫⁻ α in I, MeasureTheory.volume (unionProj (Fc a3) α ∪ unionProj (Fc b3) α)) := by
    have hm0 : Measurable fun α => MeasureTheory.volume (unionProj Frem α) := measurable_volume_unionProj Frem
    have hm1 := hmeas_pair (Fc a1) (Fc b1)
    have hm2 := hmeas_pair (Fc a2) (Fc b2)
    have hm01 : Measurable fun α =>
        MeasureTheory.volume (unionProj Frem α) +
        MeasureTheory.volume (unionProj (Fc a1) α ∪ unionProj (Fc b1) α) := hm0.add hm1
    have hm012 : Measurable fun α =>
        MeasureTheory.volume (unionProj Frem α) +
        MeasureTheory.volume (unionProj (Fc a1) α ∪ unionProj (Fc b1) α) +
        MeasureTheory.volume (unionProj (Fc a2) α ∪ unionProj (Fc b2) α) := hm01.add hm2
    calc
      ∫⁻ α in I, MeasureTheory.volume (unionProj F_in α)
          ≤ ∫⁻ α in I, (MeasureTheory.volume (unionProj Frem α) +
              MeasureTheory.volume (unionProj (Fc a1) α ∪ unionProj (Fc b1) α) +
              MeasureTheory.volume (unionProj (Fc a2) α ∪ unionProj (Fc b2) α) +
              MeasureTheory.volume (unionProj (Fc a3) α ∪ unionProj (Fc b3) α)) := lintegral_mono hpt
      _ = _ := by
        rw [lintegral_add_left hm012, lintegral_add_left hm01, lintegral_add_left hm0]
  have hbudget :
      (Frem.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
      (((Fc a1).map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
       ((Fc b1).map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum) +
      (((Fc a2).map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
       ((Fc b2).map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum) +
      (((Fc a3).map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
       ((Fc b3).map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum) =
      (F_in.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum := by
    simp_rw [disk_sum_lintegral_eq_sumWeight hI]
    set g : ℝ → ℝ := fun θ => (∫⁻ α in I, ENNReal.ofReal |Real.cos (α - θ)|).toReal
    have hg_nn : ∀ L : List Seg, 0 ≤ sumWeight g L := fun L => sumWeight_nonneg L (fun _ => ENNReal.toReal_nonneg)
    have hnn1 := add_nonneg (hg_nn (Fc a1)) (hg_nn (Fc b1))
    have hnn2 := add_nonneg (hg_nn (Fc a2)) (hg_nn (Fc b2))
    have hnn3 := add_nonneg (hg_nn (Fc a3)) (hg_nn (Fc b3))
    rw [← ENNReal.ofReal_add (hg_nn (Fc a1)) (hg_nn (Fc b1)),
      ← ENNReal.ofReal_add (hg_nn (Fc a2)) (hg_nn (Fc b2)),
      ← ENNReal.ofReal_add (hg_nn (Fc a3)) (hg_nn (Fc b3)),
      ← ENNReal.ofReal_add (hg_nn Frem) hnn1,
      ← ENNReal.ofReal_add (add_nonneg (hg_nn Frem) hnn1) hnn2,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (hg_nn Frem) hnn1) hnn2) hnn3]
    congr 1
    have h1 := hw g
    have h2 := hperm (fun i => sumWeight g (Fc i))
    linarith
  rw [ENNReal.ofReal_add (add_nonneg hs1 hs2) hs3, ENNReal.ofReal_add hs1 hs2, ← hbudget]
  calc
    (∫⁻ α in I, MeasureTheory.volume (unionProj F_in α)) +
        (ENNReal.ofReal s1 + ENNReal.ofReal s2 + ENNReal.ofReal s3)
        ≤ ((∫⁻ α in I, MeasureTheory.volume (unionProj Frem α)) +
            (∫⁻ α in I, MeasureTheory.volume (unionProj (Fc a1) α ∪ unionProj (Fc b1) α)) +
            (∫⁻ α in I, MeasureTheory.volume (unionProj (Fc a2) α ∪ unionProj (Fc b2) α)) +
            (∫⁻ α in I, MeasureTheory.volume (unionProj (Fc a3) α ∪ unionProj (Fc b3) α))) +
          (ENNReal.ofReal s1 + ENNReal.ofReal s2 + ENNReal.ofReal s3) := add_le_add hint_le le_rfl
    _ = (∫⁻ α in I, MeasureTheory.volume (unionProj Frem α)) +
        ((∫⁻ α in I, MeasureTheory.volume (unionProj (Fc a1) α ∪ unionProj (Fc b1) α)) + ENNReal.ofReal s1) +
        ((∫⁻ α in I, MeasureTheory.volume (unionProj (Fc a2) α ∪ unionProj (Fc b2) α)) + ENNReal.ofReal s2) +
        ((∫⁻ α in I, MeasureTheory.volume (unionProj (Fc a3) α ∪ unionProj (Fc b3) α)) + ENNReal.ofReal s3) := by
      ac_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add (lintegral_unionProj_le I Frem) hp1) hp2) hp3

/-! ## Factored pair-saving wrappers and Case 2 contradiction for `unitDisk_opaque_lower_bound` -/

private lemma disk_opp_pair_saving {Fc : Fin 6 → List Seg} {x : Fin 6 → Fin 3 → ℝ} {R_cap : ℝ}
    (hR_nn : 0 ≤ R_cap)
    (hFc_cap : ∀ i : Fin 6, ∀ s ∈ Fc i,
      s.toSet ⊆ diskCap ((i : ℕ) * Real.pi / 3) (1 + 335 / 10 ^ 5) (945 / 1000))
    (hx_nn : ∀ i j, 0 ≤ x i j)
    (hx_mo : ∀ i : Fin 6,
      diskMoR (x i) * Real.sin (Real.pi / 6 - 3483 / 10000) * R_cap ≤
        min ((Fc i).map fun s => s.len * max 0 (Real.sin (angDistModPi s.angle ((i : ℕ) * Real.pi / 3) - 3483 / 10000))).sum
          (2 * ((945 / 1000 : ℝ) * Real.sin (3483 / 10000) - (337174 / 10 ^ 6) * Real.cos (3483 / 10000))))
    (i j : Fin 6) (β_c : ℝ)
    (hij : ((j : ℕ) : ℝ) * Real.pi / 3 = ((i : ℕ) : ℝ) * Real.pi / 3 + Real.pi)
    (hβ : ∃ m : ℤ, β_c = ((i : ℕ) : ℝ) * Real.pi / 3 + Real.pi / 2 + (m : ℝ) * Real.pi) :
    (∫⁻ α in Set.Icc (β_c - 3535 / 10000) (β_c + 3535 / 10000),
        MeasureTheory.volume (unionProj (Fc i) α ∪ unionProj (Fc j) α)) +
      ENNReal.ofReal (2 * (7578634 / 10 ^ 9 : ℝ) * (diskMoR (x i) * diskMoR (x j)) * R_cap ^ 2) ≤
    ((Fc i).map fun s => ∫⁻ α in Set.Icc (β_c - 3535 / 10000) (β_c + 3535 / 10000), ENNReal.ofReal (s.projLen α)).sum +
    ((Fc j).map fun s => ∫⁻ α in Set.Icc (β_c - 3535 / 10000) (β_c + 3535 / 10000), ENNReal.ofReal (s.projLen α)).sum := by
  obtain ⟨_, _, _, _, _, _, _, hKo_num, _, _, _, _⟩ := disk_num_checks
  obtain ⟨_, _, _, _, hsdo_lo, _, _, _, _, _⟩ := disk_trig_enclosures
  have hKo_le : 2 * (7578634 / 10 ^ 9 : ℝ) ≤
      Real.sin (Real.pi / 6 - 3483 / 10000) ^ 2 / (2 * (1 + 335 / 10 ^ 5)) := by
    have hsq : (1744021 / 10 ^ 7 : ℝ) ^ 2 ≤ Real.sin (Real.pi / 6 - 3483 / 10000) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 2 * (1 + 335 / 10 ^ 5))
    linarith
  have hraw := hex_opp_pair_crossing (F_A := Fc i) (F_B := Fc j)
    (α_i := ((i : ℕ) : ℝ) * Real.pi / 3) (β_c := β_c) hβ (hFc_cap i)
    (by rw [← hij]; exact hFc_cap j)
    (fun s => s.len * max 0 (Real.sin (angDistModPi s.angle (((i : ℕ) : ℝ) * Real.pi / 3) - 3483 / 10000)))
    (fun s => s.len * max 0 (Real.sin (angDistModPi s.angle (((i : ℕ) : ℝ) * Real.pi / 3 + Real.pi) - 3483 / 10000)))
    (fun _ _ => rfl) (fun _ _ => rfl)
  refine le_trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)) hraw
  have hmi_nn : 0 ≤ diskMoR (x i) := by dsimp only [diskMoR]; linarith [hx_nn i 1, hx_nn i 2]
  have hmj_nn : 0 ≤ diskMoR (x j) := by dsimp only [diskMoR]; linarith [hx_nn j 1, hx_nn j 2]
  have hsin_nn : 0 ≤ Real.sin (Real.pi / 6 - 3483 / 10000) := by linarith
  have hli := hx_mo i
  have hlj := hx_mo j
  rw [hij] at hlj
  have hprod : (diskMoR (x i) * Real.sin (Real.pi / 6 - 3483 / 10000) * R_cap) *
      (diskMoR (x j) * Real.sin (Real.pi / 6 - 3483 / 10000) * R_cap) ≤ _ :=
    mul_le_mul hli hlj (by positivity) (le_trans (by positivity) hli)
  have hdiv := div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 2 * (1 + 335 / 10 ^ 5))
  calc
    2 * (7578634 / 10 ^ 9 : ℝ) * (diskMoR (x i) * diskMoR (x j)) * R_cap ^ 2
        ≤ (Real.sin (Real.pi / 6 - 3483 / 10000) ^ 2 / (2 * (1 + 335 / 10 ^ 5))) *
            ((diskMoR (x i) * diskMoR (x j)) * R_cap ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_right hKo_le (mul_nonneg (mul_nonneg hmi_nn hmj_nn) (sq_nonneg R_cap))
          linarith
      _ = ((diskMoR (x i) * Real.sin (Real.pi / 6 - 3483 / 10000) * R_cap) *
            (diskMoR (x j) * Real.sin (Real.pi / 6 - 3483 / 10000) * R_cap)) / (2 * (1 + 335 / 10 ^ 5)) := by ring
      _ ≤ _ := hdiv

private lemma disk_adj_pair_saving {Fc : Fin 6 → List Seg} {x : Fin 6 → Fin 3 → ℝ} {R_cap : ℝ}
    (hR_nn : 0 ≤ R_cap)
    (hFc_cap : ∀ i : Fin 6, ∀ s ∈ Fc i,
      s.toSet ⊆ diskCap ((i : ℕ) * Real.pi / 3) (1 + 335 / 10 ^ 5) (945 / 1000))
    (hx_nn : ∀ i j, 0 ≤ x i j)
    (hx_mp : ∀ i : Fin 6,
      diskMpR (x i) * Real.sin (Real.pi / 6 - 3535 / 10000) * R_cap ≤
        min ((Fc i).map fun s => s.len * max 0 (Real.sin (angDistModPi s.angle ((i : ℕ) * Real.pi / 3 - Real.pi / 3) - 3535 / 10000))).sum
          ((945 / 1000 : ℝ) * Real.sin (3535 / 10000) - (337174 / 10 ^ 6) * Real.cos (3535 / 10000)))
    (hx_mm : ∀ i : Fin 6,
      diskMmR (x i) * Real.sin (Real.pi / 6 - 3535 / 10000) * R_cap ≤
        min ((Fc i).map fun s => s.len * max 0 (Real.sin (angDistModPi s.angle ((i : ℕ) * Real.pi / 3 + Real.pi / 3) - 3535 / 10000))).sum
          ((945 / 1000 : ℝ) * Real.sin (3535 / 10000) - (337174 / 10 ^ 6) * Real.cos (3535 / 10000)))
    (i j : Fin 6) (β_c : ℝ)
    (hij : ∃ n : ℤ, ((j : ℕ) : ℝ) * Real.pi / 3 = ((i : ℕ) : ℝ) * Real.pi / 3 + Real.pi / 3 + (n : ℝ) * (2 * Real.pi))
    (hβ : ∃ m : ℤ, β_c = ((i : ℕ) : ℝ) * Real.pi / 3 + Real.pi / 6 + (m : ℝ) * Real.pi) :
    (∫⁻ α in Set.Icc (β_c - 3535 / 10000) (β_c + 3535 / 10000),
        MeasureTheory.volume (unionProj (Fc i) α ∪ unionProj (Fc j) α)) +
      ENNReal.ofReal (2 * (9370667 / 10 ^ 9 : ℝ) * (diskMpR (x i) * diskMmR (x j)) * R_cap ^ 2) ≤
    ((Fc i).map fun s => ∫⁻ α in Set.Icc (β_c - 3535 / 10000) (β_c + 3535 / 10000), ENNReal.ofReal (s.projLen α)).sum +
    ((Fc j).map fun s => ∫⁻ α in Set.Icc (β_c - 3535 / 10000) (β_c + 3535 / 10000), ENNReal.ofReal (s.projLen α)).sum := by
  obtain ⟨_, _, _, _, _, _, _, _, hKa_num, _, _, _⟩ := disk_num_checks
  obtain ⟨_, _, _, _, _, _, hsda_lo, _, _, _⟩ := disk_trig_enclosures
  have hsq3_hi := sqrt_three_lt
  have hKa_le : 2 * (9370667 / 10 ^ 9 : ℝ) ≤ Real.sin (Real.pi / 6 - 3535 / 10000) ^ 2 /
      ((945 / 1000 : ℝ) + (337174 / 10 ^ 6) * Real.sqrt 3) := by
    have hsq : (1692795 / 10 ^ 7 : ℝ) ^ 2 ≤ Real.sin (Real.pi / 6 - 3535 / 10000) ^ 2 := by nlinarith
    have hD_le : (945 / 1000 : ℝ) + (337174 / 10 ^ 6) * Real.sqrt 3 ≤
        945 / 1000 + (337174 / 10 ^ 6) * (17320509 / 10 ^ 7) := by nlinarith
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (1692795 / 10 ^ 7) ^ 2)
      (by positivity : 0 < (945 / 1000 : ℝ) + (337174 / 10 ^ 6) * Real.sqrt 3) hD_le
    have h2 := div_le_div_of_nonneg_right hsq
      (by positivity : (0 : ℝ) ≤ (945 / 1000 : ℝ) + (337174 / 10 ^ 6) * Real.sqrt 3)
    linarith
  obtain ⟨n, hij_eq⟩ := hij
  have hcap_j : ∀ s ∈ Fc j, s.toSet ⊆ diskCap (((i : ℕ) : ℝ) * Real.pi / 3 + Real.pi / 3) (1 + 335 / 10 ^ 5) (945 / 1000) :=
    fun s hs p hp => by
      have h1 := hFc_cap j s hs hp
      refine ⟨h1.1, ?_⟩
      have hpj : proj (((j : ℕ) : ℝ) * Real.pi / 3) p = proj (((i : ℕ) : ℝ) * Real.pi / 3 + Real.pi / 3) p := by
        rw [hij_eq]; simp only [proj, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      linarith [h1.2]
  have hang_j : ∀ θ : ℝ, angDistModPi θ (((i : ℕ) : ℝ) * Real.pi / 3 + Real.pi / 3 + Real.pi / 3) =
      angDistModPi θ (((j : ℕ) : ℝ) * Real.pi / 3 + Real.pi / 3) := fun θ => by
    have hcos : Real.cos (angDistModPi θ (((i : ℕ) : ℝ) * Real.pi / 3 + Real.pi / 3 + Real.pi / 3)) =
        Real.cos (angDistModPi θ (((j : ℕ) : ℝ) * Real.pi / 3 + Real.pi / 3)) := by
      rw [cos_angDistModPi, cos_angDistModPi, hij_eq]
      rw [show θ - (((i : ℕ) : ℝ) * Real.pi / 3 + Real.pi / 3 + (n : ℝ) * (2 * Real.pi) + Real.pi / 3) =
          (θ - (((i : ℕ) : ℝ) * Real.pi / 3 + Real.pi / 3 + Real.pi / 3)) + ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi]
    exact Real.injOn_cos ⟨angDistModPi_nonneg _ _, (angDistModPi_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩
      ⟨angDistModPi_nonneg _ _, (angDistModPi_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩ hcos
  have hraw := hex_adj_pair_crossing (F_A := Fc i) (F_B := Fc j)
    (α_i := ((i : ℕ) : ℝ) * Real.pi / 3) (β_c := β_c) hβ (hFc_cap i) hcap_j
    (fun s => s.len * max 0 (Real.sin (angDistModPi s.angle (((i : ℕ) : ℝ) * Real.pi / 3 - Real.pi / 3) - 3535 / 10000)))
    (fun s => s.len * max 0 (Real.sin (angDistModPi s.angle (((i : ℕ) : ℝ) * Real.pi / 3 + Real.pi / 3 + Real.pi / 3) - 3535 / 10000)))
    (fun _ _ => rfl) (fun _ _ => rfl)
  refine le_trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)) hraw
  have hmi_nn : 0 ≤ diskMpR (x i) := by dsimp only [diskMpR]; linarith [hx_nn i 0, hx_nn i 2]
  have hmj_nn : 0 ≤ diskMmR (x j) := by dsimp only [diskMmR]; linarith [hx_nn j 0, hx_nn j 1]
  have hsin_nn : 0 ≤ Real.sin (Real.pi / 6 - 3535 / 10000) := by linarith
  have hli := hx_mp i
  have hlj := hx_mm j
  simp_rw [← hang_j] at hlj
  have hprod : (diskMpR (x i) * Real.sin (Real.pi / 6 - 3535 / 10000) * R_cap) *
      (diskMmR (x j) * Real.sin (Real.pi / 6 - 3535 / 10000) * R_cap) ≤ _ :=
    mul_le_mul hli hlj (by positivity) (le_trans (by positivity) hli)
  have hdiv := div_le_div_of_nonneg_right hprod
    (by positivity : (0 : ℝ) ≤ (945 / 1000 : ℝ) + (337174 / 10 ^ 6) * Real.sqrt 3)
  calc
    2 * (9370667 / 10 ^ 9 : ℝ) * (diskMpR (x i) * diskMmR (x j)) * R_cap ^ 2
        ≤ (Real.sin (Real.pi / 6 - 3535 / 10000) ^ 2 / ((945 / 1000 : ℝ) + (337174 / 10 ^ 6) * Real.sqrt 3)) *
            ((diskMpR (x i) * diskMmR (x j)) * R_cap ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_right hKa_le (mul_nonneg (mul_nonneg hmi_nn hmj_nn) (sq_nonneg R_cap))
          linarith
      _ = ((diskMpR (x i) * Real.sin (Real.pi / 6 - 3535 / 10000) * R_cap) *
            (diskMmR (x j) * Real.sin (Real.pi / 6 - 3535 / 10000) * R_cap)) /
            ((945 / 1000 : ℝ) + (337174 / 10 ^ 6) * Real.sqrt 3) := by ring
      _ ≤ _ := hdiv

private lemma disk_case2_contradiction {F F_in F_out : List Seg}
    (hop : AlmostOpaque unitDisk F (1 / 10 ^ 9))
    (hF_lt : totalLen F < Real.pi + 894 / 10 ^ 7)
    (hlen_add : totalLen F_in + totalLen F_out = totalLen F)
    (hcov_D : ∀ α, unionProj F α ⊆ unionProj F_in α ∪ unionProj F_out α)
    (hFin_norm : ∀ s ∈ F_in, ∀ p ∈ s.toSet, ‖p‖ ≤ 1 + 335 / 10 ^ 5)
    (hout_int : ∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
        MeasureTheory.volume (unionProj F_out α ∩ proj α '' unitDisk) ≤
        ENNReal.ofReal (2 * (1 / (1 + 335 / 10 ^ 5 : ℝ)) * totalLen F_out))
    (hBout_lt : totalLen F_out < 1 - 945 / 1000 - 1 / 10 ^ 9) : False := by
  have hpi_lo : (3141592 : ℝ) / 10 ^ 6 < Real.pi := by have h := Real.pi_gt_d6; norm_num at h ⊢; exact h
  have hpi_hi : Real.pi < (3141593 : ℝ) / 10 ^ 6 := by have h := Real.pi_lt_d6; norm_num at h ⊢; exact h
  have hsq3_hi := sqrt_three_lt
  obtain ⟨_, hdisj_num, _, _, _, _, _, _, _, hslope_num, hf0_num, _⟩ := disk_num_checks
  set Bout := totalLen F_out
  have hBout_nn : 0 ≤ Bout := totalLen_nonneg F_out
  set R0 : ℝ := 1 - 945 / 1000 - 1 / 10 ^ 9
  set R_cap := R0 - Bout
  have hR_pos : 0 < R_cap := by dsimp only [R_cap]; linarith only [hBout_lt]
  have hR_ub : R_cap ≤ 1 - 945 / 1000 := by dsimp only [R_cap, R0]; linarith only [hBout_nn]
  have ht_disj : (1 + 335 / 10 ^ 5 : ℝ) * Real.sqrt 3 / 2 < 945 / 1000 := by nlinarith
  obtain ⟨Fc, Frem, hFc_cap, hw_hex, hcov_hex, hcov_cap⟩ :=
    hex_cap_decomp hop (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 9) (by norm_num) ht_disj (by norm_num) hcov_D hFin_norm
  have hcap_x : ∀ i : Fin 6, ∃ x : Fin 3 → ℝ, (∀ j, 0 ≤ x j) ∧ x 0 + x 1 + x 2 = 1 ∧
      diskMoR x * Real.sin (Real.pi / 6 - 3483 / 10000) * R_cap ≤
        min ((Fc i).map fun s => s.len * max 0 (Real.sin (angDistModPi s.angle ((i : ℕ) * Real.pi / 3) - 3483 / 10000))).sum
          (2 * ((945 / 1000 : ℝ) * Real.sin (3483 / 10000) - (337174 / 10 ^ 6) * Real.cos (3483 / 10000))) ∧
      diskMpR x * Real.sin (Real.pi / 6 - 3535 / 10000) * R_cap ≤
        min ((Fc i).map fun s => s.len * max 0 (Real.sin (angDistModPi s.angle ((i : ℕ) * Real.pi / 3 - Real.pi / 3) - 3535 / 10000))).sum
          ((945 / 1000 : ℝ) * Real.sin (3535 / 10000) - (337174 / 10 ^ 6) * Real.cos (3535 / 10000)) ∧
      diskMmR x * Real.sin (Real.pi / 6 - 3535 / 10000) * R_cap ≤
        min ((Fc i).map fun s => s.len * max 0 (Real.sin (angDistModPi s.angle ((i : ℕ) * Real.pi / 3 + Real.pi / 3) - 3535 / 10000))).sum
          ((945 / 1000 : ℝ) * Real.sin (3535 / 10000) - (337174 / 10 ^ 6) * Real.cos (3535 / 10000)) :=
    fun i => cap_sector_simplex_weights hR_pos.le hR_ub (by dsimp only [R_cap, R0, Bout]; exact hcov_cap i)
  choose x hx_nn hx_sum hx_mo hx_mp hx_mm using hcap_x
  let I0 : Set ℝ := Set.Icc (Real.pi / 2 - 3535 / 10000) (Real.pi / 2 + 3535 / 10000)
  let I1 : Set ℝ := Set.Icc (Real.pi / 6 - 3535 / 10000) (Real.pi / 6 + 3535 / 10000)
  let I2 : Set ℝ := Set.Icc (5 * Real.pi / 6 - 3535 / 10000) (5 * Real.pi / 6 + 3535 / 10000)
  have hI0_sub : I0 ⊆ Set.Icc (0 : ℝ) Real.pi := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hI1_sub : I1 ⊆ Set.Icc (0 : ℝ) Real.pi := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hI2_sub : I2 ⊆ Set.Icc (0 : ℝ) Real.pi := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hD01 : Disjoint I0 I1 := Set.disjoint_left.mpr fun t h0 h1 => by linarith [h0.1, h1.2]
  have hD02 : Disjoint I0 I2 := Set.disjoint_left.mpr fun t h0 h2 => by linarith [h0.2, h2.1]
  have hD12 : Disjoint I1 I2 := Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1]
  set Ko : ℝ := 7578634 / 10 ^ 9
  set Ka : ℝ := 9370667 / 10 ^ 9
  let S0 : ℝ := 2 * Ko * (diskMoR (x 0) * diskMoR (x 3)) * R_cap ^ 2 +
    2 * Ka * (diskMpR (x 1) * diskMmR (x 2)) * R_cap ^ 2 +
    2 * Ka * (diskMpR (x 4) * diskMmR (x 5)) * R_cap ^ 2
  let S1 : ℝ := 2 * Ko * (diskMoR (x 2) * diskMoR (x 5)) * R_cap ^ 2 +
    2 * Ka * (diskMpR (x 0) * diskMmR (x 1)) * R_cap ^ 2 +
    2 * Ka * (diskMpR (x 3) * diskMmR (x 4)) * R_cap ^ 2
  let S2 : ℝ := 2 * Ko * (diskMoR (x 1) * diskMoR (x 4)) * R_cap ^ 2 +
    2 * Ka * (diskMpR (x 2) * diskMmR (x 3)) * R_cap ^ 2 +
    2 * Ka * (diskMpR (x 5) * diskMmR (x 0)) * R_cap ^ 2
  have hmo_nn : ∀ i, 0 ≤ diskMoR (x i) := fun i => by dsimp only [diskMoR]; linarith [hx_nn i 1, hx_nn i 2]
  have hmp_nn : ∀ i, 0 ≤ diskMpR (x i) := fun i => by dsimp only [diskMpR]; linarith [hx_nn i 0, hx_nn i 2]
  have hmm_nn : ∀ i, 0 ≤ diskMmR (x i) := fun i => by dsimp only [diskMmR]; linarith [hx_nn i 0, hx_nn i 1]
  have hterm_nn : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ 2 * a * (b * c) * R_cap ^ 2 :=
    fun _ _ _ ha hb hc => by positivity
  have hopp := fun i j β hij hβ => disk_opp_pair_saving hR_pos.le hFc_cap hx_nn hx_mo i j β hij hβ
  have hadj := fun i j β hij hβ => disk_adj_pair_saving hR_pos.le hFc_cap hx_nn hx_mp hx_mm i j β hij hβ
  have hmatch0 : (∫⁻ α in I0, MeasureTheory.volume (unionProj F_in α)) + ENNReal.ofReal S0 ≤
      (F_in.map fun s => ∫⁻ α in I0, ENNReal.ofReal (s.projLen α)).sum :=
    three_pair_interval_waste hI0_sub hw_hex hcov_hex 0 3 1 2 4 5
      (fun f => by rw [Fin.sum_univ_six]; ring)
      (fun i => by fin_cases i <;> decide)
      (hterm_nn _ _ _ (by dsimp only [Ko]; norm_num) (hmo_nn 0) (hmo_nn 3))
      (hterm_nn _ _ _ (by dsimp only [Ka]; norm_num) (hmp_nn 1) (hmm_nn 2))
      (hterm_nn _ _ _ (by dsimp only [Ka]; norm_num) (hmp_nn 4) (hmm_nn 5))
      (hopp 0 3 (Real.pi / 2) (by norm_num) ⟨0, by norm_num⟩)
      (hadj 1 2 (Real.pi / 2) ⟨0, by norm_num; ring⟩ ⟨0, by norm_num; ring⟩)
      (hadj 4 5 (Real.pi / 2) ⟨0, by norm_num; ring⟩ ⟨-1, by norm_num; ring⟩)
  have hmatch1 : (∫⁻ α in I1, MeasureTheory.volume (unionProj F_in α)) + ENNReal.ofReal S1 ≤
      (F_in.map fun s => ∫⁻ α in I1, ENNReal.ofReal (s.projLen α)).sum :=
    three_pair_interval_waste hI1_sub hw_hex hcov_hex 2 5 0 1 3 4
      (fun f => by rw [Fin.sum_univ_six]; ring)
      (fun i => by fin_cases i <;> decide)
      (hterm_nn _ _ _ (by dsimp only [Ko]; norm_num) (hmo_nn 2) (hmo_nn 5))
      (hterm_nn _ _ _ (by dsimp only [Ka]; norm_num) (hmp_nn 0) (hmm_nn 1))
      (hterm_nn _ _ _ (by dsimp only [Ka]; norm_num) (hmp_nn 3) (hmm_nn 4))
      (hopp 2 5 (Real.pi / 6) (by norm_num; ring) ⟨-1, by norm_num; ring⟩)
      (hadj 0 1 (Real.pi / 6) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩)
      (hadj 3 4 (Real.pi / 6) ⟨0, by norm_num; ring⟩ ⟨-1, by norm_num⟩)
  have hmatch2 : (∫⁻ α in I2, MeasureTheory.volume (unionProj F_in α)) + ENNReal.ofReal S2 ≤
      (F_in.map fun s => ∫⁻ α in I2, ENNReal.ofReal (s.projLen α)).sum :=
    three_pair_interval_waste hI2_sub hw_hex hcov_hex 1 4 2 3 5 0
      (fun f => by rw [Fin.sum_univ_six]; ring)
      (fun i => by fin_cases i <;> decide)
      (hterm_nn _ _ _ (by dsimp only [Ko]; norm_num) (hmo_nn 1) (hmo_nn 4))
      (hterm_nn _ _ _ (by dsimp only [Ka]; norm_num) (hmp_nn 2) (hmm_nn 3))
      (hterm_nn _ _ _ (by dsimp only [Ka]; norm_num) (hmp_nn 5) (hmm_nn 0))
      (hopp 1 4 (5 * Real.pi / 6) (by norm_num; ring) ⟨0, by norm_num; ring⟩)
      (hadj 2 3 (5 * Real.pi / 6) ⟨0, by norm_num; ring⟩ ⟨0, by norm_num; ring⟩)
      (hadj 5 0 (5 * Real.pi / 6) ⟨-1, by norm_num; ring⟩ ⟨-1, by norm_num; ring⟩)
  have hS0_nn : 0 ≤ S0 := add_nonneg
    (add_nonneg (hterm_nn _ _ _ (by dsimp only [Ko]; norm_num) (hmo_nn 0) (hmo_nn 3))
      (hterm_nn _ _ _ (by dsimp only [Ka]; norm_num) (hmp_nn 1) (hmm_nn 2)))
    (hterm_nn _ _ _ (by dsimp only [Ka]; norm_num) (hmp_nn 4) (hmm_nn 5))
  have hS1_nn : 0 ≤ S1 := add_nonneg
    (add_nonneg (hterm_nn _ _ _ (by dsimp only [Ko]; norm_num) (hmo_nn 2) (hmo_nn 5))
      (hterm_nn _ _ _ (by dsimp only [Ka]; norm_num) (hmp_nn 0) (hmm_nn 1)))
    (hterm_nn _ _ _ (by dsimp only [Ka]; norm_num) (hmp_nn 3) (hmm_nn 4))
  have hS2_nn : 0 ≤ S2 := add_nonneg
    (add_nonneg (hterm_nn _ _ _ (by dsimp only [Ko]; norm_num) (hmo_nn 1) (hmo_nn 4))
      (hterm_nn _ _ _ (by dsimp only [Ka]; norm_num) (hmp_nn 2) (hmm_nn 3)))
    (hterm_nn _ _ _ (by dsimp only [Ka]; norm_num) (hmp_nn 5) (hmm_nn 0))
  have hcroft := crofton_disjoint_intervals_waste (K := unitDisk) (F := F) (F_in := F_in)
    (F_out := F_out) (η := 1 / 10 ^ 9) (P_K := 2 * Real.pi) (c_out := 1 / (1 + 335 / 10 ^ 5 : ℝ))
    hop (by norm_num) (by norm_num) hcov_D hlen_add (by rw [lintegral_volume_proj_unitDisk])
    hout_int [(I0, S0), (I1, S1), (I2, S2)]
    (by intro J hJ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl | rfl <;> exact measurableSet_Icc)
    (by intro J hJ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl | rfl; exact hI0_sub; exact hI1_sub; exact hI2_sub)
    (by simp [hD01, hD02, hD12])
    (by intro J hJ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl | rfl; exact hS0_nn; exact hS1_nn; exact hS2_nn)
    (by intro J hJ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl | rfl; exact hmatch0; exact hmatch1; exact hmatch2)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hcroft
  have hS_eq : S0 + S1 + S2 = 2 * diskQuadR x * R_cap ^ 2 := by
    dsimp only [S0, S1, S2, diskQuadR, Ko, Ka]; ring
  have hquad_lb : (29561643184900000000 : ℝ) / 10 ^ 21 ≤ diskQuadR x :=
    diskQuadR_ge_of_simplex x hx_nn hx_sum
  set Cq : ℝ := 29561643184900000000 / 10 ^ 21
  have hCq_nn : 0 ≤ Cq := by dsimp only [Cq]; positivity
  have hS_ge : 2 * Cq * R_cap ^ 2 ≤ S0 + S1 + S2 := by
    rw [hS_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquad_lb (by norm_num)) (sq_nonneg R_cap)
  have hk_eq : 1 - (1 / (1 + 335 / 10 ^ 5 : ℝ)) = (335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5) := by norm_num
  have hquad_mono : Cq * R0 ^ 2 ≤ ((335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5)) * Bout + Cq * R_cap ^ 2 := by
    have hid : ((335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5)) * Bout + Cq * (R0 - Bout) ^ 2 - Cq * R0 ^ 2 =
        Bout * (((335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5)) - 2 * Cq * R0) + Cq * Bout ^ 2 := by ring
    have hterm1 : 0 ≤ Bout * (((335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5)) - 2 * Cq * R0) :=
      mul_nonneg hBout_nn (by linarith only [hslope_num])
    have hterm2 : 0 ≤ Cq * Bout ^ 2 := mul_nonneg hCq_nn (sq_nonneg Bout)
    have hge : 0 ≤ ((335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5)) * Bout + Cq * (R0 - Bout) ^ 2 - Cq * R0 ^ 2 := by
      rw [hid]
      exact add_nonneg hterm1 hterm2
    dsimp only [R_cap]
    exact sub_nonneg.mp hge
  have hS_ge' : 2 * (Cq * R_cap ^ 2) ≤ S0 + (S1 + S2) := by
    rw [← mul_assoc]
    linarith only [hS_ge]
  have hpi_eta2 : Real.pi * (1 / 10 ^ 9 : ℝ) ≤ 2 * ((3141593 / 10 ^ 6 : ℝ) / 2 * (1 / 10 ^ 9)) := by
    have h1 : Real.pi * (1 / 10 ^ 9 : ℝ) ≤ (3141593 / 10 ^ 6 : ℝ) * (1 / 10 ^ 9) :=
      mul_le_mul_of_nonneg_right hpi_hi.le (by norm_num)
    linarith only [h1]
  rw [hk_eq] at hcroft
  dsimp only [Bout] at hquad_mono
  have h2quad : 2 * (Cq * R0 ^ 2) ≤
      2 * ((335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5)) * totalLen F_out + 2 * (Cq * R_cap ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left hquad_mono (by norm_num : (0 : ℝ) ≤ 2)
    calc
      2 * (Cq * R0 ^ 2)
          ≤ 2 * (((335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5)) * totalLen F_out + Cq * R_cap ^ 2) := h2
      _ = 2 * ((335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5)) * totalLen F_out + 2 * (Cq * R_cap ^ 2) := by ring
  have hcomb1 : 2 * (Cq * R0 ^ 2) ≤
      2 * ((335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5)) * totalLen F_out + (S0 + (S1 + S2)) :=
    h2quad.trans (add_le_add le_rfl hS_ge')
  have hcomb2 : 2 * Real.pi - Real.pi * (1 / 10 ^ 9 : ℝ) + 2 * (Cq * R0 ^ 2) ≤ 2 * totalLen F :=
    (add_le_add le_rfl hcomb1).trans (by
      have hassoc : (2 * Real.pi - Real.pi * (1 / 10 ^ 9 : ℝ)) +
          (2 * ((335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5)) * totalLen F_out + (S0 + (S1 + S2))) =
          2 * Real.pi - Real.pi * (1 / 10 ^ 9 : ℝ) +
          2 * ((335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5)) * totalLen F_out + (S0 + (S1 + S2)) := by ring
      rw [hassoc]; exact hcroft)
  have hf0_2 : 2 * (894 / 10 ^ 7 : ℝ) <
      2 * (Cq * R0 ^ 2) - 2 * ((3141593 / 10 ^ 6 : ℝ) / 2 * (1 / 10 ^ 9)) := by
    have h := mul_lt_mul_of_pos_left hf0_num (by norm_num : (0 : ℝ) < 2)
    rw [mul_sub] at h; exact h
  have hcomb3 : 2 * Real.pi + 2 * (894 / 10 ^ 7 : ℝ) < 2 * totalLen F := by
    calc
      2 * Real.pi + 2 * (894 / 10 ^ 7 : ℝ)
          < 2 * Real.pi + (2 * (Cq * R0 ^ 2) - 2 * ((3141593 / 10 ^ 6 : ℝ) / 2 * (1 / 10 ^ 9))) :=
        add_lt_add_of_le_of_lt le_rfl hf0_2
      _ = 2 * Real.pi - 2 * ((3141593 / 10 ^ 6 : ℝ) / 2 * (1 / 10 ^ 9)) + 2 * (Cq * R0 ^ 2) := by ring
      _ ≤ 2 * Real.pi - Real.pi * (1 / 10 ^ 9 : ℝ) + 2 * (Cq * R0 ^ 2) :=
        add_le_add (sub_le_sub_left hpi_eta2 (2 * Real.pi)) le_rfl
      _ ≤ 2 * totalLen F := hcomb2
  linarith only [hcomb3, hF_lt]

/-! ## Theorem 3: Unrestricted Unit Disk (Beam Detection) Lower Bound (`π + 8.94 × 10⁻⁵`) -/

/-- **Unrestricted Unit Disk (Beam Detection) Opaque Set Lower Bound**:
Every rectifiable barrier `B` for `unitDisk` has Euclidean length at least
`Real.pi + 894 / 10 ^ 7 ≈ π + 8.94 × 10⁻⁵`, improving Kiderlen–Pausinger
(*Acta Math. Hungar.* 178, 2026: `π + 1.076 × 10⁻⁶`) by **83.1×**. -/
theorem unitDisk_opaque_lower_bound (B : RectifiableBarrier unitDisk) :
    ENNReal.ofReal (Real.pi + 894 / 10 ^ 7) ≤ B.length := by
  by_contra hlt
  push Not at hlt
  have hfin : B.length < ⊤ := lt_of_lt_of_le hlt le_top
  have hB_lt : B.length.toReal < Real.pi + 894 / 10 ^ 7 := by
    have := (ENNReal.toReal_lt_toReal hfin.ne ENNReal.ofReal_ne_top).mpr hlt
    rwa [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])] at this
  have hB_nn : 0 ≤ B.length.toReal := ENNReal.toReal_nonneg
  let ε : ℝ := min (1 / 10 ^ 9) ((Real.pi + 894 / 10 ^ 7 - B.length.toReal) / (2 * (B.length.toReal + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  obtain ⟨F, hF_len, hop⟩ := exists_almostOpaque_of_rectifiableBarrier_unrestricted B hfin hε_pos (by norm_num : (0 : ℝ) < 1 / 10 ^ 9)
  have hF_lt : totalLen F < Real.pi + 894 / 10 ^ 7 := by
    have hε_le : ε ≤ (Real.pi + 894 / 10 ^ 7 - B.length.toReal) / (2 * (B.length.toReal + 1)) :=
      min_le_right _ _
    have hmul : ε * B.length.toReal ≤ (Real.pi + 894 / 10 ^ 7 - B.length.toReal) / 2 := by
      calc
        ε * B.length.toReal
            ≤ ((Real.pi + 894 / 10 ^ 7 - B.length.toReal) / (2 * (B.length.toReal + 1))) *
                (B.length.toReal + 1) :=
          mul_le_mul hε_le (by linarith) hB_nn (div_nonneg (by linarith) (by linarith))
        _ = (Real.pi + 894 / 10 ^ 7 - B.length.toReal) / 2 := by
          field_simp [show B.length.toReal + 1 ≠ 0 by linarith]
    linarith
  have hpi_hi : Real.pi < (3141593 : ℝ) / 10 ^ 6 := by have h := Real.pi_lt_d6; norm_num at h ⊢; exact h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hfR_num⟩ := disk_num_checks
  rcases hspD : splitListDisk (0 : E2) (1 + 335 / 10 ^ 5) F with ⟨F_in, F_out⟩
  have hsD := splitListDisk_spec (0 : E2) (by norm_num : (0 : ℝ) ≤ 1 + 335 / 10 ^ 5) F
  rw [hspD] at hsD
  have hlen_add : totalLen F_in + totalLen F_out = totalLen F := by
    simpa [sumWeight_one] using hsD.1 (fun _ => 1)
  have hcov_D : ∀ α, unionProj F α ⊆ unionProj F_in α ∪ unionProj F_out α :=
    fun α => (hsD.2.1 α).symm.subset
  set ζ := 2 * Real.arccos (1 / (1 + 335 / 10 ^ 5 : ℝ))
  have hcos_ζ : Real.cos (ζ / 2) = 1 / (1 + 335 / 10 ^ 5 : ℝ) := by
    dsimp only [ζ]
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.cos_arccos (by norm_num) (by norm_num)
  have hζ0 : 0 ≤ ζ := mul_nonneg (by norm_num) (Real.arccos_nonneg _)
  have hζpi : ζ ≤ Real.pi := by
    have := Real.arccos_le_pi_div_two.mpr (by norm_num : (0 : ℝ) ≤ 1 / (1 + 335 / 10 ^ 5 : ℝ))
    dsimp only [ζ]; linarith
  have hout_int : ∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
      MeasureTheory.volume (unionProj F_out α ∩ proj α '' unitDisk) ≤
      ENNReal.ofReal (2 * (1 / (1 + 335 / 10 ^ 5 : ℝ)) * totalLen F_out) := by
    rw [← hcos_ζ]
    refine lintegral_unionProj_inter_compact_le isCompact_unitDisk hζ0 hζpi F_out fun s hs u hu => ?_
    have hgt : 1 + 335 / 10 ^ 5 < ‖s.pt u‖ := by
      have := (hsD.2.2.2 s hs).2 u hu
      rwa [dist_zero_right] at this
    simpa [ζ, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      missing_arc_of_outside_unitDisk (by norm_num : (0 : ℝ) < 335 / 10 ^ 5) hgt
  by_cases hBout_big : (1 - 945 / 1000 - 1 / 10 ^ 9 : ℝ) ≤ totalLen F_out
  · have hcroft0 := crofton_disjoint_intervals_waste (K := unitDisk) (F := F) (F_in := F_in)
      (F_out := F_out) (η := 1 / 10 ^ 9) (P_K := 2 * Real.pi) (c_out := 1 / (1 + 335 / 10 ^ 5 : ℝ))
      hop (by norm_num) (by norm_num) hcov_D hlen_add (by rw [lintegral_volume_proj_unitDisk])
      hout_int [] (fun _ h => by cases h) (fun _ h => by cases h) List.Pairwise.nil
      (fun _ h => by cases h) (fun _ h => by cases h)
    simp only [List.map_nil, List.sum_nil, add_zero] at hcroft0
    have hk_eq : 1 - (1 / (1 + 335 / 10 ^ 5 : ℝ)) = (335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5) := by norm_num
    have h1 : ((335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5)) * (1 - 945 / 1000 - 1 / 10 ^ 9) ≤
        ((335 / 10 ^ 5 : ℝ) / (1 + 335 / 10 ^ 5)) * totalLen F_out :=
      mul_le_mul_of_nonneg_left hBout_big (by norm_num)
    have h2 : Real.pi / 2 * (1 / 10 ^ 9 : ℝ) ≤ (3141593 / 10 ^ 6 : ℝ) / 2 * (1 / 10 ^ 9) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    linarith
  · push Not at hBout_big
    have hFin_norm : ∀ s ∈ F_in, ∀ p ∈ s.toSet, ‖p‖ ≤ 1 + 335 / 10 ^ 5 := fun s hs p hp => by
      have := (hsD.2.2.1 s hs).2 p hp; rwa [dist_zero_right] at this
    exact disk_case2_contradiction hop hF_lt hlen_add hcov_D hFin_norm hout_int hBout_big

end TruthMines.Results.OpaqueSets
