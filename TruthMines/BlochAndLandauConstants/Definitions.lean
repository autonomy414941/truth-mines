import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Definitions and Fundamental Inequalities for Bloch's and Landau's Constants

Defines the classical **Bloch constant** `blochConstant` ($\mathcal{B}$), the **univalent
Bloch–Landau constant** `univalentBlochConstant` ($\mathcal{B}_u$), the **locally univalent
Bloch constant** `locallyUnivalentBlochConstant` ($\mathcal{B}_\infty$), and **Landau's
constant** `landauConstant` ($\mathcal{L}$) on the open unit disk `Metric.ball (0 : ℂ) 1`,
matching the `google-deepmind/formal-conjectures` formulations (`FormalConjectures/Wikipedia/Bloch.lean`),
together with the normalized Bloch derivative class `IsNormalizedBlochDeriv` and basic ordering
relations $0 \le \mathcal{B} \le \mathcal{L} \le 1$ and $\mathcal{B} \le \mathcal{B}_u \le 1$.
-/

set_option autoImplicit false

namespace TruthMines.BlochAndLandauConstants

open Metric Set

/-- The **Bloch constant** $\mathcal{B}$ is the supremum of radii `B` such that every holomorphic
function `f` on the open unit disk with `deriv f 0 = 1` maps some open subdomain `S ⊆ ball 0 1`
injectively onto an open disk of radius `B`. -/
noncomputable def blochConstant : ℝ :=
  sSup {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
    ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S}

/-- The **univalent Bloch–Landau constant** $\mathcal{B}_u$ is the supremum of radii `B` such that
every injective holomorphic function `f` on the open unit disk with `deriv f 0 = 1` maps some open
subdomain `S ⊆ ball 0 1` injectively onto an open disk of radius `B`. -/
noncomputable def univalentBlochConstant : ℝ :=
  sSup {B : ℝ | ∀ f : ℂ → ℂ, InjOn f (ball 0 1) → DifferentiableOn ℂ f (ball 0 1) →
    deriv f 0 = 1 → ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S}

/-- The **locally univalent Bloch constant** $\mathcal{B}_\infty$ is the supremum of radii `B` such
that every locally univalent holomorphic function `f` on `ball 0 1` (`deriv f z ≠ 0` on `ball 0 1`)
with `deriv f 0 = 1` admits a holomorphic right inverse `g : ball w B → ball 0 1`. -/
noncomputable def locallyUnivalentBlochConstant : ℝ :=
  sSup {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
    (∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0) →
    ∃ (w : ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball w B) ∧
      MapsTo g (ball w B) (ball 0 1) ∧ ∀ ζ ∈ ball w B, f (g ζ) = ζ}

/-- **Landau's constant** $\mathcal{L}$ is the supremum of radii `B` such that every holomorphic
function `f` on the open unit disk with `deriv f 0 = 1` contains an open disk of radius `B` in
`f '' ball 0 1`. -/
noncomputable def landauConstant : ℝ :=
  sSup {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
    ∃ x, ball x B ⊆ f '' ball 0 1}

/-- A function `f : ℂ → ℂ` belongs to the **normalized Bloch derivative class** $\mathcal{B}_{\mathrm{norm}}$
if `f` is holomorphic on `ball 0 1`, `f 0 = 1`, and `(1 - ‖z‖^2) * ‖f z‖ ≤ 1` for all `z ∈ ball 0 1`. -/
structure IsNormalizedBlochDeriv (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  map_zero : f 0 = 1
  hyperbolic_bound : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖f z‖ ≤ 1

/-- If a nonempty open ball `ball x r` (`0 < r`) in `ℂ` is contained in `ball y d`, then
`‖x - y‖ + r ≤ d`. -/
theorem norm_sub_add_radius_le_of_ball_subset_ball {x y : ℂ} {r d : ℝ}
    (hr : 0 < r) (hsub : ball x r ⊆ ball y d) :
    ‖x - y‖ + r ≤ d := by
  by_contra hlt
  push Not at hlt
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, norm_zero, zero_add] at hlt
    have hd_lt : max 0 d < r := max_lt hr hlt
    let t : ℝ := (max 0 d + r) / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith [le_max_left (0 : ℝ) d]
    have ht_lt_r : t < r := by dsimp [t]; linarith
    have ht_gt_d : d < t := by dsimp [t]; linarith [le_max_right (0 : ℝ) d]
    have hmem : x + (t : ℂ) ∈ ball x r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le]
      exact ht_lt_r
    have hin : x + (t : ℂ) ∈ ball x d := hsub hmem
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le] at hin
    linarith
  · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let u : ℂ := ((‖x - y‖ : ℂ))⁻¹ * (x - y)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
        inv_mul_cancel₀ hnorm_pos.ne']
    let δ : ℝ := min (r / 2) ((‖x - y‖ + r - d) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    let t : ℝ := r - δ
    have ht_pos : 0 < t := by
      have : δ ≤ r / 2 := min_le_left _ _
      dsimp [t]; linarith
    have ht_lt_r : t < r := by dsimp [t]; linarith
    have hmem : x + (t : ℂ) * u ∈ ball x r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
      exact ht_lt_r
    have hin : x + (t : ℂ) * u ∈ ball y d := hsub hmem
    rw [mem_ball, dist_eq_norm] at hin
    have hvec : x + (t : ℂ) * u - y = ((‖x - y‖ + t : ℝ) : ℂ) * u := by
      dsimp [u]
      have hneC : ((‖x - y‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      have h1 : x - y = ((‖x - y‖ : ℝ) : ℂ) * (((‖x - y‖ : ℝ) : ℂ)⁻¹ * (x - y)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hneC, one_mul]
      calc x + (t : ℂ) * (((‖x - y‖ : ℝ) : ℂ)⁻¹ * (x - y)) - y
          = (x - y) + (t : ℂ) * (((‖x - y‖ : ℝ) : ℂ)⁻¹ * (x - y)) := by ring
        _ = ((‖x - y‖ : ℝ) : ℂ) * (((‖x - y‖ : ℝ) : ℂ)⁻¹ * (x - y)) +
              (t : ℂ) * (((‖x - y‖ : ℝ) : ℂ)⁻¹ * (x - y)) := by nth_rw 1 [h1]
        _ = ((‖x - y‖ + t : ℝ) : ℂ) * (((‖x - y‖ : ℝ) : ℂ)⁻¹ * (x - y)) := by push_cast; ring
    have hsum_pos : 0 < ‖x - y‖ + t := by linarith
    rw [hvec, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsum_pos.le, hu_norm,
      mul_one] at hin
    have hδ_le : δ ≤ (‖x - y‖ + r - d) / 2 := min_le_right _ _
    dsimp [t] at hin
    linarith

/-- Radius monotonicity for nested balls in `ℂ`. -/
theorem radius_le_of_ball_subset_ball {x y : ℂ} {r d : ℝ}
    (hr : 0 < r) (hsub : ball x r ⊆ ball y d) :
    r ≤ d := by
  have h := norm_sub_add_radius_le_of_ball_subset_ball hr hsub
  linarith [norm_nonneg (x - y)]

lemma zero_mem_blochSet :
    (0 : ℝ) ∈ {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S} :=
  fun _ _ _ => ⟨∅, isOpen_empty, empty_subset _, 0, by simp, injOn_empty _⟩

lemma zero_mem_univalentBlochSet :
    (0 : ℝ) ∈ {B : ℝ | ∀ f : ℂ → ℂ, InjOn f (ball 0 1) → DifferentiableOn ℂ f (ball 0 1) →
      deriv f 0 = 1 → ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S} :=
  fun _ _ _ _ => ⟨∅, isOpen_empty, empty_subset _, 0, by simp, injOn_empty _⟩

lemma zero_mem_landauSet :
    (0 : ℝ) ∈ {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
      ∃ x, ball x B ⊆ f '' ball 0 1} :=
  fun _ _ _ => ⟨0, by simp⟩

lemma landauSet_bddAbove :
    BddAbove {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
      ∃ x, ball x B ⊆ f '' ball 0 1} := by
  refine ⟨1, fun B hB => ?_⟩
  rcases hB id differentiableOn_id (by simp) with ⟨x, hsub⟩
  rw [image_id] at hsub
  by_cases hpos : 0 < B
  · exact radius_le_of_ball_subset_ball hpos hsub
  · linarith

lemma blochSet_bddAbove :
    BddAbove {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S} := by
  refine landauSet_bddAbove.mono ?_
  intro B hB f hf hd
  rcases hB f hf hd with ⟨S, _, hS, x, hball, _⟩
  exact ⟨x, hball ▸ image_mono hS⟩

lemma univalentBlochSet_bddAbove :
    BddAbove {B : ℝ | ∀ f : ℂ → ℂ, InjOn f (ball 0 1) → DifferentiableOn ℂ f (ball 0 1) →
      deriv f 0 = 1 → ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S} := by
  refine ⟨1, fun B hB => ?_⟩
  rcases hB id (injOn_id _) differentiableOn_id (by simp) with ⟨S, _, hS, x, hball, _⟩
  rw [image_id] at hball
  by_cases hpos : 0 < B
  · exact radius_le_of_ball_subset_ball hpos (hball ▸ hS)
  · linarith

/-- `0 ≤ blochConstant`. -/
theorem blochConstant_nonneg : 0 ≤ blochConstant :=
  le_csSup blochSet_bddAbove zero_mem_blochSet

/-- `blochConstant ≤ landauConstant` ($\mathcal{B} \le \mathcal{L}$). -/
theorem blochConstant_le_landauConstant : blochConstant ≤ landauConstant := by
  refine csSup_le_csSup landauSet_bddAbove ⟨0, zero_mem_blochSet⟩ ?_
  intro B hB f hf hd
  rcases hB f hf hd with ⟨S, _, hS, x, hball, _⟩
  exact ⟨x, hball ▸ image_mono hS⟩

/-- `blochConstant ≤ univalentBlochConstant` ($\mathcal{B} \le \mathcal{B}_u$). -/
theorem blochConstant_le_univalentBlochConstant : blochConstant ≤ univalentBlochConstant :=
  csSup_le_csSup univalentBlochSet_bddAbove ⟨0, zero_mem_blochSet⟩
    (fun _ hB f _ hf hd => hB f hf hd)

/-- `landauConstant ≤ 1` ($\mathcal{L} \le 1$). -/
theorem landauConstant_le_one : landauConstant ≤ 1 := by
  refine csSup_le ⟨0, zero_mem_landauSet⟩ fun B hB => ?_
  rcases hB id differentiableOn_id (by simp) with ⟨x, hsub⟩
  rw [image_id] at hsub
  by_cases hpos : 0 < B
  · exact radius_le_of_ball_subset_ball hpos hsub
  · linarith

/-- `univalentBlochConstant ≤ 1` ($\mathcal{B}_u \le 1$). -/
theorem univalentBlochConstant_le_one : univalentBlochConstant ≤ 1 := by
  refine csSup_le ⟨0, zero_mem_univalentBlochSet⟩ fun B hB => ?_
  rcases hB id (injOn_id _) differentiableOn_id (by simp) with ⟨S, _, hS, x, hball, _⟩
  rw [image_id] at hball
  by_cases hpos : 0 < B
  · exact radius_le_of_ball_subset_ball hpos (hball ▸ hS)
  · linarith

end TruthMines.BlochAndLandauConstants
