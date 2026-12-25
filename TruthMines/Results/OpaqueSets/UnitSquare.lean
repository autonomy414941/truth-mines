/-
Copyright (c) 2026 TruthMines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.OpaqueSets.TardosReduction
public import TruthMines.Results.OpaqueSets.CrossingLemma

/-!
# World-Record Opaque Set Lower Bounds for the Unit Square

This module proves two improved lower bounds for rectifiable opaque sets (barriers) of the
centered unit square `unitSquare = [-1/2, 1/2]²`:

1. **Unrestricted barriers (`unitSquare_opaque_lower_bound`)**:
   Every rectifiable barrier `B` for `unitSquare` satisfies
   `B.length ≥ ENNReal.ofReal (2 + 1472 / 10 ^ 6)` (`2 + 1.472 × 10⁻³`),
   improving Kawamura–Moriyama–Otachi–Pach (2019: `2.00002`) by `73.6×` and the 2026 record of
   Kiderlen–Pausinger (`2 + 6.3 × 10⁻⁵`) by `23.4×`.

2. **Interior barriers (`unitSquare_interior_opaque_lower_bound`)**:
   Every rectifiable barrier `B` contained in `unitSquare` satisfies
   `B.length ≥ ENNReal.ofReal (2 + 331 / 10 ^ 5)` (`2 + 3.31 × 10⁻³`),
   improving Dumitrescu–Jiang (2014: `2 + 10⁻⁵`) by `331×` and Kiderlen–Pausinger (2026:
   `2 + 6.3 × 10⁻⁵`) by `52.5×`.

## Proof summary

* **Steinerberger 2-angle identity**: `|cos (θ - π/4)| + |cos (θ - 3π/4)| = √2 * cos (phiSq θ)`.
* **One-line Cauchy–Schwarz Lagrange bound**: for `φ ∈ [0, π/4]`, the trigonometric inequality
  `max 0 (sin (π/4 - φ - κ)) + μ (1 - cos φ) ≥ c_μ cos (π/4 - φ)` splits into two regions:
  on `[0, π/4 - κ]` it is `A cos φ + B sin φ ≤ μ` (closed by `A² + B² ≤ μ²`), and on
  `[π/4 - κ, π/4]` it is strictly increasing so it follows from the left endpoint.
* **4-disk viewing-angle hull `Q_ζ` (`ζ = 0.38`)**: every point outside the intersection of the
  four edge disks sees `unitSquare` in an open missing arc of length `ζ` via 90° rotation symmetry
  and `missing_arc_of_cone_pair`.
* **Corner regions `R_0..R_3`**: the two-disk inequality yields exact diameter `D = √2` and
  crossing gap `2 (t sin κ - v_max cos κ)`, and the final optimization over `(B_out, P_0..P_3)`
  closes globally by completing a single square.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace TruthMines.Results.OpaqueSets

/-! ## Compactness, convexity, and projection width of `unitSquare` -/

lemma isCompact_unitSquare : IsCompact unitSquare := by
  have hclosed : IsClosed unitSquare := by
    have h0 : Continuous (fun p : E2 => |p 0|) :=
      continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun p : E2 => |p 1|) :=
      continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isClosed_le h0 continuous_const).inter (isClosed_le h1 continuous_const)
  have hsub : unitSquare ⊆ Metric.closedBall (0 : E2) 1 := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_sq_eq]
      have h0 : p 0 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_le.mp hp.1]
      have h1 : p 1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_le.mp hp.2]
      linarith
    nlinarith [norm_nonneg p]
  exact (isCompact_closedBall (0 : E2) 1).of_isClosed_subset hclosed hsub

lemma convex_unitSquare : Convex ℝ unitSquare := by
  intro p hp q hq a b ha hb hab
  refine ⟨?_, ?_⟩
  · change |a * p 0 + b * q 0| ≤ 1 / 2
    calc
      |a * p 0 + b * q 0| ≤ |a * p 0| + |b * q 0| := abs_add_le _ _
      _ = a * |p 0| + b * |q 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (1 / 2) + b * (1 / 2) := by nlinarith [hp.1, hq.1]
      _ = 1 / 2 := by linarith
  · change |a * p 1 + b * q 1| ≤ 1 / 2
    calc
      |a * p 1 + b * q 1| ≤ |a * p 1| + |b * q 1| := abs_add_le _ _
      _ = a * |p 1| + b * |q 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (1 / 2) + b * (1 / 2) := by nlinarith [hp.2, hq.2]
      _ = 1 / 2 := by linarith

lemma norm_le_one_of_mem_unitSquare {p : E2} (hp : p ∈ unitSquare) : ‖p‖ ≤ 1 := by
  have hsq : ‖p‖ ^ 2 ≤ 1 := by
    rw [norm_sq_eq]
    have h0 : p 0 ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hp.1]
    have h1 : p 1 ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hp.2]
    linarith
  nlinarith [norm_nonneg p]

lemma proj_image_unitSquare (α : ℝ) :
    proj α '' unitSquare =
      Set.Icc (-((|Real.cos α| + |Real.sin α|) / 2)) ((|Real.cos α| + |Real.sin α|) / 2) := by
  set M := (|Real.cos α| + |Real.sin α|) / 2
  have hM_pos : 0 < M := by
    have hcs := Real.cos_sq_add_sin_sq α
    have h1 : 0 ≤ |Real.cos α| := abs_nonneg _
    have h2 : 0 ≤ |Real.sin α| := abs_nonneg _
    have hsq : (|Real.cos α| + |Real.sin α|) ^ 2 ≥ 1 := by
      have : |Real.cos α| ^ 2 + |Real.sin α| ^ 2 = 1 := by rw [sq_abs, sq_abs]; exact hcs
      nlinarith
    dsimp only [M]; nlinarith
  ext t
  constructor
  · rintro ⟨p, hp, rfl⟩
    have habs : |proj α p| ≤ M := by
      unfold proj
      calc
        |p 0 * Real.cos α + p 1 * Real.sin α|
            ≤ |p 0 * Real.cos α| + |p 1 * Real.sin α| := abs_add_le _ _
        _ = |p 0| * |Real.cos α| + |p 1| * |Real.sin α| := by rw [abs_mul, abs_mul]
        _ ≤ (1 / 2) * |Real.cos α| + (1 / 2) * |Real.sin α| := by
          gcongr
          · exact hp.1
          · exact hp.2
        _ = M := by dsimp [M]; ring
    exact abs_le.mp habs
  · intro ht
    let s₀ : ℝ := if 0 ≤ Real.cos α then 1 else -1
    let s₁ : ℝ := if 0 ≤ Real.sin α then 1 else -1
    have hs₀_abs : |s₀| = 1 := by dsimp [s₀]; split_ifs <;> norm_num
    have hs₁_abs : |s₁| = 1 := by dsimp [s₁]; split_ifs <;> norm_num
    have hs₀_mul : s₀ * Real.cos α = |Real.cos α| := by
      dsimp [s₀]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    have hs₁_mul : s₁ * Real.sin α = |Real.sin α| := by
      dsimp [s₁]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    let p : E2 := mkE2 (t / (2 * M) * s₀) (t / (2 * M) * s₁)
    have ht_abs : |t| ≤ M := abs_le.mpr ht
    have hdiv_le : |t / (2 * M)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * M)]
      rw [div_le_iff₀ (by linarith)]
      linarith
    refine ⟨p, ⟨?_, ?_⟩, ?_⟩
    · simp only [p, mkE2_zero, abs_mul, hs₀_abs, mul_one]; exact hdiv_le
    · simp only [p, mkE2_one, abs_mul, hs₁_abs, mul_one]; exact hdiv_le
    · simp only [proj, p, mkE2_zero, mkE2_one]
      have heq : t / (2 * M) * s₀ * Real.cos α + t / (2 * M) * s₁ * Real.sin α =
          t / (2 * M) * (s₀ * Real.cos α + s₁ * Real.sin α) := by ring
      rw [heq, hs₀_mul, hs₁_mul]
      have h2M : 2 * M = |Real.cos α| + |Real.sin α| := by dsimp [M]; ring
      rw [← h2M, div_mul_cancel₀ t (by linarith)]

lemma volume_proj_unitSquare (α : ℝ) :
    MeasureTheory.volume (proj α '' unitSquare) =
      ENNReal.ofReal (|Real.cos α| + |Real.sin α|) := by
  rw [proj_image_unitSquare, Real.volume_Icc]
  congr 1; ring

lemma lintegral_volume_proj_unitSquare :
    ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (proj α '' unitSquare) =
      ENNReal.ofReal 4 := by
  have heq : (fun α => MeasureTheory.volume (proj α '' unitSquare)) =
      fun α => ENNReal.ofReal |Real.cos (α - 0)| + ENNReal.ofReal |Real.cos (α - Real.pi / 2)| := by
    ext α
    rw [volume_proj_unitSquare, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    simp [Real.cos_sub_pi_div_two]
  rw [heq, lintegral_add_left (by fun_prop), lintegral_abs_cos_sub 0,
    lintegral_abs_cos_sub (Real.pi / 2), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma proj_image_unitSquare_pi_div_four :
    proj (Real.pi / 4) '' unitSquare = Set.Icc (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2) := by
  rw [proj_image_unitSquare, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hpos : 0 ≤ Real.sqrt 2 / 2 := by positivity
  rw [abs_of_nonneg hpos]
  have heq : (Real.sqrt 2 / 2 + Real.sqrt 2 / 2) / 2 = 1 / Real.sqrt 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; linarith
  rw [heq]

lemma proj_image_unitSquare_three_pi_div_four :
    proj (3 * Real.pi / 4) '' unitSquare = Set.Icc (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2) := by
  rw [proj_image_unitSquare]
  have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have h1 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have h1 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h1, Real.sin_pi_sub, Real.sin_pi_div_four]
  rw [hcos, hsin, abs_neg, abs_of_nonneg (by positivity)]
  have heq : (Real.sqrt 2 / 2 + Real.sqrt 2 / 2) / 2 = 1 / Real.sqrt 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; linarith
  rw [heq]

/-! ## Steinerberger 2-angle identity and penalty bound -/

/-- Deviation of line direction `θ` from the nearest axis `{0, π/2}`, lying in `[0, π/4]`. -/
noncomputable def phiSq (θ : ℝ) : ℝ :=
  min (angDistModPi θ 0) (angDistModPi θ (Real.pi / 2))

/-- Axis-alignment penalty `1 - cos (phiSq θ) ≥ 0`. -/
noncomputable def penSq (θ : ℝ) : ℝ :=
  1 - Real.cos (phiSq θ)

lemma angDistModPi_pi_div_two_eq (θ : ℝ) :
    angDistModPi θ (Real.pi / 2) = Real.pi / 2 - angDistModPi θ 0 := by
  set d := angDistModPi θ 0
  have hd0 : 0 ≤ d := angDistModPi_nonneg θ 0
  have hd2 : d ≤ Real.pi / 2 := angDistModPi_le_pi_div_two θ 0
  have h1 : Real.cos (angDistModPi θ (Real.pi / 2)) = Real.cos (Real.pi / 2 - d) := by
    rw [cos_angDistModPi, Real.cos_pi_div_two_sub, sin_angDistModPi, sub_zero,
      Real.cos_sub_pi_div_two]
  exact Real.injOn_cos
    ⟨angDistModPi_nonneg _ _, (angDistModPi_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩
    ⟨by linarith, by linarith [Real.pi_pos]⟩ h1

lemma phiSq_nonneg (θ : ℝ) : 0 ≤ phiSq θ :=
  le_min (angDistModPi_nonneg _ _) (angDistModPi_nonneg _ _)

lemma phiSq_le_pi_div_four (θ : ℝ) : phiSq θ ≤ Real.pi / 4 := by
  unfold phiSq
  rw [angDistModPi_pi_div_two_eq]
  rcases le_total (angDistModPi θ 0) (Real.pi / 4) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

lemma penSq_nonneg (θ : ℝ) : 0 ≤ penSq θ := by
  unfold penSq; linarith [Real.cos_le_one (phiSq θ)]

lemma cos_phiSq_eq_max (θ : ℝ) :
    Real.cos (phiSq θ) = max |Real.cos θ| |Real.sin θ| := by
  unfold phiSq
  rw [angDistModPi_pi_div_two_eq]
  set d := angDistModPi θ 0
  have hd0 : 0 ≤ d := angDistModPi_nonneg θ 0
  have hd2 : d ≤ Real.pi / 2 := angDistModPi_le_pi_div_two θ 0
  have hcd : Real.cos d = |Real.cos θ| := by simpa using cos_angDistModPi θ 0
  have hsd : Real.sin d = |Real.sin θ| := by simpa using sin_angDistModPi θ 0
  rcases le_total d (Real.pi / 2 - d) with h | h
  · rw [min_eq_left h, hcd]
    have hge : Real.cos (Real.pi / 2 - d) ≤ Real.cos d :=
      Real.strictAntiOn_cos.antitoneOn ⟨hd0, by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ h
    rw [Real.cos_pi_div_two_sub, hcd, hsd] at hge
    exact (max_eq_left hge).symm
  · rw [min_eq_right h, Real.cos_pi_div_two_sub, hsd]
    have hge : Real.cos d ≤ Real.cos (Real.pi / 2 - d) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨hd0, by linarith [Real.pi_pos]⟩ h
    rw [Real.cos_pi_div_two_sub, hcd, hsd] at hge
    exact (max_eq_right hge).symm

/-- **Steinerberger 2-Angle Identity for the Square**:
`|cos (θ - π/4)| + |cos (θ - 3π/4)| = √2 * cos (phiSq θ)`. -/
lemma steinerberger_square_identity (θ : ℝ) :
    |Real.cos (Real.pi / 4 - θ)| + |Real.cos (3 * Real.pi / 4 - θ)| =
      Real.sqrt 2 * Real.cos (phiSq θ) := by
  have h1 : Real.cos (Real.pi / 4 - θ) = (Real.cos θ + Real.sin θ) / Real.sqrt 2 := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; rw [hsq]
  have h2 : Real.cos (3 * Real.pi / 4 - θ) = (Real.sin θ - Real.cos θ) / Real.sqrt 2 := by
    rw [Real.cos_sub]
    have hc : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hs : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
    rw [hc, hs]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; rw [hsq]; ring
  have hmax : ∀ a b : ℝ, |a + b| + |b - a| = 2 * max |a| |b| := fun a b => by
    rcases abs_cases (a + b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (b - a) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases a with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases abs_cases b with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    simp only [h1, h2, h3, h4, max_def] <;> split_ifs <;> linarith
  rw [h1, h2, abs_div, abs_div, abs_of_pos (by positivity : 0 < Real.sqrt 2), ← add_div,
    hmax (Real.cos θ) (Real.sin θ), ← cos_phiSq_eq_max]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]; rw [hsq]; ring

/-- Either `angDistModPi θ α₀ = π/4 - phiSq θ` or `angDistModPi θ α₀ = π/4 + phiSq θ`
for both diagonal directions `α₀ ∈ {π/4, 3π/4}`. -/
lemma angDistModPi_diag_eq (θ : ℝ) {α₀ : ℝ} (hα₀ : α₀ = Real.pi / 4 ∨ α₀ = 3 * Real.pi / 4) :
    angDistModPi θ α₀ = Real.pi / 4 - phiSq θ ∨ angDistModPi θ α₀ = Real.pi / 4 + phiSq θ := by
  have hφ0 := phiSq_nonneg θ
  have hφ4 := phiSq_le_pi_div_four θ
  have hsum := steinerberger_square_identity θ
  have hdiff_id : |Real.cos (Real.pi / 4 - θ)| ^ 2 + |Real.cos (3 * Real.pi / 4 - θ)| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]
    have h1 : 3 * Real.pi / 4 - θ = (Real.pi / 4 - θ) + Real.pi / 2 := by ring
    rw [h1, Real.cos_add_pi_div_two, neg_sq]
    exact Real.cos_sq_add_sin_sq _
  set a := |Real.cos (Real.pi / 4 - θ)|
  set b := |Real.cos (3 * Real.pi / 4 - θ)|
  have ha_eq : a = Real.cos (angDistModPi θ (Real.pi / 4)) := by
    rw [cos_angDistModPi, ← Real.cos_neg (θ - Real.pi / 4), neg_sub]
  have hb_eq : b = Real.cos (angDistModPi θ (3 * Real.pi / 4)) := by
    rw [cos_angDistModPi, ← Real.cos_neg (θ - 3 * Real.pi / 4), neg_sub]
  have hc1 : Real.cos (Real.pi / 4 - phiSq θ) + Real.cos (Real.pi / 4 + phiSq θ) =
      Real.sqrt 2 * Real.cos (phiSq θ) := by
    rw [Real.cos_sub, Real.cos_add, Real.cos_pi_div_four]; ring
  have hc2 : Real.cos (Real.pi / 4 - phiSq θ) * Real.cos (Real.pi / 4 + phiSq θ) =
      Real.cos (phiSq θ) ^ 2 - 1 / 2 := by
    rw [Real.cos_sub, Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hcs := Real.sin_sq_add_cos_sq (phiSq θ)
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hprod_ab : a * b = Real.cos (phiSq θ) ^ 2 - 1 / 2 := by
    have hsum_sq : (a + b) ^ 2 = 2 * Real.cos (phiSq θ) ^ 2 := by
      rw [hsum, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [show (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) by ring]
  have hab_prod : (a - Real.cos (Real.pi / 4 - phiSq θ)) * (a - Real.cos (Real.pi / 4 + phiSq θ)) = 0 := by
    have h1 : (a - Real.cos (Real.pi / 4 - phiSq θ)) * (a - Real.cos (Real.pi / 4 + phiSq θ)) =
        a ^ 2 - (Real.cos (Real.pi / 4 - phiSq θ) + Real.cos (Real.pi / 4 + phiSq θ)) * a +
        Real.cos (Real.pi / 4 - phiSq θ) * Real.cos (Real.pi / 4 + phiSq θ) := by ring
    rw [h1, hc1, hc2, ← hsum, ← hprod_ab]
    ring
  have hcos_mem_m : Real.pi / 4 - phiSq θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hcos_mem_p : Real.pi / 4 + phiSq θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith [Real.pi_pos]⟩
  rcases mul_eq_zero.mp hab_prod with h1 | h2
  · have ha1 : a = Real.cos (Real.pi / 4 - phiSq θ) := sub_eq_zero.mp h1
    have hb1 : b = Real.cos (Real.pi / 4 + phiSq θ) := by linarith
    rcases hα₀ with rfl | rfl
    · left
      exact Real.injOn_cos ⟨angDistModPi_nonneg _ _, (angDistModPi_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩
        hcos_mem_m (ha_eq.symm.trans ha1)
    · right
      exact Real.injOn_cos ⟨angDistModPi_nonneg _ _, (angDistModPi_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩
        hcos_mem_p (hb_eq.symm.trans hb1)
  · have ha2 : a = Real.cos (Real.pi / 4 + phiSq θ) := sub_eq_zero.mp h2
    have hb2 : b = Real.cos (Real.pi / 4 - phiSq θ) := by linarith
    rcases hα₀ with rfl | rfl
    · right
      exact Real.injOn_cos ⟨angDistModPi_nonneg _ _, (angDistModPi_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩
        hcos_mem_p (ha_eq.symm.trans ha2)
    · left
      exact Real.injOn_cos ⟨angDistModPi_nonneg _ _, (angDistModPi_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩
        hcos_mem_m (hb_eq.symm.trans hb2)

/-- Penalty budget from `AlmostOpaque unitSquare F η`:
`sumWeight penSq F ≤ totalLen F - 2 + √2 * η`. -/
lemma sumWeight_penSq_le {F : List Seg} {η : ℝ} (hop : AlmostOpaque unitSquare F η) (hη : 0 ≤ η) :
    sumWeight penSq F ≤ totalLen F - 2 + Real.sqrt 2 * η := by
  have hcov_dir : ∀ α : ℝ, proj α '' unitSquare = Set.Icc (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2) →
      Real.sqrt 2 - η ≤ (F.map fun s => s.projLen α).sum := fun α hα => by
    have h1 := strip_cover_of_almostOpaque (K := unitSquare) (F := F) (F_reg := F) (F_out := [])
      (F_rest := []) (u := -(1 / Real.sqrt 2)) (v := 1 / Real.sqrt 2) hop hη
      (by linarith [show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity])
      (by rw [hα]) (by simp [unionProj]) (by simp)
    simp only [totalLen, List.map_nil, List.sum_nil, add_zero] at h1
    have h2 : 1 / Real.sqrt 2 - -(1 / Real.sqrt 2) = Real.sqrt 2 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hne]; rw [hsq]; ring
    linarith
  have h1 := hcov_dir (Real.pi / 4) proj_image_unitSquare_pi_div_four
  have h2 := hcov_dir (3 * Real.pi / 4) proj_image_unitSquare_three_pi_div_four
  have hsum_proj_all : ∀ L : List Seg, (L.map fun s => s.projLen (Real.pi / 4)).sum +
      (L.map fun s => s.projLen (3 * Real.pi / 4)).sum =
      Real.sqrt 2 * sumWeight (fun θ => Real.cos (phiSq θ)) L := fun L => by
    induction L with
    | nil => simp [sumWeight]
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons, sumWeight] at ih ⊢
      rw [s.projLen_eq, s.projLen_eq]
      have hid := congrArg (s.len * ·) (steinerberger_square_identity s.angle)
      linarith
  have hpen_eq_all : ∀ L : List Seg,
      sumWeight penSq L = totalLen L - sumWeight (fun θ => Real.cos (phiSq θ)) L := fun L => by
    induction L with
    | nil => simp [sumWeight, totalLen]
    | cons s tl ih =>
      simp only [sumWeight, totalLen, List.map_cons, List.sum_cons, penSq] at ih ⊢
      linarith
  have hsum_proj := hsum_proj_all F
  have hpen_eq := hpen_eq_all F
  have hsq2_pos : 0 < Real.sqrt 2 := by positivity
  have hcos_ge : 2 - Real.sqrt 2 * η ≤ sumWeight (fun θ => Real.cos (phiSq θ)) F := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  linarith

/-! ## One-line Cauchy–Schwarz 1D trigonometric Lagrange inequality -/

/-- General Cauchy–Schwarz + monotonicity certificate for the 1D square Lagrange inequality:
for `κ ∈ (0, π/4)`, `μ > 0`, `c > 0`, if
1. `A² + B² ≤ μ²` where `A = μ + c / √2 - sin (π/4 - κ)` and `B = c / √2 + cos (π/4 - κ)`,
2. `c * cos κ ≤ μ * (1 - cos (π/4 - κ))`, and
3. `c * sin κ ≤ μ * sin (π/4 - κ)`,
then for every `θ : ℝ` and `α₀ ∈ {π/4, 3π/4}`:
`c * |cos (α₀ - θ)| ≤ max 0 (sin (angDistModPi θ α₀ - κ)) + μ * penSq θ`. -/
lemma square_trig_lagrange {κ μ c : ℝ} (hκ0 : 0 ≤ κ) (hκ4 : κ ≤ Real.pi / 4)
    (hμ : 0 ≤ μ) (hc : 0 ≤ c)
    (hCS : (μ + c / Real.sqrt 2 - Real.sin (Real.pi / 4 - κ)) ^ 2 +
      (c / Real.sqrt 2 + Real.cos (Real.pi / 4 - κ)) ^ 2 ≤ μ ^ 2)
    (hend : c * Real.cos κ ≤ μ * (1 - Real.cos (Real.pi / 4 - κ)))
    (hder : c * Real.sin κ ≤ μ * Real.sin (Real.pi / 4 - κ))
    (θ : ℝ) {α₀ : ℝ} (hα₀ : α₀ = Real.pi / 4 ∨ α₀ = 3 * Real.pi / 4) :
    c * |Real.cos (α₀ - θ)| ≤ max 0 (Real.sin (angDistModPi θ α₀ - κ)) + μ * penSq θ := by
  set φ := phiSq θ
  have hφ0 : 0 ≤ φ := phiSq_nonneg θ
  have hφ4 : φ ≤ Real.pi / 4 := phiSq_le_pi_div_four θ
  -- First prove the tighter φ-bound for the worst case angDistModPi = π/4 - φ
  have hcore : c * Real.cos (Real.pi / 4 - φ) ≤
      max 0 (Real.sin (Real.pi / 4 - φ - κ)) + μ * (1 - Real.cos φ) := by
    by_cases hφ_le : φ ≤ Real.pi / 4 - κ
    · refine le_trans ?_ (add_le_add_left (le_max_right 0 _) _)
      -- Expand sin (π/4 - φ - κ) and cos (π/4 - φ) into cos φ and sin φ
      have h1 : Real.sin (Real.pi / 4 - φ - κ) =
          Real.sin (Real.pi / 4 - κ) * Real.cos φ - Real.cos (Real.pi / 4 - κ) * Real.sin φ := by
        rw [show Real.pi / 4 - φ - κ = (Real.pi / 4 - κ) - φ by ring, Real.sin_sub]
      have h2 : Real.cos (Real.pi / 4 - φ) = (Real.cos φ + Real.sin φ) / Real.sqrt 2 := by
        rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hne : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [hne]; rw [hsq]
      set A := μ + c / Real.sqrt 2 - Real.sin (Real.pi / 4 - κ)
      set B := c / Real.sqrt 2 + Real.cos (Real.pi / 4 - κ)
      have hCS_phi : A * Real.cos φ + B * Real.sin φ ≤ μ := by
        have hsq_id : (A * Real.cos φ + B * Real.sin φ) ^ 2 + (A * Real.sin φ - B * Real.cos φ) ^ 2 =
            A ^ 2 + B ^ 2 := by
          have hcs := Real.sin_sq_add_cos_sq φ
          nlinarith
        nlinarith [sq_nonneg (A * Real.sin φ - B * Real.cos φ)]
      rw [h1, h2]
      dsimp only [A, B] at hCS_phi
      have hrearr : c * ((Real.cos φ + Real.sin φ) / Real.sqrt 2) =
          (c / Real.sqrt 2) * Real.cos φ + (c / Real.sqrt 2) * Real.sin φ := by ring
      linarith
    · push Not at hφ_le
      refine le_trans ?_ (add_le_add_left (le_max_left 0 _) _)
      rw [zero_add]
      -- On [π/4 - κ, π/4], g(x) := μ(1 - cos x) - c cos(π/4 - x) has g'(x) ≥ 0
      let g : ℝ → ℝ := fun x => μ * (1 - Real.cos x) - c * Real.cos (Real.pi / 4 - x)
      let g' : ℝ → ℝ := fun x => μ * Real.sin x - c * Real.sin (Real.pi / 4 - x)
      have hderiv : ∀ x, HasDerivAt g (g' x) x := fun x => by
        have h1 : HasDerivAt (fun t => μ * (1 - Real.cos t)) (μ * (0 - (-Real.sin x))) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).const_mul μ
        have h2 : HasDerivAt (fun t => Real.pi / 4 - t) (0 - 1) x :=
          (hasDerivAt_const x (Real.pi / 4)).sub (hasDerivAt_id x)
        have h3 : HasDerivAt (fun t => c * Real.cos (Real.pi / 4 - t))
            (c * (-Real.sin (Real.pi / 4 - x) * (0 - 1))) x :=
          ((Real.hasDerivAt_cos (Real.pi / 4 - x)).comp x h2).const_mul c
        exact (h1.sub h3).congr_deriv (by dsimp only [g']; ring)
      have hmono : MonotoneOn g (Set.Icc (Real.pi / 4 - κ) (Real.pi / 4)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
          (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        rw [(hderiv t).deriv]
        have htI := interior_subset ht
        have hsin1 : Real.sin (Real.pi / 4 - κ) ≤ Real.sin t :=
          Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos, htI.1], by linarith [Real.pi_pos, htI.2]⟩ htI.1
        have hsin2 : Real.sin (Real.pi / 4 - t) ≤ Real.sin κ :=
          Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos, htI.2], by linarith [Real.pi_pos, htI.1]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [htI.1])
        dsimp only [g']
        nlinarith
      have hge := hmono ⟨le_rfl, by linarith⟩ ⟨hφ_le.le, hφ4⟩ hφ_le.le
      have hg0 : 0 ≤ g (Real.pi / 4 - κ) := by
        dsimp only [g]
        have heq : Real.pi / 4 - (Real.pi / 4 - κ) = κ := by ring
        rw [heq]; linarith
      dsimp only [g] at hge
      linarith
  have hcos_abs : |Real.cos (α₀ - θ)| = Real.cos (angDistModPi θ α₀) := by
    rw [cos_angDistModPi, ← Real.cos_neg (θ - α₀), neg_sub]
  rw [hcos_abs, penSq]
  rcases angDistModPi_diag_eq θ hα₀ with hcase | hcase
  · rw [hcase]; exact hcore
  · rw [hcase]
    have hcos_le : Real.cos (Real.pi / 4 + φ) ≤ Real.cos (Real.pi / 4 - φ) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
    have hsin_le : Real.sin (Real.pi / 4 - φ - κ) ≤ Real.sin (Real.pi / 4 + φ - κ) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have hmax_le : max 0 (Real.sin (Real.pi / 4 - φ - κ)) ≤
        max 0 (Real.sin (Real.pi / 4 + φ - κ)) := max_le_max_left 0 hsin_le
    nlinarith

/-! ## Viewing-angle hull `Q_ζ` via 4 edge disks and 90° rotation symmetry -/

/-- Counterclockwise 90° rotation in `E2`. -/
noncomputable def rot90 (p : E2) : E2 :=
  mkE2 (-p 1) (p 0)

lemma rot90_mem_unitSquare {p : E2} (hp : p ∈ unitSquare) : rot90 p ∈ unitSquare := by
  refine ⟨?_, ?_⟩
  · simpa [rot90, abs_neg] using hp.2
  · simpa [rot90] using hp.1

lemma proj_rot90 (α : ℝ) (p : E2) : proj (α + Real.pi / 2) (rot90 p) = proj α p := by
  simp only [proj, rot90, mkE2_zero, mkE2_one, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

lemma missing_arc_rot90 {p : E2} {ζ : ℝ}
    (h : ∃ α₀ : ℝ, ∀ α ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2),
      proj α (rot90 p) ∉ proj α '' unitSquare) :
    ∃ α₀ : ℝ, ∀ α ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2),
      proj α p ∉ proj α '' unitSquare := by
  obtain ⟨α₀, hα₀⟩ := h
  refine ⟨α₀ - Real.pi / 2, fun α hα ⟨q, hq, hqeq⟩ => ?_⟩
  have hα' : α + Real.pi / 2 ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2) :=
    ⟨by linarith [hα.1], by linarith [hα.2]⟩
  refine hα₀ (α + Real.pi / 2) hα' ⟨rot90 q, rot90_mem_unitSquare hq, ?_⟩
  rw [proj_rot90, proj_rot90, hqeq]

/-- Top-strip viewing angle: if `|p 0| ≤ 1/2`, `p 1 > 1/2`, and `p` lies strictly outside the
top edge disk of radius `1 / (2 sin ζ)` centered at `(0, (1 - cot ζ) / 2)`, then `p` has a
missing arc of length `ζ`. -/
private lemma missing_arc_top_strip {p : E2} {ζ : ℝ} (hζ0 : 0 < ζ) (hζ4 : ζ < Real.pi / 4)
    (hx : |p 0| ≤ 1 / 2) (hy : 1 / 2 < p 1)
    (hout : 1 / (2 * Real.sin ζ) < dist p (mkE2 0 ((1 - Real.cos ζ / Real.sin ζ) / 2))) :
    ∃ α₀ : ℝ, ∀ α ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2),
      proj α p ∉ proj α '' unitSquare := by
  have hsin_pos : 0 < Real.sin ζ := Real.sin_pos_of_pos_of_lt_pi hζ0 (by linarith [Real.pi_pos])
  set c := (1 - Real.cos ζ / Real.sin ζ) / 2
  set r := 1 / (2 * Real.sin ζ)
  have hr_pos : 0 < r := by positivity
  have hdist_sq : r ^ 2 < dist p (mkE2 0 c) ^ 2 := by nlinarith
  rw [dist_sq_eq, mkE2_zero, mkE2_one, sub_zero] at hdist_sq
  let u₁ : E2 := mkE2 (-(1 / 2) - p 0) (1 / 2 - p 1)
  let u₂ : E2 := mkE2 (1 / 2 - p 0) (1 / 2 - p 1)
  have hdet : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = p 1 - 1 / 2 := by
    simp only [u₁, u₂, mkE2_zero, mkE2_one]; ring
  have hinner : inner ℝ u₁ u₂ = p 0 ^ 2 - 1 / 4 + (p 1 - 1 / 2) ^ 2 := by
    rw [inner_eq]; simp only [u₁, u₂, mkE2_zero, mkE2_one]; ring
  have hang : 0 < inner ℝ u₁ u₂ * Real.sin ζ + (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * Real.cos ζ := by
    rw [hinner, hdet]
    have hident : (p 0 ^ 2 - 1 / 4 + (p 1 - 1 / 2) ^ 2) * Real.sin ζ + (p 1 - 1 / 2) * Real.cos ζ =
        Real.sin ζ * (p 0 ^ 2 + (p 1 - c) ^ 2 - r ^ 2) := by
      have hcs := Real.sin_sq_add_cos_sq ζ
      dsimp only [c, r]
      field_simp [hsin_pos.ne']
      nlinarith
    rw [hident]
    exact mul_pos hsin_pos (by linarith)
  refine missing_arc_of_cone_pair hζ0 (by linarith [Real.pi_pos]) (by rw [hdet]; linarith) hang ?_
  intro q hq
  have hden : 0 < p 1 - 1 / 2 := by linarith
  let c₁ := ((1 / 2 - q 0) * (p 1 - 1 / 2) + (1 / 2 - p 0) * (1 / 2 - q 1)) / (p 1 - 1 / 2)
  let c₂ := ((q 0 + 1 / 2) * (p 1 - 1 / 2) + (p 0 + 1 / 2) * (1 / 2 - q 1)) / (p 1 - 1 / 2)
  have hx' := abs_le.mp hx
  have hq0 := abs_le.mp hq.1
  have hq1 := abs_le.mp hq.2
  refine ⟨c₁, c₂, div_nonneg (by nlinarith) hden.le, div_nonneg (by nlinarith) hden.le, ?_, ?_⟩
  · have hsum : c₁ + c₂ = (p 1 - q 1) / (p 1 - 1 / 2) := by
      dsimp only [c₁, c₂]; field_simp [hden.ne']; ring
    rw [hsum]; exact div_pos (by linarith) hden
  · ext i; fin_cases i
    · change (q - p) 0 = (c₁ • u₁ + c₂ • u₂) 0
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₁, u₂, mkE2_zero]
      apply mul_right_cancel₀ hden.ne'
      have hc1 : c₁ * (p 1 - 1 / 2) = (1 / 2 - q 0) * (p 1 - 1 / 2) + (1 / 2 - p 0) * (1 / 2 - q 1) :=
        div_mul_cancel₀ _ hden.ne'
      have hc2 : c₂ * (p 1 - 1 / 2) = (q 0 + 1 / 2) * (p 1 - 1 / 2) + (p 0 + 1 / 2) * (1 / 2 - q 1) :=
        div_mul_cancel₀ _ hden.ne'
      have hexp : (c₁ * (-(1 / 2) - p 0) + c₂ * (1 / 2 - p 0)) * (p 1 - 1 / 2) =
          (c₁ * (p 1 - 1 / 2)) * (-(1 / 2) - p 0) + (c₂ * (p 1 - 1 / 2)) * (1 / 2 - p 0) := by ring
      rw [hexp, hc1, hc2]; ring
    · change (q - p) 1 = (c₁ • u₁ + c₂ • u₂) 1
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₁, u₂, mkE2_one]
      apply mul_right_cancel₀ hden.ne'
      have hc1 : c₁ * (p 1 - 1 / 2) = (1 / 2 - q 0) * (p 1 - 1 / 2) + (1 / 2 - p 0) * (1 / 2 - q 1) :=
        div_mul_cancel₀ _ hden.ne'
      have hc2 : c₂ * (p 1 - 1 / 2) = (q 0 + 1 / 2) * (p 1 - 1 / 2) + (p 0 + 1 / 2) * (1 / 2 - q 1) :=
        div_mul_cancel₀ _ hden.ne'
      have hexp : (c₁ * (1 / 2 - p 1) + c₂ * (1 / 2 - p 1)) * (p 1 - 1 / 2) =
          (c₁ * (p 1 - 1 / 2)) * (1 / 2 - p 1) + (c₂ * (p 1 - 1 / 2)) * (1 / 2 - p 1) := by ring
      rw [hexp, hc1, hc2]; ring

/-- Top-right quadrant viewing angle: every `p` with `p 0 > 1/2` and `p 1 > 1/2` sees `unitSquare`
within `< π/2`, hence has a missing arc of length `ζ` for any `ζ ∈ (0, π/2)`. -/
private lemma missing_arc_top_right {p : E2} {ζ : ℝ} (hζ0 : 0 < ζ) (hζ2 : ζ < Real.pi / 2)
    (hx : 1 / 2 < p 0) (hy : 1 / 2 < p 1) :
    ∃ α₀ : ℝ, ∀ α ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2),
      proj α p ∉ proj α '' unitSquare := by
  have hsin_pos : 0 < Real.sin ζ := Real.sin_pos_of_pos_of_lt_pi hζ0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos ζ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hζ2⟩
  let u₁ : E2 := mkE2 (-(1 / 2) - p 0) (1 / 2 - p 1)
  let u₂ : E2 := mkE2 (1 / 2 - p 0) (-(1 / 2) - p 1)
  have hdet : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = p 0 + p 1 := by
    simp only [u₁, u₂, mkE2_zero, mkE2_one]; ring
  have hinner : inner ℝ u₁ u₂ = p 0 ^ 2 + p 1 ^ 2 - 1 / 2 := by
    rw [inner_eq]; simp only [u₁, u₂, mkE2_zero, mkE2_one]; ring
  have hdet_pos : 0 < u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 := by rw [hdet]; linarith
  have hinner_pos : 0 < inner ℝ u₁ u₂ := by rw [hinner]; nlinarith
  refine missing_arc_of_cone_pair hζ0 (by linarith [Real.pi_pos]) hdet_pos
    (add_pos (mul_pos hinner_pos hsin_pos) (mul_pos hdet_pos hcos_pos)) ?_
  intro q hq
  have hden : 0 < p 0 + p 1 := by linarith
  let c₁ := ((1 / 2 - q 0) * (p 1 + 1 / 2) + (q 1 + 1 / 2) * (p 0 - 1 / 2)) / (p 0 + p 1)
  let c₂ := ((1 / 2 - q 1) * (p 0 + 1 / 2) + (q 0 + 1 / 2) * (p 1 - 1 / 2)) / (p 0 + p 1)
  have hq0 := abs_le.mp hq.1
  have hq1 := abs_le.mp hq.2
  refine ⟨c₁, c₂, div_nonneg (by nlinarith) hden.le, div_nonneg (by nlinarith) hden.le, ?_, ?_⟩
  · have hsum : c₁ + c₂ = ((p 0 - q 0) + (p 1 - q 1)) / (p 0 + p 1) := by
      dsimp only [c₁, c₂]; field_simp [hden.ne']; ring
    rw [hsum]; exact div_pos (by linarith) hden
  · ext i; fin_cases i
    · change (q - p) 0 = (c₁ • u₁ + c₂ • u₂) 0
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₁, u₂, mkE2_zero]
      dsimp only [c₁, c₂]; field_simp [hden.ne']; ring
    · change (q - p) 1 = (c₁ • u₁ + c₂ • u₂) 1
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₁, u₂, mkE2_one]
      dsimp only [c₁, c₂]; field_simp [hden.ne']; ring

/-- The four edge disks defining `Q_ζ` for `unitSquare`. -/
noncomputable def squareDisks (ζ : ℝ) : List (E2 × ℝ) :=
  let c := (1 - Real.cos ζ / Real.sin ζ) / 2
  let r := 1 / (2 * Real.sin ζ)
  [(mkE2 0 c, r), (mkE2 0 (-c), r), (mkE2 c 0, r), (mkE2 (-c) 0, r)]

private lemma square_strip_max_disk {x y c r : ℝ} (hc : c < 0) (hx : |x| ≤ 1 / 2) (hy : 1 / 2 < y)
    (hout : r ^ 2 < x ^ 2 + (y - c) ^ 2 ∨ r ^ 2 < x ^ 2 + (y + c) ^ 2 ∨
      r ^ 2 < (x - c) ^ 2 + y ^ 2 ∨ r ^ 2 < (x + c) ^ 2 + y ^ 2) :
    r ^ 2 < x ^ 2 + (y - c) ^ 2 := by
  have hx' := abs_le.mp hx
  have h1 : x ^ 2 + (y + c) ^ 2 ≤ x ^ 2 + (y - c) ^ 2 := by
    have hd : x ^ 2 + (y - c) ^ 2 - (x ^ 2 + (y + c) ^ 2) = (-4 * c) * y := by ring
    have hm := mul_nonneg (by linarith : 0 ≤ -4 * c) (by linarith : 0 ≤ y)
    linarith
  have h2 : (x - c) ^ 2 + y ^ 2 ≤ x ^ 2 + (y - c) ^ 2 := by
    have hd : x ^ 2 + (y - c) ^ 2 - ((x - c) ^ 2 + y ^ 2) = (-2 * c) * (y - x) := by ring
    have hm := mul_nonneg (by linarith : 0 ≤ -2 * c) (by linarith [hx'.2] : 0 ≤ y - x)
    linarith
  have h3 : (x + c) ^ 2 + y ^ 2 ≤ x ^ 2 + (y - c) ^ 2 := by
    have hd : x ^ 2 + (y - c) ^ 2 - ((x + c) ^ 2 + y ^ 2) = (-2 * c) * (y + x) := by ring
    have hm := mul_nonneg (by linarith : 0 ≤ -2 * c) (by linarith [hx'.1] : 0 ≤ y + x)
    linarith
  rcases hout with h | h | h | h <;> linarith

private lemma lt_dist_of_sq_lt {p q : E2} {r : ℝ} (hr : 0 < r) (hsq : r ^ 2 < dist p q ^ 2) :
    r < dist p q := by
  by_contra hle; push Not at hle
  have := mul_le_mul hle hle dist_nonneg hr.le
  linarith [sq (dist p q), sq r]

/-- Any point `p` strictly outside at least one disk of `squareDisks ζ` (with `0 < ζ < π/4`)
admits an open missing arc of length `ζ` avoiding `unitSquare`. -/
lemma missing_arc_outside_squareDisks {p : E2} {ζ : ℝ} (hζ0 : 0 < ζ) (hζ4 : ζ < Real.pi / 4)
    (hout : ∃ d ∈ squareDisks ζ, d.2 < dist p d.1) :
    ∃ α₀ : ℝ, ∀ α ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2),
      proj α p ∉ proj α '' unitSquare := by
  have hsin_pos : 0 < Real.sin ζ := Real.sin_pos_of_pos_of_lt_pi hζ0 (by linarith [Real.pi_pos])
  have hsin_lt_cos : Real.sin ζ < Real.cos ζ := by
    have h1 : Real.sin ζ < Real.sin (Real.pi / 4) :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hζ4
    have h2 : Real.cos (Real.pi / 4) < Real.cos ζ :=
      Real.strictAntiOn_cos ⟨hζ0.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hζ4
    rw [Real.sin_pi_div_four] at h1
    rw [Real.cos_pi_div_four] at h2
    linarith
  set c := (1 - Real.cos ζ / Real.sin ζ) / 2
  set r := 1 / (2 * Real.sin ζ)
  have hc_neg : c < 0 := by
    dsimp only [c]
    have : 1 < Real.cos ζ / Real.sin ζ := (one_lt_div hsin_pos).mpr hsin_lt_cos
    linarith
  have hr_pos : 0 < r := by positivity
  -- Extract which disk is violated
  have hout_sq : r ^ 2 < p 0 ^ 2 + (p 1 - c) ^ 2 ∨ r ^ 2 < p 0 ^ 2 + (p 1 + c) ^ 2 ∨
      r ^ 2 < (p 0 - c) ^ 2 + p 1 ^ 2 ∨ r ^ 2 < (p 0 + c) ^ 2 + p 1 ^ 2 := by
    obtain ⟨d, hd, hlt⟩ := hout
    simp only [squareDisks, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · left; have hsq : r ^ 2 < dist p (mkE2 0 c) ^ 2 := by nlinarith
      rw [dist_sq_eq, mkE2_zero, mkE2_one, sub_zero] at hsq; exact hsq
    · right; left; have hsq : r ^ 2 < dist p (mkE2 0 (-c)) ^ 2 := by nlinarith
      rw [dist_sq_eq, mkE2_zero, mkE2_one, sub_zero, sub_neg_eq_add] at hsq; exact hsq
    · right; right; left; have hsq : r ^ 2 < dist p (mkE2 c 0) ^ 2 := by nlinarith
      rw [dist_sq_eq, mkE2_zero, mkE2_one, sub_zero] at hsq; exact hsq
    · right; right; right; have hsq : r ^ 2 < dist p (mkE2 (-c) 0) ^ 2 := by nlinarith
      rw [dist_sq_eq, mkE2_zero, mkE2_one, sub_zero, sub_neg_eq_add] at hsq; exact hsq
  -- Any point in unitSquare lies in all 4 disks, so p ∉ unitSquare
  have hnot_in : ¬ (|p 0| ≤ 1 / 2 ∧ |p 1| ≤ 1 / 2) := by
    rintro ⟨hx, hy⟩
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    have hr_id : r ^ 2 = 1 / 4 + (1 / 2 - c) ^ 2 := by
      have hcs := Real.sin_sq_add_cos_sq ζ
      dsimp only [c, r]; field_simp [hsin_pos.ne']; nlinarith
    have hp0_sq : p 0 ^ 2 ≤ 1 / 4 := by
      have : p 0 ^ 2 - 1 / 4 = (p 0 - 1 / 2) * (p 0 + 1 / 2) := by ring
      nlinarith [hx'.1, hx'.2]
    have hp1_sq : p 1 ^ 2 ≤ 1 / 4 := by
      have : p 1 ^ 2 - 1 / 4 = (p 1 - 1 / 2) * (p 1 + 1 / 2) := by ring
      nlinarith [hy'.1, hy'.2]
    have h1 : p 0 ^ 2 + (p 1 - c) ^ 2 ≤ r ^ 2 := by
      rw [hr_id]
      have hd : (p 1 - c) ^ 2 - (1 / 2 - c) ^ 2 = (p 1 - 1 / 2) * (p 1 + 1 / 2 - 2 * c) := by ring
      have hle : (p 1 - c) ^ 2 ≤ (1 / 2 - c) ^ 2 := by
        have := mul_nonpos_of_nonpos_of_nonneg (by linarith [hy'.2] : p 1 - 1 / 2 ≤ 0)
          (by linarith [hy'.1, hc_neg] : 0 ≤ p 1 + 1 / 2 - 2 * c)
        linarith
      linarith
    have h2 : p 0 ^ 2 + (p 1 + c) ^ 2 ≤ r ^ 2 := by
      rw [hr_id]
      have hd : (p 1 + c) ^ 2 - (1 / 2 - c) ^ 2 = (p 1 + 1 / 2) * (p 1 - 1 / 2 + 2 * c) := by ring
      have hle : (p 1 + c) ^ 2 ≤ (1 / 2 - c) ^ 2 := by
        have := mul_nonpos_of_nonneg_of_nonpos (by linarith [hy'.1] : 0 ≤ p 1 + 1 / 2)
          (by linarith [hy'.2, hc_neg] : p 1 - 1 / 2 + 2 * c ≤ 0)
        linarith
      linarith
    have h3 : (p 0 - c) ^ 2 + p 1 ^ 2 ≤ r ^ 2 := by
      rw [hr_id]
      have hd : (p 0 - c) ^ 2 - (1 / 2 - c) ^ 2 = (p 0 - 1 / 2) * (p 0 + 1 / 2 - 2 * c) := by ring
      have hle : (p 0 - c) ^ 2 ≤ (1 / 2 - c) ^ 2 := by
        have := mul_nonpos_of_nonpos_of_nonneg (by linarith [hx'.2] : p 0 - 1 / 2 ≤ 0)
          (by linarith [hx'.1, hc_neg] : 0 ≤ p 0 + 1 / 2 - 2 * c)
        linarith
      linarith
    have h4 : (p 0 + c) ^ 2 + p 1 ^ 2 ≤ r ^ 2 := by
      rw [hr_id]
      have hd : (p 0 + c) ^ 2 - (1 / 2 - c) ^ 2 = (p 0 + 1 / 2) * (p 0 - 1 / 2 + 2 * c) := by ring
      have hle : (p 0 + c) ^ 2 ≤ (1 / 2 - c) ^ 2 := by
        have := mul_nonpos_of_nonneg_of_nonpos (by linarith [hx'.1] : 0 ≤ p 0 + 1 / 2)
          (by linarith [hx'.2, hc_neg] : p 0 - 1 / 2 + 2 * c ≤ 0)
        linarith
      linarith
    rcases hout_sq with h | h | h | h <;> linarith
  -- Case split on the 8 exterior regions around [-1/2, 1/2]²
  by_cases hx_hi : 1 / 2 < p 0
  · by_cases hy_hi : 1 / 2 < p 1
    · exact missing_arc_top_right hζ0 (by linarith [Real.pi_pos]) hx_hi hy_hi
    · by_cases hy_lo : p 1 < -(1 / 2)
      · exact missing_arc_rot90 (missing_arc_top_right hζ0 (by linarith [Real.pi_pos])
          (by simp [rot90]; linarith) (by simp [rot90]; linarith))
      · have htop_out : r ^ 2 < (-p 1) ^ 2 + (p 0 - c) ^ 2 := by
          have hout' : r ^ 2 < (-p 1) ^ 2 + (p 0 - c) ^ 2 ∨ r ^ 2 < (-p 1) ^ 2 + (p 0 + c) ^ 2 ∨
              r ^ 2 < (-p 1 - c) ^ 2 + p 0 ^ 2 ∨ r ^ 2 < (-p 1 + c) ^ 2 + p 0 ^ 2 := by
            rcases hout_sq with h | h | h | h
            · right; right; right; linarith [show (-p 1 + c) ^ 2 + p 0 ^ 2 = p 0 ^ 2 + (p 1 - c) ^ 2 by ring]
            · right; right; left; linarith [show (-p 1 - c) ^ 2 + p 0 ^ 2 = p 0 ^ 2 + (p 1 + c) ^ 2 by ring]
            · left; linarith [show (-p 1) ^ 2 + (p 0 - c) ^ 2 = (p 0 - c) ^ 2 + p 1 ^ 2 by ring]
            · right; left; linarith [show (-p 1) ^ 2 + (p 0 + c) ^ 2 = (p 0 + c) ^ 2 + p 1 ^ 2 by ring]
          exact square_strip_max_disk hc_neg (by rw [abs_neg]; exact abs_le.mpr ⟨by linarith, by linarith⟩) hx_hi hout'
        refine missing_arc_rot90 (missing_arc_top_strip hζ0 hζ4 ?_ (by simp [rot90]; linarith) ?_)
        · simp only [rot90, mkE2_zero, abs_neg]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · refine lt_dist_of_sq_lt hr_pos ?_
          rw [dist_sq_eq]; simp only [rot90, mkE2_zero, mkE2_one, sub_zero]; exact htop_out
  · by_cases hx_lo : p 0 < -(1 / 2)
    · by_cases hy_hi : 1 / 2 < p 1
      · refine missing_arc_rot90 (missing_arc_rot90 (missing_arc_rot90
          (missing_arc_top_right hζ0 (by linarith [Real.pi_pos])
            (by simp [rot90]; linarith) (by simp [rot90]; linarith))))
      · by_cases hy_lo : p 1 < -(1 / 2)
        · refine missing_arc_rot90 (missing_arc_rot90
            (missing_arc_top_right hζ0 (by linarith [Real.pi_pos])
              (by simp [rot90]; linarith) (by simp [rot90]; linarith)))
        · have htop_out : r ^ 2 < p 1 ^ 2 + (-p 0 - c) ^ 2 := by
            have hout' : r ^ 2 < p 1 ^ 2 + (-p 0 - c) ^ 2 ∨ r ^ 2 < p 1 ^ 2 + (-p 0 + c) ^ 2 ∨
                r ^ 2 < (p 1 - c) ^ 2 + (-p 0) ^ 2 ∨ r ^ 2 < (p 1 + c) ^ 2 + (-p 0) ^ 2 := by
              rcases hout_sq with h | h | h | h
              · right; right; left; linarith [show (p 1 - c) ^ 2 + (-p 0) ^ 2 = p 0 ^ 2 + (p 1 - c) ^ 2 by ring]
              · right; right; right; linarith [show (p 1 + c) ^ 2 + (-p 0) ^ 2 = p 0 ^ 2 + (p 1 + c) ^ 2 by ring]
              · right; left; linarith [show p 1 ^ 2 + (-p 0 + c) ^ 2 = (p 0 - c) ^ 2 + p 1 ^ 2 by ring]
              · left; linarith [show p 1 ^ 2 + (-p 0 - c) ^ 2 = (p 0 + c) ^ 2 + p 1 ^ 2 by ring]
            exact square_strip_max_disk hc_neg (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith) hout'
          refine missing_arc_rot90 (missing_arc_rot90 (missing_arc_rot90
            (missing_arc_top_strip hζ0 hζ4 ?_ (by simp [rot90]; linarith) ?_)))
          · simp only [rot90, mkE2_zero, mkE2_one, neg_neg]; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · refine lt_dist_of_sq_lt hr_pos ?_
            rw [dist_sq_eq]; simp only [rot90, mkE2_zero, mkE2_one, neg_neg, sub_zero]; exact htop_out
    · have hx_abs : |p 0| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      by_cases hy_hi : 1 / 2 < p 1
      · have htop_out := square_strip_max_disk hc_neg hx_abs hy_hi hout_sq
        refine missing_arc_top_strip hζ0 hζ4 hx_abs hy_hi (lt_dist_of_sq_lt hr_pos ?_)
        rw [dist_sq_eq, mkE2_zero, mkE2_one, sub_zero]; exact htop_out
      · have hy_lo : p 1 < -(1 / 2) := by
          by_contra hge; push Not at hge
          exact hnot_in ⟨hx_abs, abs_le.mpr ⟨hge, not_lt.mp hy_hi⟩⟩
        have htop_out : r ^ 2 < (-p 0) ^ 2 + (-p 1 - c) ^ 2 := by
          have hout' : r ^ 2 < (-p 0) ^ 2 + (-p 1 - c) ^ 2 ∨ r ^ 2 < (-p 0) ^ 2 + (-p 1 + c) ^ 2 ∨
              r ^ 2 < (-p 0 - c) ^ 2 + (-p 1) ^ 2 ∨ r ^ 2 < (-p 0 + c) ^ 2 + (-p 1) ^ 2 := by
            rcases hout_sq with h | h | h | h
            · right; left; linarith [show (-p 0) ^ 2 + (-p 1 + c) ^ 2 = p 0 ^ 2 + (p 1 - c) ^ 2 by ring]
            · left; linarith [show (-p 0) ^ 2 + (-p 1 - c) ^ 2 = p 0 ^ 2 + (p 1 + c) ^ 2 by ring]
            · right; right; right; linarith [show (-p 0 + c) ^ 2 + (-p 1) ^ 2 = (p 0 - c) ^ 2 + p 1 ^ 2 by ring]
            · right; right; left; linarith [show (-p 0 - c) ^ 2 + (-p 1) ^ 2 = (p 0 + c) ^ 2 + p 1 ^ 2 by ring]
          exact square_strip_max_disk hc_neg (by rw [abs_neg]; exact hx_abs) (by linarith) hout'
        refine missing_arc_rot90 (missing_arc_rot90
          (missing_arc_top_strip hζ0 hζ4 ?_ (by simp [rot90]; linarith) ?_))
        · simp only [rot90, mkE2_zero, mkE2_one, abs_neg]; exact hx_abs
        · refine lt_dist_of_sq_lt hr_pos ?_
          rw [dist_sq_eq]; simp only [rot90, mkE2_zero, mkE2_one, sub_zero]; exact htop_out

/-! ## Rotated diagonal coordinates and corner-region geometry -/

lemma proj_pi_div_four_eq (p : E2) : proj (Real.pi / 4) p = (p 0 + p 1) / Real.sqrt 2 := by
  simp only [proj, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]; rw [hsq]

lemma proj_three_pi_div_four_eq (p : E2) :
    proj (3 * Real.pi / 4) p = (p 1 - p 0) / Real.sqrt 2 := by
  have hc : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hs : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
  simp only [proj, hc, hs]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]; rw [hsq]; ring

lemma proj_three_pi_div_four_sub (κ : ℝ) (p : E2) :
    proj (3 * Real.pi / 4 - κ) p =
      proj (Real.pi / 4) p * Real.sin κ + proj (3 * Real.pi / 4) p * Real.cos κ := by
  rw [proj_pi_div_four_eq, proj_three_pi_div_four_eq]
  simp only [proj, Real.cos_sub, Real.sin_sub]
  have hc : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hs : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
  rw [hc, hs]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]; rw [hsq]; ring

lemma proj_three_pi_div_four_add (κ : ℝ) (p : E2) :
    proj (3 * Real.pi / 4 + κ) p =
      -proj (Real.pi / 4) p * Real.sin κ + proj (3 * Real.pi / 4) p * Real.cos κ := by
  have := proj_three_pi_div_four_sub (-κ) p
  rw [sub_neg_eq_add, Real.sin_neg, Real.cos_neg] at this
  linarith

lemma proj_pi_div_four_sub (κ : ℝ) (p : E2) :
    proj (Real.pi / 4 - κ) p =
      proj (Real.pi / 4) p * Real.cos κ - proj (3 * Real.pi / 4) p * Real.sin κ := by
  rw [proj_pi_div_four_eq, proj_three_pi_div_four_eq]
  simp only [proj, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]; rw [hsq]; ring

lemma proj_pi_div_four_add (κ : ℝ) (p : E2) :
    proj (Real.pi / 4 + κ) p =
      proj (Real.pi / 4) p * Real.cos κ + proj (3 * Real.pi / 4) p * Real.sin κ := by
  have := proj_pi_div_four_sub (-κ) p
  rw [sub_neg_eq_add, Real.sin_neg, Real.cos_neg] at this
  linarith

/-- Key algebraic identity for any point inside all 4 disks of `squareDisks ζ`:
in diagonal coordinates `(u, v) = (proj (π/4) p, proj (3π/4) p)`,
`u² + v² + ((cot ζ - 1) / √2) * (|u| + |v|) ≤ cot ζ / 2`. -/
lemma diag_quad_of_mem_squareDisks {p : E2} {ζ : ℝ} (hζ0 : 0 < ζ) (hζ4 : ζ < Real.pi / 4)
    (hin : ∀ d ∈ squareDisks ζ, dist p d.1 ≤ d.2) :
    let u := proj (Real.pi / 4) p
    let v := proj (3 * Real.pi / 4) p
    u ^ 2 + v ^ 2 + ((Real.cos ζ / Real.sin ζ - 1) / Real.sqrt 2) * (|u| + |v|) ≤
      (Real.cos ζ / Real.sin ζ) / 2 := by
  have hsin_pos : 0 < Real.sin ζ := Real.sin_pos_of_pos_of_lt_pi hζ0 (by linarith [Real.pi_pos])
  set c := (1 - Real.cos ζ / Real.sin ζ) / 2
  set r := 1 / (2 * Real.sin ζ)
  set u := proj (Real.pi / 4) p
  set v := proj (3 * Real.pi / 4) p
  have huv_sq : u ^ 2 + v ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    dsimp only [u, v]; rw [proj_pi_div_four_eq, proj_three_pi_div_four_eq]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; nlinarith
  have hpx : p 0 = (u - v) / Real.sqrt 2 := by
    dsimp only [u, v]; rw [proj_pi_div_four_eq, proj_three_pi_div_four_eq]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; rw [hsq]; ring
  have hpy : p 1 = (u + v) / Real.sqrt 2 := by
    dsimp only [u, v]; rw [proj_pi_div_four_eq, proj_three_pi_div_four_eq]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; rw [hsq]; ring
  have hrc : r ^ 2 - c ^ 2 = (Real.cos ζ / Real.sin ζ) / 2 := by
    have hcs := Real.sin_sq_add_cos_sq ζ
    dsimp only [c, r]; field_simp [hsin_pos.ne']; nlinarith
  have hdisk_sq : ∀ x₀ y₀ : ℝ, (mkE2 x₀ y₀, r) ∈ squareDisks ζ →
      (p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2 ≤ r ^ 2 := fun x₀ y₀ hm => by
    have h := hin _ hm
    have hsq : dist p (mkE2 x₀ y₀) ^ 2 ≤ r ^ 2 := by nlinarith [dist_nonneg (x := p) (y := mkE2 x₀ y₀)]
    rw [dist_sq_eq, mkE2_zero, mkE2_one] at hsq; exact hsq
  have htop := hdisk_sq 0 c (by simp [squareDisks, c, r])
  have hbot := hdisk_sq 0 (-c) (by simp [squareDisks, c, r])
  have hright := hdisk_sq c 0 (by simp [squareDisks, c, r])
  have hleft := hdisk_sq (-c) 0 (by simp [squareDisks, c, r])
  have hb_eq : -2 * c = Real.cos ζ / Real.sin ζ - 1 := by dsimp only [c]; ring
  have h1 : u ^ 2 + v ^ 2 + ((Real.cos ζ / Real.sin ζ - 1) / Real.sqrt 2) * (u + v) ≤
      (Real.cos ζ / Real.sin ζ) / 2 := by
    have hexp : p 0 ^ 2 + (p 1 - c) ^ 2 - c ^ 2 = (p 0 ^ 2 + p 1 ^ 2) + (-2 * c) * p 1 := by ring
    have heq : p 0 ^ 2 + (p 1 - c) ^ 2 - c ^ 2 =
        u ^ 2 + v ^ 2 + ((Real.cos ζ / Real.sin ζ - 1) / Real.sqrt 2) * (u + v) := by
      rw [hexp, ← huv_sq, hpy, hb_eq]; ring
    linarith [htop, hrc]
  have h2 : u ^ 2 + v ^ 2 + ((Real.cos ζ / Real.sin ζ - 1) / Real.sqrt 2) * (-(u + v)) ≤
      (Real.cos ζ / Real.sin ζ) / 2 := by
    have hexp : p 0 ^ 2 + (p 1 - -c) ^ 2 - c ^ 2 = (p 0 ^ 2 + p 1 ^ 2) - (-2 * c) * p 1 := by ring
    have heq : p 0 ^ 2 + (p 1 - -c) ^ 2 - c ^ 2 =
        u ^ 2 + v ^ 2 + ((Real.cos ζ / Real.sin ζ - 1) / Real.sqrt 2) * (-(u + v)) := by
      rw [hexp, ← huv_sq, hpy, hb_eq]; ring
    linarith [hbot, hrc]
  have h3 : u ^ 2 + v ^ 2 + ((Real.cos ζ / Real.sin ζ - 1) / Real.sqrt 2) * (u - v) ≤
      (Real.cos ζ / Real.sin ζ) / 2 := by
    have hexp : (p 0 - c) ^ 2 + p 1 ^ 2 - c ^ 2 = (p 0 ^ 2 + p 1 ^ 2) + (-2 * c) * p 0 := by ring
    have heq : (p 0 - c) ^ 2 + p 1 ^ 2 - c ^ 2 =
        u ^ 2 + v ^ 2 + ((Real.cos ζ / Real.sin ζ - 1) / Real.sqrt 2) * (u - v) := by
      rw [hexp, ← huv_sq, hpx, hb_eq]; ring
    linarith [hright, hrc]
  have h4 : u ^ 2 + v ^ 2 + ((Real.cos ζ / Real.sin ζ - 1) / Real.sqrt 2) * (-(u - v)) ≤
      (Real.cos ζ / Real.sin ζ) / 2 := by
    have hexp : (p 0 - -c) ^ 2 + p 1 ^ 2 - c ^ 2 = (p 0 ^ 2 + p 1 ^ 2) - (-2 * c) * p 0 := by ring
    have heq : (p 0 - -c) ^ 2 + p 1 ^ 2 - c ^ 2 =
        u ^ 2 + v ^ 2 + ((Real.cos ζ / Real.sin ζ - 1) / Real.sqrt 2) * (-(u - v)) := by
      rw [hexp, ← huv_sq, hpx, hb_eq]; ring
    linarith [hleft, hrc]
  change u ^ 2 + v ^ 2 + ((Real.cos ζ / Real.sin ζ - 1) / Real.sqrt 2) * (|u| + |v|) ≤
    (Real.cos ζ / Real.sin ζ) / 2
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv]; exact h1
  · rw [abs_of_nonneg hu, abs_of_nonpos hv]; simpa [sub_eq_add_neg] using h3
  · rw [abs_of_nonpos hu, abs_of_nonneg hv]; convert h4 using 2; ring
  · rw [abs_of_nonpos hu, abs_of_nonpos hv]; convert h2 using 2; ring

/-- **Two-line exact diameter bound for `Q_ζ`**: every `p` inside all 4 edge disks satisfies
`‖p‖ ≤ 1 / √2` (so any two points in `Q_ζ` satisfy `dist p q ≤ √2`). -/
lemma norm_le_inv_sqrt_two_of_mem_squareDisks {p : E2} {ζ : ℝ} (hζ0 : 0 < ζ) (hζ4 : ζ < Real.pi / 4)
    (hin : ∀ d ∈ squareDisks ζ, dist p d.1 ≤ d.2) :
    ‖p‖ ≤ 1 / Real.sqrt 2 := by
  have hsin_pos : 0 < Real.sin ζ := Real.sin_pos_of_pos_of_lt_pi hζ0 (by linarith [Real.pi_pos])
  have hsin_lt_cos : Real.sin ζ < Real.cos ζ := by
    have h1 : Real.sin ζ < Real.sin (Real.pi / 4) :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hζ4
    have h2 : Real.cos (Real.pi / 4) < Real.cos ζ :=
      Real.strictAntiOn_cos ⟨hζ0.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hζ4
    rw [Real.sin_pi_div_four] at h1; rw [Real.cos_pi_div_four] at h2; linarith
  have hcot_gt1 : 1 < Real.cos ζ / Real.sin ζ := (one_lt_div hsin_pos).mpr hsin_lt_cos
  have hq := diag_quad_of_mem_squareDisks hζ0 hζ4 hin
  set u := proj (Real.pi / 4) p
  set v := proj (3 * Real.pi / 4) p
  have huv_sq : u ^ 2 + v ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq_eq]; dsimp only [u, v]; rw [proj_pi_div_four_eq, proj_three_pi_div_four_eq]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; nlinarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := by positivity
  have hnorm_sq : ‖p‖ ^ 2 ≤ 1 / 2 := by
    rw [← huv_sq]
    rcases le_total (|u| + |v|) (1 / Real.sqrt 2) with hle | hge
    · have h1 : u ^ 2 + v ^ 2 ≤ (|u| + |v|) ^ 2 := by
        rw [← sq_abs u, ← sq_abs v]; nlinarith [abs_nonneg u, abs_nonneg v]
      have h2 : (|u| + |v|) ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by nlinarith [abs_nonneg u, abs_nonneg v]
      have h3 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by field_simp [hne2]; linarith
      linarith
    · have hb_nn : 0 ≤ (Real.cos ζ / Real.sin ζ - 1) / Real.sqrt 2 :=
        div_nonneg (by linarith) (by positivity)
      have hmul : ((Real.cos ζ / Real.sin ζ - 1) / Real.sqrt 2) * (1 / Real.sqrt 2) ≤
          ((Real.cos ζ / Real.sin ζ - 1) / Real.sqrt 2) * (|u| + |v|) :=
        mul_le_mul_of_nonneg_left hge hb_nn
      have hcalc : ((Real.cos ζ / Real.sin ζ - 1) / Real.sqrt 2) * (1 / Real.sqrt 2) =
          (Real.cos ζ / Real.sin ζ) / 2 - 1 / 2 := by
        field_simp [hne2]; rw [hsq2]
      linarith
  have htarget : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by field_simp [hne2]; rw [hsq2]
  have hinv_nn : 0 ≤ 1 / Real.sqrt 2 := by positivity
  nlinarith [norm_nonneg p]

/-! ## Unified almost-opaque square lower-bound core -/

private lemma sum_lintegral_projLen_eq_sumWeight {I : Set ℝ} (hI : I ⊆ Set.Icc (0 : ℝ) Real.pi)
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

/-- Decomposes `F_in` into four disjoint diagonal-corner lists `(F0, F2, F1, F3)` plus remainder
`Frest`, proving region containment, weight additivity, projection union, and strip-cover lower
bounds for all four corners. -/
private lemma square_four_region_decomp {F F_in F_out : List Seg}
    {η t v_max R_in : ℝ}
    (hop : AlmostOpaque unitSquare F η) (hη : 0 ≤ η)
    (ht0 : 0 < t) (ht_lt : t < 1 / Real.sqrt 2) (hv_lt : v_max < t)
    (hcov : ∀ α, unionProj F α ⊆ unionProj F_in α ∪ unionProj F_out α)
    (hFin_norm : ∀ s ∈ F_in, ∀ p ∈ s.toSet, ‖p‖ ≤ R_in)
    (hFin_v1 : ∀ s ∈ F_in, ∀ p ∈ s.toSet, t ≤ |proj (Real.pi / 4) p| → |proj (3 * Real.pi / 4) p| ≤ v_max)
    (hFin_v2 : ∀ s ∈ F_in, ∀ p ∈ s.toSet, t ≤ |proj (3 * Real.pi / 4) p| → |proj (Real.pi / 4) p| ≤ v_max) :
    ∃ F0 F2 F1 F3 Frest : List Seg,
      (∀ s ∈ F0, s.toSet ⊆ {p | ‖p‖ ≤ R_in ∧ t ≤ proj (Real.pi / 4) p ∧ |proj (3 * Real.pi / 4) p| ≤ v_max}) ∧
      (∀ s ∈ F2, s.toSet ⊆ {p | ‖p‖ ≤ R_in ∧ proj (Real.pi / 4) p ≤ -t ∧ |proj (3 * Real.pi / 4) p| ≤ v_max}) ∧
      (∀ s ∈ F1, s.toSet ⊆ {p | ‖p‖ ≤ R_in ∧ t ≤ proj (3 * Real.pi / 4) p ∧ |proj (Real.pi / 4) p| ≤ v_max}) ∧
      (∀ s ∈ F3, s.toSet ⊆ {p | ‖p‖ ≤ R_in ∧ proj (3 * Real.pi / 4) p ≤ -t ∧ |proj (Real.pi / 4) p| ≤ v_max}) ∧
      (∀ w : ℝ → ℝ, sumWeight w F0 + sumWeight w F2 + sumWeight w F1 +
        sumWeight w F3 + sumWeight w Frest = sumWeight w F_in) ∧
      (∀ α : ℝ, unionProj F_in α =
        unionProj F0 α ∪ unionProj F2 α ∪ unionProj F1 α ∪ unionProj F3 α ∪ unionProj Frest α) ∧
      (1 / Real.sqrt 2 - t - η - totalLen F_out ≤ (F0.map fun s => s.projLen (Real.pi / 4)).sum) ∧
      (1 / Real.sqrt 2 - t - η - totalLen F_out ≤ (F2.map fun s => s.projLen (Real.pi / 4)).sum) ∧
      (1 / Real.sqrt 2 - t - η - totalLen F_out ≤ (F1.map fun s => s.projLen (3 * Real.pi / 4)).sum) ∧
      (1 / Real.sqrt 2 - t - η - totalLen F_out ≤ (F3.map fun s => s.projLen (3 * Real.pi / 4)).sum) := by
  rcases hsp0 : splitListHalfPlane (dirVec (Real.pi / 4)) t F_in with ⟨Fa, F0⟩
  rcases hsp2 : splitListHalfPlane (-dirVec (Real.pi / 4)) t Fa with ⟨Fb, F2⟩
  rcases hsp1 : splitListHalfPlane (dirVec (3 * Real.pi / 4)) t Fb with ⟨Fc, F1⟩
  rcases hsp3 : splitListHalfPlane (-dirVec (3 * Real.pi / 4)) t Fc with ⟨Frest, F3⟩
  have hs0 := splitListHalfPlane_spec (dirVec (Real.pi / 4)) t F_in; rw [hsp0] at hs0
  have hs2 := splitListHalfPlane_spec (-dirVec (Real.pi / 4)) t Fa; rw [hsp2] at hs2
  have hs1 := splitListHalfPlane_spec (dirVec (3 * Real.pi / 4)) t Fb; rw [hsp1] at hs1
  have hs3 := splitListHalfPlane_spec (-dirVec (3 * Real.pi / 4)) t Fc; rw [hsp3] at hs3
  have hsub_Fa : ∀ s ∈ Fa, ∃ s₀ ∈ F_in, s.toSet ⊆ s₀.toSet := fun s hs => (hs0.2.2.1 s hs).1
  have hsub_F0 : ∀ s ∈ F0, ∃ s₀ ∈ F_in, s.toSet ⊆ s₀.toSet := fun s hs => (hs0.2.2.2 s hs).1
  have hsub_Fb : ∀ s ∈ Fb, ∃ s₀ ∈ F_in, s.toSet ⊆ s₀.toSet := fun s hs => by
    obtain ⟨sa, hsa, h1⟩ := (hs2.2.2.1 s hs).1; obtain ⟨s0, hs0', h2⟩ := hsub_Fa sa hsa
    exact ⟨s0, hs0', h1.trans h2⟩
  have hsub_F2 : ∀ s ∈ F2, ∃ s₀ ∈ F_in, s.toSet ⊆ s₀.toSet := fun s hs => by
    obtain ⟨sa, hsa, h1⟩ := (hs2.2.2.2 s hs).1; obtain ⟨s0, hs0', h2⟩ := hsub_Fa sa hsa
    exact ⟨s0, hs0', h1.trans h2⟩
  have hsub_Fc : ∀ s ∈ Fc, ∃ s₀ ∈ F_in, s.toSet ⊆ s₀.toSet := fun s hs => by
    obtain ⟨sb, hsb, h1⟩ := (hs1.2.2.1 s hs).1; obtain ⟨s0, hs0', h2⟩ := hsub_Fb sb hsb
    exact ⟨s0, hs0', h1.trans h2⟩
  have hsub_F1 : ∀ s ∈ F1, ∃ s₀ ∈ F_in, s.toSet ⊆ s₀.toSet := fun s hs => by
    obtain ⟨sb, hsb, h1⟩ := (hs1.2.2.2 s hs).1; obtain ⟨s0, hs0', h2⟩ := hsub_Fb sb hsb
    exact ⟨s0, hs0', h1.trans h2⟩
  have hsub_F3 : ∀ s ∈ F3, ∃ s₀ ∈ F_in, s.toSet ⊆ s₀.toSet := fun s hs => by
    obtain ⟨sc, hsc, h1⟩ := (hs3.2.2.2 s hs).1; obtain ⟨s0, hs0', h2⟩ := hsub_Fc sc hsc
    exact ⟨s0, hs0', h1.trans h2⟩
  have hF0_R : ∀ s ∈ F0, s.toSet ⊆ {p | ‖p‖ ≤ R_in ∧ t ≤ proj (Real.pi / 4) p ∧ |proj (3 * Real.pi / 4) p| ≤ v_max} :=
    fun s hs p hp => by
      obtain ⟨s0, hs0', hsub⟩ := hsub_F0 s hs
      have hu : t ≤ proj (Real.pi / 4) p := by rw [proj_eq_inner]; exact (hs0.2.2.2 s hs).2.1 p hp
      exact ⟨hFin_norm s0 hs0' p (hsub hp), hu,
        hFin_v1 s0 hs0' p (hsub hp) (by rw [abs_of_nonneg (by linarith)]; exact hu)⟩
  have hF2_R : ∀ s ∈ F2, s.toSet ⊆ {p | ‖p‖ ≤ R_in ∧ proj (Real.pi / 4) p ≤ -t ∧ |proj (3 * Real.pi / 4) p| ≤ v_max} :=
    fun s hs p hp => by
      obtain ⟨s0, hs0', hsub⟩ := hsub_F2 s hs
      have hu : proj (Real.pi / 4) p ≤ -t := by
        have h1 := (hs2.2.2.2 s hs).2.1 p hp
        rw [inner_neg_right, ← proj_eq_inner] at h1; linarith
      exact ⟨hFin_norm s0 hs0' p (hsub hp), hu,
        hFin_v1 s0 hs0' p (hsub hp) (by rw [abs_of_nonpos (by linarith)]; linarith)⟩
  have hF1_R : ∀ s ∈ F1, s.toSet ⊆ {p | ‖p‖ ≤ R_in ∧ t ≤ proj (3 * Real.pi / 4) p ∧ |proj (Real.pi / 4) p| ≤ v_max} :=
    fun s hs p hp => by
      obtain ⟨s0, hs0', hsub⟩ := hsub_F1 s hs
      have hv : t ≤ proj (3 * Real.pi / 4) p := by rw [proj_eq_inner]; exact (hs1.2.2.2 s hs).2.1 p hp
      exact ⟨hFin_norm s0 hs0' p (hsub hp), hv,
        hFin_v2 s0 hs0' p (hsub hp) (by rw [abs_of_nonneg (by linarith)]; exact hv)⟩
  have hF3_R : ∀ s ∈ F3, s.toSet ⊆ {p | ‖p‖ ≤ R_in ∧ proj (3 * Real.pi / 4) p ≤ -t ∧ |proj (Real.pi / 4) p| ≤ v_max} :=
    fun s hs p hp => by
      obtain ⟨s0, hs0', hsub⟩ := hsub_F3 s hs
      have hv : proj (3 * Real.pi / 4) p ≤ -t := by
        have h1 := (hs3.2.2.2 s hs).2.1 p hp
        rw [inner_neg_right, ← proj_eq_inner] at h1; linarith
      exact ⟨hFin_norm s0 hs0' p (hsub hp), hv,
        hFin_v2 s0 hs0' p (hsub hp) (by rw [abs_of_nonpos (by linarith)]; linarith)⟩
  have hw5 : ∀ w : ℝ → ℝ, sumWeight w F0 + sumWeight w F2 + sumWeight w F1 +
      sumWeight w F3 + sumWeight w Frest = sumWeight w F_in := fun w => by
    linarith [hs0.1 w, hs2.1 w, hs1.1 w, hs3.1 w]
  have hcov5 : ∀ α : ℝ, unionProj F_in α =
      unionProj F0 α ∪ unionProj F2 α ∪ unionProj F1 α ∪ unionProj F3 α ∪ unionProj Frest α := fun α => by
    have h0 := hs0.2.1 α; have h2 := hs2.2.1 α; have h1 := hs1.2.1 α; have h3 := hs3.2.1 α
    rw [← h0, ← h2, ← h1, ← h3]
    ext x; simp only [Set.mem_union]; tauto
  have hdisj_of_le : ∀ {s : Seg} {α₀ u v : ℝ}, (∀ p ∈ s.toSet, proj α₀ p ≤ u) →
      Disjoint (s.projInterval α₀) (Set.Ioo u v) := fun hle => by
    rw [Set.disjoint_left]; intro x hx1 hx2
    rw [← Seg.proj_image_toSet] at hx1
    obtain ⟨p, hp, rfl⟩ := hx1; linarith [hle p hp, hx2.1]
  have hdisj_of_ge : ∀ {s : Seg} {α₀ u v : ℝ}, (∀ p ∈ s.toSet, v ≤ proj α₀ p) →
      Disjoint (s.projInterval α₀) (Set.Ioo u v) := fun hge => by
    rw [Set.disjoint_left]; intro x hx1 hx2
    rw [← Seg.proj_image_toSet] at hx1
    obtain ⟨p, hp, rfl⟩ := hx1; linarith [hge p hp, hx2.2]
  have hFa_ub : ∀ s ∈ F2 ++ F1 ++ F3 ++ Frest, ∀ p ∈ s.toSet, proj (Real.pi / 4) p ≤ t := fun s hs p hp => by
    have hmem : ∃ sa ∈ Fa, s.toSet ⊆ sa.toSet := by
      simp only [List.mem_append] at hs
      rcases hs with ((h | h) | h) | h
      · exact (hs2.2.2.2 s h).1
      · obtain ⟨sb, hsb, h1⟩ := (hs1.2.2.2 s h).1; obtain ⟨sa, hsa, h2⟩ := (hs2.2.2.1 sb hsb).1
        exact ⟨sa, hsa, h1.trans h2⟩
      · obtain ⟨sc, hsc, h1⟩ := (hs3.2.2.2 s h).1; obtain ⟨sb, hsb, h2⟩ := (hs1.2.2.1 sc hsc).1
        obtain ⟨sa, hsa, h3⟩ := (hs2.2.2.1 sb hsb).1; exact ⟨sa, hsa, h1.trans (h2.trans h3)⟩
      · obtain ⟨sc, hsc, h1⟩ := (hs3.2.2.1 s h).1; obtain ⟨sb, hsb, h2⟩ := (hs1.2.2.1 sc hsc).1
        obtain ⟨sa, hsa, h3⟩ := (hs2.2.2.1 sb hsb).1; exact ⟨sa, hsa, h1.trans (h2.trans h3)⟩
    obtain ⟨sa, hsa, hsub⟩ := hmem
    rw [proj_eq_inner]; exact (hs0.2.2.1 sa hsa).2 p (hsub hp)
  have hFb_lb : ∀ s ∈ F1 ++ F3 ++ Frest, ∀ p ∈ s.toSet, -t ≤ proj (Real.pi / 4) p := fun s hs p hp => by
    have hmem : ∃ sb ∈ Fb, s.toSet ⊆ sb.toSet := by
      simp only [List.mem_append] at hs
      rcases hs with (h | h) | h
      · exact (hs1.2.2.2 s h).1
      · obtain ⟨sc, hsc, h1⟩ := (hs3.2.2.2 s h).1; obtain ⟨sb, hsb, h2⟩ := (hs1.2.2.1 sc hsc).1
        exact ⟨sb, hsb, h1.trans h2⟩
      · obtain ⟨sc, hsc, h1⟩ := (hs3.2.2.1 s h).1; obtain ⟨sb, hsb, h2⟩ := (hs1.2.2.1 sc hsc).1
        exact ⟨sb, hsb, h1.trans h2⟩
    obtain ⟨sb, hsb, hsub⟩ := hmem
    have h1 := (hs2.2.2.1 sb hsb).2 p (hsub hp)
    rw [inner_neg_right, ← proj_eq_inner] at h1; linarith
  have hcov_F0 : 1 / Real.sqrt 2 - t - η - totalLen F_out ≤ (F0.map fun s => s.projLen (Real.pi / 4)).sum := by
    have := strip_cover_of_almostOpaque (K := unitSquare) (F := F) (F_reg := F0) (F_out := F_out)
      (F_rest := F2 ++ F1 ++ F3 ++ Frest) (u := t) (v := 1 / Real.sqrt 2) hop hη ht_lt.le
      (by rw [proj_image_unitSquare_pi_div_four]; intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
      (fun x hx => by
        rcases hcov _ hx with hin | hout'
        · rw [hcov5] at hin; simp only [unionProj_append, Set.mem_union] at hin ⊢; tauto
        · exact Or.inl (Or.inr hout'))
      (fun s hs => hdisj_of_le (hFa_ub s hs))
    linarith
  have hcov_F2 : 1 / Real.sqrt 2 - t - η - totalLen F_out ≤ (F2.map fun s => s.projLen (Real.pi / 4)).sum := by
    have := strip_cover_of_almostOpaque (K := unitSquare) (F := F) (F_reg := F2) (F_out := F_out)
      (F_rest := F0 ++ F1 ++ F3 ++ Frest) (u := -(1 / Real.sqrt 2)) (v := -t) hop hη (by linarith)
      (by rw [proj_image_unitSquare_pi_div_four]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
      (fun x hx => by
        rcases hcov _ hx with hin | hout'
        · rw [hcov5] at hin; simp only [unionProj_append, Set.mem_union] at hin ⊢; tauto
        · exact Or.inl (Or.inr hout'))
      (fun s hs => hdisj_of_ge fun p hp => by
        simp only [List.mem_append] at hs
        rcases hs with ((h | h) | h) | h
        · linarith [(hF0_R s h hp).2.1]
        · exact hFb_lb s (by simp [h]) p hp
        · exact hFb_lb s (by simp [h]) p hp
        · exact hFb_lb s (by simp [h]) p hp)
    linarith
  have hcov_F1 : 1 / Real.sqrt 2 - t - η - totalLen F_out ≤ (F1.map fun s => s.projLen (3 * Real.pi / 4)).sum := by
    have := strip_cover_of_almostOpaque (K := unitSquare) (F := F) (F_reg := F1) (F_out := F_out)
      (F_rest := F0 ++ F2 ++ F3 ++ Frest) (u := t) (v := 1 / Real.sqrt 2) hop hη ht_lt.le
      (by rw [proj_image_unitSquare_three_pi_div_four]; intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
      (fun x hx => by
        rcases hcov _ hx with hin | hout'
        · rw [hcov5] at hin; simp only [unionProj_append, Set.mem_union] at hin ⊢; tauto
        · exact Or.inl (Or.inr hout'))
      (fun s hs => hdisj_of_le fun p hp => by
        simp only [List.mem_append] at hs
        rcases hs with ((h | h) | h) | h
        · linarith [(abs_le.mp (hF0_R s h hp).2.2).2]
        · linarith [(abs_le.mp (hF2_R s h hp).2.2).2]
        · obtain ⟨sc, hsc, hsub⟩ := (hs3.2.2.2 s h).1
          rw [proj_eq_inner]; exact (hs1.2.2.1 sc hsc).2 p (hsub hp)
        · obtain ⟨sc, hsc, hsub⟩ := (hs3.2.2.1 s h).1
          rw [proj_eq_inner]; exact (hs1.2.2.1 sc hsc).2 p (hsub hp))
    linarith
  have hcov_F3 : 1 / Real.sqrt 2 - t - η - totalLen F_out ≤ (F3.map fun s => s.projLen (3 * Real.pi / 4)).sum := by
    have := strip_cover_of_almostOpaque (K := unitSquare) (F := F) (F_reg := F3) (F_out := F_out)
      (F_rest := F0 ++ F2 ++ F1 ++ Frest) (u := -(1 / Real.sqrt 2)) (v := -t) hop hη (by linarith)
      (by rw [proj_image_unitSquare_three_pi_div_four]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
      (fun x hx => by
        rcases hcov _ hx with hin | hout'
        · rw [hcov5] at hin; simp only [unionProj_append, Set.mem_union] at hin ⊢; tauto
        · exact Or.inl (Or.inr hout'))
      (fun s hs => hdisj_of_ge fun p hp => by
        simp only [List.mem_append] at hs
        rcases hs with ((h | h) | h) | h
        · linarith [(abs_le.mp (hF0_R s h hp).2.2).1]
        · linarith [(abs_le.mp (hF2_R s h hp).2.2).1]
        · linarith [(hF1_R s h hp).2.1]
        · have h1 := (hs3.2.2.1 s h).2 p hp
          rw [inner_neg_right, ← proj_eq_inner] at h1; linarith)
    linarith
  exact ⟨F0, F2, F1, F3, Frest, hF0_R, hF2_R, hF1_R, hF3_R, hw5, hcov5,
    hcov_F0, hcov_F2, hcov_F1, hcov_F3⟩

private lemma square_diag_crossing1 {F2 F0 : List Seg} {t κ v_max R_in gap : ℝ}
    (hκ0 : 0 ≤ κ) (hκ4 : κ < Real.pi / 4) (hR_pos : 0 < R_in)
    (hgap_eq : gap = 2 * (t * Real.sin κ - v_max * Real.cos κ)) (hgap_nn : 0 ≤ gap)
    (hF2_R : ∀ s ∈ F2, s.toSet ⊆ {p | ‖p‖ ≤ R_in ∧ proj (Real.pi / 4) p ≤ -t ∧ |proj (3 * Real.pi / 4) p| ≤ v_max})
    (hF0_R : ∀ s ∈ F0, s.toSet ⊆ {p | ‖p‖ ≤ R_in ∧ t ≤ proj (Real.pi / 4) p ∧ |proj (3 * Real.pi / 4) p| ≤ v_max}) :
    let w1 : Seg → ℝ := fun s => s.len * max 0 (Real.sin (angDistModPi s.angle (Real.pi / 4) - κ))
    (∫⁻ α in Set.Icc (3 * Real.pi / 4 - κ) (3 * Real.pi / 4 + κ),
        MeasureTheory.volume (unionProj F2 α ∪ unionProj F0 α)) +
      ENNReal.ofReal (min (F2.map w1).sum gap * min (F0.map w1).sum gap / (2 * R_in)) ≤
    (F2.map fun s => ∫⁻ α in Set.Icc (3 * Real.pi / 4 - κ) (3 * Real.pi / 4 + κ), ENNReal.ofReal (s.projLen α)).sum +
    (F0.map fun s => ∫⁻ α in Set.Icc (3 * Real.pi / 4 - κ) (3 * Real.pi / 4 + κ), ENNReal.ofReal (s.projLen α)).sum := by
  intro w1
  exact asymmetric_weighted_crossing_of_dist (F_A := F2) (F_B := F0)
    (w_A := w1) (w_B := w1) (α_L := 3 * Real.pi / 4 - κ) (α_R := 3 * Real.pi / 4 + κ)
    (gap := gap) (D := 2 * R_in) (by linarith) hgap_nn (by linarith) hF2_R hF0_R
    (fun s _ => ⟨mul_nonneg s.len_nonneg (le_max_left _ _), fun α hα => by
      rw [s.projLen_eq]
      refine mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) ?_) s.len_nonneg
      exact abs_cos_ge_sin_angDistModPi_sub
        (by rw [show Real.pi / 4 + Real.pi / 2 = 3 * Real.pi / 4 by ring]; exact abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩)
        hκ0 (by linarith [Real.pi_pos])⟩)
    (fun s _ => ⟨mul_nonneg s.len_nonneg (le_max_left _ _), fun α hα => by
      rw [s.projLen_eq]
      refine mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) ?_) s.len_nonneg
      exact abs_cos_ge_sin_angDistModPi_sub
        (by rw [show Real.pi / 4 + Real.pi / 2 = 3 * Real.pi / 4 by ring]; exact abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩)
        hκ0 (by linarith [Real.pi_pos])⟩)
    (fun p hp q hq => by
      rw [proj_three_pi_div_four_sub, proj_three_pi_div_four_sub, hgap_eq]
      have hsk : 0 ≤ Real.sin κ := Real.sin_nonneg_of_nonneg_of_le_pi hκ0 (by linarith [Real.pi_pos])
      have hck : 0 ≤ Real.cos κ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      nlinarith [hp.2.1, (abs_le.mp hp.2.2).2, hq.2.1, (abs_le.mp hq.2.2).1])
    (fun p hp q hq => by
      rw [proj_three_pi_div_four_add, proj_three_pi_div_four_add, hgap_eq]
      have hsk : 0 ≤ Real.sin κ := Real.sin_nonneg_of_nonneg_of_le_pi hκ0 (by linarith [Real.pi_pos])
      have hck : 0 ≤ Real.cos κ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      nlinarith [hp.2.1, (abs_le.mp hp.2.2).1, hq.2.1, (abs_le.mp hq.2.2).2])
    (fun p hp q hq => by
      calc dist p q ≤ dist p 0 + dist 0 q := dist_triangle p 0 q
        _ = ‖p‖ + ‖q‖ := by rw [dist_zero_right, dist_zero_left]
        _ ≤ 2 * R_in := by linarith [hp.1, hq.1])

private lemma square_diag_crossing2 {F1 F3 : List Seg} {t κ v_max R_in gap : ℝ}
    (hκ0 : 0 ≤ κ) (hκ4 : κ < Real.pi / 4) (hR_pos : 0 < R_in)
    (hgap_eq : gap = 2 * (t * Real.sin κ - v_max * Real.cos κ)) (hgap_nn : 0 ≤ gap)
    (hF1_R : ∀ s ∈ F1, s.toSet ⊆ {p | ‖p‖ ≤ R_in ∧ t ≤ proj (3 * Real.pi / 4) p ∧ |proj (Real.pi / 4) p| ≤ v_max})
    (hF3_R : ∀ s ∈ F3, s.toSet ⊆ {p | ‖p‖ ≤ R_in ∧ proj (3 * Real.pi / 4) p ≤ -t ∧ |proj (Real.pi / 4) p| ≤ v_max}) :
    let w2 : Seg → ℝ := fun s => s.len * max 0 (Real.sin (angDistModPi s.angle (3 * Real.pi / 4) - κ))
    (∫⁻ α in Set.Icc (Real.pi / 4 - κ) (Real.pi / 4 + κ),
        MeasureTheory.volume (unionProj F1 α ∪ unionProj F3 α)) +
      ENNReal.ofReal (min (F1.map w2).sum gap * min (F3.map w2).sum gap / (2 * R_in)) ≤
    (F1.map fun s => ∫⁻ α in Set.Icc (Real.pi / 4 - κ) (Real.pi / 4 + κ), ENNReal.ofReal (s.projLen α)).sum +
    (F3.map fun s => ∫⁻ α in Set.Icc (Real.pi / 4 - κ) (Real.pi / 4 + κ), ENNReal.ofReal (s.projLen α)).sum := by
  intro w2
  exact asymmetric_weighted_crossing_of_dist (F_A := F1) (F_B := F3)
    (w_A := w2) (w_B := w2) (α_L := Real.pi / 4 - κ) (α_R := Real.pi / 4 + κ)
    (gap := gap) (D := 2 * R_in) (by linarith) hgap_nn (by linarith) hF1_R hF3_R
    (fun s _ => ⟨mul_nonneg s.len_nonneg (le_max_left _ _), fun α hα => by
      rw [s.projLen_eq]
      refine mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) ?_) s.len_nonneg
      have heq_cos : |Real.cos (α - s.angle)| = |Real.cos ((α + Real.pi) - s.angle)| := by
        rw [show α + Real.pi - s.angle = (α - s.angle) + Real.pi by ring, Real.cos_add_pi, abs_neg]
      rw [heq_cos]
      exact abs_cos_ge_sin_angDistModPi_sub
        (by rw [show 3 * Real.pi / 4 + Real.pi / 2 = Real.pi / 4 + Real.pi by ring]; exact abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩)
        hκ0 (by linarith [Real.pi_pos])⟩)
    (fun s _ => ⟨mul_nonneg s.len_nonneg (le_max_left _ _), fun α hα => by
      rw [s.projLen_eq]
      refine mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) ?_) s.len_nonneg
      have heq_cos : |Real.cos (α - s.angle)| = |Real.cos ((α + Real.pi) - s.angle)| := by
        rw [show α + Real.pi - s.angle = (α - s.angle) + Real.pi by ring, Real.cos_add_pi, abs_neg]
      rw [heq_cos]
      exact abs_cos_ge_sin_angDistModPi_sub
        (by rw [show 3 * Real.pi / 4 + Real.pi / 2 = Real.pi / 4 + Real.pi by ring]; exact abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩)
        hκ0 (by linarith [Real.pi_pos])⟩)
    (fun p hp q hq => by
      rw [proj_pi_div_four_sub, proj_pi_div_four_sub, hgap_eq]
      have hsk : 0 ≤ Real.sin κ := Real.sin_nonneg_of_nonneg_of_le_pi hκ0 (by linarith [Real.pi_pos])
      have hck : 0 ≤ Real.cos κ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      nlinarith [hp.2.1, (abs_le.mp hp.2.2).2, hq.2.1, (abs_le.mp hq.2.2).1])
    (fun p hp q hq => by
      rw [proj_pi_div_four_add, proj_pi_div_four_add, hgap_eq]
      have hsk : 0 ≤ Real.sin κ := Real.sin_nonneg_of_nonneg_of_le_pi hκ0 (by linarith [Real.pi_pos])
      have hck : 0 ≤ Real.cos κ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      nlinarith [hp.2.1, (abs_le.mp hp.2.2).1, hq.2.1, (abs_le.mp hq.2.2).2])
    (fun p hp q hq => by
      calc dist p q ≤ dist p 0 + dist 0 q := dist_triangle p 0 q
        _ = ‖p‖ + ‖q‖ := by rw [dist_zero_right, dist_zero_left]
        _ ≤ 2 * R_in := by linarith [hp.1, hq.1])

private lemma square_one_pair_waste {I : Set ℝ} (hI : I ⊆ Set.Icc (0 : ℝ) Real.pi)
    {F_in F_a F_b F_rem : List Seg} {S : ℝ} (hS : 0 ≤ S)
    (hcov : ∀ α, unionProj F_in α ⊆ unionProj F_rem α ∪ (unionProj F_a α ∪ unionProj F_b α))
    (hw : ∀ w : ℝ → ℝ, sumWeight w F_rem + sumWeight w F_a + sumWeight w F_b = sumWeight w F_in)
    (hcross : (∫⁻ α in I, MeasureTheory.volume (unionProj F_a α ∪ unionProj F_b α)) +
        ENNReal.ofReal S ≤
      (F_a.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
      (F_b.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum) :
    (∫⁻ α in I, MeasureTheory.volume (unionProj F_in α)) + ENNReal.ofReal S ≤
      (F_in.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum := by
  have hm := matching_interval_waste (I := I) (F_in := F_in) (F_rem := F_rem)
    [(F_a, F_b)] (fun _ => S) (by simp [hS])
    (fun α x hx => by
      have h1 := hcov α hx
      simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left] at h1 ⊢
      exact h1)
    (by
      simp only [List.map_singleton, List.sum_singleton]
      rw [sum_lintegral_projLen_eq_sumWeight hI F_rem,
        sum_lintegral_projLen_eq_sumWeight hI F_a,
        sum_lintegral_projLen_eq_sumWeight hI F_b,
        sum_lintegral_projLen_eq_sumWeight hI F_in]
      set g : ℝ → ℝ := fun θ => (∫⁻ α in I, ENNReal.ofReal |Real.cos (α - θ)|).toReal
      have hnn_rem : 0 ≤ sumWeight g F_rem := sumWeight_nonneg F_rem (fun _ => ENNReal.toReal_nonneg)
      have hnn_a : 0 ≤ sumWeight g F_a := sumWeight_nonneg F_a (fun _ => ENNReal.toReal_nonneg)
      have hnn_b : 0 ≤ sumWeight g F_b := sumWeight_nonneg F_b (fun _ => ENNReal.toReal_nonneg)
      rw [← ENNReal.ofReal_add hnn_a hnn_b, ← ENNReal.ofReal_add hnn_rem (add_nonneg hnn_a hnn_b)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      linarith [hw g])
    (fun p hp => by rw [List.mem_singleton] at hp; subst hp; exact hcross)
  simpa using hm

/-- Shared 4-region splitting + crossing engine for any `AlmostOpaque unitSquare F η` split into
`(F_in, F_out)` where `F_in` satisfies the diagonal-box bounds (`|v| ≤ v_max` whenever `|u| ≥ t`,
and `‖p‖ ≤ R_in`). Used for BOTH unrestricted and interior unit-square bounds. -/
private lemma square_almostOpaque_core {F F_in F_out : List Seg}
    {η t κ μ c_mu v_max R_in c_out gap : ℝ}
    (hop : AlmostOpaque unitSquare F η) (hη : 0 ≤ η)
    (ht0 : 0 < t) (ht_lt : t < 1 / Real.sqrt 2)
    (hκ0 : 0 ≤ κ) (hκ4 : κ < Real.pi / 4)
    (hμ : 0 ≤ μ) (hc : 0 ≤ c_mu) (hc_out0 : 0 ≤ c_out)
    (hv_lt : v_max < t) (hR_pos : 0 < R_in)
    (hgap_eq : gap = 2 * (t * Real.sin κ - v_max * Real.cos κ)) (hgap_nn : 0 ≤ gap)
    (hcov : ∀ α, unionProj F α ⊆ unionProj F_in α ∪ unionProj F_out α)
    (hw_add : ∀ w : ℝ → ℝ, sumWeight w F_in + sumWeight w F_out = sumWeight w F)
    (hout : ∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
        MeasureTheory.volume (unionProj F_out α ∩ proj α '' unitSquare) ≤
      ENNReal.ofReal (2 * c_out * totalLen F_out))
    (hFin_norm : ∀ s ∈ F_in, ∀ p ∈ s.toSet, ‖p‖ ≤ R_in)
    (hFin_v1 : ∀ s ∈ F_in, ∀ p ∈ s.toSet, t ≤ |proj (Real.pi / 4) p| → |proj (3 * Real.pi / 4) p| ≤ v_max)
    (hFin_v2 : ∀ s ∈ F_in, ∀ p ∈ s.toSet, t ≤ |proj (3 * Real.pi / 4) p| → |proj (Real.pi / 4) p| ≤ v_max)
    (hlag : ∀ θ : ℝ, ∀ α₀ : ℝ, α₀ = Real.pi / 4 ∨ α₀ = 3 * Real.pi / 4 →
      c_mu * |Real.cos (α₀ - θ)| ≤ max 0 (Real.sin (angDistModPi θ α₀ - κ)) + μ * penSq θ) :
    let δ := totalLen F - 2
    let A := c_mu * (1 / Real.sqrt 2 - t - η - totalLen F_out)
    let M := min gap (max 0 A)
    0 ≤ M → μ * (δ + Real.sqrt 2 * η) ≤ M →
    (1 - c_out) * totalLen F_out +
        (2 * M ^ 2 - μ * M * (δ + Real.sqrt 2 * η)) / (4 * R_in) - Real.pi / 2 * η ≤ δ := by
  intro δ A M hM0 hM_ge
  obtain ⟨F0, F2, F1, F3, Frest, hF0_R, hF2_R, hF1_R, hF3_R, hw5, hcov5,
      hcov_F0, hcov_F2, hcov_F1, hcov_F3⟩ :=
    square_four_region_decomp hop hη ht0 ht_lt hv_lt hcov hFin_norm hFin_v1 hFin_v2
  let R0 : Set E2 := {p | ‖p‖ ≤ R_in ∧ t ≤ proj (Real.pi / 4) p ∧ |proj (3 * Real.pi / 4) p| ≤ v_max}
  let R2 : Set E2 := {p | ‖p‖ ≤ R_in ∧ proj (Real.pi / 4) p ≤ -t ∧ |proj (3 * Real.pi / 4) p| ≤ v_max}
  let R1 : Set E2 := {p | ‖p‖ ≤ R_in ∧ t ≤ proj (3 * Real.pi / 4) p ∧ |proj (Real.pi / 4) p| ≤ v_max}
  let R3 : Set E2 := {p | ‖p‖ ≤ R_in ∧ proj (3 * Real.pi / 4) p ≤ -t ∧ |proj (Real.pi / 4) p| ≤ v_max}
  -- Crossing weights w_diag1 (for F0, F2 crossing on [3π/4 - κ, 3π/4 + κ])
  -- and w_diag2 (for F1, F3 crossing on [π/4 - κ, π/4 + κ])
  let w1 : Seg → ℝ := fun s => s.len * max 0 (Real.sin (angDistModPi s.angle (Real.pi / 4) - κ))
  let w2 : Seg → ℝ := fun s => s.len * max 0 (Real.sin (angDistModPi s.angle (3 * Real.pi / 4) - κ))
  have hw_lag : ∀ (L : List Seg) (α₀ : ℝ), α₀ = Real.pi / 4 ∨ α₀ = 3 * Real.pi / 4 →
      c_mu * (L.map fun s => s.projLen α₀).sum ≤
        (L.map fun s => s.len * max 0 (Real.sin (angDistModPi s.angle α₀ - κ))).sum +
          μ * sumWeight penSq L := fun L α₀ hα₀ => by
    induction L with
    | nil => simp [sumWeight]
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons, sumWeight] at ih ⊢
      rw [s.projLen_eq]
      have h1 := mul_le_mul_of_nonneg_left (hlag s.angle α₀ hα₀) s.len_nonneg
      have hre1 : s.len * (c_mu * |Real.cos (α₀ - s.angle)|) =
          c_mu * (s.len * |Real.cos (α₀ - s.angle)|) := by ring
      have hre2 : s.len * (max 0 (Real.sin (angDistModPi s.angle α₀ - κ)) + μ * penSq s.angle) =
          s.len * max 0 (Real.sin (angDistModPi s.angle α₀ - κ)) + μ * (s.len * penSq s.angle) := by ring
      linarith
  set P0 := sumWeight penSq F0
  set P2 := sumWeight penSq F2
  set P1 := sumWeight penSq F1
  set P3 := sumWeight penSq F3
  have hP0_nn : 0 ≤ P0 := sumWeight_nonneg F0 (fun θ => penSq_nonneg θ)
  have hP2_nn : 0 ≤ P2 := sumWeight_nonneg F2 (fun θ => penSq_nonneg θ)
  have hP1_nn : 0 ≤ P1 := sumWeight_nonneg F1 (fun θ => penSq_nonneg θ)
  have hP3_nn : 0 ≤ P3 := sumWeight_nonneg F3 (fun θ => penSq_nonneg θ)
  have hPsum : P0 + P2 + P1 + P3 ≤ δ + Real.sqrt 2 * η := by
    have hpenF := sumWeight_penSq_le hop hη
    have hrest_nn : 0 ≤ sumWeight penSq Frest := sumWeight_nonneg Frest (fun θ => penSq_nonneg θ)
    have hout_nn : 0 ≤ sumWeight penSq F_out := sumWeight_nonneg F_out (fun θ => penSq_nonneg θ)
    have hadd_all := hw_add penSq
    have hadd5 := hw5 penSq
    dsimp only [δ, P0, P2, P1, P3] at *
    linarith
  have hW0_lb : A - μ * P0 ≤ (F0.map w1).sum := by
    have := hw_lag F0 (Real.pi / 4) (Or.inl rfl)
    have hmul : c_mu * (1 / Real.sqrt 2 - t - η - totalLen F_out) ≤
        c_mu * (F0.map fun s => s.projLen (Real.pi / 4)).sum := mul_le_mul_of_nonneg_left hcov_F0 hc
    dsimp only [A, P0, w1]; linarith
  have hW2_lb : A - μ * P2 ≤ (F2.map w1).sum := by
    have := hw_lag F2 (Real.pi / 4) (Or.inl rfl)
    have hmul : c_mu * (1 / Real.sqrt 2 - t - η - totalLen F_out) ≤
        c_mu * (F2.map fun s => s.projLen (Real.pi / 4)).sum := mul_le_mul_of_nonneg_left hcov_F2 hc
    dsimp only [A, P2, w1]; linarith
  have hW1_lb : A - μ * P1 ≤ (F1.map w2).sum := by
    have := hw_lag F1 (3 * Real.pi / 4) (Or.inr rfl)
    have hmul : c_mu * (1 / Real.sqrt 2 - t - η - totalLen F_out) ≤
        c_mu * (F1.map fun s => s.projLen (3 * Real.pi / 4)).sum := mul_le_mul_of_nonneg_left hcov_F1 hc
    dsimp only [A, P1, w2]; linarith
  have hW3_lb : A - μ * P3 ≤ (F3.map w2).sum := by
    have := hw_lag F3 (3 * Real.pi / 4) (Or.inr rfl)
    have hmul : c_mu * (1 / Real.sqrt 2 - t - η - totalLen F_out) ≤
        c_mu * (F3.map fun s => s.projLen (3 * Real.pi / 4)).sum := mul_le_mul_of_nonneg_left hcov_F3 hc
    dsimp only [A, P3, w2]; linarith
  -- Apply asymmetric_weighted_crossing_of_dist on I1 = [3π/4 - κ, 3π/4 + κ] (F2 vs F0)
  -- and I2 = [π/4 - κ, π/4 + κ] (F1 vs F3)
  let I1 : Set ℝ := Set.Icc (3 * Real.pi / 4 - κ) (3 * Real.pi / 4 + κ)
  let I2 : Set ℝ := Set.Icc (Real.pi / 4 - κ) (Real.pi / 4 + κ)
  have hcross1 := square_diag_crossing1 hκ0 hκ4 hR_pos hgap_eq hgap_nn hF2_R hF0_R
  have hcross2 := square_diag_crossing2 hκ0 hκ4 hR_pos hgap_eq hgap_nn hF1_R hF3_R
  -- Transfer sumWeight partition equalities to ∫⁻_I projLen equalities for I ⊆ [0, π]
  have hI1_sub : I1 ⊆ Set.Icc (0 : ℝ) Real.pi := fun x hx =>
    ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
  have hI2_sub : I2 ⊆ Set.Icc (0 : ℝ) Real.pi := fun x hx =>
    ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
  have hI12_disj : Disjoint I1 I2 := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.1, hx2.2]
  set S1 := min (F2.map w1).sum gap * min (F0.map w1).sum gap / (2 * R_in)
  set S2 := min (F1.map w2).sum gap * min (F3.map w2).sum gap / (2 * R_in)
  have hS1_nn : 0 ≤ S1 := by
    have h1 : 0 ≤ (F2.map w1).sum := List.sum_nonneg fun x hx => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact mul_nonneg s.len_nonneg (le_max_left _ _)
    have h2 : 0 ≤ (F0.map w1).sum := List.sum_nonneg fun x hx => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact mul_nonneg s.len_nonneg (le_max_left _ _)
    exact div_nonneg (mul_nonneg (le_min h1 hgap_nn) (le_min h2 hgap_nn)) (by linarith)
  have hS2_nn : 0 ≤ S2 := by
    have h1 : 0 ≤ (F1.map w2).sum := List.sum_nonneg fun x hx => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact mul_nonneg s.len_nonneg (le_max_left _ _)
    have h2 : 0 ≤ (F3.map w2).sum := List.sum_nonneg fun x hx => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact mul_nonneg s.len_nonneg (le_max_left _ _)
    exact div_nonneg (mul_nonneg (le_min h1 hgap_nn) (le_min h2 hgap_nn)) (by linarith)
  have hmatch1 : (∫⁻ α in I1, MeasureTheory.volume (unionProj F_in α)) + ENNReal.ofReal S1 ≤
      (F_in.map fun s => ∫⁻ α in I1, ENNReal.ofReal (s.projLen α)).sum :=
    square_one_pair_waste (F_rem := F1 ++ F3 ++ Frest) hI1_sub hS1_nn
      (fun α x hx => by
        rw [hcov5 α] at hx; simp only [unionProj_append, Set.mem_union] at hx ⊢; tauto)
      (fun w => by simp only [sumWeight_append]; linarith [hw5 w])
      hcross1
  have hmatch2 : (∫⁻ α in I2, MeasureTheory.volume (unionProj F_in α)) + ENNReal.ofReal S2 ≤
      (F_in.map fun s => ∫⁻ α in I2, ENNReal.ofReal (s.projLen α)).sum :=
    square_one_pair_waste (F_rem := F0 ++ F2 ++ Frest) hI2_sub hS2_nn
      (fun α x hx => by
        rw [hcov5 α] at hx; simp only [unionProj_append, Set.mem_union] at hx ⊢; tauto)
      (fun w => by simp only [sumWeight_append]; linarith [hw5 w])
      hcross2
  -- Combine via crofton_disjoint_intervals_waste
  have hlen_add : totalLen F_in + totalLen F_out = totalLen F := by
    simpa [sumWeight_one] using hw_add (fun _ => 1)
  have hcroft := crofton_disjoint_intervals_waste (K := unitSquare) (F := F) (F_in := F_in)
    (F_out := F_out) (η := η) (P_K := 4) (c_out := c_out) hop hη hc_out0 hcov hlen_add
    (by rw [lintegral_volume_proj_unitSquare]) hout
    [(I1, S1), (I2, S2)]
    (by simp [I1, I2, measurableSet_Icc])
    (by intro J hJ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl; exact hI1_sub; exact hI2_sub)
    (by simp [hI12_disj])
    (by intro J hJ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl; exact hS1_nn; exact hS2_nn)
    (by intro J hJ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl; exact hmatch1; exact hmatch2)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hcroft
  -- Lower bound S1 + S2 using M := min gap (max 0 A) and u_i := M - μ * P_i ≥ 0
  have hu0_nn : 0 ≤ M - μ * P0 := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith only [hPsum, hP2_nn, hP1_nn, hP3_nn] : P0 ≤ δ + Real.sqrt 2 * η) hμ
    linarith only [h1, hM_ge]
  have hu2_nn : 0 ≤ M - μ * P2 := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith only [hPsum, hP0_nn, hP1_nn, hP3_nn] : P2 ≤ δ + Real.sqrt 2 * η) hμ
    linarith only [h1, hM_ge]
  have hu1_nn : 0 ≤ M - μ * P1 := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith only [hPsum, hP0_nn, hP2_nn, hP3_nn] : P1 ≤ δ + Real.sqrt 2 * η) hμ
    linarith only [h1, hM_ge]
  have hu3_nn : 0 ≤ M - μ * P3 := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith only [hPsum, hP0_nn, hP2_nn, hP1_nn] : P3 ≤ δ + Real.sqrt 2 * η) hμ
    linarith only [h1, hM_ge]
  have hmin_ge' : ∀ W P : ℝ, 0 ≤ W → 0 ≤ P → A - μ * P ≤ W → M - μ * P ≤ min W gap :=
    fun W P hW0 hP hW => by
      have hμP : 0 ≤ μ * P := mul_nonneg hμ hP
      refine le_min ?_ (by have hMg : M ≤ gap := min_le_left _ _; linarith only [hMg, hμP])
      have hMA : M ≤ max 0 A := min_le_right _ _
      rcases le_total 0 A with hA0 | hA0
      · rw [max_eq_right hA0] at hMA; linarith only [hMA, hW]
      · rw [max_eq_left hA0] at hMA
        have hM_zero : M = 0 := le_antisymm hMA hM0
        linarith only [hM_zero, hW0, hμP]
  have hW0_nn : 0 ≤ (F0.map w1).sum := List.sum_nonneg fun x hx => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact mul_nonneg s.len_nonneg (le_max_left _ _)
  have hW2_nn : 0 ≤ (F2.map w1).sum := List.sum_nonneg fun x hx => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact mul_nonneg s.len_nonneg (le_max_left _ _)
  have hW1_nn : 0 ≤ (F1.map w2).sum := List.sum_nonneg fun x hx => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact mul_nonneg s.len_nonneg (le_max_left _ _)
  have hW3_nn : 0 ≤ (F3.map w2).sum := List.sum_nonneg fun x hx => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact mul_nonneg s.len_nonneg (le_max_left _ _)
  have hS1_ge : (M - μ * P2) * (M - μ * P0) / (2 * R_in) ≤ S1 :=
    div_le_div_of_nonneg_right
      (mul_le_mul (hmin_ge' _ _ hW2_nn hP2_nn hW2_lb) (hmin_ge' _ _ hW0_nn hP0_nn hW0_lb) hu0_nn
        (le_min hW2_nn hgap_nn))
      (by linarith only [hR_pos])
  have hS2_ge : (M - μ * P1) * (M - μ * P3) / (2 * R_in) ≤ S2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul (hmin_ge' _ _ hW1_nn hP1_nn hW1_lb) (hmin_ge' _ _ hW3_nn hP3_nn hW3_lb) hu3_nn
        (le_min hW1_nn hgap_nn))
      (by linarith only [hR_pos])
  have hquad_sum : 2 * M ^ 2 - μ * M * (δ + Real.sqrt 2 * η) ≤
      (M - μ * P2) * (M - μ * P0) + (M - μ * P1) * (M - μ * P3) := by
    have h1 : 0 ≤ μ ^ 2 * (P2 * P0 + P1 * P3) := by positivity
    have h2 : μ * M * (P0 + P2 + P1 + P3) ≤ μ * M * (δ + Real.sqrt 2 * η) :=
      mul_le_mul_of_nonneg_left hPsum (mul_nonneg hμ hM0)
    have hexp : (M - μ * P2) * (M - μ * P0) + (M - μ * P1) * (M - μ * P3) =
        2 * M ^ 2 - μ * M * (P0 + P2 + P1 + P3) + μ ^ 2 * (P2 * P0 + P1 * P3) := by ring
    linarith only [h1, h2, hexp]
  have hS_sum : (2 * M ^ 2 - μ * M * (δ + Real.sqrt 2 * η)) / (2 * R_in) ≤ S1 + S2 := by
    have hdiv := div_le_div_of_nonneg_right hquad_sum (by linarith only [hR_pos] : (0 : ℝ) ≤ 2 * R_in)
    rw [add_div] at hdiv
    linarith only [hdiv, hS1_ge, hS2_ge]
  dsimp only [δ] at hS_sum ⊢
  have hdiv2 : (2 * M ^ 2 - μ * M * (totalLen F - 2 + Real.sqrt 2 * η)) / (4 * R_in) =
      ((2 * M ^ 2 - μ * M * (totalLen F - 2 + Real.sqrt 2 * η)) / (2 * R_in)) / 2 := by ring
  linarith only [hcroft, hS_sum, hdiv2]

/-! ## Theorem 1: Unrestricted Unit Square Lower Bound (`2 + 1.472 × 10⁻³`) -/

private lemma pi_gt_rat : (3141592 : ℝ) / 10 ^ 6 < Real.pi := by
  have h := Real.pi_gt_d6; norm_num at h ⊢; exact h

private lemma pi_lt_rat : Real.pi < (3141593 : ℝ) / 10 ^ 6 := by
  have h := Real.pi_lt_d6; norm_num at h ⊢; exact h

private lemma unres_trig_enclosures :
    (3709204 : ℝ) / 10 ^ 7 < Real.sin (38 / 100) ∧
    Real.sin (38 / 100) < (3709207 : ℝ) / 10 ^ 7 ∧
    (9286646 : ℝ) / 10 ^ 7 < Real.cos (38 / 100) ∧
    Real.cos (38 / 100) < (9286647 : ℝ) / 10 ^ 7 ∧
    (2503674 : ℝ) / 10 ^ 6 < Real.cos (38 / 100) / Real.sin (38 / 100) ∧
    Real.cos (38 / 100) / Real.sin (38 / 100) < (2503677 : ℝ) / 10 ^ 6 ∧
    Real.cos ((38 / 100 : ℝ) / 2) < 1 - (17995 : ℝ) / 10 ^ 6 ∧
    (4617791 : ℝ) / 10 ^ 7 < Real.sin (48 / 100) ∧
    Real.sin (48 / 100) < (461781 : ℝ) / 10 ^ 6 ∧
    Real.cos (48 / 100) < (8869950 : ℝ) / 10 ^ 7 ∧
    (3006727 : ℝ) / 10 ^ 7 < Real.sin (Real.pi / 4 - 48 / 100) ∧
    Real.cos (Real.pi / 4 - 48 / 100) < (9537274 : ℝ) / 10 ^ 7 := by
  have hpi_lo := pi_gt_rat
  have hpi_hi := pi_lt_rat
  have h1 : (3709204 : ℝ) / 10 ^ 7 < Real.sin (38 / 100) := by
    have := sin_ge_poly7 (x := (38 : ℝ) / 100) (by norm_num); norm_num at this; linarith
  have h2 : Real.sin (38 / 100) < (3709207 : ℝ) / 10 ^ 7 := by
    have := sin_le_poly5 (x := (38 : ℝ) / 100) (by norm_num); norm_num at this; linarith
  have h3 : (9286646 : ℝ) / 10 ^ 7 < Real.cos (38 / 100) := by
    have := cos_ge_poly6 (x := (38 : ℝ) / 100); norm_num at this; linarith
  have h4 : Real.cos (38 / 100) < (9286647 : ℝ) / 10 ^ 7 := by
    have := cos_le_poly8 (x := (38 : ℝ) / 100); norm_num at this; linarith
  have h5 : (2503674 : ℝ) / 10 ^ 6 < Real.cos (38 / 100) / Real.sin (38 / 100) := by
    rw [lt_div_iff₀ (by linarith)]
    have hnum : (2503674 : ℝ) / 10 ^ 6 * (3709207 / 10 ^ 7) < 9286646 / 10 ^ 7 := by norm_num
    nlinarith
  have h6 : Real.cos (38 / 100) / Real.sin (38 / 100) < (2503677 : ℝ) / 10 ^ 6 := by
    rw [div_lt_iff₀ (by linarith)]
    have hnum : (9286647 : ℝ) / 10 ^ 7 < (2503677 / 10 ^ 6) * (3709204 / 10 ^ 7) := by norm_num
    nlinarith
  have h7 : Real.cos ((38 / 100 : ℝ) / 2) < 1 - (17995 : ℝ) / 10 ^ 6 := by
    have := cos_le_poly8 (x := ((38 : ℝ) / 100) / 2); norm_num at this; linarith
  have h8 : (4617791 : ℝ) / 10 ^ 7 < Real.sin (48 / 100) := by
    have := sin_ge_poly7 (x := (48 : ℝ) / 100) (by norm_num); norm_num at this; linarith
  have h9 : Real.sin (48 / 100) < (461781 : ℝ) / 10 ^ 6 := by
    have := sin_le_poly5 (x := (48 : ℝ) / 100) (by norm_num); norm_num at this; linarith
  have h10 : Real.cos (48 / 100) < (8869950 : ℝ) / 10 ^ 7 := by
    have := cos_le_poly8 (x := (48 : ℝ) / 100); norm_num at this; linarith
  have ha_lo : (305398 : ℝ) / 10 ^ 6 < Real.pi / 4 - 48 / 100 := by linarith
  have h11 : (3006727 : ℝ) / 10 ^ 7 < Real.sin (Real.pi / 4 - 48 / 100) := by
    have hm : Real.sin (305398 / 10 ^ 6) ≤ Real.sin (Real.pi / 4 - 48 / 100) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ha_lo.le
    have hp := sin_ge_poly7 (x := (305398 : ℝ) / 10 ^ 6) (by norm_num)
    norm_num at hp; linarith
  have h12 : Real.cos (Real.pi / 4 - 48 / 100) < (9537274 : ℝ) / 10 ^ 7 := by
    have hm : Real.cos (Real.pi / 4 - 48 / 100) ≤ Real.cos (305398 / 10 ^ 6) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith⟩
        ⟨by linarith, by linarith⟩ ha_lo.le
    have hp := cos_le_poly8 (x := (305398 : ℝ) / 10 ^ 6)
    norm_num at hp; linarith
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

private lemma unres_lagrange_ok :
    ∀ θ : ℝ, ∀ α₀ : ℝ, α₀ = Real.pi / 4 ∨ α₀ = 3 * Real.pi / 4 →
      ((3596 : ℝ) / 10000) * |Real.cos (α₀ - θ)| ≤
        max 0 (Real.sin (angDistModPi θ α₀ - 48 / 100)) + (63 / 4 : ℝ) * penSq θ := by
  have hpi_lo := pi_gt_rat
  have hsq2_lo := sqrt_two_gt
  obtain ⟨_, _, _, _, _, _, _, _, hsinκ_hi, hcosκ_hi, hsin_a_lo, hcos_a_hi⟩ := unres_trig_enclosures
  have hcos_a_lo : 0 ≤ Real.cos (Real.pi / 4 - 48 / 100) :=
    Real.cos_nonneg_of_mem_Icc (x := Real.pi / 4 - 48 / 100) ⟨by linarith, by linarith⟩
  have hCS : ((63 / 4 : ℝ) + (3596 / 10000) / Real.sqrt 2 - Real.sin (Real.pi / 4 - 48 / 100)) ^ 2 +
      ((3596 / 10000 : ℝ) / Real.sqrt 2 + Real.cos (Real.pi / 4 - 48 / 100)) ^ 2 ≤ (63 / 4 : ℝ) ^ 2 := by
    have hinv_le : (3596 / 10000 : ℝ) / Real.sqrt 2 ≤ (3596 / 10000 : ℝ) / (14142135 / 10 ^ 7) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq2_lo.le
    have hinv_nn : (0 : ℝ) ≤ (3596 / 10000 : ℝ) / Real.sqrt 2 := by positivity
    have hA_nn : 0 ≤ (63 / 4 : ℝ) + (3596 / 10000) / Real.sqrt 2 - Real.sin (Real.pi / 4 - 48 / 100) := by
      linarith [Real.sin_le_one (Real.pi / 4 - 48 / 100)]
    have hB_nn : 0 ≤ (3596 / 10000 : ℝ) / Real.sqrt 2 + Real.cos (Real.pi / 4 - 48 / 100) := by linarith
    have hnum : ((63 / 4 : ℝ) + (3596 / 10000) / (14142135 / 10 ^ 7) - 3006727 / 10 ^ 7) ^ 2 +
        ((3596 / 10000 : ℝ) / (14142135 / 10 ^ 7) + 9537274 / 10 ^ 7) ^ 2 ≤ (63 / 4 : ℝ) ^ 2 := by
      norm_num
    nlinarith
  have hend : (3596 / 10000 : ℝ) * Real.cos (48 / 100) ≤
      (63 / 4 : ℝ) * (1 - Real.cos (Real.pi / 4 - 48 / 100)) := by nlinarith
  have hder : (3596 / 10000 : ℝ) * Real.sin (48 / 100) ≤
      (63 / 4 : ℝ) * Real.sin (Real.pi / 4 - 48 / 100) := by nlinarith
  exact fun θ α₀ hα₀ =>
    square_trig_lagrange (by norm_num) (by linarith) (by norm_num) (by norm_num)
      hCS hend hder θ hα₀

private lemma unres_quadratic_positive (x : ℝ) :
    (1472 : ℝ) / 10 ^ 6 <
      (17995 / 10 ^ 6) * (1 / (14142136 / 10 ^ 7) - 5586 / 10000 - 1 / 10 ^ 9 - x) +
      (2 * ((3596 / 10000) * x) ^ 2 -
        (63 / 4) * ((3596 / 10000) * x) * (1472 / 10 ^ 6 + (14142136 / 10 ^ 7) * (1 / 10 ^ 9))) /
        (2 * (14142136 / 10 ^ 7)) -
      (3141593 / 10 ^ 6) / 2 * (1 / 10 ^ 9) := by
  -- Express quadratic a*x^2 + b*x + c as a*(x + b/(2a))^2 + (c - b^2/(4a))
  set a : ℝ := (3596 / 10000 : ℝ) ^ 2 / (14142136 / 10 ^ 7)
  set b : ℝ := -(17995 / 10 ^ 6 + (63 / 4) * (3596 / 10000) *
    (1472 / 10 ^ 6 + (14142136 / 10 ^ 7) * (1 / 10 ^ 9)) / (2 * (14142136 / 10 ^ 7)))
  set c : ℝ := (17995 / 10 ^ 6) * (1 / (14142136 / 10 ^ 7) - 5586 / 10000 - 1 / 10 ^ 9) -
    (3141593 / 10 ^ 6) / 2 * (1 / 10 ^ 9) - 1472 / 10 ^ 6
  have heq : (17995 / 10 ^ 6 : ℝ) * (1 / (14142136 / 10 ^ 7) - 5586 / 10000 - 1 / 10 ^ 9 - x) +
      (2 * ((3596 / 10000) * x) ^ 2 -
        (63 / 4) * ((3596 / 10000) * x) * (1472 / 10 ^ 6 + (14142136 / 10 ^ 7) * (1 / 10 ^ 9))) /
        (2 * (14142136 / 10 ^ 7)) -
      (3141593 / 10 ^ 6) / 2 * (1 / 10 ^ 9) - 1472 / 10 ^ 6 =
      a * x ^ 2 + b * x + c := by
    dsimp only [a, b, c]; ring
  have ha_pos : 0 < a := by dsimp only [a]; norm_num
  have hdisc : 0 < 4 * a * c - b ^ 2 := by dsimp only [a, b, c]; norm_num
  have hsq : 4 * a * (a * x ^ 2 + b * x + c) = (2 * a * x + b) ^ 2 + (4 * a * c - b ^ 2) := by ring
  have hpos : 0 < a * x ^ 2 + b * x + c := by nlinarith [sq_nonneg (2 * a * x + b)]
  rw [← heq] at hpos
  linarith

private lemma quad_mono_ge {b c x y : ℝ} (hxy : x ≤ y) (hderiv : b * c ≤ 2 * (x + y)) :
    2 * x ^ 2 - b * x * c ≤ 2 * y ^ 2 - b * y * c := by
  have hdiff : (2 * y ^ 2 - b * y * c) - (2 * x ^ 2 - b * x * c) =
      (y - x) * (2 * (x + y) - b * c) := by ring
  have hprod : 0 ≤ (y - x) * (2 * (x + y) - b * c) := mul_nonneg (by linarith) (by linarith)
  linarith

private lemma unres_diag_bound {b_lo b_coeff r_hi u v : ℝ}
    (hb_nn : 0 ≤ b_lo) (hb : b_lo ≤ b_coeff)
    (hnum : r_hi < (5586 / 10000 : ℝ) ^ 2 + (261150 / 10 ^ 6 : ℝ) ^ 2 +
      b_lo * (5586 / 10000 + 261150 / 10 ^ 6))
    (hq : u ^ 2 + v ^ 2 + b_coeff * (|u| + |v|) ≤ r_hi)
    (hu : (5586 : ℝ) / 10000 ≤ |u|) :
    |v| ≤ 261150 / 10 ^ 6 := by
  by_contra hgt; push Not at hgt
  have h1 : (5586 / 10000 : ℝ) ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs u]; nlinarith [abs_nonneg u]
  have h2 : (261150 / 10 ^ 6 : ℝ) ^ 2 ≤ v ^ 2 := by
    rw [← sq_abs v]; nlinarith [abs_nonneg v]
  have h3 : b_lo * (5586 / 10000 + 261150 / 10 ^ 6) ≤ b_coeff * (|u| + |v|) := by
    calc
      b_lo * (5586 / 10000 + 261150 / 10 ^ 6)
          ≤ b_lo * (|u| + |v|) := mul_le_mul_of_nonneg_left (by linarith) hb_nn
      _ ≤ b_coeff * (|u| + |v|) := mul_le_mul_of_nonneg_right hb (by positivity)
  linarith

private lemma unres_num_checks :
    (2503677 : ℝ) / 10 ^ 6 / 2 <
      (5586 / 10000 : ℝ) ^ 2 + (261150 / 10 ^ 6 : ℝ) ^ 2 +
      (((2503674 : ℝ) / 10 ^ 6 - 1) / ((14142136 : ℝ) / 10 ^ 7)) *
        (5586 / 10000 + 261150 / 10 ^ 6) ∧
    (63 / 4 : ℝ) * (1472 / 10 ^ 6 + ((14142136 : ℝ) / 10 ^ 7) * (1 / 10 ^ 9)) ≤
      (3596 / 10000) * (1 / ((14142136 : ℝ) / 10 ^ 7) - 5586 / 10000 - 1 / 10 ^ 9 -
        (1472 / 10 ^ 6 + ((3141593 : ℝ) / 10 ^ 6) / 2 * (1 / 10 ^ 9)) / (17995 / 10 ^ 6)) ∧
    (63 / 4 : ℝ) * (1472 / 10 ^ 6 + ((14142136 : ℝ) / 10 ^ 7) * (1 / 10 ^ 9)) ≤
      4 * (52620 / 10 ^ 6) ∧
    (1472 : ℝ) / 10 ^ 6 <
      (2 * ((52620 : ℝ) / 10 ^ 6) ^ 2 -
        (63 / 4 : ℝ) * (52620 / 10 ^ 6) * (1472 / 10 ^ 6 + ((14142136 : ℝ) / 10 ^ 7) * (1 / 10 ^ 9))) /
        (2 * ((14142136 : ℝ) / 10 ^ 7)) -
      ((3141593 : ℝ) / 10 ^ 6) / 2 * (1 / 10 ^ 9) ∧
    (52620 : ℝ) / 10 ^ 6 ≤
      2 * ((5586 / 10000 : ℝ) * (4617791 / 10 ^ 7) - (261150 / 10 ^ 6) * (8869950 / 10 ^ 7)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Pure scalar arithmetic closure for Case 2 of `unitSquare_opaque_lower_bound`. -/
private lemma unres_case2_contradiction {Bout gap δ A : ℝ}
    (hBout_nn : 0 ≤ Bout)
    (hBout_ub : Bout < (1472 / 10 ^ 6 + ((3141593 : ℝ) / 10 ^ 6) / 2 * (1 / 10 ^ 9)) / (17995 / 10 ^ 6))
    (hgap_ge : (52620 : ℝ) / 10 ^ 6 ≤ gap)
    (hδ_lt : δ < 1472 / 10 ^ 6)
    (hA_lo : (3596 / 10000 : ℝ) * (1 / ((14142136 : ℝ) / 10 ^ 7) - 5586 / 10000 - 1 / 10 ^ 9 - Bout) ≤ A)
    (hcore : ∀ M : ℝ, M = min gap (max 0 A) → 0 ≤ M →
      (63 / 4 : ℝ) * (δ + Real.sqrt 2 * (1 / 10 ^ 9)) ≤ M →
      (1 - Real.cos ((38 / 100 : ℝ) / 2)) * Bout +
        (2 * M ^ 2 - (63 / 4 : ℝ) * M * (δ + Real.sqrt 2 * (1 / 10 ^ 9))) / (4 * (1 / Real.sqrt 2)) -
        Real.pi / 2 * (1 / 10 ^ 9) ≤ δ) :
    False := by
  have hpi_hi := pi_lt_rat
  have hsq2_hi := sqrt_two_lt
  have hsq2_pos : 0 < Real.sqrt 2 := by positivity
  obtain ⟨_, _, _, _, _, _, hcosζ2_hi, _, _, _, _, _⟩ := unres_trig_enclosures
  obtain ⟨_, hA_pos_num, hgap_4_num, hnum_2a, _⟩ := unres_num_checks
  set η : ℝ := 1 / 10 ^ 9
  set c_hi : ℝ := 1472 / 10 ^ 6 + ((14142136 : ℝ) / 10 ^ 7) * η
  set M := min gap (max 0 A)
  have hδ_eta_le : δ + Real.sqrt 2 * η ≤ c_hi := by
    have : Real.sqrt 2 * η ≤ ((14142136 : ℝ) / 10 ^ 7) * η :=
      mul_le_mul_of_nonneg_right hsq2_hi.le (by dsimp only [η]; norm_num)
    dsimp only [c_hi]; linarith
  have hA_ge_c : (63 / 4 : ℝ) * c_hi ≤ A := by
    have h1 : (3596 / 10000 : ℝ) * (1 / ((14142136 : ℝ) / 10 ^ 7) - 5586 / 10000 - η -
        (1472 / 10 ^ 6 + ((3141593 : ℝ) / 10 ^ 6) / 2 * η) / (17995 / 10 ^ 6)) ≤ A := by
      have : (3596 / 10000 : ℝ) * ((1472 / 10 ^ 6 + ((3141593 : ℝ) / 10 ^ 6) / 2 * η) / (17995 / 10 ^ 6) - Bout) ≥ 0 :=
        mul_nonneg (by norm_num) (by dsimp only [η]; linarith)
      dsimp only [η] at *; linarith
    dsimp only [c_hi, η] at *; linarith
  have hA_nn : 0 ≤ A := by
    have : (0 : ℝ) ≤ (63 / 4 : ℝ) * c_hi := by dsimp only [c_hi, η]; positivity
    linarith
  have hgap_nn : 0 ≤ gap := by linarith
  have hM0 : 0 ≤ M := le_min hgap_nn (le_max_left _ _)
  have hM_ge : (63 / 4 : ℝ) * (δ + Real.sqrt 2 * η) ≤ M :=
    le_min (by dsimp only [c_hi, η] at *; linarith) (by linarith [le_max_right (0 : ℝ) A])
  have hineq := hcore M rfl hM0 hM_ge
  have h4R : 4 * (1 / Real.sqrt 2) = 2 * Real.sqrt 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hsq2_pos.ne']; rw [hsq]; ring
  rw [h4R] at hineq
  have hnum_nn : 0 ≤ 2 * M ^ 2 - (63 / 4 : ℝ) * M * (δ + Real.sqrt 2 * η) := by
    have heq : 2 * M ^ 2 - (63 / 4 : ℝ) * M * (δ + Real.sqrt 2 * η) =
        M * (2 * M - (63 / 4 : ℝ) * (δ + Real.sqrt 2 * η)) := by ring
    rw [heq]; exact mul_nonneg hM0 (by linarith)
  have hdiv_ge : (2 * M ^ 2 - (63 / 4 : ℝ) * M * c_hi) / (2 * ((14142136 : ℝ) / 10 ^ 7)) ≤
      (2 * M ^ 2 - (63 / 4 : ℝ) * M * (δ + Real.sqrt 2 * η)) / (2 * Real.sqrt 2) := by
    have h1 : 2 * M ^ 2 - (63 / 4 : ℝ) * M * c_hi ≤ 2 * M ^ 2 - (63 / 4 : ℝ) * M * (δ + Real.sqrt 2 * η) := by
      have := mul_le_mul_of_nonneg_left hδ_eta_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 63 / 4) hM0)
      linarith
    calc
      (2 * M ^ 2 - (63 / 4 : ℝ) * M * c_hi) / (2 * ((14142136 : ℝ) / 10 ^ 7))
          ≤ (2 * M ^ 2 - (63 / 4 : ℝ) * M * (δ + Real.sqrt 2 * η)) / (2 * ((14142136 : ℝ) / 10 ^ 7)) :=
        div_le_div_of_nonneg_right h1 (by norm_num)
      _ ≤ (2 * M ^ 2 - (63 / 4 : ℝ) * M * (δ + Real.sqrt 2 * η)) / (2 * Real.sqrt 2) :=
        div_le_div_of_nonneg_left hnum_nn (by positivity) (by linarith)
  have hmain : (17995 / 10 ^ 6 : ℝ) * Bout +
      (2 * M ^ 2 - (63 / 4 : ℝ) * M * c_hi) / (2 * ((14142136 : ℝ) / 10 ^ 7)) -
      ((3141593 : ℝ) / 10 ^ 6) / 2 * η ≤ δ := by
    have h1 : (17995 / 10 ^ 6 : ℝ) * Bout ≤ (1 - Real.cos ((38 / 100 : ℝ) / 2)) * Bout :=
      mul_le_mul_of_nonneg_right (by linarith) hBout_nn
    have h2 : Real.pi / 2 * η ≤ ((3141593 : ℝ) / 10 ^ 6) / 2 * η :=
      mul_le_mul_of_nonneg_right (by linarith) (by dsimp only [η]; norm_num)
    linarith
  have hM_eq : M = min gap A := by dsimp only [M]; rw [max_eq_right hA_nn]
  rcases le_total gap A with hga | hag
  · have hM_val : M = gap := by rw [hM_eq, min_eq_left hga]
    have hquad_mono : 2 * ((52620 : ℝ) / 10 ^ 6) ^ 2 - (63 / 4 : ℝ) * (52620 / 10 ^ 6) * c_hi ≤
        2 * M ^ 2 - (63 / 4 : ℝ) * M * c_hi :=
      quad_mono_ge (by rw [hM_val]; exact hgap_ge) (by rw [hM_val]; dsimp only [c_hi, η]; linarith)
    have hBout_k : 0 ≤ (17995 / 10 ^ 6 : ℝ) * Bout := mul_nonneg (by norm_num) hBout_nn
    have hdiv_m := div_le_div_of_nonneg_right hquad_mono (by norm_num : (0 : ℝ) ≤ 2 * (14142136 / 10 ^ 7))
    dsimp only [c_hi, η] at hdiv_m hmain
    linarith
  · have hM_val : M = A := by rw [hM_eq, min_eq_right hag]
    set x := 1 / ((14142136 : ℝ) / 10 ^ 7) - 5586 / 10000 - η - Bout
    have hcx_le : (3596 / 10000 : ℝ) * x ≤ M := by rw [hM_val]; exact hA_lo
    have hcx_ge : (63 / 4 : ℝ) * c_hi ≤ (3596 / 10000 : ℝ) * x := by
      have h1 : (3596 / 10000 : ℝ) * ((1472 / 10 ^ 6 + ((3141593 : ℝ) / 10 ^ 6) / 2 * η) / (17995 / 10 ^ 6) - Bout) ≥ 0 :=
        mul_nonneg (by norm_num) (by dsimp only [η]; linarith)
      dsimp only [x, c_hi, η] at *; linarith
    have hquad_mono : 2 * ((3596 / 10000 : ℝ) * x) ^ 2 - (63 / 4 : ℝ) * ((3596 / 10000 : ℝ) * x) * c_hi ≤
        2 * M ^ 2 - (63 / 4 : ℝ) * M * c_hi :=
      quad_mono_ge hcx_le (by linarith)
    have hBout_x : Bout = 1 / ((14142136 : ℝ) / 10 ^ 7) - 5586 / 10000 - η - x := by
      dsimp only [x]; ring
    have hsq_pos := unres_quadratic_positive x
    have hdiv_m := div_le_div_of_nonneg_right hquad_mono (by norm_num : (0 : ℝ) ≤ 2 * (14142136 / 10 ^ 7))
    dsimp only [c_hi, η] at hdiv_m hmain hBout_x
    rw [← hBout_x] at hsq_pos
    linarith

/-- **Unrestricted Unit Square Opaque Set Lower Bound**:
Every rectifiable barrier `B` for `unitSquare` has Euclidean length at least
`2 + 1472 / 10 ^ 6 = 2.001472`, beating Kiderlen–Pausinger (2026, `2 + 6.3 × 10⁻⁵`) by `23.4×`. -/
theorem unitSquare_opaque_lower_bound (B : RectifiableBarrier unitSquare) :
    ENNReal.ofReal (2 + 1472 / 10 ^ 6) ≤ B.length := by
  by_contra hlt
  push Not at hlt
  have hfin : B.length < ⊤ := lt_of_lt_of_le hlt le_top
  have hB_lt : B.length.toReal < 2 + 1472 / 10 ^ 6 := by
    have := (ENNReal.toReal_lt_toReal hfin.ne ENNReal.ofReal_ne_top).mpr hlt
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have hB_nn : 0 ≤ B.length.toReal := ENNReal.toReal_nonneg
  let ε : ℝ := min (1 / 10 ^ 9) ((2 + 1472 / 10 ^ 6 - B.length.toReal) / (2 * (B.length.toReal + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  let η : ℝ := 1 / 10 ^ 9
  have hη_pos : 0 < η := by norm_num
  obtain ⟨F, hF_len, hop⟩ := exists_almostOpaque_of_rectifiableBarrier_unrestricted B hfin hε_pos hη_pos
  have hF_lt : totalLen F < 2 + 1472 / 10 ^ 6 := by
    have hε_le : ε ≤ (2 + 1472 / 10 ^ 6 - B.length.toReal) / (2 * (B.length.toReal + 1)) :=
      min_le_right _ _
    have hmul : ε * B.length.toReal ≤ (2 + 1472 / 10 ^ 6 - B.length.toReal) / 2 := by
      calc
        ε * B.length.toReal
            ≤ ((2 + 1472 / 10 ^ 6 - B.length.toReal) / (2 * (B.length.toReal + 1))) *
                (B.length.toReal + 1) := by
          exact mul_le_mul hε_le (by linarith) hB_nn (div_nonneg (by linarith) (by linarith))
        _ = (2 + 1472 / 10 ^ 6 - B.length.toReal) / 2 := by
          field_simp [show B.length.toReal + 1 ≠ 0 by linarith]
    linarith
  have hpi_lo := pi_gt_rat
  have hpi_hi := pi_lt_rat
  have hsq2_lo := sqrt_two_gt
  have hsq2_hi := sqrt_two_lt
  have hsq2_pos : 0 < Real.sqrt 2 := by positivity
  obtain ⟨hsinζ_lo, _, _, _, hcot_lo, hcot_hi, hcosζ2_hi, hsinκ_lo, _, hcosκ_hi, _, _⟩ :=
    unres_trig_enclosures
  -- Split F against the 4 edge disks of Q_{0.38}
  have hdisks_nn : ∀ d ∈ squareDisks (38 / 100), 0 ≤ d.2 := fun d hd => by
    simp only [squareDisks, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> exact div_nonneg zero_le_one (by linarith)
  rcases hspD : splitListDisks (squareDisks (38 / 100)) F with ⟨F_in, F_out⟩
  have hsD := splitListDisks_spec (squareDisks (38 / 100)) hdisks_nn F
  rw [hspD] at hsD
  have hout_int : ∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
      MeasureTheory.volume (unionProj F_out α ∩ proj α '' unitSquare) ≤
      ENNReal.ofReal (2 * Real.cos ((38 / 100 : ℝ) / 2) * totalLen F_out) := by
    refine lintegral_unionProj_inter_compact_le isCompact_unitSquare (by norm_num)
      (by linarith) F_out fun s hs u hu => ?_
    obtain ⟨_, d, hd, hgt⟩ := hsD.2.2.2 s hs
    exact missing_arc_outside_squareDisks (by norm_num) (by linarith) ⟨d, hd, hgt u hu⟩
  -- Geometric bounds on F_in (inside all 4 edge disks)
  have hFin_norm : ∀ s ∈ F_in, ∀ p ∈ s.toSet, ‖p‖ ≤ 1 / Real.sqrt 2 := fun s hs p hp =>
    norm_le_inv_sqrt_two_of_mem_squareDisks (by norm_num) (by linarith)
      (fun d hd => (hsD.2.2.1 s hs).2 d hd p hp)
  have hb_lo : ((2503674 : ℝ) / 10 ^ 6 - 1) / ((14142136 : ℝ) / 10 ^ 7) ≤
      (Real.cos (38 / 100) / Real.sin (38 / 100) - 1) / Real.sqrt 2 := by
    calc
      ((2503674 : ℝ) / 10 ^ 6 - 1) / ((14142136 : ℝ) / 10 ^ 7)
          ≤ ((2503674 : ℝ) / 10 ^ 6 - 1) / Real.sqrt 2 :=
        div_le_div_of_nonneg_left (by norm_num) hsq2_pos hsq2_hi.le
      _ ≤ (Real.cos (38 / 100) / Real.sin (38 / 100) - 1) / Real.sqrt 2 :=
        div_le_div_of_nonneg_right (by linarith) hsq2_pos.le
  obtain ⟨hv_num, hA_pos_num, hgap_4_num, hnum_2a, hgap_num⟩ := unres_num_checks
  have hb_lo_nn : (0 : ℝ) ≤ ((2503674 : ℝ) / 10 ^ 6 - 1) / ((14142136 : ℝ) / 10 ^ 7) := by norm_num
  have hFin_diag : ∀ s ∈ F_in, ∀ p ∈ s.toSet,
      (5586 : ℝ) / 10000 ≤ |proj (Real.pi / 4) p| → |proj (3 * Real.pi / 4) p| ≤ 261150 / 10 ^ 6 :=
    fun s hs p hp hu => by
      have hq := diag_quad_of_mem_squareDisks (by norm_num) (by linarith)
        (fun d hd => (hsD.2.2.1 s hs).2 d hd p hp)
      dsimp only at hq
      exact unres_diag_bound hb_lo_nn hb_lo hv_num (hq.trans (by linarith)) hu
  have hFin_diag2 : ∀ s ∈ F_in, ∀ p ∈ s.toSet,
      (5586 : ℝ) / 10000 ≤ |proj (3 * Real.pi / 4) p| → |proj (Real.pi / 4) p| ≤ 261150 / 10 ^ 6 :=
    fun s hs p hp hv => by
      have hq := diag_quad_of_mem_squareDisks (by norm_num) (by linarith)
        (fun d hd => (hsD.2.2.1 s hs).2 d hd p hp)
      dsimp only at hq
      have hq' : proj (3 * Real.pi / 4) p ^ 2 + proj (Real.pi / 4) p ^ 2 +
          ((Real.cos (38 / 100) / Real.sin (38 / 100) - 1) / Real.sqrt 2) *
            (|proj (3 * Real.pi / 4) p| + |proj (Real.pi / 4) p|) ≤ (2503677 : ℝ) / 10 ^ 6 / 2 := by
        linarith
      exact unres_diag_bound hb_lo_nn hb_lo hv_num hq' hv
  -- Case 1: Bout large enough that exterior waste alone beats 1472/10^6
  set Bout := totalLen F_out
  have hBout_nn : 0 ≤ Bout := totalLen_nonneg F_out
  have hkout_le : (17995 : ℝ) / 10 ^ 6 ≤ 1 - Real.cos ((38 / 100 : ℝ) / 2) := by linarith
  by_cases hBout_big : 1472 / 10 ^ 6 + Real.pi / 2 * η ≤ (17995 / 10 ^ 6) * Bout
  · have hlen_add : totalLen F_in + totalLen F_out = totalLen F := by
      simpa [sumWeight_one] using hsD.1 (fun _ => 1)
    have hcroft0 := crofton_disjoint_intervals_waste (K := unitSquare) (F := F) (F_in := F_in)
      (F_out := F_out) (η := η) (P_K := 4) (c_out := Real.cos ((38 / 100 : ℝ) / 2)) hop hη_pos.le
      (Real.cos_nonneg_of_mem_Icc (x := (38 / 100 : ℝ) / 2) ⟨by linarith, by linarith⟩)
      (fun α => (hsD.2.1 α).symm.subset) hlen_add (by rw [lintegral_volume_proj_unitSquare])
      hout_int [] (fun _ h => by cases h) (fun _ h => by cases h) List.Pairwise.nil
      (fun _ h => by cases h) (fun _ h => by cases h)
    simp only [List.map_nil, List.sum_nil, add_zero] at hcroft0
    have h1 : (17995 / 10 ^ 6 : ℝ) * Bout ≤ (1 - Real.cos ((38 / 100 : ℝ) / 2)) * Bout :=
      mul_le_mul_of_nonneg_right hkout_le hBout_nn
    linarith
  · push Not at hBout_big
    set gap := 2 * ((5586 / 10000 : ℝ) * Real.sin (48 / 100) - (261150 / 10 ^ 6) * Real.cos (48 / 100))
    have hgap_ge : (52620 : ℝ) / 10 ^ 6 ≤ gap := by dsimp only [gap]; linarith
    have hgap_nn : 0 ≤ gap := by linarith
    have hcore := square_almostOpaque_core (F := F) (F_in := F_in) (F_out := F_out)
      (η := η) (t := 5586 / 10000) (κ := 48 / 100) (μ := 63 / 4) (c_mu := 3596 / 10000)
      (v_max := 261150 / 10 ^ 6) (R_in := 1 / Real.sqrt 2) (c_out := Real.cos ((38 / 100 : ℝ) / 2))
      (gap := gap) hop hη_pos.le (by norm_num)
      (by rw [lt_div_iff₀ hsq2_pos]; linarith)
      (by norm_num) (by linarith) (by norm_num) (by norm_num)
      (Real.cos_nonneg_of_mem_Icc (x := (38 / 100 : ℝ) / 2) ⟨by linarith, by linarith⟩)
      (by norm_num) (by positivity) rfl hgap_nn
      (fun α => (hsD.2.1 α).symm.subset) hsD.1 hout_int hFin_norm hFin_diag hFin_diag2 unres_lagrange_ok
    dsimp only at hcore
    have hinv2_ge : 1 / ((14142136 : ℝ) / 10 ^ 7) ≤ 1 / Real.sqrt 2 :=
      one_div_le_one_div_of_le hsq2_pos hsq2_hi.le
    have hBout_ub : Bout < (1472 / 10 ^ 6 + ((3141593 : ℝ) / 10 ^ 6) / 2 * (1 / 10 ^ 9)) / (17995 / 10 ^ 6) := by
      rw [lt_div_iff₀ (by norm_num)]
      have : Real.pi / 2 * (1 / 10 ^ 9) ≤ ((3141593 : ℝ) / 10 ^ 6) / 2 * (1 / 10 ^ 9) :=
        mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
      dsimp only [η] at hBout_big; linarith
    have hA_lo : (3596 / 10000 : ℝ) * (1 / ((14142136 : ℝ) / 10 ^ 7) - 5586 / 10000 - 1 / 10 ^ 9 - Bout) ≤
        (3596 / 10000 : ℝ) * (1 / Real.sqrt 2 - 5586 / 10000 - η - Bout) :=
      mul_le_mul_of_nonneg_left (by dsimp only [η]; linarith) (by norm_num)
    exact unres_case2_contradiction (δ := totalLen F - 2) hBout_nn hBout_ub hgap_ge (by linarith) hA_lo
      (fun M hM hM0 hM_ge => by subst hM; exact hcore hM0 hM_ge)

/-! ## Theorem 2: Interior Unit Square Lower Bound (`2 + 3.31 × 10⁻³`) -/

private lemma inter_trig_enclosures :
    (3828690 : ℝ) / 10 ^ 7 < Real.sin (3929 / 10000) ∧
    Real.sin (3929 / 10000) < (3828700 : ℝ) / 10 ^ 7 ∧
    Real.cos (3929 / 10000) < (9238027 : ℝ) / 10 ^ 7 ∧
    (3824976 : ℝ) / 10 ^ 7 < Real.sin (Real.pi / 4 - 3929 / 10000) ∧
    Real.cos (Real.pi / 4 - 3929 / 10000) < (9239565 : ℝ) / 10 ^ 7 := by
  have hpi_lo := pi_gt_rat
  have hpi_hi := pi_lt_rat
  have h1 : (3828690 : ℝ) / 10 ^ 7 < Real.sin (3929 / 10000) := by
    have := sin_ge_poly7 (x := (3929 : ℝ) / 10000) (by norm_num); norm_num at this; linarith
  have h2 : Real.sin (3929 / 10000) < (3828700 : ℝ) / 10 ^ 7 := by
    have := sin_le_poly5 (x := (3929 : ℝ) / 10000) (by norm_num); norm_num at this; linarith
  have h3 : Real.cos (3929 / 10000) < (9238027 : ℝ) / 10 ^ 7 := by
    have := cos_le_poly8 (x := (3929 : ℝ) / 10000); norm_num at this; linarith
  have ha_lo : (392498 : ℝ) / 10 ^ 6 < Real.pi / 4 - 3929 / 10000 := by linarith
  have h4 : (3824976 : ℝ) / 10 ^ 7 < Real.sin (Real.pi / 4 - 3929 / 10000) := by
    have hm : Real.sin (392498 / 10 ^ 6) ≤ Real.sin (Real.pi / 4 - 3929 / 10000) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ha_lo.le
    have hp := sin_ge_poly7 (x := (392498 : ℝ) / 10 ^ 6) (by norm_num)
    norm_num at hp; linarith
  have h5 : Real.cos (Real.pi / 4 - 3929 / 10000) < (9239565 : ℝ) / 10 ^ 7 := by
    have hm : Real.cos (Real.pi / 4 - 3929 / 10000) ≤ Real.cos (392498 / 10 ^ 6) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith⟩
        ⟨by linarith, by linarith⟩ ha_lo.le
    have hp := cos_le_poly8 (x := (392498 : ℝ) / 10 ^ 6)
    norm_num at hp; linarith
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma inter_lagrange_ok :
    ∀ θ : ℝ, ∀ α₀ : ℝ, α₀ = Real.pi / 4 ∨ α₀ = 3 * Real.pi / 4 →
      ((46667 : ℝ) / 100000) * |Real.cos (α₀ - θ)| ≤
        max 0 (Real.sin (angDistModPi θ α₀ - 3929 / 10000)) + (15 : ℝ) * penSq θ := by
  have hpi_lo := pi_gt_rat
  have hsq2_lo := sqrt_two_gt
  obtain ⟨_, hsinκ_hi, hcosκ_hi, hsin_a_lo, hcos_a_hi⟩ := inter_trig_enclosures
  have hcos_a_lo : 0 ≤ Real.cos (Real.pi / 4 - 3929 / 10000) :=
    Real.cos_nonneg_of_mem_Icc (x := Real.pi / 4 - 3929 / 10000) ⟨by linarith, by linarith⟩
  have hCS : ((15 : ℝ) + (46667 / 100000) / Real.sqrt 2 - Real.sin (Real.pi / 4 - 3929 / 10000)) ^ 2 +
      ((46667 / 100000 : ℝ) / Real.sqrt 2 + Real.cos (Real.pi / 4 - 3929 / 10000)) ^ 2 ≤ (15 : ℝ) ^ 2 := by
    have hinv_le : (46667 / 100000 : ℝ) / Real.sqrt 2 ≤ (46667 / 100000 : ℝ) / (14142135 / 10 ^ 7) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq2_lo.le
    have hinv_nn : (0 : ℝ) ≤ (46667 / 100000 : ℝ) / Real.sqrt 2 := by positivity
    have hA_nn : 0 ≤ (15 : ℝ) + (46667 / 100000) / Real.sqrt 2 - Real.sin (Real.pi / 4 - 3929 / 10000) := by
      linarith [Real.sin_le_one (Real.pi / 4 - 3929 / 10000)]
    have hB_nn : 0 ≤ (46667 / 100000 : ℝ) / Real.sqrt 2 + Real.cos (Real.pi / 4 - 3929 / 10000) := by linarith
    have hnum : ((15 : ℝ) + (46667 / 100000) / (14142135 / 10 ^ 7) - 3824976 / 10 ^ 7) ^ 2 +
        ((46667 / 100000 : ℝ) / (14142135 / 10 ^ 7) + 9239565 / 10 ^ 7) ^ 2 ≤ (15 : ℝ) ^ 2 := by
      norm_num
    nlinarith
  have hend : (46667 / 100000 : ℝ) * Real.cos (3929 / 10000) ≤
      (15 : ℝ) * (1 - Real.cos (Real.pi / 4 - 3929 / 10000)) := by nlinarith
  have hder : (46667 / 100000 : ℝ) * Real.sin (3929 / 10000) ≤
      (15 : ℝ) * Real.sin (Real.pi / 4 - 3929 / 10000) := by nlinarith
  exact fun θ α₀ hα₀ =>
    square_trig_lagrange (by norm_num) (by linarith) (by norm_num) (by norm_num)
      hCS hend hder θ hα₀

private lemma inter_num_checks :
    let R_in : ℝ := (1 + 4 / 10 ^ 9) / (14142135 / 10 ^ 7)
    let v_max : ℝ := R_in - 5314 / 10000
    (0 < R_in) ∧
    (0 ≤ v_max) ∧
    (v_max < 5314 / 10000) ∧
    ((1 / 2 + 2 / 10 ^ 9 : ℝ) ^ 2 * 2 ≤ R_in ^ 2) ∧
    ((82276 : ℝ) / 10 ^ 6 ≤ 2 * ((5314 / 10000 : ℝ) * (3828690 / 10 ^ 7) - v_max * (9238027 / 10 ^ 7))) ∧
    ((81997 : ℝ) / 10 ^ 6 ≤ (46667 / 100000 : ℝ) * (1 / (14142136 / 10 ^ 7) - 5314 / 10000 - 1 / 10 ^ 9)) ∧
    ((15 : ℝ) * (331 / 10 ^ 5 + (14142136 / 10 ^ 7) * (1 / 10 ^ 9)) ≤ 81997 / 10 ^ 6) ∧
    ((331 : ℝ) / 10 ^ 5 <
      (2 * ((81997 : ℝ) / 10 ^ 6) ^ 2 -
        (15 : ℝ) * (81997 / 10 ^ 6) * (331 / 10 ^ 5 + (14142136 / 10 ^ 7) * (1 / 10 ^ 9))) /
        (4 * R_in) -
      (3141593 / 10 ^ 6) / 2 * (1 / 10 ^ 9)) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma inter_contradiction {δ gap A : ℝ}
    (hδ_lt : δ < 331 / 10 ^ 5)
    (hgap_ge : (82276 : ℝ) / 10 ^ 6 ≤ gap)
    (hA_ge : (81997 : ℝ) / 10 ^ 6 ≤ A)
    (hcore : ∀ M : ℝ, M = min gap (max 0 A) → 0 ≤ M →
      (15 : ℝ) * (δ + Real.sqrt 2 * (1 / 10 ^ 9)) ≤ M →
      (2 * M ^ 2 - (15 : ℝ) * M * (δ + Real.sqrt 2 * (1 / 10 ^ 9))) /
        (4 * ((1 + 4 / 10 ^ 9) / (14142135 / 10 ^ 7))) -
      Real.pi / 2 * (1 / 10 ^ 9) ≤ δ) :
    False := by
  have hpi_hi := pi_lt_rat
  have hsq2_hi := sqrt_two_lt
  obtain ⟨hR_pos, _, _, _, _, _, hM_mu_num, hnum_final⟩ := inter_num_checks
  set R_in : ℝ := (1 + 4 / 10 ^ 9) / (14142135 / 10 ^ 7)
  set c_hi : ℝ := 331 / 10 ^ 5 + ((14142136 : ℝ) / 10 ^ 7) * (1 / 10 ^ 9)
  set M := min gap (max 0 A)
  have hM_ge_val : (81997 : ℝ) / 10 ^ 6 ≤ M :=
    le_min (by linarith) (hA_ge.trans (le_max_right 0 A))
  have hM0 : 0 ≤ M := by linarith
  have hδ_eta_le : δ + Real.sqrt 2 * (1 / 10 ^ 9) ≤ c_hi := by
    have : Real.sqrt 2 * (1 / 10 ^ 9) ≤ ((14142136 : ℝ) / 10 ^ 7) * (1 / 10 ^ 9) :=
      mul_le_mul_of_nonneg_right hsq2_hi.le (by norm_num)
    dsimp only [c_hi]; linarith
  have hM_ge_mu : (15 : ℝ) * (δ + Real.sqrt 2 * (1 / 10 ^ 9)) ≤ M := by
    dsimp only [c_hi] at *; linarith
  have hineq := hcore M rfl hM0 hM_ge_mu
  have hquad_mono : 2 * ((81997 : ℝ) / 10 ^ 6) ^ 2 - (15 : ℝ) * (81997 / 10 ^ 6) * c_hi ≤
      2 * M ^ 2 - (15 : ℝ) * M * (δ + Real.sqrt 2 * (1 / 10 ^ 9)) := by
    have h1 : 2 * M ^ 2 - (15 : ℝ) * M * c_hi ≤
        2 * M ^ 2 - (15 : ℝ) * M * (δ + Real.sqrt 2 * (1 / 10 ^ 9)) := by
      have := mul_le_mul_of_nonneg_left hδ_eta_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) hM0)
      linarith
    have h2 := quad_mono_ge (b := 15) (c := c_hi) hM_ge_val (by dsimp only [c_hi]; linarith)
    linarith
  have hdiv_le : (2 * ((81997 : ℝ) / 10 ^ 6) ^ 2 - (15 : ℝ) * (81997 / 10 ^ 6) * c_hi) / (4 * R_in) ≤
      (2 * M ^ 2 - (15 : ℝ) * M * (δ + Real.sqrt 2 * (1 / 10 ^ 9))) / (4 * R_in) :=
    div_le_div_of_nonneg_right hquad_mono (by linarith)
  have hpi_eta : Real.pi / 2 * (1 / 10 ^ 9) ≤ (3141593 / 10 ^ 6) / 2 * (1 / 10 ^ 9) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  dsimp only [c_hi, R_in] at hdiv_le hineq hnum_final
  linarith

/-- **Interior Unit Square Opaque Set Lower Bound**:
Every rectifiable barrier `B` contained inside `unitSquare` has Euclidean length at least
`2 + 331 / 10 ^ 5 = 2.00331`, improving Dumitrescu–Jiang (2014: `2 + 10⁻⁵`) by `331×` and
Kiderlen–Pausinger (2026: `2 + 6.3 × 10⁻⁵`) by `52.5×`. -/
theorem unitSquare_interior_opaque_lower_bound (B : RectifiableBarrier unitSquare)
    (hB_in : (⋃ n, B.curve n '' Set.Icc 0 1) ⊆ unitSquare) :
    ENNReal.ofReal (2 + 331 / 10 ^ 5) ≤ B.length := by
  by_contra hlt
  push Not at hlt
  have hfin : B.length < ⊤ := lt_of_lt_of_le hlt le_top
  have hB_lt : B.length.toReal < 2 + 331 / 10 ^ 5 := by
    have := (ENNReal.toReal_lt_toReal hfin.ne ENNReal.ofReal_ne_top).mpr hlt
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have hB_nn : 0 ≤ B.length.toReal := ENNReal.toReal_nonneg
  let ε : ℝ := min (1 / 10 ^ 9) ((2 + 331 / 10 ^ 5 - B.length.toReal) / (2 * (B.length.toReal + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hε_le1 : ε ≤ 1 / 10 ^ 9 := min_le_left _ _
  let η : ℝ := 1 / 10 ^ 9
  have hη_pos : 0 < η := by norm_num
  obtain ⟨F, hF_len, hop, hF_near⟩ := exists_almostOpaque_of_rectifiableBarrier B hfin hε_pos hη_pos
    convex_unitSquare hB_in zero_le_one (fun p hp => norm_le_one_of_mem_unitSquare hp)
  have hF_lt : totalLen F < 2 + 331 / 10 ^ 5 := by
    have hε_le : ε ≤ (2 + 331 / 10 ^ 5 - B.length.toReal) / (2 * (B.length.toReal + 1)) :=
      min_le_right _ _
    have hmul : ε * B.length.toReal ≤ (2 + 331 / 10 ^ 5 - B.length.toReal) / 2 := by
      calc
        ε * B.length.toReal
            ≤ ((2 + 331 / 10 ^ 5 - B.length.toReal) / (2 * (B.length.toReal + 1))) *
                (B.length.toReal + 1) := by
          exact mul_le_mul hε_le (by linarith) hB_nn (div_nonneg (by linarith) (by linarith))
        _ = (2 + 331 / 10 ^ 5 - B.length.toReal) / 2 := by
          field_simp [show B.length.toReal + 1 ≠ 0 by linarith]
    linarith
  have hpi_lo := pi_gt_rat
  have hpi_hi := pi_lt_rat
  have hsq2_lo := sqrt_two_gt
  have hsq2_hi := sqrt_two_lt
  have hsq2_pos : 0 < Real.sqrt 2 := by positivity
  obtain ⟨hsinκ_lo, _, hcosκ_hi, _, _⟩ := inter_trig_enclosures
  obtain ⟨hR_pos, hv_nn, hv_lt, hR_sq, hgap_num, hA_num, hM_mu_num, hnum_final⟩ := inter_num_checks
  -- Coordinate proximity: every p ∈ s.toSet (s ∈ F) satisfies |p 0|, |p 1| ≤ 1/2 + 2/10^9
  have hF_box : ∀ s ∈ F, ∀ p ∈ s.toSet, |p 0| ≤ 1 / 2 + 2 / 10 ^ 9 ∧ |p 1| ≤ 1 / 2 + 2 / 10 ^ 9 :=
    fun s hs p hp => by
      obtain ⟨q, hq, hdist⟩ := hF_near s hs p hp
      have hd : dist p q ≤ 2 / 10 ^ 9 := by linarith
      have h0 : |p 0 - q 0| ≤ 2 / 10 ^ 9 := by
        have hsq : (p 0 - q 0) ^ 2 ≤ dist p q ^ 2 := by rw [dist_sq_eq]; nlinarith [sq_nonneg (p 1 - q 1)]
        have : |p 0 - q 0| ≤ dist p q := by nlinarith [sq_abs (p 0 - q 0), abs_nonneg (p 0 - q 0), dist_nonneg (x := p) (y := q)]
        linarith
      have h1 : |p 1 - q 1| ≤ 2 / 10 ^ 9 := by
        have hsq : (p 1 - q 1) ^ 2 ≤ dist p q ^ 2 := by rw [dist_sq_eq]; nlinarith [sq_nonneg (p 0 - q 0)]
        have : |p 1 - q 1| ≤ dist p q := by nlinarith [sq_abs (p 1 - q 1), abs_nonneg (p 1 - q 1), dist_nonneg (x := p) (y := q)]
        linarith
      exact ⟨by linarith [abs_sub_abs_le_abs_sub (p 0) (q 0), hq.1],
             by linarith [abs_sub_abs_le_abs_sub (p 1) (q 1), hq.2]⟩
  set R_in : ℝ := (1 + 4 / 10 ^ 9) / (14142135 / 10 ^ 7)
  set v_max : ℝ := R_in - 5314 / 10000
  have hF_norm : ∀ s ∈ F, ∀ p ∈ s.toSet, ‖p‖ ≤ R_in := fun s hs p hp => by
    obtain ⟨h0, h1⟩ := hF_box s hs p hp
    have hsq : ‖p‖ ^ 2 ≤ (1 / 2 + 2 / 10 ^ 9) ^ 2 * 2 := by
      rw [norm_sq_eq]; nlinarith [abs_le.mp h0, abs_le.mp h1]
    have hle : ‖p‖ ^ 2 ≤ R_in ^ 2 := hsq.trans hR_sq
    by_contra hgt; push Not at hgt
    have : R_in ^ 2 < ‖p‖ ^ 2 := by nlinarith [norm_nonneg p, hR_pos]
    linarith
  have hF_diag_sum : ∀ s ∈ F, ∀ p ∈ s.toSet,
      |proj (Real.pi / 4) p| + |proj (3 * Real.pi / 4) p| ≤ R_in := fun s hs p hp => by
    obtain ⟨h0, h1⟩ := hF_box s hs p hp
    rw [proj_pi_div_four_eq, proj_three_pi_div_four_eq, abs_div, abs_div,
      abs_of_pos hsq2_pos, ← add_div]
    have hsum : |p 0 + p 1| + |p 1 - p 0| ≤ 1 + 4 / 10 ^ 9 := by
      have h0' := abs_le.mp h0; have h1' := abs_le.mp h1
      rcases le_total 0 (p 0 + p 1) with ha | ha <;> rcases le_total 0 (p 1 - p 0) with hb | hb
      · rw [abs_of_nonneg ha, abs_of_nonneg hb]; linarith
      · rw [abs_of_nonneg ha, abs_of_nonpos hb]; linarith
      · rw [abs_of_nonpos ha, abs_of_nonneg hb]; linarith
      · rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith
    calc
      (|p 0 + p 1| + |p 1 - p 0|) / Real.sqrt 2
          ≤ (1 + 4 / 10 ^ 9) / Real.sqrt 2 := div_le_div_of_nonneg_right hsum hsq2_pos.le
      _ ≤ R_in := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq2_lo.le
  set gap := 2 * ((5314 / 10000 : ℝ) * Real.sin (3929 / 10000) - v_max * Real.cos (3929 / 10000))
  have hgap_ge : (82276 : ℝ) / 10 ^ 6 ≤ gap := by
    have h1 : v_max * Real.cos (3929 / 10000) ≤ v_max * (9238027 / 10 ^ 7) :=
      mul_le_mul_of_nonneg_left hcosκ_hi.le hv_nn
    dsimp only [gap]; linarith
  have hgap_nn : 0 ≤ gap := by linarith
  have hcore := square_almostOpaque_core (F := F) (F_in := F) (F_out := [])
    (η := η) (t := 5314 / 10000) (κ := 3929 / 10000) (μ := 15) (c_mu := 46667 / 100000)
    (v_max := v_max) (R_in := R_in) (c_out := 1) (gap := gap)
    hop hη_pos.le (by norm_num)
    (by rw [lt_div_iff₀ hsq2_pos]; linarith)
    (by norm_num) (by linarith) (by norm_num) (by norm_num)
    zero_le_one hv_lt hR_pos rfl hgap_nn
    (fun α => by simp [unionProj]) (fun w => by simp [sumWeight])
    (by simp [unionProj, totalLen]) hF_norm
    (fun s hs p hp hu => by linarith [hF_diag_sum s hs p hp])
    (fun s hs p hp hv => by linarith [hF_diag_sum s hs p hp])
    inter_lagrange_ok
  dsimp only at hcore
  have hnil : totalLen [] = 0 := by simp [totalLen]
  rw [hnil, sub_zero, sub_self, zero_mul, zero_add] at hcore
  have hA_ge : (81997 : ℝ) / 10 ^ 6 ≤ (46667 / 100000 : ℝ) * (1 / Real.sqrt 2 - 5314 / 10000 - η) := by
    have hinv2_ge : 1 / ((14142136 : ℝ) / 10 ^ 7) ≤ 1 / Real.sqrt 2 :=
      one_div_le_one_div_of_le hsq2_pos hsq2_hi.le
    have := mul_le_mul_of_nonneg_left (show 1 / ((14142136 : ℝ) / 10 ^ 7) - 5314 / 10000 - 1 / 10 ^ 9 ≤
      1 / Real.sqrt 2 - 5314 / 10000 - η by dsimp only [η]; linarith) (by norm_num : (0 : ℝ) ≤ 46667 / 100000)
    linarith
  exact inter_contradiction (δ := totalLen F - 2) (by linarith) hgap_ge hA_ge
    (fun M hM hM0 hM_ge => by subst hM; exact hcore hM0 hM_ge)

end TruthMines.Results.OpaqueSets
