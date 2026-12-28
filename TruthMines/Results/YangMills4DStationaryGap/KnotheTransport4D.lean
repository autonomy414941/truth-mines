/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.KnotheTransport1D
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Four-Dimensional Knothe–Rosenblatt Triangular Transport Engine on `[-A, A]⁴`

Formalizes the 4D iterated box integral `boxInt4`, Fubini axis permutation `boxInt4_move_coord_inner`,
4D triangular product-target Knothe–Rosenblatt diffeomorphism `knotheU4D`, 4-term AM–GM, and
axiswise 1D integration by parts `boxInt4_ibp_scaled_coord`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators

/-! ### 1. 4D Coordinate Helper `vec4` and Iterated Box Integral `boxInt4` -/

abbrev Pt4 := Fin 4 → ℝ

def vec4 (x₀ x₁ x₂ x₃ : ℝ) : Pt4
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃

@[simp] theorem vec4_0 (x₀ x₁ x₂ x₃ : ℝ) : vec4 x₀ x₁ x₂ x₃ 0 = x₀ := rfl
@[simp] theorem vec4_1 (x₀ x₁ x₂ x₃ : ℝ) : vec4 x₀ x₁ x₂ x₃ 1 = x₁ := rfl
@[simp] theorem vec4_2 (x₀ x₁ x₂ x₃ : ℝ) : vec4 x₀ x₁ x₂ x₃ 2 = x₂ := rfl
@[simp] theorem vec4_3 (x₀ x₁ x₂ x₃ : ℝ) : vec4 x₀ x₁ x₂ x₃ 3 = x₃ := rfl

theorem continuous_vec4 :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ => vec4 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
  · exact continuous_snd.comp (continuous_snd.comp continuous_snd)

/-- Insert active coordinate `t` at axis `k : Fin 4` among remaining coordinates `(y₀, y₁, y₂)`. -/
def insCoord4 : Fin 4 → ℝ → ℝ → ℝ → ℝ → Pt4
  | 0, t, y₀, y₁, y₂ => vec4 t y₀ y₁ y₂
  | 1, t, y₀, y₁, y₂ => vec4 y₀ t y₁ y₂
  | 2, t, y₀, y₁, y₂ => vec4 y₀ y₁ t y₂
  | 3, t, y₀, y₁, y₂ => vec4 y₀ y₁ y₂ t

/-- 4D iterated box integral over `[-A, A]⁴`. -/
noncomputable def boxInt4 (A : ℝ) (F : Pt4 → ℝ) : ℝ :=
  ∫ x₀ in (-A)..A, ∫ x₁ in (-A)..A, ∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A,
    F (vec4 x₀ x₁ x₂ x₃)

theorem continuous_int_last {A : ℝ} {G : ℝ × ℝ × ℝ × ℝ → ℝ} (hG : Continuous G) :
    Continuous (fun p : ℝ × ℝ × ℝ => ∫ x₃ in (-A)..A, G (p.1, p.2.1, p.2.2, x₃)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ × ℝ) (x₃ : ℝ) => G (p.1, p.2.1, p.2.2, x₃))
    (by
      have heq : Function.uncurry (fun (p : ℝ × ℝ × ℝ) (x₃ : ℝ) => G (p.1, p.2.1, p.2.2, x₃)) =
          fun q : (ℝ × ℝ × ℝ) × ℝ => G (q.1.1, q.1.2.1, q.1.2.2, q.2) := by
        funext q; rfl
      rw [heq]
      exact hG.comp (continuous_fst.fst.prodMk
        (((continuous_fst.comp continuous_snd).comp continuous_fst).prodMk
          (((continuous_snd.comp continuous_snd).comp continuous_fst).prodMk continuous_snd))))
    (-A) A

theorem continuous_int_last2 {A : ℝ} {G : ℝ × ℝ × ℝ → ℝ} (hG : Continuous G) :
    Continuous (fun p : ℝ × ℝ => ∫ x₂ in (-A)..A, G (p.1, p.2, x₂)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) (x₂ : ℝ) => G (p.1, p.2, x₂))
    (by
      have heq : Function.uncurry (fun (p : ℝ × ℝ) (x₂ : ℝ) => G (p.1, p.2, x₂)) =
          fun q : (ℝ × ℝ) × ℝ => G (q.1.1, q.1.2, q.2) := by
        funext q; rfl
      rw [heq]
      exact hG.comp (continuous_fst.fst.prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    (-A) A

theorem continuous_int_last1 {A : ℝ} {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    Continuous (fun x₀ : ℝ => ∫ x₁ in (-A)..A, G (x₀, x₁)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x₀ x₁ => G (x₀, x₁)) hG (-A) A

theorem boxInt4_nonneg {A : ℝ} (hA : 0 ≤ A) {F : Pt4 → ℝ}
    (hF_nn : ∀ x : Pt4, 0 ≤ F x) : 0 ≤ boxInt4 A F := by
  have hle : -A ≤ A := by linarith
  unfold boxInt4
  refine integral_nonneg hle fun x₀ _ => integral_nonneg hle fun x₁ _ =>
    integral_nonneg hle fun x₂ _ => integral_nonneg hle fun x₃ _ => hF_nn _

theorem boxInt4_const_mul (A c : ℝ) (F : Pt4 → ℝ) :
    boxInt4 A (fun x => c * F x) = c * boxInt4 A F := by
  unfold boxInt4
  simp_rw [intervalIntegral.integral_const_mul]

theorem boxInt4_add {A : ℝ} {F G : Pt4 → ℝ} (hF : Continuous F) (hG : Continuous G) :
    boxInt4 A (fun x => F x + G x) = boxInt4 A F + boxInt4 A G := by
  unfold boxInt4
  have hF4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F (vec4 p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
    hF.comp continuous_vec4
  have hG4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => G (vec4 p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
    hG.comp continuous_vec4
  have hF3 := continuous_int_last (A := A) hF4
  have hG3 := continuous_int_last (A := A) hG4
  have hF2 := continuous_int_last2 (A := A) hF3
  have hG2 := continuous_int_last2 (A := A) hG3
  have hF1 := continuous_int_last1 (A := A) hF2
  have hG1 := continuous_int_last1 (A := A) hG2
  have hs3 : ∀ x₀ x₁ x₂,
      (∫ x₃ in (-A)..A, F (vec4 x₀ x₁ x₂ x₃) + G (vec4 x₀ x₁ x₂ x₃)) =
        (∫ x₃ in (-A)..A, F (vec4 x₀ x₁ x₂ x₃)) + (∫ x₃ in (-A)..A, G (vec4 x₀ x₁ x₂ x₃)) := by
    intro x₀ x₁ x₂
    have cF : Continuous (fun x₃ : ℝ => F (vec4 x₀ x₁ x₂ x₃)) :=
      hF4.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    have cG : Continuous (fun x₃ : ℝ => G (vec4 x₀ x₁ x₂ x₃)) :=
      hG4.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    exact intervalIntegral.integral_add (cF.intervalIntegrable _ _) (cG.intervalIntegrable _ _)
  simp_rw [hs3]
  have hs2 : ∀ x₀ x₁,
      (∫ x₂ in (-A)..A, (∫ x₃ in (-A)..A, F (vec4 x₀ x₁ x₂ x₃)) +
        (∫ x₃ in (-A)..A, G (vec4 x₀ x₁ x₂ x₃))) =
      (∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A, F (vec4 x₀ x₁ x₂ x₃)) +
        (∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A, G (vec4 x₀ x₁ x₂ x₃)) := by
    intro x₀ x₁
    have cF : Continuous (fun x₂ : ℝ => ∫ x₃ in (-A)..A, F (vec4 x₀ x₁ x₂ x₃)) :=
      hF3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have cG : Continuous (fun x₂ : ℝ => ∫ x₃ in (-A)..A, G (vec4 x₀ x₁ x₂ x₃)) :=
      hG3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact intervalIntegral.integral_add (cF.intervalIntegrable _ _) (cG.intervalIntegrable _ _)
  simp_rw [hs2]
  have hs1 : ∀ x₀,
      (∫ x₁ in (-A)..A, (∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A, F (vec4 x₀ x₁ x₂ x₃)) +
        (∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A, G (vec4 x₀ x₁ x₂ x₃))) =
      (∫ x₁ in (-A)..A, ∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A, F (vec4 x₀ x₁ x₂ x₃)) +
        (∫ x₁ in (-A)..A, ∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A, G (vec4 x₀ x₁ x₂ x₃)) := by
    intro x₀
    have cF : Continuous (fun x₁ : ℝ => ∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A, F (vec4 x₀ x₁ x₂ x₃)) :=
      hF2.comp (continuous_const.prodMk continuous_id)
    have cG : Continuous (fun x₁ : ℝ => ∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A, G (vec4 x₀ x₁ x₂ x₃)) :=
      hG2.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_add (cF.intervalIntegrable _ _) (cG.intervalIntegrable _ _)
  simp_rw [hs1]
  exact intervalIntegral.integral_add (hF1.intervalIntegrable _ _) (hG1.intervalIntegrable _ _)

theorem boxInt4_sub {A : ℝ} {F G : Pt4 → ℝ} (hF : Continuous F) (hG : Continuous G) :
    boxInt4 A (fun x => F x - G x) = boxInt4 A F - boxInt4 A G := by
  have hrew : (fun x => F x - G x) = fun x => F x + (-1 : ℝ) * G x := by funext x; ring
  have hcG : Continuous (fun x => (-1 : ℝ) * G x) := continuous_const.mul hG
  rw [hrew, boxInt4_add hF hcG, boxInt4_const_mul]
  ring

theorem boxInt4_mono {A : ℝ} (hA : 0 ≤ A) {F G : Pt4 → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hle : ∀ x : Pt4, F x ≤ G x) :
    boxInt4 A F ≤ boxInt4 A G := by
  have hnn : 0 ≤ boxInt4 A (fun x => G x - F x) :=
    boxInt4_nonneg hA fun x => sub_nonneg.mpr (hle x)
  rw [boxInt4_sub hG hF] at hnn
  linarith

theorem boxInt4_finset_sum {ι : Type*} (s : Finset ι) {A : ℝ} {F : ι → Pt4 → ℝ}
    (hF : ∀ i ∈ s, Continuous (F i)) :
    boxInt4 A (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, boxInt4 A (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold boxInt4; simp
  | @insert a s ha ih =>
      have ha_cont : Continuous (F a) := hF a (Finset.mem_insert_self a s)
      have hs_cont : ∀ i ∈ s, Continuous (F i) :=
        fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hsum_cont : Continuous (fun x => ∑ i ∈ s, F i x) :=
        continuous_finsetSum s fun i hi => hs_cont i hi
      simp_rw [Finset.sum_insert ha]
      rw [boxInt4_add ha_cont hsum_cont, ih hs_cont]

theorem boxInt4_prod4 (B : ℝ) (f₀ f₁ f₂ f₃ : ℝ → ℝ) :
    boxInt4 B (fun u => f₀ (u 0) * f₁ (u 1) * f₂ (u 2) * f₃ (u 3)) =
      (∫ u₀ in (-B)..B, f₀ u₀) * (∫ u₁ in (-B)..B, f₁ u₁) *
        (∫ u₂ in (-B)..B, f₂ u₂) * (∫ u₃ in (-B)..B, f₃ u₃) := by
  unfold boxInt4
  simp only [vec4_0, vec4_1, vec4_2, vec4_3]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- **4D Cauchy–Schwarz on `boxInt4`** via quadratic discriminant `0 ≤ boxInt4 A ((t F - G)²)`. -/
theorem boxInt4_cauchy_schwarz {A : ℝ} (hA : 0 ≤ A) {F G : Pt4 → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    boxInt4 A (fun x => F x * G x) ^ 2 ≤
      boxInt4 A (fun x => F x ^ 2) * boxInt4 A (fun x => G x ^ 2) := by
  let a := boxInt4 A (fun x => F x ^ 2)
  let b := boxInt4 A (fun x => F x * G x)
  let c := boxInt4 A (fun x => G x ^ 2)
  have ha_nn : 0 ≤ a := boxInt4_nonneg hA fun _ => sq_nonneg _
  have hc_nn : 0 ≤ c := boxInt4_nonneg hA fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * b + c := by
    intro t
    have hnn : 0 ≤ boxInt4 A (fun x => (t * F x - G x) ^ 2) :=
      boxInt4_nonneg hA fun _ => sq_nonneg _
    have hexp : (fun x : Pt4 => (t * F x - G x) ^ 2) =
        fun x : Pt4 => (t ^ 2 * (F x ^ 2) + (-2 * t) * (F x * G x)) + G x ^ 2 := by
      funext x; ring
    have hc1 : Continuous (fun x : Pt4 => t ^ 2 * (F x ^ 2)) :=
      continuous_const.mul (hF.pow 2)
    have hc2 : Continuous (fun x : Pt4 => (-2 * t) * (F x * G x)) :=
      continuous_const.mul (hF.mul hG)
    have hc12 : Continuous (fun x : Pt4 => t ^ 2 * (F x ^ 2) + (-2 * t) * (F x * G x)) := hc1.add hc2
    have hc3 : Continuous (fun x : Pt4 => G x ^ 2) := hG.pow 2
    rw [hexp, boxInt4_add hc12 hc3, boxInt4_add hc1 hc2,
        boxInt4_const_mul, boxInt4_const_mul] at hnn
    dsimp only [a, b, c]
    linarith
  change b ^ 2 ≤ a * c
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · rw [hb0, ha0]; norm_num
    · have h := hquad ((c + 1) / (2 * b))
      rw [ha0, mul_zero, zero_sub] at h
      have hmul : 2 * ((c + 1) / (2 * b)) * b = c + 1 := by field_simp [hb0]
      linarith
  · have h := hquad (b / a)
    have hmul := mul_le_mul_of_nonneg_left h ha_nn
    have hsimp : a * ((b / a) ^ 2 * a - 2 * (b / a) * b + c) = a * c - b ^ 2 := by
      field_simp [ha0]; ring
    linarith

/-- Swap two adjacent `(-A)..A` interval integrals of a jointly continuous function. -/
private theorem swap_int2 {A : ℝ} {H : ℝ → ℝ → ℝ} (hH : Continuous H.uncurry) :
    (∫ x in (-A)..A, ∫ y in (-A)..A, H x y) =
      ∫ y in (-A)..A, ∫ x in (-A)..A, H x y := by
  refine intervalIntegral_intervalIntegral_swap ?_
  exact (hH.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- Move coordinate `k : Fin 4` to the innermost integral of `boxInt4 A F`. -/
theorem boxInt4_move_coord_inner {A : ℝ} {F : Pt4 → ℝ} (hF : Continuous F) (k : Fin 4) :
    boxInt4 A F =
      ∫ y₀ in (-A)..A, ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A, ∫ t in (-A)..A,
        F (insCoord4 k t y₀ y₁ y₂) := by
  have hF4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F (vec4 p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
    hF.comp continuous_vec4
  fin_cases k
  · change boxInt4 A F =
      ∫ y₀ in (-A)..A, ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A, ∫ t in (-A)..A,
        F (vec4 t y₀ y₁ y₂)
    unfold boxInt4
    have h3 := continuous_int_last (A := A) hF4
    have h2 := continuous_int_last2 (A := A) h3
    rw [swap_int2 (A := A) (H := fun x₀ x₁ => ∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A, F (vec4 x₀ x₁ x₂ x₃)) h2]
    refine integral_congr fun y₀ _ => ?_
    have h3_y0 : Continuous (Function.uncurry fun x₀ x₂ =>
        ∫ x₃ in (-A)..A, F (vec4 x₀ y₀ x₂ x₃)) :=
      h3.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    rw [swap_int2 (A := A) h3_y0]
    refine integral_congr fun y₁ _ => ?_
    have h4_y01 : Continuous (Function.uncurry fun x₀ x₃ => F (vec4 x₀ y₀ y₁ x₃)) :=
      hF4.comp (continuous_fst.prodMk
        (continuous_const.prodMk (continuous_const.prodMk continuous_snd)))
    exact swap_int2 (A := A) h4_y01
  · change boxInt4 A F =
      ∫ y₀ in (-A)..A, ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A, ∫ t in (-A)..A,
        F (vec4 y₀ t y₁ y₂)
    unfold boxInt4
    have h3 := continuous_int_last (A := A) hF4
    refine integral_congr fun y₀ _ => ?_
    have h3_y0 : Continuous (Function.uncurry fun x₁ x₂ =>
        ∫ x₃ in (-A)..A, F (vec4 y₀ x₁ x₂ x₃)) :=
      h3.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
    rw [swap_int2 (A := A) h3_y0]
    refine integral_congr fun y₁ _ => ?_
    have h4_y01 : Continuous (Function.uncurry fun x₁ x₃ => F (vec4 y₀ x₁ y₁ x₃)) :=
      hF4.comp (continuous_const.prodMk
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    exact swap_int2 (A := A) h4_y01
  · change boxInt4 A F =
      ∫ y₀ in (-A)..A, ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A, ∫ t in (-A)..A,
        F (vec4 y₀ y₁ t y₂)
    unfold boxInt4
    refine integral_congr fun y₀ _ => integral_congr fun y₁ _ => ?_
    have h4_y01 : Continuous (Function.uncurry fun x₂ x₃ => F (vec4 y₀ y₁ x₂ x₃)) :=
      hF4.comp (continuous_const.prodMk
        (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
    exact swap_int2 (A := A) h4_y01
  · rfl

/-! ### 2. 4D Triangular Product-Target Knothe–Rosenblatt Map `knotheU4D` -/

section ProductKnothe

noncomputable def margP2 (A : ℝ) (P : Pt4 → ℝ) (x₀ x₁ x₂ : ℝ) : ℝ :=
  ∫ x₃ in (-A)..A, P (vec4 x₀ x₁ x₂ x₃)

noncomputable def margP1 (A : ℝ) (P : Pt4 → ℝ) (x₀ x₁ : ℝ) : ℝ :=
  ∫ x₂ in (-A)..A, margP2 A P x₀ x₁ x₂

noncomputable def margP0 (A : ℝ) (P : Pt4 → ℝ) (x₀ : ℝ) : ℝ :=
  ∫ x₁ in (-A)..A, margP1 A P x₀ x₁

theorem continuous_margP2 (A : ℝ) {P : Pt4 → ℝ} (hP : Continuous P) :
    Continuous (fun p : ℝ × ℝ × ℝ => margP2 A P p.1 p.2.1 p.2.2) :=
  continuous_int_last (hP.comp continuous_vec4)

theorem continuous_margP1 (A : ℝ) {P : Pt4 → ℝ} (hP : Continuous P) :
    Continuous (fun p : ℝ × ℝ => margP1 A P p.1 p.2) :=
  continuous_int_last2 (continuous_margP2 A hP)

theorem continuous_margP0 (A : ℝ) {P : Pt4 → ℝ} (hP : Continuous P) :
    Continuous (margP0 A P) :=
  continuous_int_last1 (continuous_margP1 A hP)

theorem continuous_sliceP (x₀ x₁ x₂ : ℝ) {P : Pt4 → ℝ} (hP : Continuous P) :
    Continuous (fun t : ℝ => P (vec4 x₀ x₁ x₂ t)) :=
  (hP.comp continuous_vec4).comp
    (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

theorem continuous_sliceMargP2 (A x₀ x₁ : ℝ) {P : Pt4 → ℝ} (hP : Continuous P) :
    Continuous (margP2 A P x₀ x₁) :=
  (continuous_margP2 A hP).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

theorem continuous_sliceMargP1 (A x₀ : ℝ) {P : Pt4 → ℝ} (hP : Continuous P) :
    Continuous (margP1 A P x₀) :=
  (continuous_margP1 A hP).comp (continuous_const.prodMk continuous_id)

theorem margP2_pos {A : ℝ} (hA : 0 < A) {P : Pt4 → ℝ} (hP_cont : Continuous P)
    (hP_pos : ∀ x, 0 < P x) (x₀ x₁ x₂ : ℝ) : 0 < margP2 A P x₀ x₁ x₂ :=
  (knothe1DMap_pos hA one_pos continuous_const (fun _ => one_pos)
    (continuous_sliceP x₀ x₁ x₂ hP_cont) (fun _ _ => hP_pos _)).1

theorem margP1_pos {A : ℝ} (hA : 0 < A) {P : Pt4 → ℝ} (hP_cont : Continuous P)
    (hP_pos : ∀ x, 0 < P x) (x₀ x₁ : ℝ) : 0 < margP1 A P x₀ x₁ :=
  (knothe1DMap_pos hA one_pos continuous_const (fun _ => one_pos)
    (continuous_sliceMargP2 A x₀ x₁ hP_cont)
    (fun t _ => margP2_pos hA hP_cont hP_pos x₀ x₁ t)).1

theorem margP0_pos {A : ℝ} (hA : 0 < A) {P : Pt4 → ℝ} (hP_cont : Continuous P)
    (hP_pos : ∀ x, 0 < P x) (x₀ : ℝ) : 0 < margP0 A P x₀ :=
  (knothe1DMap_pos hA one_pos continuous_const (fun _ => one_pos)
    (continuous_sliceMargP1 A x₀ hP_cont)
    (fun t _ => margP1_pos hA hP_cont hP_pos x₀ t)).1

theorem boxInt4_pos_of_pos {A : ℝ} (hA : 0 < A) {P : Pt4 → ℝ} (hP_cont : Continuous P)
    (hP_pos : ∀ x, 0 < P x) : 0 < boxInt4 A P :=
  (knothe1DMap_pos hA one_pos continuous_const (fun _ => one_pos)
    (continuous_margP0 A hP_cont) (fun t _ => margP0_pos hA hP_cont hP_pos t)).1

/-- Coordinate `k` of the 4D triangular Knothe map `U : [-A, A]⁴ → [-B, B]⁴`. -/
noncomputable def knotheUCoord (A : ℝ) {B : ℝ} (hB : 0 < B) {σ : Fin 4 → ℝ → ℝ}
    (hσ_cont : ∀ k, Continuous (σ k)) (hσ_pos : ∀ k z, 0 < σ k z) (P : Pt4 → ℝ) :
    Fin 4 → Pt4 → ℝ
  | 0, x => knothe1DMap A hB (hσ_cont 0) (hσ_pos 0) (margP0 A P) (x 0)
  | 1, x => knothe1DMap A hB (hσ_cont 1) (hσ_pos 1) (margP1 A P (x 0)) (x 1)
  | 2, x => knothe1DMap A hB (hσ_cont 2) (hσ_pos 2) (margP2 A P (x 0) (x 1)) (x 2)
  | 3, x => knothe1DMap A hB (hσ_cont 3) (hσ_pos 3)
              (fun t => P (vec4 (x 0) (x 1) (x 2) t)) (x 3)

noncomputable def knotheU4D (A : ℝ) {B : ℝ} (hB : 0 < B) {σ : Fin 4 → ℝ → ℝ}
    (hσ_cont : ∀ k, Continuous (σ k)) (hσ_pos : ∀ k z, 0 < σ k z) (P : Pt4 → ℝ)
    (x : Pt4) : Pt4 :=
  fun k => knotheUCoord A hB hσ_cont hσ_pos P k x

theorem continuous_knotheUCoord {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {σ : Fin 4 → ℝ → ℝ}
    (hσ_cont : ∀ k, Continuous (σ k)) (hσ_pos : ∀ k z, 0 < σ k z)
    {P : Pt4 → ℝ} (hP_cont : Continuous P) (hP_pos : ∀ x, 0 < P x) (k : Fin 4) :
    Continuous (knotheUCoord A hB hσ_cont hσ_pos P k) := by
  fin_cases k
  · change Continuous fun x : Pt4 =>
      knothe1DMap A hB (hσ_cont 0) (hσ_pos 0) (margP0 A P) (x 0)
    unfold knothe1DMap
    refine (continuous_targetInvCDF hB (hσ_cont 0) (hσ_pos 0)).comp (continuous_const.mul ?_)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : Pt4) t => margP0 A P t)
      ((continuous_margP0 A hP_cont).comp continuous_snd) (continuous_apply (0 : Fin 4) : Continuous fun x : Pt4 => x 0)
  · change Continuous fun x : Pt4 =>
      knothe1DMap A hB (hσ_cont 1) (hσ_pos 1) (margP1 A P (x 0)) (x 1)
    unfold knothe1DMap
    refine (continuous_targetInvCDF hB (hσ_cont 1) (hσ_pos 1)).comp ?_
    have hden : Continuous (fun x : Pt4 => ∫ t in (-A)..A, margP1 A P (x 0) t) :=
      (continuous_margP0 A hP_cont).comp (continuous_apply (0 : Fin 4) : Continuous fun x : Pt4 => x 0)
    have hnum : Continuous (fun x : Pt4 => ∫ t in (-A)..x 1, margP1 A P (x 0) t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (x : Pt4) t => margP1 A P (x 0) t)
        ((continuous_margP1 A hP_cont).comp (((continuous_apply (0 : Fin 4) : Continuous fun x : Pt4 => x 0).comp continuous_fst).prodMk continuous_snd))
        (continuous_apply (1 : Fin 4) : Continuous fun x : Pt4 => x 1)
    exact (continuous_const.div hden fun x => ne_of_gt (margP0_pos hA hP_cont hP_pos _)).mul hnum
  · change Continuous fun x : Pt4 =>
      knothe1DMap A hB (hσ_cont 2) (hσ_pos 2) (margP2 A P (x 0) (x 1)) (x 2)
    unfold knothe1DMap
    refine (continuous_targetInvCDF hB (hσ_cont 2) (hσ_pos 2)).comp ?_
    have hden : Continuous (fun x : Pt4 => ∫ t in (-A)..A, margP2 A P (x 0) (x 1) t) :=
      (continuous_margP1 A hP_cont).comp ((continuous_apply (0 : Fin 4) : Continuous fun x : Pt4 => x 0).prodMk (continuous_apply (1 : Fin 4) : Continuous fun x : Pt4 => x 1))
    have hnum : Continuous (fun x : Pt4 => ∫ t in (-A)..x 2, margP2 A P (x 0) (x 1) t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (x : Pt4) t => margP2 A P (x 0) (x 1) t)
        ((continuous_margP2 A hP_cont).comp
          (((continuous_apply (0 : Fin 4) : Continuous fun x : Pt4 => x 0).comp continuous_fst).prodMk
            (((continuous_apply (1 : Fin 4) : Continuous fun x : Pt4 => x 1).comp continuous_fst).prodMk continuous_snd)))
        (continuous_apply (2 : Fin 4) : Continuous fun x : Pt4 => x 2)
    exact (continuous_const.div hden fun x => ne_of_gt (margP1_pos hA hP_cont hP_pos _ _)).mul hnum
  · change Continuous fun x : Pt4 =>
      knothe1DMap A hB (hσ_cont 3) (hσ_pos 3) (fun t => P (vec4 (x 0) (x 1) (x 2) t)) (x 3)
    unfold knothe1DMap
    refine (continuous_targetInvCDF hB (hσ_cont 3) (hσ_pos 3)).comp ?_
    have hden : Continuous (fun x : Pt4 => ∫ t in (-A)..A, P (vec4 (x 0) (x 1) (x 2) t)) :=
      (continuous_margP2 A hP_cont).comp
        ((continuous_apply (0 : Fin 4) : Continuous fun x : Pt4 => x 0).prodMk ((continuous_apply (1 : Fin 4) : Continuous fun x : Pt4 => x 1).prodMk (continuous_apply (2 : Fin 4) : Continuous fun x : Pt4 => x 2)))
    have hnum : Continuous (fun x : Pt4 => ∫ t in (-A)..x 3, P (vec4 (x 0) (x 1) (x 2) t)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (x : Pt4) t => P (vec4 (x 0) (x 1) (x 2) t))
        (hP_cont.comp (continuous_vec4.comp
          (((continuous_apply (0 : Fin 4) : Continuous fun x : Pt4 => x 0).comp continuous_fst).prodMk
            (((continuous_apply (1 : Fin 4) : Continuous fun x : Pt4 => x 1).comp continuous_fst).prodMk
              (((continuous_apply (2 : Fin 4) : Continuous fun x : Pt4 => x 2).comp continuous_fst).prodMk continuous_snd)))))
        (continuous_apply (3 : Fin 4) : Continuous fun x : Pt4 => x 3)
    exact (continuous_const.div hden fun x => ne_of_gt (margP2_pos hA hP_cont hP_pos _ _ _)).mul hnum

theorem continuous_knotheU4D {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {σ : Fin 4 → ℝ → ℝ}
    (hσ_cont : ∀ k, Continuous (σ k)) (hσ_pos : ∀ k z, 0 < σ k z)
    {P : Pt4 → ℝ} (hP_cont : Continuous P) (hP_pos : ∀ x, 0 < P x) :
    Continuous (knotheU4D A hB hσ_cont hσ_pos P) :=
  continuous_pi fun k => continuous_knotheUCoord hA hB hσ_cont hσ_pos hP_cont hP_pos k

/-- **4D Knothe–Rosenblatt Product-Target Pushforward Identity**. -/
theorem boxInt4_knotheU4D_pushforward {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {σ : Fin 4 → ℝ → ℝ} (hσ_cont : ∀ k, Continuous (σ k)) (hσ_pos : ∀ k z, 0 < σ k z)
    {P : Pt4 → ℝ} (hP_cont : Continuous P) (hP_pos : ∀ x, 0 < P x)
    {Φ : Pt4 → ℝ} (hΦ : Continuous Φ) :
    boxInt4 A (fun x => Φ (knotheU4D A hB hσ_cont hσ_pos P x) * P x) =
      (boxInt4 A P / ∏ k : Fin 4, ∫ u in (-B)..B, σ k u) *
        boxInt4 B (fun u => Φ u * ∏ k : Fin 4, σ k (u k)) := by
  let Z (k : Fin 4) : ℝ := ∫ u in (-B)..B, σ k u
  have hZ_pos : ∀ k, 0 < Z k := fun k => by
    dsimp only [Z]; rw [← targetCDF_top_eq hB (σ k)]
    exact targetCDF_top_pos hB (hσ_cont k) (hσ_pos k)
  have hZ_ne : ∀ k, Z k ≠ 0 := fun k => ne_of_gt (hZ_pos k)
  have hΦ4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => Φ (vec4 p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
    hΦ.comp continuous_vec4
  -- Step 3 (innermost `x₃`):
  have hstep3 : ∀ x₀ x₁ x₂ : ℝ,
      (∫ x₃ in (-A)..A, Φ (knotheU4D A hB hσ_cont hσ_pos P (vec4 x₀ x₁ x₂ x₃)) *
          P (vec4 x₀ x₁ x₂ x₃)) =
        (1 / Z 3) *
          ((∫ u₃ in (-B)..B,
              Φ (vec4
                (knothe1DMap A hB (hσ_cont 0) (hσ_pos 0) (margP0 A P) x₀)
                (knothe1DMap A hB (hσ_cont 1) (hσ_pos 1) (margP1 A P x₀) x₁)
                (knothe1DMap A hB (hσ_cont 2) (hσ_pos 2) (margP2 A P x₀ x₁) x₂)
                u₃) * σ 3 u₃) *
            margP2 A P x₀ x₁ x₂) := by
    intro x₀ x₁ x₂
    let u₀ := knothe1DMap A hB (hσ_cont 0) (hσ_pos 0) (margP0 A P) x₀
    let u₁ := knothe1DMap A hB (hσ_cont 1) (hσ_pos 1) (margP1 A P x₀) x₁
    let u₂ := knothe1DMap A hB (hσ_cont 2) (hσ_pos 2) (margP2 A P x₀ x₁) x₂
    have heq : (fun x₃ : ℝ => Φ (knotheU4D A hB hσ_cont hσ_pos P (vec4 x₀ x₁ x₂ x₃)) *
        P (vec4 x₀ x₁ x₂ x₃)) =
        fun x₃ : ℝ => Φ (vec4 u₀ u₁ u₂
          (knothe1DMap A hB (hσ_cont 3) (hσ_pos 3) (fun t => P (vec4 x₀ x₁ x₂ t)) x₃)) *
          P (vec4 x₀ x₁ x₂ x₃) := by
      funext x₃; congr 2; funext k; fin_cases k <;> rfl
    rw [heq]
    have hpf := integral_knothe1DMap_pushforward hA hB (hσ_cont 3) (hσ_pos 3)
      (ρ := fun t => P (vec4 x₀ x₁ x₂ t))
      (continuous_sliceP x₀ x₁ x₂ hP_cont)
      (fun _ _ => hP_pos _)
      (f := fun u₃ => Φ (vec4 u₀ u₁ u₂ u₃))
      (hΦ4.comp (continuous_const.prodMk
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))))
    change (∫ x₃ in (-A)..A, Φ (vec4 u₀ u₁ u₂
      (knothe1DMap A hB (hσ_cont 3) (hσ_pos 3) (fun t => P (vec4 x₀ x₁ x₂ t)) x₃)) *
        P (vec4 x₀ x₁ x₂ x₃)) =
      (margP2 A P x₀ x₁ x₂ / Z 3) * (∫ u₃ in (-B)..B, Φ (vec4 u₀ u₁ u₂ u₃) * σ 3 u₃) at hpf
    rw [hpf]; ring
  -- Step 2 (`x₂`):
  let G₂ (u₀ u₁ u₂ : ℝ) : ℝ :=
    (∫ u₃ in (-B)..B, Φ (vec4 u₀ u₁ u₂ u₃) * σ 3 u₃) * σ 2 u₂
  have hG₂_int_cont : Continuous (fun p : ℝ × ℝ × ℝ =>
      ∫ u₃ in (-B)..B, Φ (vec4 p.1 p.2.1 p.2.2 u₃) * σ 3 u₃) :=
    continuous_int_last (hΦ4.mul ((hσ_cont 3).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hstep2 : ∀ x₀ x₁ : ℝ,
      (∫ x₂ in (-A)..A,
          (∫ u₃ in (-B)..B,
            Φ (vec4
              (knothe1DMap A hB (hσ_cont 0) (hσ_pos 0) (margP0 A P) x₀)
              (knothe1DMap A hB (hσ_cont 1) (hσ_pos 1) (margP1 A P x₀) x₁)
              (knothe1DMap A hB (hσ_cont 2) (hσ_pos 2) (margP2 A P x₀ x₁) x₂)
              u₃) * σ 3 u₃) * margP2 A P x₀ x₁ x₂) =
        (1 / Z 2) *
          ((∫ u₂ in (-B)..B,
              G₂ (knothe1DMap A hB (hσ_cont 0) (hσ_pos 0) (margP0 A P) x₀)
                 (knothe1DMap A hB (hσ_cont 1) (hσ_pos 1) (margP1 A P x₀) x₁) u₂) *
            margP1 A P x₀ x₁) := by
    intro x₀ x₁
    let u₀ := knothe1DMap A hB (hσ_cont 0) (hσ_pos 0) (margP0 A P) x₀
    let u₁ := knothe1DMap A hB (hσ_cont 1) (hσ_pos 1) (margP1 A P x₀) x₁
    have hpf := integral_knothe1DMap_pushforward hA hB (hσ_cont 2) (hσ_pos 2)
      (ρ := margP2 A P x₀ x₁)
      (continuous_sliceMargP2 A x₀ x₁ hP_cont)
      (fun t _ => margP2_pos hA hP_cont hP_pos x₀ x₁ t)
      (f := fun u₂ => ∫ u₃ in (-B)..B, Φ (vec4 u₀ u₁ u₂ u₃) * σ 3 u₃)
      (hG₂_int_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    dsimp only [u₀, u₁] at hpf
    change _ = (margP1 A P x₀ x₁ / Z 2) * _ at hpf
    rw [hpf]; ring
  -- Step 1 (`x₁`):
  let G₁ (u₀ u₁ : ℝ) : ℝ := (∫ u₂ in (-B)..B, G₂ u₀ u₁ u₂) * σ 1 u₁
  have hG₁_int_cont : Continuous (fun p : ℝ × ℝ => ∫ u₂ in (-B)..B, G₂ p.1 p.2 u₂) :=
    continuous_int_last2 (hG₂_int_cont.mul ((hσ_cont 2).comp (continuous_snd.comp continuous_snd)))
  have hstep1 : ∀ x₀ : ℝ,
      (∫ x₁ in (-A)..A,
          (∫ u₂ in (-B)..B,
            G₂ (knothe1DMap A hB (hσ_cont 0) (hσ_pos 0) (margP0 A P) x₀)
               (knothe1DMap A hB (hσ_cont 1) (hσ_pos 1) (margP1 A P x₀) x₁) u₂) *
          margP1 A P x₀ x₁) =
        (1 / Z 1) *
          ((∫ u₁ in (-B)..B,
              G₁ (knothe1DMap A hB (hσ_cont 0) (hσ_pos 0) (margP0 A P) x₀) u₁) *
            margP0 A P x₀) := by
    intro x₀
    let u₀ := knothe1DMap A hB (hσ_cont 0) (hσ_pos 0) (margP0 A P) x₀
    have hpf := integral_knothe1DMap_pushforward hA hB (hσ_cont 1) (hσ_pos 1)
      (ρ := margP1 A P x₀)
      (continuous_sliceMargP1 A x₀ hP_cont)
      (fun t _ => margP1_pos hA hP_cont hP_pos x₀ t)
      (f := fun u₁ => ∫ u₂ in (-B)..B, G₂ u₀ u₁ u₂)
      (hG₁_int_cont.comp (continuous_const.prodMk continuous_id))
    dsimp only [u₀] at hpf
    change _ = (margP0 A P x₀ / Z 1) * _ at hpf
    rw [hpf]; ring
  -- Step 0 (`x₀`):
  have hG₀_int_cont : Continuous (fun u₀ : ℝ => ∫ u₁ in (-B)..B, G₁ u₀ u₁) :=
    continuous_int_last1 (hG₁_int_cont.mul ((hσ_cont 1).comp continuous_snd))
  have hstep0 :
      (∫ x₀ in (-A)..A,
          (∫ u₁ in (-B)..B,
            G₁ (knothe1DMap A hB (hσ_cont 0) (hσ_pos 0) (margP0 A P) x₀) u₁) *
          margP0 A P x₀) =
        (boxInt4 A P / Z 0) *
          ∫ u₀ in (-B)..B, (∫ u₁ in (-B)..B, G₁ u₀ u₁) * σ 0 u₀ :=
    integral_knothe1DMap_pushforward hA hB (hσ_cont 0) (hσ_pos 0)
      (ρ := margP0 A P) (continuous_margP0 A hP_cont)
      (fun t _ => margP0_pos hA hP_cont hP_pos t)
      (f := fun u₀ => ∫ u₁ in (-B)..B, G₁ u₀ u₁) hG₀_int_cont
  -- Assemble the 4 steps:
  unfold boxInt4
  simp_rw [hstep3, intervalIntegral.integral_const_mul, hstep2,
    intervalIntegral.integral_const_mul, hstep1, intervalIntegral.integral_const_mul, hstep0]
  have hrhs : (∫ u₀ in (-B)..B, (∫ u₁ in (-B)..B, G₁ u₀ u₁) * σ 0 u₀) =
      ∫ u₀ in (-B)..B, ∫ u₁ in (-B)..B, ∫ u₂ in (-B)..B, ∫ u₃ in (-B)..B,
        Φ (vec4 u₀ u₁ u₂ u₃) * ∏ k : Fin 4, σ k (vec4 u₀ u₁ u₂ u₃ k) := by
    refine integral_congr fun u₀ _ => ?_
    dsimp only [G₁, G₂]
    rw [← intervalIntegral.integral_mul_const]
    refine integral_congr fun u₁ _ => ?_
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
    refine integral_congr fun u₂ _ => ?_
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_mul_const]
    refine integral_congr fun u₃ _ => ?_
    simp only [Fin.prod_univ_four, vec4_0, vec4_1, vec4_2, vec4_3]
    ring
  rw [hrhs]
  change (1 / Z 3) * ((1 / Z 2) * ((1 / Z 1) * ((boxInt4 A P / Z 0) * _))) =
    (boxInt4 A P / ∏ k : Fin 4, Z k) * _
  simp only [Fin.prod_univ_four]
  field_simp [hZ_ne 0, hZ_ne 1, hZ_ne 2, hZ_ne 3]

/-- Diagonal derivative `d_k U_k(x)` along coordinate `k` and exact 4-fold Jacobian product. -/
noncomputable def knotheUDiagDeriv (A : ℝ) {B : ℝ} (hB : 0 < B) {σ : Fin 4 → ℝ → ℝ}
    (hσ_cont : ∀ k, Continuous (σ k)) (hσ_pos : ∀ k z, 0 < σ k z) (P : Pt4 → ℝ) :
    Fin 4 → Pt4 → ℝ
  | 0, x => ((targetCDF B (σ 0) B / boxInt4 A P) * margP0 A P (x 0)) /
              σ 0 (knotheUCoord A hB hσ_cont hσ_pos P 0 x)
  | 1, x => ((targetCDF B (σ 1) B / margP0 A P (x 0)) * margP1 A P (x 0) (x 1)) /
              σ 1 (knotheUCoord A hB hσ_cont hσ_pos P 1 x)
  | 2, x => ((targetCDF B (σ 2) B / margP1 A P (x 0) (x 1)) * margP2 A P (x 0) (x 1) (x 2)) /
              σ 2 (knotheUCoord A hB hσ_cont hσ_pos P 2 x)
  | 3, x => ((targetCDF B (σ 3) B / margP2 A P (x 0) (x 1) (x 2)) * P x) /
              σ 3 (knotheUCoord A hB hσ_cont hσ_pos P 3 x)

theorem continuous_knotheUDiagDeriv {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {σ : Fin 4 → ℝ → ℝ} (hσ_cont : ∀ k, Continuous (σ k)) (hσ_pos : ∀ k z, 0 < σ k z)
    {P : Pt4 → ℝ} (hP_cont : Continuous P) (hP_pos : ∀ x, 0 < P x) (k : Fin 4) :
    Continuous (knotheUDiagDeriv A hB hσ_cont hσ_pos P k) := by
  have hU := continuous_knotheUCoord hA hB hσ_cont hσ_pos hP_cont hP_pos k
  fin_cases k
  · dsimp only [knotheUDiagDeriv]
    exact (continuous_const.mul ((continuous_margP0 A hP_cont).comp (continuous_apply (0 : Fin 4) : Continuous fun x : Pt4 => x 0))).div
      ((hσ_cont 0).comp hU) (fun x => ne_of_gt (hσ_pos 0 _))
  · dsimp only [knotheUDiagDeriv]
    exact ((continuous_const.div ((continuous_margP0 A hP_cont).comp (continuous_apply (0 : Fin 4) : Continuous fun x : Pt4 => x 0))
        (fun x => ne_of_gt (margP0_pos hA hP_cont hP_pos _))).mul
      ((continuous_margP1 A hP_cont).comp ((continuous_apply (0 : Fin 4) : Continuous fun x : Pt4 => x 0).prodMk (continuous_apply (1 : Fin 4) : Continuous fun x : Pt4 => x 1)))).div
      ((hσ_cont 1).comp hU) (fun x => ne_of_gt (hσ_pos 1 _))
  · dsimp only [knotheUDiagDeriv]
    exact ((continuous_const.div
        ((continuous_margP1 A hP_cont).comp ((continuous_apply (0 : Fin 4) : Continuous fun x : Pt4 => x 0).prodMk (continuous_apply (1 : Fin 4) : Continuous fun x : Pt4 => x 1)))
        (fun x => ne_of_gt (margP1_pos hA hP_cont hP_pos _ _))).mul
      ((continuous_margP2 A hP_cont).comp
        ((continuous_apply (0 : Fin 4) : Continuous fun x : Pt4 => x 0).prodMk ((continuous_apply (1 : Fin 4) : Continuous fun x : Pt4 => x 1).prodMk (continuous_apply (2 : Fin 4) : Continuous fun x : Pt4 => x 2))))).div
      ((hσ_cont 2).comp hU) (fun x => ne_of_gt (hσ_pos 2 _))
  · dsimp only [knotheUDiagDeriv]
    exact ((continuous_const.div
        ((continuous_margP2 A hP_cont).comp
          ((continuous_apply (0 : Fin 4) : Continuous fun x : Pt4 => x 0).prodMk ((continuous_apply (1 : Fin 4) : Continuous fun x : Pt4 => x 1).prodMk (continuous_apply (2 : Fin 4) : Continuous fun x : Pt4 => x 2))))
        (fun x => ne_of_gt (margP2_pos hA hP_cont hP_pos _ _ _))).mul hP_cont).div
      ((hσ_cont 3).comp hU) (fun x => ne_of_gt (hσ_pos 3 _))

theorem knotheUDiagDeriv_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {σ : Fin 4 → ℝ → ℝ} (hσ_cont : ∀ k, Continuous (σ k)) (hσ_pos : ∀ k z, 0 < σ k z)
    {P : Pt4 → ℝ} (hP_cont : Continuous P) (hP_pos : ∀ x, 0 < P x) (k : Fin 4) (x : Pt4) :
    0 < knotheUDiagDeriv A hB hσ_cont hσ_pos P k x := by
  have hΨ : ∀ j, 0 < targetCDF B (σ j) B :=
    fun j => targetCDF_top_pos hB (hσ_cont j) (hσ_pos j)
  have hB4 := boxInt4_pos_of_pos hA hP_cont hP_pos
  have hm0 := margP0_pos hA hP_cont hP_pos (x 0)
  have hm1 := margP1_pos hA hP_cont hP_pos (x 0) (x 1)
  have hm2 := margP2_pos hA hP_cont hP_pos (x 0) (x 1) (x 2)
  have hp := hP_pos x
  fin_cases k <;> dsimp only [knotheUDiagDeriv] <;>
    exact div_pos (mul_pos (div_pos (hΨ _) (by assumption)) (by assumption)) (hσ_pos _ _)

theorem knotheUDiagDeriv_prod_eq {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {σ : Fin 4 → ℝ → ℝ} (hσ_cont : ∀ k, Continuous (σ k)) (hσ_pos : ∀ k z, 0 < σ k z)
    {P : Pt4 → ℝ} (hP_cont : Continuous P) (hP_pos : ∀ x, 0 < P x) (x : Pt4) :
    (∏ k : Fin 4, knotheUDiagDeriv A hB hσ_cont hσ_pos P k x) =
      ((∏ k : Fin 4, ∫ u in (-B)..B, σ k u) / boxInt4 A P) *
        (P x / ∏ k : Fin 4, σ k (knotheUCoord A hB hσ_cont hσ_pos P k x)) := by
  have hB4 := ne_of_gt (boxInt4_pos_of_pos hA hP_cont hP_pos)
  have hm0 := ne_of_gt (margP0_pos hA hP_cont hP_pos (x 0))
  have hm1 := ne_of_gt (margP1_pos hA hP_cont hP_pos (x 0) (x 1))
  have hm2 := ne_of_gt (margP2_pos hA hP_cont hP_pos (x 0) (x 1) (x 2))
  have hs : ∀ k, σ k (knotheUCoord A hB hσ_cont hσ_pos P k x) ≠ 0 :=
    fun k => ne_of_gt (hσ_pos k _)
  simp only [Fin.prod_univ_four, knotheUDiagDeriv, targetCDF_top_eq hB]
  field_simp [hB4, hm0, hm1, hm2, hs 0, hs 1, hs 2, hs 3]

theorem hasDerivAt_knotheUCoord_axis {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {σ : Fin 4 → ℝ → ℝ} (hσ_cont : ∀ k, Continuous (σ k)) (hσ_pos : ∀ k z, 0 < σ k z)
    {P : Pt4 → ℝ} (hP_cont : Continuous P) (hP_pos : ∀ x, 0 < P x)
    (k : Fin 4) (y₀ y₁ y₂ : ℝ) {t : ℝ} (ht : t ∈ Icc (-A) A) :
    HasDerivAt (fun s => knotheUCoord A hB hσ_cont hσ_pos P k (insCoord4 k s y₀ y₁ y₂))
      (knotheUDiagDeriv A hB hσ_cont hσ_pos P k (insCoord4 k t y₀ y₁ y₂)) t := by
  fin_cases k
  · change HasDerivAt (knothe1DMap A hB (hσ_cont 0) (hσ_pos 0) (margP0 A P))
      (((targetCDF B (σ 0) B / ∫ s in (-A)..A, margP0 A P s) * margP0 A P t) /
        σ 0 (knothe1DMap A hB (hσ_cont 0) (hσ_pos 0) (margP0 A P) t)) t
    exact hasDerivAt_knothe1DMap hA hB (hσ_cont 0) (hσ_pos 0) (continuous_margP0 A hP_cont)
      (fun s _ => margP0_pos hA hP_cont hP_pos s) ht
  · change HasDerivAt (knothe1DMap A hB (hσ_cont 1) (hσ_pos 1) (margP1 A P y₀))
      (((targetCDF B (σ 1) B / ∫ s in (-A)..A, margP1 A P y₀ s) * margP1 A P y₀ t) /
        σ 1 (knothe1DMap A hB (hσ_cont 1) (hσ_pos 1) (margP1 A P y₀) t)) t
    exact hasDerivAt_knothe1DMap hA hB (hσ_cont 1) (hσ_pos 1)
      (ρ := margP1 A P y₀) (continuous_sliceMargP1 A y₀ hP_cont)
      (fun s _ => margP1_pos hA hP_cont hP_pos y₀ s) ht
  · change HasDerivAt (knothe1DMap A hB (hσ_cont 2) (hσ_pos 2) (margP2 A P y₀ y₁))
      (((targetCDF B (σ 2) B / ∫ s in (-A)..A, margP2 A P y₀ y₁ s) * margP2 A P y₀ y₁ t) /
        σ 2 (knothe1DMap A hB (hσ_cont 2) (hσ_pos 2) (margP2 A P y₀ y₁) t)) t
    exact hasDerivAt_knothe1DMap hA hB (hσ_cont 2) (hσ_pos 2)
      (ρ := margP2 A P y₀ y₁) (continuous_sliceMargP2 A y₀ y₁ hP_cont)
      (fun s _ => margP2_pos hA hP_cont hP_pos y₀ y₁ s) ht
  · change HasDerivAt (knothe1DMap A hB (hσ_cont 3) (hσ_pos 3) (fun s => P (vec4 y₀ y₁ y₂ s)))
      (((targetCDF B (σ 3) B / ∫ s in (-A)..A, P (vec4 y₀ y₁ y₂ s)) * P (vec4 y₀ y₁ y₂ t)) /
        σ 3 (knothe1DMap A hB (hσ_cont 3) (hσ_pos 3) (fun s => P (vec4 y₀ y₁ y₂ s)) t)) t
    exact hasDerivAt_knothe1DMap hA hB (hσ_cont 3) (hσ_pos 3)
      (ρ := fun s => P (vec4 y₀ y₁ y₂ s)) (continuous_sliceP y₀ y₁ y₂ hP_cont)
      (fun _ _ => hP_pos _) ht

theorem knotheUCoord_mem_Icc {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {σ : Fin 4 → ℝ → ℝ} (hσ_cont : ∀ k, Continuous (σ k)) (hσ_pos : ∀ k z, 0 < σ k z)
    {P : Pt4 → ℝ} (hP_cont : Continuous P) (hP_pos : ∀ x, 0 < P x)
    (k : Fin 4) {x : Pt4} (hx : x k ∈ Icc (-A) A) :
    knotheUCoord A hB hσ_cont hσ_pos P k x ∈ Icc (-B) B := by
  fin_cases k
  · exact knothe1DMap_mem_Icc hA hB (hσ_cont 0) (hσ_pos 0)
      (continuous_margP0 A hP_cont) (fun s _ => margP0_pos hA hP_cont hP_pos s) hx
  · exact knothe1DMap_mem_Icc hA hB (hσ_cont 1) (hσ_pos 1)
      (ρ := margP1 A P (x 0)) (continuous_sliceMargP1 A (x 0) hP_cont)
      (fun s _ => margP1_pos hA hP_cont hP_pos _ s) hx
  · exact knothe1DMap_mem_Icc hA hB (hσ_cont 2) (hσ_pos 2)
      (ρ := margP2 A P (x 0) (x 1)) (continuous_sliceMargP2 A (x 0) (x 1) hP_cont)
      (fun s _ => margP2_pos hA hP_cont hP_pos _ _ s) hx
  · exact knothe1DMap_mem_Icc hA hB (hσ_cont 3) (hσ_pos 3)
      (ρ := fun t => P (vec4 (x 0) (x 1) (x 2) t))
      (continuous_sliceP (x 0) (x 1) (x 2) hP_cont)
      (fun _ _ => hP_pos _) hx

end ProductKnothe

/-! ### 3. 4-Term AM–GM and Axiswise 1D Integration by Parts on `boxInt4` -/

theorem am_gm_four_rpow {d₀ d₁ d₂ d₃ : ℝ} (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁)
    (h₂ : 0 ≤ d₂) (h₃ : 0 ≤ d₃) :
    4 * (d₀ * d₁ * d₂ * d₃) ^ (1 / 4 : ℝ) ≤ d₀ + d₁ + d₂ + d₃ := by
  have hsq : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → 2 * Real.sqrt (a * b) ≤ a + b := by
    intro a b ha hb
    have h := sq_nonneg (Real.sqrt a - Real.sqrt b)
    rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha] at h
    linarith
  have h12 := hsq h₀ h₁
  have h34 := hsq h₂ h₃
  have hmid := hsq (Real.sqrt_nonneg (d₀ * d₁)) (Real.sqrt_nonneg (d₂ * d₃))
  have h4 : (d₀ * d₁ * d₂ * d₃) ^ (1 / 4 : ℝ) =
      Real.sqrt (Real.sqrt (d₀ * d₁) * Real.sqrt (d₂ * d₃)) := by
    rw [← Real.sqrt_mul (mul_nonneg h₀ h₁),
        show d₀ * d₁ * (d₂ * d₃) = d₀ * d₁ * d₂ * d₃ by ring,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h4]
  linarith

/-- 1D integration by parts along coordinate `k` on `[-A, A]⁴`, where `R x` does not depend on `x k`
and `|R x * U_k x| ≤ M_B` at `x k = ±A`, while `V x = V₀` is constant on `x k = ±A`. -/
theorem boxInt4_ibp_scaled_coord {A M_B V₀ : ℝ} (hA : 0 < A) (hV₀ : 0 ≤ V₀)
    {V dV_k R Uk dUk : Pt4 → ℝ} (k : Fin 4)
    (hV_cont : Continuous V) (hdV_cont : Continuous dV_k)
    (hR_cont : Continuous R) (hUk_cont : Continuous Uk) (hdUk_cont : Continuous dUk)
    (hV_bdry : ∀ y₀ y₁ y₂,
      V (insCoord4 k (-A) y₀ y₁ y₂) = V₀ ∧ V (insCoord4 k A y₀ y₁ y₂) = V₀)
    (hR_indep : ∀ y₀ y₁ y₂ s t,
      R (insCoord4 k s y₀ y₁ y₂) = R (insCoord4 k t y₀ y₁ y₂))
    (hRU_bound : ∀ y₀ y₁ y₂, y₀ ∈ Icc (-A) A → y₁ ∈ Icc (-A) A → y₂ ∈ Icc (-A) A →
      |R (insCoord4 k (-A) y₀ y₁ y₂) * Uk (insCoord4 k (-A) y₀ y₁ y₂)| ≤ M_B ∧
      |R (insCoord4 k A y₀ y₁ y₂) * Uk (insCoord4 k A y₀ y₁ y₂)| ≤ M_B)
    (hV_deriv : ∀ y₀ y₁ y₂ t,
      HasDerivAt (fun s => V (insCoord4 k s y₀ y₁ y₂)) (dV_k (insCoord4 k t y₀ y₁ y₂)) t)
    (hUk_deriv : ∀ y₀ y₁ y₂, ∀ t ∈ Icc (-A) A,
      HasDerivAt (fun s => Uk (insCoord4 k s y₀ y₁ y₂)) (dUk (insCoord4 k t y₀ y₁ y₂)) t) :
    boxInt4 A (fun x => V x * (R x * dUk x)) ≤
      16 * A ^ 3 * M_B * V₀ + boxInt4 A (fun x => -(dV_k x * (R x * Uk x))) := by
  have hleA : -A ≤ A := by linarith
  have hset_cont : ∀ y₀ y₁ y₂, Continuous (fun s => insCoord4 k s y₀ y₁ y₂) := by
    intro y₀ y₁ y₂
    fin_cases k <;> dsimp only [insCoord4]
    · exact continuous_vec4.comp (continuous_id.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_const)))
    · exact continuous_vec4.comp (continuous_const.prodMk (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
    · exact continuous_vec4.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    · exact continuous_vec4.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hc_lhs : Continuous (fun x => V x * (R x * dUk x)) := hV_cont.mul (hR_cont.mul hdUk_cont)
  have hc_rhs : Continuous (fun x => -(dV_k x * (R x * Uk x))) :=
    (hdV_cont.mul (hR_cont.mul hUk_cont)).neg
  rw [boxInt4_move_coord_inner hc_lhs k, boxInt4_move_coord_inner hc_rhs k]
  have hinner : ∀ y₀ ∈ Icc (-A) A, ∀ y₁ ∈ Icc (-A) A, ∀ y₂ ∈ Icc (-A) A,
      (∫ t in (-A)..A, V (insCoord4 k t y₀ y₁ y₂) *
        (R (insCoord4 k t y₀ y₁ y₂) * dUk (insCoord4 k t y₀ y₁ y₂))) ≤
      2 * M_B * V₀ +
        ∫ t in (-A)..A, -(dV_k (insCoord4 k t y₀ y₁ y₂) *
          (R (insCoord4 k t y₀ y₁ y₂) * Uk (insCoord4 k t y₀ y₁ y₂))) := by
    intro y₀ hy₀ y₁ hy₁ y₂ hy₂
    let r₀ := R (insCoord4 k 0 y₀ y₁ y₂)
    have hr_eq : ∀ s, R (insCoord4 k s y₀ y₁ y₂) = r₀ := fun s => hR_indep y₀ y₁ y₂ s 0
    simp_rw [hr_eq]
    have hsc := hset_cont y₀ y₁ y₂
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun s => V (insCoord4 k s y₀ y₁ y₂))
      (u' := fun s => dV_k (insCoord4 k s y₀ y₁ y₂))
      (v := fun s => r₀ * Uk (insCoord4 k s y₀ y₁ y₂))
      (v' := fun s => r₀ * dUk (insCoord4 k s y₀ y₁ y₂))
      (a := -A) (b := A)
      (fun t _ => hV_deriv y₀ y₁ y₂ t)
      (fun t ht => by
        rw [uIcc_of_le hleA] at ht
        exact (hUk_deriv y₀ y₁ y₂ t ht).const_mul r₀)
      ((hdV_cont.comp hsc).intervalIntegrable _ _)
      ((continuous_const.mul (hdUk_cont.comp hsc)).intervalIntegrable _ _)
    rw [hibp]
    rcases hV_bdry y₀ y₁ y₂ with ⟨hVm, hVp⟩
    rcases hRU_bound y₀ y₁ y₂ hy₀ hy₁ hy₂ with ⟨hBm, hBp⟩
    rw [hr_eq (-A)] at hBm
    rw [hr_eq A] at hBp
    rw [hVm, hVp, intervalIntegral.integral_neg]
    have hb1 : V₀ * (r₀ * Uk (insCoord4 k A y₀ y₁ y₂)) ≤ V₀ * M_B :=
      mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hBp) hV₀
    have hb2 : -(V₀ * (r₀ * Uk (insCoord4 k (-A) y₀ y₁ y₂))) ≤ V₀ * M_B := by
      have hm : -M_B ≤ r₀ * Uk (insCoord4 k (-A) y₀ y₁ y₂) := (abs_le.mp hBm).1
      nlinarith
    linarith
  have hconst3 :
      (∫ (_ : ℝ) in (-A)..A, ∫ (_ : ℝ) in (-A)..A, ∫ (_ : ℝ) in (-A)..A, (2 * M_B * V₀)) =
        16 * A ^ 3 * M_B * V₀ := by
    simp [intervalIntegral.integral_const]
    ring
  have hset4 : Continuous (fun q : ℝ × ℝ × ℝ × ℝ => insCoord4 k q.2.2.2 q.1 q.2.1 q.2.2.1) := by
    fin_cases k <;> dsimp only [insCoord4]
    · exact continuous_vec4.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))))
    · exact continuous_vec4.comp (continuous_fst.prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))))
    · exact continuous_vec4.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))))
    · exact continuous_vec4
  have hG1_cont : Continuous (fun p : ℝ × ℝ × ℝ =>
      ∫ t in (-A)..A, V (insCoord4 k t p.1 p.2.1 p.2.2) *
        (R (insCoord4 k t p.1 p.2.1 p.2.2) * dUk (insCoord4 k t p.1 p.2.1 p.2.2))) :=
    continuous_int_last (hc_lhs.comp hset4)
  let H (y₀ y₁ y₂ : ℝ) : ℝ :=
    ∫ t in (-A)..A, -(dV_k (insCoord4 k t y₀ y₁ y₂) *
      (R (insCoord4 k t y₀ y₁ y₂) * Uk (insCoord4 k t y₀ y₁ y₂)))
  have hHp : Continuous (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2) :=
    continuous_int_last (hc_rhs.comp hset4)
  have hG2_cont : Continuous (fun p : ℝ × ℝ × ℝ => 2 * M_B * V₀ + H p.1 p.2.1 p.2.2) :=
    continuous_const.add hHp
  have hle_int :
      (∫ y₀ in (-A)..A, ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A, ∫ t in (-A)..A,
        V (insCoord4 k t y₀ y₁ y₂) *
          (R (insCoord4 k t y₀ y₁ y₂) * dUk (insCoord4 k t y₀ y₁ y₂))) ≤
      ∫ y₀ in (-A)..A, ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A, (2 * M_B * V₀ + H y₀ y₁ y₂) := by
    refine integral_mono_on hleA ((continuous_int_last1 (continuous_int_last2 hG1_cont)).intervalIntegrable _ _)
      ((continuous_int_last1 (continuous_int_last2 hG2_cont)).intervalIntegrable _ _) fun y₀ hy₀ => ?_
    have c1_1 : Continuous (fun y₁ : ℝ => ∫ y₂ in (-A)..A, ∫ t in (-A)..A,
        V (insCoord4 k t y₀ y₁ y₂) *
          (R (insCoord4 k t y₀ y₁ y₂) * dUk (insCoord4 k t y₀ y₁ y₂))) :=
      (continuous_int_last2 hG1_cont).comp (continuous_const.prodMk continuous_id)
    have c2_1 : Continuous (fun y₁ : ℝ => ∫ y₂ in (-A)..A, (2 * M_B * V₀ + H y₀ y₁ y₂)) :=
      (continuous_int_last2 hG2_cont).comp (continuous_const.prodMk continuous_id)
    refine integral_mono_on hleA (c1_1.intervalIntegrable _ _) (c2_1.intervalIntegrable _ _)
      fun y₁ hy₁ => ?_
    have c1_2 : Continuous (fun y₂ : ℝ => ∫ t in (-A)..A,
        V (insCoord4 k t y₀ y₁ y₂) *
          (R (insCoord4 k t y₀ y₁ y₂) * dUk (insCoord4 k t y₀ y₁ y₂))) :=
      hG1_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have c2_2 : Continuous (fun y₂ : ℝ => 2 * M_B * V₀ + H y₀ y₁ y₂) :=
      hG2_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact integral_mono_on hleA (c1_2.intervalIntegrable _ _) (c2_2.intervalIntegrable _ _)
      fun y₂ hy₂ => hinner y₀ hy₀ y₁ hy₁ y₂ hy₂
  refine le_trans hle_int (le_of_eq ?_)
  have hHp2 := continuous_int_last2 (A := A) hHp
  have hHp1 := continuous_int_last1 (A := A) hHp2
  have hs2 : ∀ y₀ y₁,
      (∫ y₂ in (-A)..A, (2 * M_B * V₀ + H y₀ y₁ y₂)) =
        (∫ (_ : ℝ) in (-A)..A, (2 * M_B * V₀)) + (∫ y₂ in (-A)..A, H y₀ y₁ y₂) := by
    intro y₀ y₁
    have cH : Continuous (fun y₂ : ℝ => H y₀ y₁ y₂) :=
      hHp.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact intervalIntegral.integral_add intervalIntegrable_const (cH.intervalIntegrable _ _)
  have hs1 : ∀ y₀,
      (∫ y₁ in (-A)..A, ((∫ (_ : ℝ) in (-A)..A, (2 * M_B * V₀)) + ∫ y₂ in (-A)..A, H y₀ y₁ y₂)) =
        (∫ (_ : ℝ) in (-A)..A, ∫ (_ : ℝ) in (-A)..A, (2 * M_B * V₀)) +
          (∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A, H y₀ y₁ y₂) := by
    intro y₀
    have cH : Continuous (fun y₁ : ℝ => ∫ y₂ in (-A)..A, H y₀ y₁ y₂) :=
      hHp2.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_add intervalIntegrable_const (cH.intervalIntegrable _ _)
  have hs0 :
      (∫ y₀ in (-A)..A,
          ((∫ (_ : ℝ) in (-A)..A, ∫ (_ : ℝ) in (-A)..A, (2 * M_B * V₀)) +
            ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A, H y₀ y₁ y₂)) =
        (∫ (_ : ℝ) in (-A)..A, ∫ (_ : ℝ) in (-A)..A, ∫ (_ : ℝ) in (-A)..A, (2 * M_B * V₀)) +
          (∫ y₀ in (-A)..A, ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A, H y₀ y₁ y₂) :=
    intervalIntegral.integral_add intervalIntegrable_const (hHp1.intervalIntegrable _ _)
  simp_rw [hs2, hs1]
  rw [hs0, hconst3]

end TruthMines.Results.YangMills4DStationaryGap
