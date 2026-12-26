/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.KnotheTransport4D

/-!
# Sharp 4D Aubin–Talenti (`L² → L⁴`) and 4D Gaussian `L³` Gagliardo–Nirenberg Inequalities

Applies the 4D triangular Knothe–Rosenblatt transport engine from `KnotheTransport4D` to prove:
1. `aubin_talenti_4d_compact`:
   `(4 * √6 * π / 3) * √(∫_{[-A,A]⁴} w⁴) ≤ ∫_{[-A,A]⁴} |∇w|²`.
2. `gagliardo_nirenberg_L3_4d_compact`:
   `∫_{[-A,A]⁴} w³ ≤ ((6561 * √6) / (65536 * π)) * √(∫_{[-A,A]⁴} w²) * ∫_{[-A,A]⁴} |∇w|²`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators

/-! ### 1. Compact-Box Helpers: Constant Integral, Domain Monotonicity, and 4-Vector Cauchy–Schwarz -/

theorem boxInt4_const (A c : ℝ) :
    boxInt4 A (fun _ => c) = (2 * A) ^ 4 * c := by
  unfold boxInt4
  simp [intervalIntegral.integral_const]
  ring

theorem boxInt4_mono_on {A : ℝ} (hA : 0 ≤ A) {F G : Pt4 → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hle : ∀ x₀ ∈ Icc (-A) A, ∀ x₁ ∈ Icc (-A) A, ∀ x₂ ∈ Icc (-A) A, ∀ x₃ ∈ Icc (-A) A,
      F (vec4 x₀ x₁ x₂ x₃) ≤ G (vec4 x₀ x₁ x₂ x₃)) :
    boxInt4 A F ≤ boxInt4 A G := by
  have hleA : -A ≤ A := by linarith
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
  unfold boxInt4
  refine integral_mono_on hleA (hF1.intervalIntegrable _ _) (hG1.intervalIntegrable _ _)
    fun x₀ hx₀ => ?_
  have cF1 : Continuous (fun x₁ : ℝ => ∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A, F (vec4 x₀ x₁ x₂ x₃)) :=
    hF2.comp (continuous_const.prodMk continuous_id)
  have cG1 : Continuous (fun x₁ : ℝ => ∫ x₂ in (-A)..A, ∫ x₃ in (-A)..A, G (vec4 x₀ x₁ x₂ x₃)) :=
    hG2.comp (continuous_const.prodMk continuous_id)
  refine integral_mono_on hleA (cF1.intervalIntegrable _ _) (cG1.intervalIntegrable _ _)
    fun x₁ hx₁ => ?_
  have cF2 : Continuous (fun x₂ : ℝ => ∫ x₃ in (-A)..A, F (vec4 x₀ x₁ x₂ x₃)) :=
    hF3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have cG2 : Continuous (fun x₂ : ℝ => ∫ x₃ in (-A)..A, G (vec4 x₀ x₁ x₂ x₃)) :=
    hG3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  refine integral_mono_on hleA (cF2.intervalIntegrable _ _) (cG2.intervalIntegrable _ _)
    fun x₂ hx₂ => ?_
  have cF3 := continuous_sliceP x₀ x₁ x₂ hF
  have cG3 := continuous_sliceP x₀ x₁ x₂ hG
  exact integral_mono_on hleA (cF3.intervalIntegrable _ _) (cG3.intervalIntegrable _ _)
    fun x₃ hx₃ => hle x₀ hx₀ x₁ hx₁ x₂ hx₂ x₃ hx₃

theorem boxInt4_vec4_cauchy_schwarz {A : ℝ} (hA : 0 ≤ A)
    {F G : Fin 4 → Pt4 → ℝ} (hF : ∀ k, Continuous (F k)) (hG : ∀ k, Continuous (G k)) :
    (∑ k : Fin 4, boxInt4 A (fun x => -(F k x * G k x))) ≤
      Real.sqrt (boxInt4 A (fun x => ∑ k : Fin 4, F k x ^ 2)) *
        Real.sqrt (boxInt4 A (fun x => ∑ k : Fin 4, G k x ^ 2)) := by
  have hk_le : ∀ k : Fin 4,
      boxInt4 A (fun x => -(F k x * G k x)) ≤
        Real.sqrt (boxInt4 A (fun x => F k x ^ 2)) *
          Real.sqrt (boxInt4 A (fun x => G k x ^ 2)) := by
    intro k
    have hneg : boxInt4 A (fun x => -(F k x * G k x)) =
        -boxInt4 A (fun x => F k x * G k x) := by
      have heq : (fun x : Pt4 => -(F k x * G k x)) =
          fun x : Pt4 => (-1 : ℝ) * (F k x * G k x) := by funext x; ring
      rw [heq, boxInt4_const_mul]; ring
    rw [hneg]
    have hcs := boxInt4_cauchy_schwarz hA (hF k) (hG k)
    have hle1 : -boxInt4 A (fun x => F k x * G k x) ≤ |boxInt4 A (fun x => F k x * G k x)| :=
      neg_le_abs _
    refine le_trans hle1 ?_
    rw [← Real.sqrt_sq_eq_abs,
        ← Real.sqrt_mul (boxInt4_nonneg hA fun _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt hcs
  calc (∑ k : Fin 4, boxInt4 A (fun x => -(F k x * G k x)))
      ≤ ∑ k : Fin 4, Real.sqrt (boxInt4 A (fun x => F k x ^ 2)) *
          Real.sqrt (boxInt4 A (fun x => G k x ^ 2)) :=
        Finset.sum_le_sum fun k _ => hk_le k
    _ ≤ Real.sqrt (∑ k : Fin 4, Real.sqrt (boxInt4 A (fun x => F k x ^ 2)) ^ 2) *
          Real.sqrt (∑ k : Fin 4, Real.sqrt (boxInt4 A (fun x => G k x ^ 2)) ^ 2) := by
        have h4 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
          (fun k => Real.sqrt (boxInt4 A (fun x => F k x ^ 2)))
          (fun k => Real.sqrt (boxInt4 A (fun x => G k x ^ 2)))
        have hnn : 0 ≤ ∑ k : Fin 4, Real.sqrt (boxInt4 A (fun x => F k x ^ 2)) *
            Real.sqrt (boxInt4 A (fun x => G k x ^ 2)) :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [← Real.sqrt_sq hnn,
            ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Real.sqrt_le_sqrt h4
    _ = Real.sqrt (boxInt4 A (fun x => ∑ k : Fin 4, F k x ^ 2)) *
          Real.sqrt (boxInt4 A (fun x => ∑ k : Fin 4, G k x ^ 2)) := by
        have hsqF : (∑ k : Fin 4, Real.sqrt (boxInt4 A (fun x => F k x ^ 2)) ^ 2) =
            boxInt4 A (fun x => ∑ k : Fin 4, F k x ^ 2) := by
          rw [boxInt4_finset_sum Finset.univ (F := fun k x => F k x ^ 2) (fun k _ => (hF k).pow 2)]
          exact Finset.sum_congr rfl fun k _ =>
            Real.sq_sqrt (boxInt4_nonneg hA fun _ => sq_nonneg _)
        have hsqG : (∑ k : Fin 4, Real.sqrt (boxInt4 A (fun x => G k x ^ 2)) ^ 2) =
            boxInt4 A (fun x => ∑ k : Fin 4, G k x ^ 2) := by
          rw [boxInt4_finset_sum Finset.univ (F := fun k x => G k x ^ 2) (fun k _ => (hG k).pow 2)]
          exact Finset.sum_congr rfl fun k _ =>
            Real.sq_sqrt (boxInt4_nonneg hA fun _ => sq_nonneg _)
        rw [hsqF, hsqG]

private theorem exists_upper_bound_on_box {A : ℝ} (hA : 0 < A) {w : Pt4 → ℝ}
    (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x) :
    ∃ Mw : ℝ, 0 ≤ Mw ∧
      ∀ x₀ ∈ Icc (-A) A, ∀ x₁ ∈ Icc (-A) A, ∀ x₂ ∈ Icc (-A) A, ∀ x₃ ∈ Icc (-A) A,
        w (vec4 x₀ x₁ x₂ x₃) ≤ Mw := by
  let S : Set (ℝ × ℝ × ℝ × ℝ) :=
    Icc (-A) A ×ˢ (Icc (-A) A ×ˢ (Icc (-A) A ×ˢ Icc (-A) A))
  have hS_comp : IsCompact S :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hS_ne : S.Nonempty :=
    ⟨(0, 0, 0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hcont4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => w (vec4 p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
    hw_cont.comp continuous_vec4
  obtain ⟨p₀, _, hp₀_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont4.continuousOn
  refine ⟨w (vec4 p₀.1 p₀.2.1 p₀.2.2.1 p₀.2.2.2), hw_nn _, fun x₀ hx₀ x₁ hx₁ x₂ hx₂ x₃ hx₃ => ?_⟩
  exact hp₀_max (show (x₀, x₁, x₂, x₃) ∈ S from ⟨hx₀, hx₁, hx₂, hx₃⟩)

private theorem tendsto_nat_inv_add_one :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  exact (tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_add tendsto_const_nhds).inv_tendsto_atTop

private theorem tendsto_boxInt4_pow_shift {A : ℝ} (hA : 0 < A) {w : Pt4 → ℝ}
    (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x) (n : ℕ) (hn : n ≤ 4) :
    Tendsto (fun m : ℕ => boxInt4 A (fun x => (w x + ((m : ℝ) + 1)⁻¹) ^ n)) atTop
      (𝓝 (boxInt4 A (fun x => w x ^ n))) := by
  obtain ⟨Mw, hMw_nn, hMw_le⟩ := exists_upper_bound_on_box hA hw_cont hw_nn
  let C : ℝ := (2 * A) ^ 4 * (15 * (Mw + 1) ^ 4)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero_norm' (a := fun m : ℕ => C * ((m : ℝ) + 1)⁻¹) ?_ ?_
  · refine Eventually.of_forall fun m => ?_
    let δ : ℝ := ((m : ℝ) + 1)⁻¹
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_le1 : δ ≤ 1 := by
      dsimp [δ]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hge : boxInt4 A (fun x => w x ^ n) ≤ boxInt4 A (fun x => (w x + δ) ^ n) :=
      boxInt4_mono (le_of_lt hA) (F := fun x => w x ^ n) (G := fun x => (w x + δ) ^ n)
        (hw_cont.pow n) ((hw_cont.add continuous_const).pow n)
        (fun x => pow_le_pow_left₀ (hw_nn x) (by linarith) n)
    have hle : boxInt4 A (fun x => (w x + δ) ^ n) ≤
        boxInt4 A (fun x => w x ^ n) + C * δ := by
      have hpt : ∀ x₀ ∈ Icc (-A) A, ∀ x₁ ∈ Icc (-A) A, ∀ x₂ ∈ Icc (-A) A, ∀ x₃ ∈ Icc (-A) A,
          (w (vec4 x₀ x₁ x₂ x₃) + δ) ^ n ≤
            w (vec4 x₀ x₁ x₂ x₃) ^ n + 15 * (Mw + 1) ^ 4 * δ := by
        intro x₀ hx₀ x₁ hx₁ x₂ hx₂ x₃ hx₃
        let y := w (vec4 x₀ x₁ x₂ x₃)
        have hy0 : 0 ≤ y := hw_nn _
        have hyM : y ≤ Mw := hMw_le x₀ hx₀ x₁ hx₁ x₂ hx₂ x₃ hx₃
        have hM1 : 1 ≤ Mw + 1 := by linarith
        have hy1 : y ≤ Mw + 1 := by linarith
        interval_cases n
        · simp; positivity
        · simp only [pow_one]
          have : 1 ≤ (Mw + 1) ^ 4 := one_le_pow₀ hM1
          nlinarith
        · have h2 : (y + δ) ^ 2 - y ^ 2 = δ * (2 * y + δ) := by ring
          have hb : 2 * y + δ ≤ 3 * (Mw + 1) ^ 4 := by
            have : Mw + 1 ≤ (Mw + 1) ^ 4 := le_self_pow₀ hM1 (by norm_num)
            linarith
          nlinarith
        · have h3 : (y + δ) ^ 3 - y ^ 3 = δ * (3 * y ^ 2 + 3 * y * δ + δ ^ 2) := by ring
          have hy2 : y ^ 2 ≤ (Mw + 1) ^ 2 := pow_le_pow_left₀ hy0 hy1 2
          have hp24 : (Mw + 1) ^ 2 ≤ (Mw + 1) ^ 4 :=
            pow_le_pow_right₀ hM1 (by norm_num)
          have hp14 : Mw + 1 ≤ (Mw + 1) ^ 4 := le_self_pow₀ hM1 (by norm_num)
          have hp04 : 1 ≤ (Mw + 1) ^ 4 := one_le_pow₀ hM1
          have hyd : y * δ ≤ Mw + 1 := by nlinarith
          have hd2 : δ ^ 2 ≤ 1 := by nlinarith
          nlinarith
        · have h4 : (y + δ) ^ 4 - y ^ 4 =
              δ * (4 * y ^ 3 + 6 * y ^ 2 * δ + 4 * y * δ ^ 2 + δ ^ 3) := by ring
          have hy3 : y ^ 3 ≤ (Mw + 1) ^ 3 := pow_le_pow_left₀ hy0 hy1 3
          have hy2 : y ^ 2 ≤ (Mw + 1) ^ 2 := pow_le_pow_left₀ hy0 hy1 2
          have hp34 : (Mw + 1) ^ 3 ≤ (Mw + 1) ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
          have hp24 : (Mw + 1) ^ 2 ≤ (Mw + 1) ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
          have hp14 : Mw + 1 ≤ (Mw + 1) ^ 4 := le_self_pow₀ hM1 (by norm_num)
          have hp04 : 1 ≤ (Mw + 1) ^ 4 := one_le_pow₀ hM1
          have hd2 : δ ^ 2 ≤ 1 := by nlinarith
          have hd3 : δ ^ 3 ≤ 1 := by nlinarith
          have hy2d : y ^ 2 * δ ≤ (Mw + 1) ^ 2 := by nlinarith
          have hyd2 : y * δ ^ 2 ≤ Mw + 1 := by nlinarith
          nlinarith
      have hmono := boxInt4_mono_on (le_of_lt hA)
        (F := fun x => (w x + δ) ^ n)
        (G := fun x => w x ^ n + 15 * (Mw + 1) ^ 4 * δ)
        ((hw_cont.add continuous_const).pow n)
        ((hw_cont.pow n).add continuous_const) hpt
      rw [boxInt4_add (F := fun x => w x ^ n) (G := fun _ => 15 * (Mw + 1) ^ 4 * δ)
        (hw_cont.pow n) continuous_const, boxInt4_const] at hmono
      dsimp only [C, δ] at hmono ⊢
      linarith
    dsimp only [δ] at hge
    try rw [norm_norm]
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hge)]
    dsimp only [δ] at hle ⊢
    linarith
  · simpa using tendsto_nat_inv_add_one.const_mul C

/-! ### 2. Theorem A: Sharp 4D Aubin–Talenti `L⁴` Sobolev Inequality -/

private noncomputable def σAT : Fin 4 → ℝ → ℝ
  | 0 => fun s => (1 + s ^ 2) ^ (-(5 / 2 : ℝ))
  | 1 => fun s => (1 + s ^ 2) ^ (-(3 : ℝ))
  | 2 => fun s => (1 + s ^ 2) ^ (-(7 / 2 : ℝ))
  | 3 => fun s => (1 + s ^ 2) ^ (-(4 : ℝ))

private theorem continuous_σAT (k : Fin 4) : Continuous (σAT k) := by
  fin_cases k <;> dsimp only [σAT] <;>
    exact Continuous.rpow_const (continuous_const.add (continuous_pow 2))
      (fun s => Or.inl (ne_of_gt (by positivity)))

private theorem σAT_pos (k : Fin 4) (s : ℝ) : 0 < σAT k s := by
  fin_cases k <;> dsimp only [σAT] <;> exact Real.rpow_pos_of_pos (by positivity) _

private noncomputable def scaleAT : Fin 4 → Pt4 → ℝ
  | 0, _ => 1
  | 1, u => Real.sqrt (1 + (u 0) ^ 2)
  | 2, u => Real.sqrt ((1 + (u 0) ^ 2) * (1 + (u 1) ^ 2))
  | 3, u => Real.sqrt ((1 + (u 0) ^ 2) * (1 + (u 1) ^ 2) * (1 + (u 2) ^ 2))

private noncomputable def invGAT (u : Pt4) : ℝ :=
  ∏ k : Fin 4, (1 + (u k) ^ 2)

private theorem invGAT_pos (u : Pt4) : 0 < invGAT u := by
  unfold invGAT; simp only [Fin.prod_univ_four]; positivity

private theorem continuous_invGAT : Continuous invGAT := by
  unfold invGAT
  exact continuous_finsetProd Finset.univ fun k _ =>
    continuous_const.add ((continuous_apply k : Continuous fun u : Pt4 => u k).pow 2)

private theorem scaleAT_norm_sq_eq (u : Pt4) :
    (∑ k : Fin 4, (scaleAT k u * u k) ^ 2) = invGAT u - 1 := by
  unfold invGAT
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, scaleAT, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + (u 0) ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ (1 + (u 0) ^ 2) * (1 + (u 1) ^ 2)),
    Real.sq_sqrt (by positivity : 0 ≤ (1 + (u 0) ^ 2) * (1 + (u 1) ^ 2) * (1 + (u 2) ^ 2))]
  ring

private theorem scaleAT_div_σAT_eq (u : Pt4) :
    (∏ k : Fin 4, scaleAT k u) / (∏ k : Fin 4, σAT k (u k)) = invGAT u ^ 4 := by
  unfold invGAT
  simp only [Fin.prod_univ_four, scaleAT, σAT]
  let a₀ := 1 + (u 0) ^ 2
  let a₁ := 1 + (u 1) ^ 2
  let a₂ := 1 + (u 2) ^ 2
  let a₃ := 1 + (u 3) ^ 2
  have h0 : 0 < a₀ := by dsimp [a₀]; positivity
  have h1 : 0 < a₁ := by dsimp [a₁]; positivity
  have h2 : 0 < a₂ := by dsimp [a₂]; positivity
  have h3 : 0 < a₃ := by dsimp [a₃]; positivity
  change (1 * Real.sqrt a₀ * Real.sqrt (a₀ * a₁) * Real.sqrt (a₀ * a₁ * a₂)) /
    (a₀ ^ (-(5 / 2 : ℝ)) * a₁ ^ (-(3 : ℝ)) * a₂ ^ (-(7 / 2 : ℝ)) * a₃ ^ (-(4 : ℝ))) =
    (a₀ * a₁ * a₂ * a₃) ^ 4
  rw [Real.sqrt_mul (le_of_lt h0), Real.sqrt_mul (mul_nonneg (le_of_lt h0) (le_of_lt h1)),
      Real.sqrt_mul (le_of_lt h0)]
  have hs0 : Real.sqrt a₀ * Real.sqrt a₀ * Real.sqrt a₀ / a₀ ^ (-(5 / 2 : ℝ)) = a₀ ^ 4 := by
    rw [Real.mul_self_sqrt (le_of_lt h0), Real.sqrt_eq_rpow, div_eq_mul_inv,
        ← Real.rpow_neg (le_of_lt h0), neg_neg,
        show a₀ * a₀ ^ (1 / 2 : ℝ) * a₀ ^ (5 / 2 : ℝ) =
          a₀ * (a₀ ^ (1 / 2 : ℝ) * a₀ ^ (5 / 2 : ℝ)) by ring,
        ← Real.rpow_add h0,
        show (1 / 2 : ℝ) + 5 / 2 = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    ring
  have hs1 : Real.sqrt a₁ * Real.sqrt a₁ / a₁ ^ (-(3 : ℝ)) = a₁ ^ 4 := by
    rw [Real.mul_self_sqrt (le_of_lt h1), div_eq_mul_inv, ← Real.rpow_neg (le_of_lt h1),
        neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hs2 : Real.sqrt a₂ / a₂ ^ (-(7 / 2 : ℝ)) = a₂ ^ 4 := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt h2), neg_neg,
        ← Real.rpow_add h2, show (1 / 2 : ℝ) + 7 / 2 = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
  have hs3 : 1 / a₃ ^ (-(4 : ℝ)) = a₃ ^ 4 := by
    rw [one_div, ← Real.rpow_neg (le_of_lt h3), neg_neg,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc (1 * Real.sqrt a₀ * (Real.sqrt a₀ * Real.sqrt a₁) *
          (Real.sqrt a₀ * Real.sqrt a₁ * Real.sqrt a₂)) /
        (a₀ ^ (-(5 / 2 : ℝ)) * a₁ ^ (-(3 : ℝ)) * a₂ ^ (-(7 / 2 : ℝ)) * a₃ ^ (-(4 : ℝ)))
      = (Real.sqrt a₀ * Real.sqrt a₀ * Real.sqrt a₀ / a₀ ^ (-(5 / 2 : ℝ))) *
        (Real.sqrt a₁ * Real.sqrt a₁ / a₁ ^ (-(3 : ℝ))) *
        (Real.sqrt a₂ / a₂ ^ (-(7 / 2 : ℝ))) *
        (1 / a₃ ^ (-(4 : ℝ))) := by ring
    _ = (a₀ * a₁ * a₂ * a₃) ^ 4 := by rw [hs0, hs1, hs2, hs3]; ring

/-- **Sharp 4D Compact-Cube Aubin–Talenti (`L² → L⁴`) Inequality**:
For every continuous `w ≥ 0` on `[-A, A]⁴` (`A > 0`) vanishing on `∂[-A, A]⁴` with continuous
axiswise partial derivatives `dw k`,
`(4 * √6 * π / 3) * √(∫_{[-A,A]⁴} w⁴) ≤ ∫_{[-A,A]⁴} |∇w|²`. -/
theorem aubin_talenti_4d_compact {A : ℝ} (hA : 0 < A)
    {w : Pt4 → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_bdry : ∀ (k : Fin 4) (y₀ y₁ y₂ : ℝ),
      w (insCoord4 k (-A) y₀ y₁ y₂) = 0 ∧ w (insCoord4 k A y₀ y₁ y₂) = 0)
    {dw : Fin 4 → Pt4 → ℝ} (hdw_cont : ∀ k, Continuous (dw k))
    (hdw_deriv : ∀ (k : Fin 4) (y₀ y₁ y₂ t : ℝ),
      HasDerivAt (fun s => w (insCoord4 k s y₀ y₁ y₂)) (dw k (insCoord4 k t y₀ y₁ y₂)) t) :
    (4 * Real.sqrt 6 * Real.pi / 3) * Real.sqrt (boxInt4 A (fun x => w x ^ 4)) ≤
      boxInt4 A (fun x => ∑ k : Fin 4, dw k x ^ 2) := by
  let Iw4 := boxInt4 A (fun x => w x ^ 4)
  let Igrad := boxInt4 A (fun x => ∑ k : Fin 4, dw k x ^ 2)
  have hIgrad_nn : 0 ≤ Igrad :=
    boxInt4_nonneg (le_of_lt hA) fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hIw0 : Iw4 = 0
  · change (4 * Real.sqrt 6 * Real.pi / 3) * Real.sqrt Iw4 ≤ Igrad
    rw [hIw0, Real.sqrt_zero, mul_zero]; exact hIgrad_nn
  have hIw_pos : 0 < Iw4 :=
    lt_of_le_of_ne (boxInt4_nonneg (le_of_lt hA) fun _ => by positivity) (Ne.symm hIw0)
  -- Step 1: For fixed `B > 0`, prove the finite-`B` inequality by letting `δ_m = (m + 1)⁻¹ → 0`:
  let Ig4 (B : ℝ) : ℝ := ∏ k : Fin 4, ∫ s in (-B)..B, σAT k s
  let Ig3 (B : ℝ) : ℝ := boxInt4 B (fun u => invGAT u * ∏ k : Fin 4, σAT k (u k))
  have hIg4_lim : Tendsto Ig4 atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    have heq : Ig4 = fun B =>
        (∫ s in (-B)..B, (1 + s ^ 2) ^ (-(5 / 2 : ℝ))) *
        (∫ s in (-B)..B, (1 + s ^ 2) ^ (-(3 : ℝ))) *
        (∫ s in (-B)..B, (1 + s ^ 2) ^ (-(7 / 2 : ℝ))) *
        (∫ s in (-B)..B, (1 + s ^ 2) ^ (-(4 : ℝ))) := by
      funext B; dsimp only [Ig4, σAT]; simp only [Fin.prod_univ_four]
    rw [heq, show Real.pi ^ 2 / 6 = (4 / 3) * (3 * Real.pi / 8) * (16 / 15) * (5 * Real.pi / 16) by ring]
    exact (((tendsto_int_inv_one_add_sq_pow5_2.mul tendsto_int_inv_one_add_sq_pow3).mul
      tendsto_int_inv_one_add_sq_pow7_2).mul tendsto_int_inv_one_add_sq_pow4)
  have hIg3_lim : Tendsto Ig3 atTop (𝓝 (Real.pi ^ 2 / 2)) := by
    have heq : Ig3 = fun B =>
        (∫ s in (-B)..B, (1 + s ^ 2) ^ (-(3 / 2 : ℝ))) *
        (∫ s in (-B)..B, (1 + s ^ 2) ^ (-(2 : ℝ))) *
        (∫ s in (-B)..B, (1 + s ^ 2) ^ (-(5 / 2 : ℝ))) *
        (∫ s in (-B)..B, (1 + s ^ 2) ^ (-(3 : ℝ))) := by
      funext B
      dsimp only [Ig3]
      have hprod_eq : (fun u : Pt4 => invGAT u * ∏ k : Fin 4, σAT k (u k)) =
          fun u : Pt4 =>
            ((1 + (u 0) ^ 2) ^ (-(3 / 2 : ℝ))) *
            ((1 + (u 1) ^ 2) ^ (-(2 : ℝ))) *
            ((1 + (u 2) ^ 2) ^ (-(5 / 2 : ℝ))) *
            ((1 + (u 3) ^ 2) ^ (-(3 : ℝ))) := by
        funext u; unfold invGAT; simp only [Fin.prod_univ_four, σAT]
        have hr : ∀ (s p : ℝ), (1 + s ^ 2) * (1 + s ^ 2) ^ p = (1 + s ^ 2) ^ (1 + p) := by
          intro s p
          have hs : 0 < 1 + s ^ 2 := by positivity
          calc (1 + s ^ 2) * (1 + s ^ 2) ^ p
              = (1 + s ^ 2) ^ (1 : ℝ) * (1 + s ^ 2) ^ p := by rw [Real.rpow_one]
            _ = (1 + s ^ 2) ^ (1 + p) := (Real.rpow_add hs 1 p).symm
        have e0 : (1 + (u 0) ^ 2) * (1 + (u 0) ^ 2) ^ (-(5 / 2 : ℝ)) =
            (1 + (u 0) ^ 2) ^ (-(3 / 2 : ℝ)) := by rw [hr]; congr 1; norm_num
        have e1 : (1 + (u 1) ^ 2) * (1 + (u 1) ^ 2) ^ (-(3 : ℝ)) =
            (1 + (u 1) ^ 2) ^ (-(2 : ℝ)) := by rw [hr]; congr 1; norm_num
        have e2 : (1 + (u 2) ^ 2) * (1 + (u 2) ^ 2) ^ (-(7 / 2 : ℝ)) =
            (1 + (u 2) ^ 2) ^ (-(5 / 2 : ℝ)) := by rw [hr]; congr 1; norm_num
        have e3 : (1 + (u 3) ^ 2) * (1 + (u 3) ^ 2) ^ (-(4 : ℝ)) =
            (1 + (u 3) ^ 2) ^ (-(3 : ℝ)) := by rw [hr]; congr 1; norm_num
        calc ((1 + u 0 ^ 2) * (1 + u 1 ^ 2) * (1 + u 2 ^ 2) * (1 + u 3 ^ 2)) *
              ((1 + u 0 ^ 2) ^ (-(5 / 2 : ℝ)) * (1 + u 1 ^ 2) ^ (-(3 : ℝ)) *
                (1 + u 2 ^ 2) ^ (-(7 / 2 : ℝ)) * (1 + u 3 ^ 2) ^ (-(4 : ℝ)))
            = ((1 + u 0 ^ 2) * (1 + u 0 ^ 2) ^ (-(5 / 2 : ℝ))) *
              ((1 + u 1 ^ 2) * (1 + u 1 ^ 2) ^ (-(3 : ℝ))) *
              ((1 + u 2 ^ 2) * (1 + u 2 ^ 2) ^ (-(7 / 2 : ℝ))) *
              ((1 + u 3 ^ 2) * (1 + u 3 ^ 2) ^ (-(4 : ℝ))) := by ring
          _ = _ := by rw [e0, e1, e2, e3]
      rw [hprod_eq, boxInt4_prod4 B
        (fun s => (1 + s ^ 2) ^ (-(3 / 2 : ℝ)))
        (fun s => (1 + s ^ 2) ^ (-(2 : ℝ)))
        (fun s => (1 + s ^ 2) ^ (-(5 / 2 : ℝ)))
        (fun s => (1 + s ^ 2) ^ (-(3 : ℝ)))]
    rw [heq, show Real.pi ^ 2 / 2 = 2 * (Real.pi / 2) * (4 / 3) * (3 * Real.pi / 8) by ring]
    exact (((tendsto_int_inv_one_add_sq_pow3_2.mul tendsto_int_inv_one_add_sq_pow2).mul
      tendsto_int_inv_one_add_sq_pow5_2).mul tendsto_int_inv_one_add_sq_pow3)
  have hfinB : ∀ {B : ℝ}, 0 < B →
      16 * (Iw4 / Ig4 B) ^ (1 / 2 : ℝ) * Ig3 B ^ 2 ≤
        9 * (Ig3 B - Ig4 B) * Igrad := by
    intro B hB
    have hIg4_pos : 0 < Ig4 B :=
      Finset.prod_pos fun k _ => by
        rw [← targetCDF_top_eq hB]; exact targetCDF_top_pos hB (continuous_σAT k) (σAT_pos k)
    have hIg3_ge : Ig4 B ≤ Ig3 B := by
      have h1 : Ig4 B = boxInt4 B (fun u => 1 * ∏ k : Fin 4, σAT k (u k)) := by
        simp only [one_mul]
        dsimp only [Ig4]
        simp only [Fin.prod_univ_four]
        exact (boxInt4_prod4 B (σAT 0) (σAT 1) (σAT 2) (σAT 3)).symm
      rw [h1]
      refine boxInt4_mono (le_of_lt hB)
        (continuous_const.mul (continuous_finsetProd Finset.univ fun k _ =>
          (continuous_σAT k).comp (continuous_apply k : Continuous fun u : Pt4 => u k)))
        (continuous_invGAT.mul (continuous_finsetProd Finset.univ fun k _ =>
          (continuous_σAT k).comp (continuous_apply k : Continuous fun u : Pt4 => u k)))
        fun u => mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun k _ => le_of_lt (σAT_pos k _))
      unfold invGAT; simp only [Fin.prod_univ_four]
      have p0 : 1 ≤ 1 + (u 0) ^ 2 := by nlinarith [sq_nonneg (u 0)]
      have p1 : 1 ≤ 1 + (u 1) ^ 2 := by nlinarith [sq_nonneg (u 1)]
      have p2 : 1 ≤ 1 + (u 2) ^ 2 := by nlinarith [sq_nonneg (u 2)]
      have p3 : 1 ≤ 1 + (u 3) ^ 2 := by nlinarith [sq_nonneg (u 3)]
      have p01 : 1 ≤ (1 + (u 0) ^ 2) * (1 + (u 1) ^ 2) := by nlinarith
      have p23 : 1 ≤ (1 + (u 2) ^ 2) * (1 + (u 3) ^ 2) := by nlinarith
      calc (1 : ℝ) ≤ ((1 + (u 0) ^ 2) * (1 + (u 1) ^ 2)) * ((1 + (u 2) ^ 2) * (1 + (u 3) ^ 2)) := by nlinarith
        _ = _ := by ring
    -- Prove for each `m : ℕ` (`δ_m = (m + 1)⁻¹`), then pass `m → ∞`:
    let MB : ℝ := B * (1 + B ^ 2) ^ 2
    have hMB_nn : 0 ≤ MB := by dsimp [MB]; positivity
    have hstep_m : ∀ m : ℕ,
        4 * ((boxInt4 A (fun x => (w x + ((m : ℝ) + 1)⁻¹) ^ 4)) / Ig4 B) ^ (3 / 4 : ℝ) * Ig3 B ≤
          64 * A ^ 3 * MB * (((m : ℝ) + 1)⁻¹) ^ 3 +
            3 * Real.sqrt (((boxInt4 A (fun x => (w x + ((m : ℝ) + 1)⁻¹) ^ 4)) / Ig4 B) *
              (Ig3 B - Ig4 B)) * Real.sqrt Igrad := by
      intro m
      let δ : ℝ := ((m : ℝ) + 1)⁻¹
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      let u (x : Pt4) : ℝ := w x + δ
      have hu_cont : Continuous u := hw_cont.add continuous_const
      have hu_pos : ∀ x, 0 < u x := fun x => add_pos_of_nonneg_of_pos (hw_nn x) hδ_pos
      let P (x : Pt4) : ℝ := u x ^ 4
      have hP_cont : Continuous P := hu_cont.pow 4
      have hP_pos : ∀ x, 0 < P x := fun x => pow_pos (hu_pos x) 4
      let Iu4 := boxInt4 A P
      have hIu4_pos : 0 < Iu4 := boxInt4_pos_of_pos hA hP_cont hP_pos
      let U := knotheU4D A hB continuous_σAT σAT_pos P
      have hU_cont : Continuous U := continuous_knotheU4D hA hB continuous_σAT σAT_pos hP_cont hP_pos
      let dU := knotheUDiagDeriv A hB continuous_σAT σAT_pos P
      let R (k : Fin 4) (x : Pt4) : ℝ := scaleAT k (U x)
      have hR_cont : ∀ k, Continuous (R k) := by
        intro k; fin_cases k <;> dsimp only [R, scaleAT]
        · exact continuous_const
        · exact Real.continuous_sqrt.comp (continuous_const.add
            (((continuous_apply (0 : Fin 4) : Continuous fun z : Pt4 => z 0).comp hU_cont).pow 2))
        · exact Real.continuous_sqrt.comp
            ((continuous_const.add (((continuous_apply (0 : Fin 4) : Continuous fun z : Pt4 => z 0).comp hU_cont).pow 2)).mul
             (continuous_const.add (((continuous_apply (1 : Fin 4) : Continuous fun z : Pt4 => z 1).comp hU_cont).pow 2)))
        · exact Real.continuous_sqrt.comp
            (((continuous_const.add (((continuous_apply (0 : Fin 4) : Continuous fun z : Pt4 => z 0).comp hU_cont).pow 2)).mul
              (continuous_const.add (((continuous_apply (1 : Fin 4) : Continuous fun z : Pt4 => z 1).comp hU_cont).pow 2))).mul
             (continuous_const.add (((continuous_apply (2 : Fin 4) : Continuous fun z : Pt4 => z 2).comp hU_cont).pow 2)))
      have hR_nn : ∀ k x, 0 ≤ R k x := by
        intro k x; fin_cases k <;> dsimp only [R, scaleAT] <;> positivity
      -- Pointwise AM-GM multiplied by `u x ^ 3`:
      let r : ℝ := (Iu4 / Ig4 B) ^ (1 / 4 : ℝ)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hIu4_pos hIg4_pos) _
      have hr4 : r ^ 4 = Iu4 / Ig4 B := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (div_pos hIu4_pos hIg4_pos))]
        norm_num
      have hamgm_pt : ∀ x : Pt4,
          4 * r⁻¹ * (invGAT (U x) * P x) ≤
            ∑ k : Fin 4, u x ^ 3 * (R k x * dU k x) := by
        intro x
        have hd_nn : ∀ k, 0 ≤ R k x * dU k x := fun k =>
          mul_nonneg (hR_nn k x)
            (le_of_lt (knotheUDiagDeriv_pos hA hB continuous_σAT σAT_pos hP_cont hP_pos k x))
        have ham := am_gm_four_rpow (hd_nn 0) (hd_nn 1) (hd_nn 2) (hd_nn 3)
        have hprod4 : (R 0 x * dU 0 x) * (R 1 x * dU 1 x) * (R 2 x * dU 2 x) * (R 3 x * dU 3 x) =
            (r⁻¹ * u x * invGAT (U x)) ^ 4 := by
          have hpU := knotheUDiagDeriv_prod_eq hA hB continuous_σAT σAT_pos hP_cont hP_pos x
          have hRS := scaleAT_div_σAT_eq (U x)
          have h1 : (R 0 x * dU 0 x) * (R 1 x * dU 1 x) * (R 2 x * dU 2 x) * (R 3 x * dU 3 x) =
              (∏ k : Fin 4, scaleAT k (U x)) * (∏ k : Fin 4, dU k x) := by
            simp only [Fin.prod_univ_four, R]; ring
          rw [h1, hpU]
          change (∏ k : Fin 4, scaleAT k (U x)) * ((Ig4 B / Iu4) * (u x ^ 4 / ∏ k : Fin 4, σAT k (U x k))) = _
          have hinv_r4 : Ig4 B / Iu4 = (r⁻¹) ^ 4 := by
            rw [inv_pow, hr4, inv_div]
          rw [hinv_r4,
              show (∏ k : Fin 4, scaleAT k (U x)) * ((r⁻¹) ^ 4 * (u x ^ 4 / ∏ k : Fin 4, σAT k (U x k))) =
                (r⁻¹) ^ 4 * u x ^ 4 * ((∏ k : Fin 4, scaleAT k (U x)) / (∏ k : Fin 4, σAT k (U x k))) by ring,
              hRS]
          ring
        have hbase_nn : 0 ≤ r⁻¹ * u x * invGAT (U x) :=
          mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hr_pos)) (le_of_lt (hu_pos x)))
            (le_of_lt (invGAT_pos _))
        rw [hprod4, ← Real.rpow_natCast (r⁻¹ * u x * invGAT (U x)) 4,
            ← Real.rpow_mul hbase_nn, show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at ham
        have hmul := mul_le_mul_of_nonneg_left ham (pow_nonneg (le_of_lt (hu_pos x)) 3)
        simp only [Fin.sum_univ_four]
        dsimp only [P]
        linarith
      -- Integrate `hamgm_pt` over `boxInt4 A`:
      have hlhs_eq : boxInt4 A (fun x => 4 * r⁻¹ * (invGAT (U x) * P x)) =
          4 * (Iu4 / Ig4 B) ^ (3 / 4 : ℝ) * Ig3 B := by
        rw [boxInt4_const_mul,
            boxInt4_knotheU4D_pushforward hA hB continuous_σAT σAT_pos hP_cont hP_pos continuous_invGAT]
        change 4 * r⁻¹ * ((Iu4 / Ig4 B) * Ig3 B) = _
        have hr3 : r⁻¹ * (Iu4 / Ig4 B) = (Iu4 / Ig4 B) ^ (3 / 4 : ℝ) := by
          have hr34 : r ^ 3 = (Iu4 / Ig4 B) ^ (3 / 4 : ℝ) := by
            dsimp only [r]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (div_pos hIu4_pos hIg4_pos))]
            norm_num
          rw [← hr34, ← hr4]
          field_simp [ne_of_gt hr_pos]
        calc 4 * r⁻¹ * ((Iu4 / Ig4 B) * Ig3 B)
            = 4 * (r⁻¹ * (Iu4 / Ig4 B)) * Ig3 B := by ring
          _ = 4 * (Iu4 / Ig4 B) ^ (3 / 4 : ℝ) * Ig3 B := by rw [hr3]
      -- Bound each axis `k` on the RHS by `boxInt4_ibp_scaled_coord`:
      have hk_ibp : ∀ k : Fin 4,
          boxInt4 A (fun x => u x ^ 3 * (R k x * dU k x)) ≤
            16 * A ^ 3 * MB * δ ^ 3 +
              boxInt4 A (fun x => -((3 * u x ^ 2 * dw k x) * (R k x * U x k))) := by
        intro k
        refine boxInt4_ibp_scaled_coord hA (pow_nonneg (le_of_lt hδ_pos) 3) k
          (hu_cont.pow 3) ((continuous_const.mul (hu_cont.pow 2)).mul (hdw_cont k))
          (hR_cont k) (continuous_knotheUCoord hA hB continuous_σAT σAT_pos hP_cont hP_pos k)
          (continuous_knotheUDiagDeriv hA hB continuous_σAT σAT_pos hP_cont hP_pos k)
          (fun y₀ y₁ y₂ => by
            rcases hw_bdry k y₀ y₁ y₂ with ⟨hm, hp⟩
            dsimp only [u]; rw [hm, hp, zero_add]; exact ⟨rfl, rfl⟩)
          (fun y₀ y₁ y₂ s t => by
            fin_cases k <;> dsimp only [R, scaleAT, U, knotheU4D, knotheUCoord, insCoord4,
              vec4_0, vec4_1, vec4_2])
          (fun y₀ y₁ y₂ hy₀ hy₁ hy₂ => by
            have hbound_pt : ∀ x : Pt4,
                x 0 ∈ Icc (-A) A → x 1 ∈ Icc (-A) A → x 2 ∈ Icc (-A) A → x 3 ∈ Icc (-A) A →
                |R k x * U x k| ≤ MB := by
              intro x hx0 hx1 hx2 hx3
              have hm0 := knotheUCoord_mem_Icc hA hB continuous_σAT σAT_pos hP_cont hP_pos 0 hx0
              have hm1 := knotheUCoord_mem_Icc hA hB continuous_σAT σAT_pos hP_cont hP_pos 1 hx1
              have hm2 := knotheUCoord_mem_Icc hA hB continuous_σAT σAT_pos hP_cont hP_pos 2 hx2
              have hm3 := knotheUCoord_mem_Icc hA hB continuous_σAT σAT_pos hP_cont hP_pos 3 hx3
              have hUk_abs : |U x k| ≤ B := by
                fin_cases k <;> exact abs_le.mpr (by assumption)
              have hRk_le : R k x ≤ (1 + B ^ 2) ^ 2 := by
                have h0 : 1 + (U x 0) ^ 2 ≤ 1 + B ^ 2 := by
                  change 1 + (knotheUCoord A hB continuous_σAT σAT_pos P 0 x) ^ 2 ≤ 1 + B ^ 2
                  nlinarith [hm0.1, hm0.2]
                have h1 : 1 + (U x 1) ^ 2 ≤ 1 + B ^ 2 := by
                  change 1 + (knotheUCoord A hB continuous_σAT σAT_pos P 1 x) ^ 2 ≤ 1 + B ^ 2
                  nlinarith [hm1.1, hm1.2]
                have h2 : 1 + (U x 2) ^ 2 ≤ 1 + B ^ 2 := by
                  change 1 + (knotheUCoord A hB continuous_σAT σAT_pos P 2 x) ^ 2 ≤ 1 + B ^ 2
                  nlinarith [hm2.1, hm2.2]
                have h1B : 1 ≤ 1 + B ^ 2 := by nlinarith
                have h01 : (1 + (U x 0) ^ 2) * (1 + (U x 1) ^ 2) ≤ (1 + B ^ 2) ^ 2 := by
                  nlinarith [h0, h1, sq_nonneg (U x 0), sq_nonneg (U x 1)]
                have h012 : (1 + (U x 0) ^ 2) * (1 + (U x 1) ^ 2) * (1 + (U x 2) ^ 2) ≤
                    (1 + B ^ 2) ^ 3 := by
                  have h2_nn : 0 ≤ 1 + (U x 2) ^ 2 := by positivity
                  have h1B2_nn : 0 ≤ (1 + B ^ 2) ^ 2 := by positivity
                  calc (1 + (U x 0) ^ 2) * (1 + (U x 1) ^ 2) * (1 + (U x 2) ^ 2)
                      ≤ (1 + B ^ 2) ^ 2 * (1 + B ^ 2) := mul_le_mul h01 h2 h2_nn h1B2_nn
                    _ = (1 + B ^ 2) ^ 3 := by ring
                have hsq1 : 1 + B ^ 2 ≤ ((1 + B ^ 2) ^ 2) ^ 2 := by
                  rw [← pow_mul]; exact le_self_pow₀ h1B (by norm_num)
                have hsq2 : (1 + B ^ 2) ^ 2 ≤ ((1 + B ^ 2) ^ 2) ^ 2 :=
                  le_self_pow₀ (by nlinarith [h1B]) (by norm_num)
                have hsq3 : (1 + B ^ 2) ^ 3 ≤ ((1 + B ^ 2) ^ 2) ^ 2 := by
                  rw [← pow_mul]; exact pow_le_pow_right₀ h1B (by norm_num)
                have hr1 : Real.sqrt (1 + (U x 0) ^ 2) ≤ (1 + B ^ 2) ^ 2 := by
                  rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 + B ^ 2) ^ 2)]
                  exact Real.sqrt_le_sqrt (le_trans h0 hsq1)
                have hr2 : Real.sqrt ((1 + (U x 0) ^ 2) * (1 + (U x 1) ^ 2)) ≤ (1 + B ^ 2) ^ 2 := by
                  rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 + B ^ 2) ^ 2)]
                  exact Real.sqrt_le_sqrt (le_trans h01 hsq2)
                have hr3 : Real.sqrt ((1 + (U x 0) ^ 2) * (1 + (U x 1) ^ 2) * (1 + (U x 2) ^ 2)) ≤
                    (1 + B ^ 2) ^ 2 := by
                  rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 + B ^ 2) ^ 2)]
                  exact Real.sqrt_le_sqrt (le_trans h012 hsq3)
                fin_cases k
                · dsimp only [R, scaleAT]; nlinarith
                · exact hr1
                · exact hr2
                · exact hr3
              rw [abs_mul, abs_of_nonneg (hR_nn k x)]
              dsimp only [MB]
              calc R k x * |U x k| ≤ (1 + B ^ 2) ^ 2 * B :=
                    mul_le_mul hRk_le hUk_abs (abs_nonneg _) (by positivity)
                _ = B * (1 + B ^ 2) ^ 2 := mul_comm _ _
            have hAm : -A ∈ Icc (-A) A := ⟨le_rfl, by linarith⟩
            have hAp : A ∈ Icc (-A) A := ⟨by linarith, le_rfl⟩
            constructor <;> (fin_cases k <;> exact hbound_pt _ (by assumption) (by assumption) (by assumption) (by assumption)))
          (fun y₀ y₁ y₂ t => by
            have hd := ((hdw_deriv k y₀ y₁ y₂ t).add_const δ).pow 3
            refine hd.congr_deriv ?_
            dsimp only [u]; push_cast; ring)
          (fun y₀ y₁ y₂ t ht =>
            hasDerivAt_knotheUCoord_axis hA hB continuous_σAT σAT_pos hP_cont hP_pos k y₀ y₁ y₂ ht)
      -- Combine AM-GM + 4-axis IBP + 4-vector Cauchy-Schwarz:
      have hmono := boxInt4_mono (le_of_lt hA)
        (F := fun x => 4 * r⁻¹ * (invGAT (U x) * P x))
        (G := fun x => ∑ k : Fin 4, u x ^ 3 * (R k x * dU k x))
        (continuous_const.mul (continuous_invGAT.comp hU_cont |>.mul hP_cont))
        (continuous_finsetSum Finset.univ fun k _ =>
          (hu_cont.pow 3).mul ((hR_cont k).mul
            (continuous_knotheUDiagDeriv hA hB continuous_σAT σAT_pos hP_cont hP_pos k)))
        hamgm_pt
      rw [hlhs_eq, boxInt4_finset_sum Finset.univ
        (F := fun k x => u x ^ 3 * (R k x * dU k x))
        (fun k _ => (hu_cont.pow 3).mul ((hR_cont k).mul
          (continuous_knotheUDiagDeriv hA hB continuous_σAT σAT_pos hP_cont hP_pos k)))] at hmono
      have hsum_ibp : (∑ k : Fin 4, boxInt4 A (fun x => u x ^ 3 * (R k x * dU k x))) ≤
          64 * A ^ 3 * MB * δ ^ 3 +
            3 * ∑ k : Fin 4, boxInt4 A (fun x => -((u x ^ 2 * (R k x * U x k)) * dw k x)) := by
        calc (∑ k : Fin 4, boxInt4 A (fun x => u x ^ 3 * (R k x * dU k x)))
            ≤ ∑ k : Fin 4, (16 * A ^ 3 * MB * δ ^ 3 +
                boxInt4 A (fun x => -((3 * u x ^ 2 * dw k x) * (R k x * U x k)))) :=
              Finset.sum_le_sum fun k _ => hk_ibp k
          _ = 64 * A ^ 3 * MB * δ ^ 3 +
                3 * ∑ k : Fin 4, boxInt4 A (fun x => -((u x ^ 2 * (R k x * U x k)) * dw k x)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, Finset.mul_sum]
              congr 1
              · simp [nsmul_eq_mul]; ring
              · refine Finset.sum_congr rfl fun k _ => ?_
                rw [← boxInt4_const_mul]; congr 1; funext x; ring
      have hcs4 := boxInt4_vec4_cauchy_schwarz (le_of_lt hA)
        (F := fun k x => u x ^ 2 * (R k x * U x k))
        (G := dw)
        (fun k => (hu_cont.pow 2).mul ((hR_cont k).mul
          (continuous_knotheUCoord hA hB continuous_σAT σAT_pos hP_cont hP_pos k)))
        hdw_cont
      have hT2_eq : boxInt4 A (fun x => ∑ k : Fin 4, (u x ^ 2 * (R k x * U x k)) ^ 2) =
          (Iu4 / Ig4 B) * (Ig3 B - Ig4 B) := by
        have hfun : (fun x : Pt4 => ∑ k : Fin 4, (u x ^ 2 * (R k x * U x k)) ^ 2) =
            fun x : Pt4 => (invGAT (U x) - 1) * P x := by
          funext x
          have h1 : (∑ k : Fin 4, (u x ^ 2 * (R k x * U x k)) ^ 2) =
              u x ^ 4 * ∑ k : Fin 4, (scaleAT k (U x) * U x k) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [R]; ring
          rw [h1, scaleAT_norm_sq_eq (U x)]; dsimp only [P]; ring
        rw [hfun,
            boxInt4_knotheU4D_pushforward hA hB continuous_σAT σAT_pos hP_cont hP_pos
              (Φ := fun z => invGAT z - 1) (continuous_invGAT.sub continuous_const)]
        congr 1
        have hsub_prod : (fun u : Pt4 => (invGAT u - 1) * ∏ k : Fin 4, σAT k (u k)) =
            fun u : Pt4 => invGAT u * (∏ k : Fin 4, σAT k (u k)) - ∏ k : Fin 4, σAT k (u k) := by
          funext u; ring
        have hc_sig : Continuous (fun u : Pt4 => ∏ k : Fin 4, σAT k (u k)) :=
          continuous_finsetProd Finset.univ fun k _ =>
            (continuous_σAT k).comp (continuous_apply k : Continuous fun u : Pt4 => u k)
        rw [hsub_prod, boxInt4_sub (F := fun u => invGAT u * ∏ k, σAT k (u k)) (G := fun u => ∏ k, σAT k (u k)) (continuous_invGAT.mul hc_sig) hc_sig]
        congr 1
        dsimp only [Ig4]
        simp only [Fin.prod_univ_four]
        exact boxInt4_prod4 B (σAT 0) (σAT 1) (σAT 2) (σAT 3)
      rw [hT2_eq] at hcs4
      linarith
    -- Pass `m → ∞` at fixed `B`:
    have ht_w4 := tendsto_boxInt4_pow_shift hA hw_cont hw_nn 4 (by norm_num)
    have hlim_lhs : Tendsto
        (fun m : ℕ => 4 * ((boxInt4 A (fun x => (w x + ((m : ℝ) + 1)⁻¹) ^ 4)) / Ig4 B) ^ (3 / 4 : ℝ) * Ig3 B)
        atTop (𝓝 (4 * (Iw4 / Ig4 B) ^ (3 / 4 : ℝ) * Ig3 B)) :=
      (((ht_w4.div_const (Ig4 B)).rpow_const
        (Or.inl (ne_of_gt (div_pos hIw_pos hIg4_pos)))).const_mul 4).mul_const (Ig3 B)
    have hlim_rhs : Tendsto
        (fun m : ℕ => 64 * A ^ 3 * MB * (((m : ℝ) + 1)⁻¹) ^ 3 +
          3 * Real.sqrt (((boxInt4 A (fun x => (w x + ((m : ℝ) + 1)⁻¹) ^ 4)) / Ig4 B) *
            (Ig3 B - Ig4 B)) * Real.sqrt Igrad)
        atTop (𝓝 (0 + 3 * Real.sqrt ((Iw4 / Ig4 B) * (Ig3 B - Ig4 B)) * Real.sqrt Igrad)) := by
      refine Tendsto.add ?_ ?_
      · simpa using (tendsto_nat_inv_add_one.pow 3).const_mul (64 * A ^ 3 * MB)
      · exact ((Real.continuous_sqrt.continuousAt.tendsto.comp
          ((ht_w4.div_const (Ig4 B)).mul_const (Ig3 B - Ig4 B))).const_mul 3).mul_const (Real.sqrt Igrad)
    have hle_B0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hstep_m)
    rw [zero_add] at hle_B0
    -- Square both sides and cancel `(Iw4 / Ig4 B) > 0`:
    have hsq_B := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt (div_pos hIw_pos hIg4_pos)) _))
        (le_trans (le_of_lt hIg4_pos) hIg3_ge))
      hle_B0 2
    have hq_pos : 0 < Iw4 / Ig4 B := div_pos hIw_pos hIg4_pos
    have hlhs_sq : (4 * (Iw4 / Ig4 B) ^ (3 / 4 : ℝ) * Ig3 B) ^ 2 =
        (Iw4 / Ig4 B) * (16 * (Iw4 / Ig4 B) ^ (1 / 2 : ℝ) * Ig3 B ^ 2) := by
      have hrp : ((Iw4 / Ig4 B) ^ (3 / 4 : ℝ)) ^ 2 =
          (Iw4 / Ig4 B) * (Iw4 / Ig4 B) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq_pos)]
        conv_rhs => rw [← Real.rpow_one_add' (le_of_lt hq_pos) (by norm_num)]
        norm_num
      calc (4 * (Iw4 / Ig4 B) ^ (3 / 4 : ℝ) * Ig3 B) ^ 2
          = 16 * ((Iw4 / Ig4 B) ^ (3 / 4 : ℝ)) ^ 2 * Ig3 B ^ 2 := by ring
        _ = (Iw4 / Ig4 B) * (16 * (Iw4 / Ig4 B) ^ (1 / 2 : ℝ) * Ig3 B ^ 2) := by rw [hrp]; ring
    have hrhs_sq : (3 * Real.sqrt ((Iw4 / Ig4 B) * (Ig3 B - Ig4 B)) * Real.sqrt Igrad) ^ 2 =
        (Iw4 / Ig4 B) * (9 * (Ig3 B - Ig4 B) * Igrad) := by
      have h1 : (3 * Real.sqrt ((Iw4 / Ig4 B) * (Ig3 B - Ig4 B)) * Real.sqrt Igrad) ^ 2 =
          9 * Real.sqrt ((Iw4 / Ig4 B) * (Ig3 B - Ig4 B)) ^ 2 * Real.sqrt Igrad ^ 2 := by ring
      rw [h1, Real.sq_sqrt (mul_nonneg (le_of_lt hq_pos) (sub_nonneg.mpr hIg3_ge)),
          Real.sq_sqrt hIgrad_nn]
      ring
    rw [hlhs_sq, hrhs_sq] at hsq_B
    exact le_of_mul_le_mul_left hsq_B hq_pos
  -- Step 2: Pass `B → ∞`:
  have hpi2_pos : 0 < Real.pi ^ 2 / 6 := by positivity
  have hB_lhs : Tendsto (fun B : ℝ => 16 * (Iw4 / Ig4 B) ^ (1 / 2 : ℝ) * Ig3 B ^ 2) atTop
      (𝓝 (16 * (Iw4 / (Real.pi ^ 2 / 6)) ^ (1 / 2 : ℝ) * (Real.pi ^ 2 / 2) ^ 2)) :=
    ((((tendsto_const_nhds.div hIg4_lim (ne_of_gt hpi2_pos)).rpow_const
      (Or.inl (ne_of_gt (div_pos hIw_pos hpi2_pos)))).const_mul 16).mul (hIg3_lim.pow 2))
  have hB_rhs : Tendsto (fun B : ℝ => 9 * (Ig3 B - Ig4 B) * Igrad) atTop
      (𝓝 (9 * (Real.pi ^ 2 / 2 - Real.pi ^ 2 / 6) * Igrad)) :=
    (((hIg3_lim.sub hIg4_lim).const_mul 9).mul_const Igrad)
  have hfinal := le_of_tendsto_of_tendsto hB_lhs hB_rhs (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    exact hfinB hB)
  -- Simplify constants:
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div (le_of_lt hIw_pos),
      Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq (le_of_lt Real.pi_pos)] at hfinal
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hs6_ne : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hrew_l : 16 * (Real.sqrt Iw4 / (Real.pi / Real.sqrt 6)) * (Real.pi ^ 2 / 2) ^ 2 =
      (3 * Real.pi ^ 2) * ((4 * Real.sqrt 6 * Real.pi / 3) * Real.sqrt Iw4) := by
    field_simp [hpi_ne, hs6_ne]; ring
  have hrew_r : 9 * (Real.pi ^ 2 / 2 - Real.pi ^ 2 / 6) * Igrad =
      (3 * Real.pi ^ 2) * Igrad := by ring
  rw [hrew_l, hrew_r] at hfinal
  exact le_of_mul_le_mul_left hfinal (by positivity)

/-! ### 3. Theorem B: 4D Gaussian `L³` Gagliardo–Nirenberg Inequality -/

private noncomputable def σGauss : Fin 4 → ℝ → ℝ :=
  fun _ s => Real.exp (-3 * s ^ 2)

private theorem continuous_σGauss (k : Fin 4) : Continuous (σGauss k) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))

private theorem σGauss_pos (k : Fin 4) (s : ℝ) : 0 < σGauss k s :=
  Real.exp_pos _

private theorem boxInt4_z4_gaussian_le {B : ℝ} (hB : 0 < B) :
    boxInt4 B (fun u => (∑ k : Fin 4, (u k) ^ 2) ^ 2 * ∏ k : Fin 4, σGauss k (u k)) ≤
      (2 / 3 : ℝ) * (∫ s in (-B)..B, Real.exp (-3 * s ^ 2)) ^ 4 := by
  let M0 := ∫ s in (-B)..B, Real.exp (-3 * s ^ 2)
  let M2 := ∫ s in (-B)..B, s ^ 2 * Real.exp (-3 * s ^ 2)
  let M4 := ∫ s in (-B)..B, s ^ 4 * Real.exp (-3 * s ^ 2)
  have hM0_nn : 0 ≤ M0 := integral_nonneg (by linarith) fun _ _ => le_of_lt (Real.exp_pos _)
  have hM2_nn : 0 ≤ M2 :=
    integral_nonneg (by linarith) fun _ _ => mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos _))
  have hm2 : M2 ≤ (1 / 6 : ℝ) * M0 := int_gaussian_moment2_le hB
  have hm4 : M4 ≤ (1 / 12 : ℝ) * M0 := int_gaussian_moment4_le hB
  have hc0 : Continuous (fun s : ℝ => Real.exp (-3 * s ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  let fk (i j k : Fin 4) (s : ℝ) : ℝ :=
    (if k = i then s ^ 2 else 1) * (if k = j then s ^ 2 else 1) * Real.exp (-3 * s ^ 2)
  have hfk_cont : ∀ i j k, Continuous (fk i j k) := by
    intro i j k; dsimp only [fk]
    split_ifs <;> first
      | exact ((continuous_pow 2).mul (continuous_pow 2)).mul hc0
      | exact ((continuous_pow 2).mul continuous_const).mul hc0
      | exact (continuous_const.mul (continuous_pow 2)).mul hc0
      | exact (continuous_const.mul continuous_const).mul hc0
  have hexp : (fun u : Pt4 => (∑ k : Fin 4, (u k) ^ 2) ^ 2 * ∏ k : Fin 4, σGauss k (u k)) =
      fun u : Pt4 => ∑ p : Fin 4 × Fin 4,
        (fk p.1 p.2 0 (u 0) * fk p.1 p.2 1 (u 1) * fk p.1 p.2 2 (u 2) * fk p.1 p.2 3 (u 3)) := by
    funext u; dsimp only [σGauss, fk]
    rw [Fintype.sum_prod_type]
    simp (config := { decide := true }) only [Fin.sum_univ_four, Fin.prod_univ_four, ↓reduceIte]
    ring
  rw [hexp, boxInt4_finset_sum Finset.univ (fun p _ =>
    ((((hfk_cont p.1 p.2 0).comp (continuous_apply (0 : Fin 4) : Continuous fun u : Pt4 => u 0)).mul
      ((hfk_cont p.1 p.2 1).comp (continuous_apply (1 : Fin 4) : Continuous fun u : Pt4 => u 1))).mul
      ((hfk_cont p.1 p.2 2).comp (continuous_apply (2 : Fin 4) : Continuous fun u : Pt4 => u 2))).mul
      ((hfk_cont p.1 p.2 3).comp (continuous_apply (3 : Fin 4) : Continuous fun u : Pt4 => u 3)))]
  simp_rw [boxInt4_prod4]
  have h11 : ∫ s in (-B)..B, (1 : ℝ) * 1 * Real.exp (-3 * s ^ 2) = M0 := by
    dsimp only [M0]; congr 1; funext s; ring
  have hs1 : ∫ s in (-B)..B, s ^ 2 * 1 * Real.exp (-3 * s ^ 2) = M2 := by
    dsimp only [M2]; congr 1; funext s; ring
  have h1s : ∫ s in (-B)..B, (1 : ℝ) * s ^ 2 * Real.exp (-3 * s ^ 2) = M2 := by
    dsimp only [M2]; congr 1; funext s; ring
  have hss : ∫ s in (-B)..B, s ^ 2 * s ^ 2 * Real.exp (-3 * s ^ 2) = M4 := by
    dsimp only [M4]; congr 1; funext s; ring
  rw [Fintype.sum_prod_type]
  simp (config := { decide := true }) only [Fin.sum_univ_four, fk, ↓reduceIte]
  rw [h11, hs1, h1s, hss]
  have hcalc : 4 * (M4 * M0 ^ 3) + 12 * (M2 ^ 2 * M0 ^ 2) ≤ (2 / 3 : ℝ) * M0 ^ 4 := by
    have h1 : M4 * M0 ^ 3 ≤ ((1 / 12 : ℝ) * M0) * M0 ^ 3 :=
      mul_le_mul_of_nonneg_right hm4 (pow_nonneg hM0_nn 3)
    have h2 : M2 ^ 2 ≤ ((1 / 6 : ℝ) * M0) ^ 2 := pow_le_pow_left₀ hM2_nn hm2 2
    have h3 : M2 ^ 2 * M0 ^ 2 ≤ ((1 / 6 : ℝ) * M0) ^ 2 * M0 ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (sq_nonneg M0)
    linarith
  linarith

/-- **4D Compact-Cube Gaussian `L³` Gagliardo–Nirenberg Inequality**:
For every continuous `w ≥ 0` on `[-A, A]⁴` (`A > 0`) vanishing on `∂[-A, A]⁴` with continuous
axiswise partial derivatives `dw k`,
`∫_{[-A,A]⁴} w³ ≤ ((6561 * √6) / (65536 * π)) * √(∫_{[-A,A]⁴} w²) * ∫_{[-A,A]⁴} |∇w|²`. -/
theorem gagliardo_nirenberg_L3_4d_compact {A : ℝ} (hA : 0 < A)
    {w : Pt4 → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_bdry : ∀ (k : Fin 4) (y₀ y₁ y₂ : ℝ),
      w (insCoord4 k (-A) y₀ y₁ y₂) = 0 ∧ w (insCoord4 k A y₀ y₁ y₂) = 0)
    {dw : Fin 4 → Pt4 → ℝ} (hdw_cont : ∀ k, Continuous (dw k))
    (hdw_deriv : ∀ (k : Fin 4) (y₀ y₁ y₂ t : ℝ),
      HasDerivAt (fun s => w (insCoord4 k s y₀ y₁ y₂)) (dw k (insCoord4 k t y₀ y₁ y₂)) t) :
    boxInt4 A (fun x => w x ^ 3) ≤
      ((6561 * Real.sqrt 6) / (65536 * Real.pi)) *
        Real.sqrt (boxInt4 A (fun x => w x ^ 2)) *
        boxInt4 A (fun x => ∑ k : Fin 4, dw k x ^ 2) := by
  let Iw3 := boxInt4 A (fun x => w x ^ 3)
  let Iw2 := boxInt4 A (fun x => w x ^ 2)
  let Igrad := boxInt4 A (fun x => ∑ k : Fin 4, dw k x ^ 2)
  have hIw2_nn : 0 ≤ Iw2 := boxInt4_nonneg (le_of_lt hA) fun _ => sq_nonneg _
  have hIgrad_nn : 0 ≤ Igrad :=
    boxInt4_nonneg (le_of_lt hA) fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hIw3_0 : Iw3 = 0
  · change Iw3 ≤ _
    rw [hIw3_0]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hIgrad_nn
  have hIw3_pos : 0 < Iw3 :=
    lt_of_le_of_ne (boxInt4_nonneg (le_of_lt hA) fun x => pow_nonneg (hw_nn x) 3) (Ne.symm hIw3_0)
  let M0 (B : ℝ) : ℝ := ∫ s in (-B)..B, Real.exp (-3 * s ^ 2)
  let N0 (B : ℝ) : ℝ := ∫ s in (-B)..B, Real.exp (-(9 / 4 : ℝ) * s ^ 2)
  have hM0_lim : Tendsto M0 atTop (𝓝 (Real.sqrt (Real.pi / 3))) :=
    tendsto_int_gaussian_1d (by norm_num)
  have hN0_lim : Tendsto N0 atTop (𝓝 (Real.sqrt (Real.pi / (9 / 4 : ℝ)))) :=
    tendsto_int_gaussian_1d (by norm_num)
  -- Step 1: Finite-`B` inequality by passing `δ_m = (m + 1)⁻¹ → 0`:
  have hfinB : ∀ {B : ℝ}, 0 < B →
      16 * (Iw3 / M0 B ^ 4) * N0 B ^ 8 ≤
        (81 / 16 : ℝ) * Real.sqrt Iw2 * Real.sqrt ((2 / 3 : ℝ) * M0 B ^ 4) * Igrad := by
    intro B hB
    have hM0_pos : 0 < M0 B := by
      dsimp only [M0]; rw [← targetCDF_top_eq hB]
      exact targetCDF_top_pos hB (continuous_σGauss 0) (σGauss_pos 0)
    have hN0_pos : 0 < N0 B := by
      dsimp only [N0]; rw [← targetCDF_top_eq hB]
      exact targetCDF_top_pos hB
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
        (fun _ => Real.exp_pos _)
    have hIg3_eq : (∏ k : Fin 4, ∫ s in (-B)..B, σGauss k s) = M0 B ^ 4 := by
      simp only [Fin.prod_univ_four, σGauss]; dsimp only [M0]; ring
    have hstep_m : ∀ m : ℕ,
        4 * ((boxInt4 A (fun x => (w x + ((m : ℝ) + 1)⁻¹) ^ 3)) / M0 B ^ 4) ^ (3 / 4 : ℝ) *
          N0 B ^ 4 ≤
        64 * A ^ 3 * B * (((m : ℝ) + 1)⁻¹) ^ (9 / 4 : ℝ) +
          (9 / 4 : ℝ) *
            Real.sqrt (Real.sqrt (boxInt4 A (fun x => (w x + ((m : ℝ) + 1)⁻¹) ^ 2)) *
              Real.sqrt (((boxInt4 A (fun x => (w x + ((m : ℝ) + 1)⁻¹) ^ 3)) / M0 B ^ 4) *
                ((2 / 3 : ℝ) * M0 B ^ 4))) *
            Real.sqrt Igrad := by
      intro m
      let δ : ℝ := ((m : ℝ) + 1)⁻¹
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      let u (x : Pt4) : ℝ := w x + δ
      have hu_cont : Continuous u := hw_cont.add continuous_const
      have hu_pos : ∀ x, 0 < u x := fun x => add_pos_of_nonneg_of_pos (hw_nn x) hδ_pos
      let P (x : Pt4) : ℝ := u x ^ 3
      have hP_cont : Continuous P := hu_cont.pow 3
      have hP_pos : ∀ x, 0 < P x := fun x => pow_pos (hu_pos x) 3
      let Iu3 := boxInt4 A P
      have hIu3_pos : 0 < Iu3 := boxInt4_pos_of_pos hA hP_cont hP_pos
      let U := knotheU4D A hB continuous_σGauss σGauss_pos P
      have hU_cont : Continuous U :=
        continuous_knotheU4D hA hB continuous_σGauss σGauss_pos hP_cont hP_pos
      let dU := knotheUDiagDeriv A hB continuous_σGauss σGauss_pos P
      let r : ℝ := (Iu3 / M0 B ^ 4) ^ (1 / 4 : ℝ)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hIu3_pos (pow_pos hM0_pos 4)) _
      have hr4 : r ^ 4 = Iu3 / M0 B ^ 4 := by
        dsimp only [r]
        rw [← Real.rpow_natCast,
            ← Real.rpow_mul (le_of_lt (div_pos hIu3_pos (pow_pos hM0_pos 4)))]
        norm_num
      let Φ94 (z : Pt4) : ℝ := Real.exp ((3 / 4 : ℝ) * ∑ k : Fin 4, (z k) ^ 2)
      have hΦ94_cont : Continuous Φ94 :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ =>
          (continuous_apply k : Continuous fun z : Pt4 => z k).pow 2))
      have hamgm_pt : ∀ x : Pt4,
          4 * r⁻¹ * (Φ94 (U x) * P x) ≤
            ∑ k : Fin 4, u x ^ (9 / 4 : ℝ) * (1 * dU k x) := by
        intro x
        have hd_nn : ∀ k, 0 ≤ dU k x := fun k =>
          le_of_lt (knotheUDiagDeriv_pos hA hB continuous_σGauss σGauss_pos hP_cont hP_pos k x)
        have ham := am_gm_four_rpow (hd_nn 0) (hd_nn 1) (hd_nn 2) (hd_nn 3)
        have hprod4 : dU 0 x * dU 1 x * dU 2 x * dU 3 x =
            (r⁻¹ * u x ^ (3 / 4 : ℝ) * Φ94 (U x)) ^ 4 := by
          have hpU := knotheUDiagDeriv_prod_eq hA hB continuous_σGauss σGauss_pos hP_cont hP_pos x
          simp only [Fin.prod_univ_four] at hpU
          change dU 0 x * dU 1 x * dU 2 x * dU 3 x = _ at hpU
          rw [hpU]
          have hM4 : (∫ u_1 in (-B)..B, σGauss 0 u_1) * (∫ u_1 in (-B)..B, σGauss 1 u_1) *
              (∫ u_1 in (-B)..B, σGauss 2 u_1) * (∫ u_1 in (-B)..B, σGauss 3 u_1) = M0 B ^ 4 := by
            dsimp only [σGauss, M0]; ring
          rw [hM4]
          have hinv_r4 : M0 B ^ 4 / Iu3 = (r⁻¹) ^ 4 := by rw [inv_pow, hr4, inv_div]
          have hexp4 : Φ94 (U x) ^ 4 =
              (σGauss 0 (U x 0) * σGauss 1 (U x 1) * σGauss 2 (U x 2) * σGauss 3 (U x 3))⁻¹ := by
            dsimp only [Φ94, σGauss]
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]
            congr 1; simp only [Fin.sum_univ_four]; push_cast; ring
          have hu34 : (u x ^ (3 / 4 : ℝ)) ^ 4 = P x := by
            dsimp only [P]
            rw [← Real.rpow_natCast (u x ^ (3 / 4 : ℝ)) 4,
                ← Real.rpow_mul (le_of_lt (hu_pos x)),
                show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast]
          calc (M0 B ^ 4 / Iu3) *
                (P x / (σGauss 0 (U x 0) * σGauss 1 (U x 1) * σGauss 2 (U x 2) * σGauss 3 (U x 3)))
              = (r⁻¹) ^ 4 * (u x ^ (3 / 4 : ℝ)) ^ 4 * Φ94 (U x) ^ 4 := by
                  rw [hinv_r4, hu34, hexp4, div_eq_mul_inv]; ring
            _ = (r⁻¹ * u x ^ (3 / 4 : ℝ) * Φ94 (U x)) ^ 4 := by ring
        have hbase_nn : 0 ≤ r⁻¹ * u x ^ (3 / 4 : ℝ) * Φ94 (U x) :=
          mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hr_pos))
            (Real.rpow_nonneg (le_of_lt (hu_pos x)) _)) (le_of_lt (Real.exp_pos _))
        rw [hprod4, ← Real.rpow_natCast (r⁻¹ * u x ^ (3 / 4 : ℝ) * Φ94 (U x)) 4,
            ← Real.rpow_mul hbase_nn, show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at ham
        have hmul := mul_le_mul_of_nonneg_left ham (Real.rpow_nonneg (le_of_lt (hu_pos x)) (9 / 4))
        have hu_merge : u x ^ (9 / 4 : ℝ) * u x ^ (3 / 4 : ℝ) = P x := by
          dsimp only [P]
          rw [← Real.rpow_add (hu_pos x),
              show (9 / 4 : ℝ) + 3 / 4 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        simp only [Fin.sum_univ_four, one_mul]
        calc 4 * r⁻¹ * (Φ94 (U x) * P x)
            = u x ^ (9 / 4 : ℝ) * (4 * (r⁻¹ * u x ^ (3 / 4 : ℝ) * Φ94 (U x))) := by
                rw [← hu_merge]; ring
          _ ≤ u x ^ (9 / 4 : ℝ) * (dU 0 x + dU 1 x + dU 2 x + dU 3 x) := hmul
          _ = _ := by ring
      -- LHS integral via 4D pushforward:
      have hlhs_eq : boxInt4 A (fun x => 4 * r⁻¹ * (Φ94 (U x) * P x)) =
          4 * (Iu3 / M0 B ^ 4) ^ (3 / 4 : ℝ) * N0 B ^ 4 := by
        rw [boxInt4_const_mul,
            boxInt4_knotheU4D_pushforward hA hB continuous_σGauss σGauss_pos hP_cont hP_pos hΦ94_cont,
            hIg3_eq]
        have hN4 : boxInt4 B (fun z => Φ94 z * ∏ k : Fin 4, σGauss k (z k)) = N0 B ^ 4 := by
          have hfun : (fun z : Pt4 => Φ94 z * ∏ k : Fin 4, σGauss k (z k)) =
              fun z : Pt4 =>
                Real.exp (-(9 / 4 : ℝ) * (z 0) ^ 2) *
                Real.exp (-(9 / 4 : ℝ) * (z 1) ^ 2) *
                Real.exp (-(9 / 4 : ℝ) * (z 2) ^ 2) *
                Real.exp (-(9 / 4 : ℝ) * (z 3) ^ 2) := by
            funext z; dsimp only [Φ94, σGauss]
            simp only [Fin.sum_univ_four, Fin.prod_univ_four]
            simp_rw [← Real.exp_add]
            congr 1; ring
          rw [hfun, boxInt4_prod4 B
            (fun s => Real.exp (-(9 / 4 : ℝ) * s ^ 2))
            (fun s => Real.exp (-(9 / 4 : ℝ) * s ^ 2))
            (fun s => Real.exp (-(9 / 4 : ℝ) * s ^ 2))
            (fun s => Real.exp (-(9 / 4 : ℝ) * s ^ 2))]
          dsimp only [N0]; ring
        rw [hN4]
        have hr3 : r⁻¹ * (Iu3 / M0 B ^ 4) = (Iu3 / M0 B ^ 4) ^ (3 / 4 : ℝ) := by
          have hr34 : r ^ 3 = (Iu3 / M0 B ^ 4) ^ (3 / 4 : ℝ) := by
            dsimp only [r]
            rw [← Real.rpow_natCast,
                ← Real.rpow_mul (le_of_lt (div_pos hIu3_pos (pow_pos hM0_pos 4)))]
            norm_num
          rw [← hr34, ← hr4]
          field_simp [ne_of_gt hr_pos]
        change 4 * r⁻¹ * ((Iu3 / M0 B ^ 4) * N0 B ^ 4) = _
        calc 4 * r⁻¹ * ((Iu3 / M0 B ^ 4) * N0 B ^ 4)
            = 4 * (r⁻¹ * (Iu3 / M0 B ^ 4)) * N0 B ^ 4 := by ring
          _ = 4 * (Iu3 / M0 B ^ 4) ^ (3 / 4 : ℝ) * N0 B ^ 4 := by rw [hr3]
      -- Axiswise IBP on `V(x) = u(x)^{9/4}` (`R ≡ 1`, `M_B = B`):
      have hk_ibp : ∀ k : Fin 4,
          boxInt4 A (fun x => u x ^ (9 / 4 : ℝ) * ((1 : ℝ) * dU k x)) ≤
            16 * A ^ 3 * B * δ ^ (9 / 4 : ℝ) +
              boxInt4 A (fun x => -(((9 / 4 : ℝ) * u x ^ (5 / 4 : ℝ) * dw k x) * ((1 : ℝ) * U x k))) := by
        intro k
        refine boxInt4_ibp_scaled_coord hA (Real.rpow_nonneg (le_of_lt hδ_pos) _) k
          (Continuous.rpow_const hu_cont fun x => Or.inl (ne_of_gt (hu_pos x)))
          ((continuous_const.mul (Continuous.rpow_const hu_cont fun x => Or.inl (ne_of_gt (hu_pos x)))).mul
            (hdw_cont k))
          continuous_const
          (continuous_knotheUCoord hA hB continuous_σGauss σGauss_pos hP_cont hP_pos k)
          (continuous_knotheUDiagDeriv hA hB continuous_σGauss σGauss_pos hP_cont hP_pos k)
          (fun y₀ y₁ y₂ => by
            rcases hw_bdry k y₀ y₁ y₂ with ⟨hm, hp⟩
            dsimp only [u]; rw [hm, hp, zero_add]; exact ⟨rfl, rfl⟩)
          (fun _ _ _ _ _ => rfl)
          (fun y₀ y₁ y₂ _ _ _ => by
            have hAm : -A ∈ Icc (-A) A := ⟨le_rfl, by linarith⟩
            have hAp : A ∈ Icc (-A) A := ⟨by linarith, le_rfl⟩
            simp only [one_mul]
            constructor
            · refine abs_le.mpr (knotheUCoord_mem_Icc hA hB continuous_σGauss σGauss_pos hP_cont hP_pos k ?_)
              fin_cases k <;> exact hAm
            · refine abs_le.mpr (knotheUCoord_mem_Icc hA hB continuous_σGauss σGauss_pos hP_cont hP_pos k ?_)
              fin_cases k <;> exact hAp)
          (fun y₀ y₁ y₂ t => by
            have hd := ((hdw_deriv k y₀ y₁ y₂ t).add_const δ).rpow_const
              (p := (9 / 4 : ℝ)) (Or.inl (ne_of_gt (hu_pos _)))
            refine hd.congr_deriv ?_
            dsimp only [u]; norm_num; ring)
          (fun y₀ y₁ y₂ t ht =>
            hasDerivAt_knotheUCoord_axis hA hB continuous_σGauss σGauss_pos hP_cont hP_pos k y₀ y₁ y₂ ht)
      have hV_cont : Continuous (fun x : Pt4 => u x ^ (9 / 4 : ℝ)) :=
        Continuous.rpow_const hu_cont fun x => Or.inl (ne_of_gt (hu_pos x))
      have hmono := boxInt4_mono (le_of_lt hA)
        (F := fun x => 4 * r⁻¹ * (Φ94 (U x) * P x))
        (G := fun x => ∑ k : Fin 4, u x ^ (9 / 4 : ℝ) * ((1 : ℝ) * dU k x))
        (continuous_const.mul ((hΦ94_cont.comp hU_cont).mul hP_cont))
        (continuous_finsetSum Finset.univ fun k _ =>
          hV_cont.mul (continuous_const.mul
            (continuous_knotheUDiagDeriv hA hB continuous_σGauss σGauss_pos hP_cont hP_pos k)))
        hamgm_pt
      rw [hlhs_eq, boxInt4_finset_sum Finset.univ
        (F := fun k x => u x ^ (9 / 4 : ℝ) * ((1 : ℝ) * dU k x))
        (fun k _ => hV_cont.mul (continuous_const.mul
          (continuous_knotheUDiagDeriv hA hB continuous_σGauss σGauss_pos hP_cont hP_pos k)))] at hmono
      have hsum_ibp : (∑ k : Fin 4, boxInt4 A (fun x => u x ^ (9 / 4 : ℝ) * ((1 : ℝ) * dU k x))) ≤
          64 * A ^ 3 * B * δ ^ (9 / 4 : ℝ) +
            (9 / 4 : ℝ) * ∑ k : Fin 4, boxInt4 A (fun x => -((u x ^ (5 / 4 : ℝ) * U x k) * dw k x)) := by
        calc (∑ k : Fin 4, boxInt4 A (fun x => u x ^ (9 / 4 : ℝ) * ((1 : ℝ) * dU k x)))
            ≤ ∑ k : Fin 4, (16 * A ^ 3 * B * δ ^ (9 / 4 : ℝ) +
                boxInt4 A (fun x => -(((9 / 4 : ℝ) * u x ^ (5 / 4 : ℝ) * dw k x) * ((1 : ℝ) * U x k)))) :=
              Finset.sum_le_sum fun k _ => hk_ibp k
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, Finset.mul_sum]
              congr 1
              · simp [nsmul_eq_mul]; ring
              · refine Finset.sum_congr rfl fun k _ => ?_
                rw [← boxInt4_const_mul]; congr 1; funext x; ring
      have hu54_cont : Continuous (fun x : Pt4 => u x ^ (5 / 4 : ℝ)) :=
        Continuous.rpow_const hu_cont fun x => Or.inl (ne_of_gt (hu_pos x))
      have hcs4 := boxInt4_vec4_cauchy_schwarz (le_of_lt hA)
        (F := fun k x => u x ^ (5 / 4 : ℝ) * U x k)
        (G := dw)
        (fun k => hu54_cont.mul
          (continuous_knotheUCoord hA hB continuous_σGauss σGauss_pos hP_cont hP_pos k))
        hdw_cont
      -- Bound `boxInt4 A (∑_k (u^{5/4} U_k)²)` via Cauchy-Schwarz on `u` and `u^{3/2} |U|²`:
      have hu52_le :
          boxInt4 A (fun x => ∑ k : Fin 4, (u x ^ (5 / 4 : ℝ) * U x k) ^ 2) ≤
            Real.sqrt (boxInt4 A (fun x => u x ^ 2)) *
              Real.sqrt ((Iu3 / M0 B ^ 4) * ((2 / 3 : ℝ) * M0 B ^ 4)) := by
        have hrew : (fun x : Pt4 => ∑ k : Fin 4, (u x ^ (5 / 4 : ℝ) * U x k) ^ 2) =
            fun x : Pt4 => u x * (u x ^ (3 / 2 : ℝ) * ∑ k : Fin 4, (U x k) ^ 2) := by
          funext x
          have hp : (u x ^ (5 / 4 : ℝ)) ^ 2 = u x * u x ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast (u x ^ (5 / 4 : ℝ)) 2,
                ← Real.rpow_mul (le_of_lt (hu_pos x)),
                ← Real.rpow_one_add' (le_of_lt (hu_pos x)) (by norm_num)]
            norm_num
          simp_rw [mul_pow, hp, ← Finset.mul_sum]; ring
        rw [hrew]
        have hu32_cont : Continuous (fun x : Pt4 => u x ^ (3 / 2 : ℝ)) :=
          Continuous.rpow_const hu_cont fun x => Or.inl (ne_of_gt (hu_pos x))
        have hU2_cont : Continuous (fun x : Pt4 => ∑ k : Fin 4, (U x k) ^ 2) :=
          continuous_finsetSum Finset.univ fun k _ =>
            (continuous_knotheUCoord hA hB continuous_σGauss σGauss_pos hP_cont hP_pos k).pow 2
        have hcs2 := boxInt4_cauchy_schwarz (le_of_lt hA)
          (F := u) (G := fun x => u x ^ (3 / 2 : ℝ) * ∑ k : Fin 4, (U x k) ^ 2)
          hu_cont (hu32_cont.mul hU2_cont)
        have hnn_lhs : 0 ≤ boxInt4 A (fun x => u x * (u x ^ (3 / 2 : ℝ) * ∑ k : Fin 4, (U x k) ^ 2)) :=
          boxInt4_nonneg (le_of_lt hA) fun x =>
            mul_nonneg (le_of_lt (hu_pos x)) (mul_nonneg (Real.rpow_nonneg (le_of_lt (hu_pos x)) _)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        have hsq_g : (fun x : Pt4 => (u x ^ (3 / 2 : ℝ) * ∑ k : Fin 4, (U x k) ^ 2) ^ 2) =
            fun x : Pt4 => ((∑ k : Fin 4, (U x k) ^ 2) ^ 2) * P x := by
          funext x; dsimp only [P]
          have hp : (u x ^ (3 / 2 : ℝ)) ^ 2 = u x ^ 3 := by
            rw [← Real.rpow_natCast (u x ^ (3 / 2 : ℝ)) 2,
                ← Real.rpow_mul (le_of_lt (hu_pos x)),
                show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast]
          rw [mul_pow, hp]; ring
        rw [hsq_g,
            boxInt4_knotheU4D_pushforward hA hB continuous_σGauss σGauss_pos hP_cont hP_pos
              (Φ := fun z => (∑ k : Fin 4, (z k) ^ 2) ^ 2)
              ((continuous_finsetSum Finset.univ fun k _ =>
                (continuous_apply k : Continuous fun z : Pt4 => z k).pow 2).pow 2),
            hIg3_eq] at hcs2
        have hz4_le : (Iu3 / M0 B ^ 4) *
            boxInt4 B (fun z => (∑ k : Fin 4, (z k) ^ 2) ^ 2 * ∏ k : Fin 4, σGauss k (z k)) ≤
            (Iu3 / M0 B ^ 4) * ((2 / 3 : ℝ) * M0 B ^ 4) :=
          mul_le_mul_of_nonneg_left (boxInt4_z4_gaussian_le hB)
            (le_of_lt (div_pos hIu3_pos (pow_pos hM0_pos 4)))
        have hcomb := le_trans hcs2 (mul_le_mul_of_nonneg_left hz4_le
          (boxInt4_nonneg (le_of_lt hA) fun _ => sq_nonneg _))
        rw [← Real.sqrt_sq hnn_lhs,
            ← Real.sqrt_mul (boxInt4_nonneg (le_of_lt hA) fun _ => sq_nonneg _)]
        exact Real.sqrt_le_sqrt hcomb
      have hcs_tot : (∑ k : Fin 4, boxInt4 A (fun x => -((u x ^ (5 / 4 : ℝ) * U x k) * dw k x))) ≤
          Real.sqrt (Real.sqrt (boxInt4 A (fun x => u x ^ 2)) *
            Real.sqrt ((Iu3 / M0 B ^ 4) * ((2 / 3 : ℝ) * M0 B ^ 4))) *
          Real.sqrt Igrad :=
        le_trans hcs4 (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hu52_le) (Real.sqrt_nonneg _))
      linarith
    -- Pass `m → ∞` at fixed `B`:
    have ht_w3 := tendsto_boxInt4_pow_shift hA hw_cont hw_nn 3 (by norm_num)
    have ht_w2 := tendsto_boxInt4_pow_shift hA hw_cont hw_nn 2 (by norm_num)
    have hM4_pos : 0 < M0 B ^ 4 := pow_pos hM0_pos 4
    have hlim_lhs : Tendsto
        (fun m : ℕ =>
          4 * ((boxInt4 A (fun x => (w x + ((m : ℝ) + 1)⁻¹) ^ 3)) / M0 B ^ 4) ^ (3 / 4 : ℝ) *
            N0 B ^ 4)
        atTop (𝓝 (4 * (Iw3 / M0 B ^ 4) ^ (3 / 4 : ℝ) * N0 B ^ 4)) :=
      (((ht_w3.div_const (M0 B ^ 4)).rpow_const
        (Or.inl (ne_of_gt (div_pos hIw3_pos hM4_pos)))).const_mul 4).mul_const (N0 B ^ 4)
    have hlim_rhs : Tendsto
        (fun m : ℕ =>
          64 * A ^ 3 * B * (((m : ℝ) + 1)⁻¹) ^ (9 / 4 : ℝ) +
            (9 / 4 : ℝ) *
              Real.sqrt (Real.sqrt (boxInt4 A (fun x => (w x + ((m : ℝ) + 1)⁻¹) ^ 2)) *
                Real.sqrt (((boxInt4 A (fun x => (w x + ((m : ℝ) + 1)⁻¹) ^ 3)) / M0 B ^ 4) *
                  ((2 / 3 : ℝ) * M0 B ^ 4))) *
              Real.sqrt Igrad)
        atTop
        (𝓝 (0 + (9 / 4 : ℝ) *
          Real.sqrt (Real.sqrt Iw2 * Real.sqrt ((Iw3 / M0 B ^ 4) * ((2 / 3 : ℝ) * M0 B ^ 4))) *
          Real.sqrt Igrad)) := by
      refine Tendsto.add ?_ ?_
      · have hr0 : Tendsto (fun m : ℕ => (((m : ℝ) + 1)⁻¹) ^ (9 / 4 : ℝ)) atTop (𝓝 0) := by
          simpa using tendsto_nat_inv_add_one.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 9 / 4))
        simpa using hr0.const_mul (64 * A ^ 3 * B)
      · have hs1 : Tendsto (fun m : ℕ =>
            Real.sqrt (boxInt4 A (fun x => (w x + ((m : ℝ) + 1)⁻¹) ^ 2)))
            atTop (𝓝 (Real.sqrt Iw2)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp ht_w2
        have hs2 : Tendsto (fun m : ℕ =>
            Real.sqrt (((boxInt4 A (fun x => (w x + ((m : ℝ) + 1)⁻¹) ^ 3)) / M0 B ^ 4) *
              ((2 / 3 : ℝ) * M0 B ^ 4)))
            atTop (𝓝 (Real.sqrt ((Iw3 / M0 B ^ 4) * ((2 / 3 : ℝ) * M0 B ^ 4)))) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp
            ((ht_w3.div_const (M0 B ^ 4)).mul_const ((2 / 3 : ℝ) * M0 B ^ 4))
        exact (((Real.continuous_sqrt.continuousAt.tendsto.comp (hs1.mul hs2)).const_mul (9 / 4 : ℝ)).mul_const
          (Real.sqrt Igrad))
    have hle_B0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hstep_m)
    rw [zero_add] at hle_B0
    -- Square both sides and cancel `√(Iw3 / M0 B ^ 4) > 0`:
    have hq_pos : 0 < Iw3 / M0 B ^ 4 := div_pos hIw3_pos hM4_pos
    have hsq_B := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hq_pos) _))
        (pow_nonneg (le_of_lt hN0_pos) 4))
      hle_B0 2
    have hlhs_sq : (4 * (Iw3 / M0 B ^ 4) ^ (3 / 4 : ℝ) * N0 B ^ 4) ^ 2 =
        Real.sqrt (Iw3 / M0 B ^ 4) * (16 * (Iw3 / M0 B ^ 4) * N0 B ^ 8) := by
      have hrp : ((Iw3 / M0 B ^ 4) ^ (3 / 4 : ℝ)) ^ 2 =
          Real.sqrt (Iw3 / M0 B ^ 4) * (Iw3 / M0 B ^ 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq_pos)]
        conv_rhs => rw [← Real.rpow_add_one (ne_of_gt hq_pos)]
        norm_num
      calc (4 * (Iw3 / M0 B ^ 4) ^ (3 / 4 : ℝ) * N0 B ^ 4) ^ 2
          = 16 * ((Iw3 / M0 B ^ 4) ^ (3 / 4 : ℝ)) ^ 2 * N0 B ^ 8 := by ring
        _ = Real.sqrt (Iw3 / M0 B ^ 4) * (16 * (Iw3 / M0 B ^ 4) * N0 B ^ 8) := by rw [hrp]; ring
    have hrhs_sq : ((9 / 4 : ℝ) *
          Real.sqrt (Real.sqrt Iw2 * Real.sqrt ((Iw3 / M0 B ^ 4) * ((2 / 3 : ℝ) * M0 B ^ 4))) *
          Real.sqrt Igrad) ^ 2 =
        Real.sqrt (Iw3 / M0 B ^ 4) *
          ((81 / 16 : ℝ) * Real.sqrt Iw2 * Real.sqrt ((2 / 3 : ℝ) * M0 B ^ 4) * Igrad) := by
      have h1 : ((9 / 4 : ℝ) *
            Real.sqrt (Real.sqrt Iw2 * Real.sqrt ((Iw3 / M0 B ^ 4) * ((2 / 3 : ℝ) * M0 B ^ 4))) *
            Real.sqrt Igrad) ^ 2 =
          (81 / 16 : ℝ) *
            Real.sqrt (Real.sqrt Iw2 * Real.sqrt ((Iw3 / M0 B ^ 4) * ((2 / 3 : ℝ) * M0 B ^ 4))) ^ 2 *
            Real.sqrt Igrad ^ 2 := by ring
      rw [h1,
          Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
          Real.sq_sqrt hIgrad_nn,
          Real.sqrt_mul (le_of_lt hq_pos)]
      ring
    rw [hlhs_sq, hrhs_sq] at hsq_B
    exact le_of_mul_le_mul_left hsq_B (Real.sqrt_pos.mpr hq_pos)
  -- Step 2: Pass `B → ∞`:
  have hM_lim4 : Tendsto (fun B : ℝ => M0 B ^ 4) atTop (𝓝 (Real.pi ^ 2 / 9)) := by
    have h4 : (Real.sqrt (Real.pi / 3)) ^ 4 = Real.pi ^ 2 / 9 := by
      have h2 : Real.sqrt (Real.pi / 3) ^ 2 = Real.pi / 3 := Real.sq_sqrt (by positivity)
      calc Real.sqrt (Real.pi / 3) ^ 4 = (Real.sqrt (Real.pi / 3) ^ 2) ^ 2 := by ring
        _ = Real.pi ^ 2 / 9 := by rw [h2]; ring
    rw [← h4]; exact hM0_lim.pow 4
  have hN_lim8 : Tendsto (fun B : ℝ => N0 B ^ 8) atTop (𝓝 (256 * Real.pi ^ 4 / 6561)) := by
    have h8 : (Real.sqrt (Real.pi / (9 / 4 : ℝ))) ^ 8 = 256 * Real.pi ^ 4 / 6561 := by
      have h2 : Real.sqrt (Real.pi / (9 / 4 : ℝ)) ^ 2 = 4 * Real.pi / 9 := by
        rw [Real.sq_sqrt (by positivity)]; ring
      calc Real.sqrt (Real.pi / (9 / 4 : ℝ)) ^ 8
          = (Real.sqrt (Real.pi / (9 / 4 : ℝ)) ^ 2) ^ 4 := by ring
        _ = 256 * Real.pi ^ 4 / 6561 := by rw [h2]; ring
    rw [← h8]; exact hN0_lim.pow 8
  have hpi29_ne : Real.pi ^ 2 / 9 ≠ 0 := ne_of_gt (by positivity)
  have hB_lhs : Tendsto (fun B : ℝ => 16 * (Iw3 / M0 B ^ 4) * N0 B ^ 8) atTop
      (𝓝 (16 * (Iw3 / (Real.pi ^ 2 / 9)) * (256 * Real.pi ^ 4 / 6561))) :=
    (((tendsto_const_nhds.div hM_lim4 hpi29_ne).const_mul 16).mul hN_lim8)
  have hB_rhs : Tendsto
      (fun B : ℝ => (81 / 16 : ℝ) * Real.sqrt Iw2 * Real.sqrt ((2 / 3 : ℝ) * M0 B ^ 4) * Igrad)
      atTop
      (𝓝 ((81 / 16 : ℝ) * Real.sqrt Iw2 * Real.sqrt ((2 / 3 : ℝ) * (Real.pi ^ 2 / 9)) * Igrad)) :=
    (((Real.continuous_sqrt.continuousAt.tendsto.comp
      (hM_lim4.const_mul (2 / 3 : ℝ))).const_mul ((81 / 16 : ℝ) * Real.sqrt Iw2)).mul_const Igrad)
  have hfinal := le_of_tendsto_of_tendsto hB_lhs hB_rhs (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    exact hfinB hB)
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsqrt_simp : Real.sqrt ((2 / 3 : ℝ) * (Real.pi ^ 2 / 9)) =
      (Real.sqrt 6 / 9) * Real.pi := by
    have hrew : (2 / 3 : ℝ) * (Real.pi ^ 2 / 9) = ((Real.pi / 9) ^ 2) * 6 := by ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  rw [hsqrt_simp] at hfinal
  have hrew_l : 16 * (Iw3 / (Real.pi ^ 2 / 9)) * (256 * Real.pi ^ 4 / 6561) =
      (4096 * Real.pi ^ 2 / 729) * Iw3 := by
    field_simp [hpi_ne]; ring
  have hrew_r : (81 / 16 : ℝ) * Real.sqrt Iw2 * ((Real.sqrt 6 / 9) * Real.pi) * Igrad =
      (4096 * Real.pi ^ 2 / 729) *
        (((6561 * Real.sqrt 6) / (65536 * Real.pi)) * Real.sqrt Iw2 * Igrad) := by
    field_simp [hpi_ne]; ring
  rw [hrew_l, hrew_r] at hfinal
  exact le_of_mul_le_mul_left hfinal (by positivity)

end TruthMines.Results.YangMills4DStationaryGap
