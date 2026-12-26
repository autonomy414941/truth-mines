module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ShiftTransport

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### Shared Stage-2 / Stage-5b Transverse Shear Algebra and Chain Steps D1 & D2 -/

private lemma pderiv4_ne_zero_u_pow_mul_general (k : ℕ) {G : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) {z : Vec4} (hz0 : z 0 = 0)
    {m : Fin 4} (hm : m ≠ 0) {t : ℝ} (ht : z + t • basisVec4 0 ∈ U) :
    pderiv4 m (fun u : Vec4 => (u 0 : ℝ) ^ k * G u) (z + t • basisVec4 0) =
      t ^ k * pderiv4 m G (z + t • basisVec4 0) := by
  have hdG : DifferentiableAt ℝ G (z + t • basisVec4 0) :=
    (hG.contDiffAt (hU.mem_nhds ht)).differentiableAt one_ne_zero
  have hdu : DifferentiableAt ℝ (fun u : Vec4 => (u 0 : ℝ) ^ k) (z + t • basisVec4 0) :=
    (coordCLM4 0).differentiableAt.pow k
  have hpu : pderiv4 m (fun u : Vec4 => (u 0 : ℝ) ^ k) (z + t • basisVec4 0) = 0 := by
    refine pderiv4_eq_of_hasDerivAt hdu ?_
    have hbm0 : basisVec4 m 0 = 0 := by
      fin_cases m <;> (try contradiction) <;> simp [basisVec4_apply]
    have hconst : (fun s : ℝ => (((z + t • basisVec4 0) + s • basisVec4 m) 0 : ℝ) ^ k) =
        fun _ => t ^ k := by
      ext s; simp [hz0, hbm0, basisVec4_apply]
    rw [hconst]; exact hasDerivAt_const 0 (t ^ k)
  rw [pderiv4_mul hdu hdG m, hpu]
  simp [hz0, basisVec4_apply]

/-- Closed-form Christoffel shift tensor on `{u = 0}` produced by shifting `γ_{AB}` by `u m_{AB}`
(at order `u⁰` in `Γ`) or by `(1/2) u² m_{AB}` (at order `u¹` in `∂_u Γ`). -/
private def stage2DeltaGamma4 (J : DoubleNullJetData4) (m22 m23 m33 : Vec4 → ℝ)
    (w : Vec4) (σ a b : Fin 4) : ℝ :=
  let Δ₀ := J.g22 w * J.g33 w - (J.g23 w) ^ 2
  if σ = 1 ∧ a = 2 ∧ b = 2 then m22 w / (4 * (J.Ω₀ w) ^ 2)
  else if σ = 1 ∧ ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) then m23 w / (4 * (J.Ω₀ w) ^ 2)
  else if σ = 1 ∧ a = 3 ∧ b = 3 then m33 w / (4 * (J.Ω₀ w) ^ 2)
  else if σ = 2 ∧ ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) then
    (J.g33 w * m22 w - J.g23 w * m23 w) / (2 * Δ₀)
  else if σ = 2 ∧ ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) then
    (J.g33 w * m23 w - J.g23 w * m33 w) / (2 * Δ₀)
  else if σ = 3 ∧ ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) then
    (-J.g23 w * m22 w + J.g22 w * m23 w) / (2 * Δ₀)
  else if σ = 3 ∧ ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) then
    (-J.g23 w * m23 w + J.g22 w * m33 w) / (2 * Δ₀)
  else 0

/-- Linear first-order `v`-transport operator governing both Stage-2 incoming shear `k_{AB}` in
`Ric_{AB}(0)` and Stage-5b second-order transverse metric `h_{AB}` in `∂_u Ric_{AB}(0)`. -/
def stage2RicOp (J : DoubleNullJetData4) (m22 m23 m33 : Vec4 → ℝ)
    (z : Vec4) (μ ν : Fin 4) : ℝ :=
  let Δ₀ := J.g22 z * J.g33 z - (J.g23 z) ^ 2
  if μ = 2 ∧ ν = 2 then
    (4 * Δ₀ * pderiv4 1 m22 z +
      J.g22 z * m22 z * pderiv4 1 J.g33 z -
      4 * J.g22 z * m23 z * pderiv4 1 J.g23 z +
      J.g22 z * m33 z * pderiv4 1 J.g22 z +
      2 * J.g23 z * m22 z * pderiv4 1 J.g23 z +
      2 * J.g23 z * m23 z * pderiv4 1 J.g22 z -
      2 * J.g33 z * m22 z * pderiv4 1 J.g22 z) / (8 * Δ₀ * (J.Ω₀ z) ^ 2)
  else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then
    (4 * Δ₀ * pderiv4 1 m23 z -
      J.g22 z * m23 z * pderiv4 1 J.g33 z -
      J.g22 z * m33 z * pderiv4 1 J.g23 z +
      2 * J.g23 z * m22 z * pderiv4 1 J.g33 z +
      2 * J.g23 z * m33 z * pderiv4 1 J.g22 z -
      J.g33 z * m22 z * pderiv4 1 J.g23 z -
      J.g33 z * m23 z * pderiv4 1 J.g22 z) / (8 * Δ₀ * (J.Ω₀ z) ^ 2)
  else if μ = 3 ∧ ν = 3 then
    (4 * Δ₀ * pderiv4 1 m33 z -
      2 * J.g22 z * m33 z * pderiv4 1 J.g33 z +
      2 * J.g23 z * m23 z * pderiv4 1 J.g33 z +
      2 * J.g23 z * m33 z * pderiv4 1 J.g23 z +
      J.g33 z * m22 z * pderiv4 1 J.g33 z -
      4 * J.g33 z * m23 z * pderiv4 1 J.g23 z +
      J.g33 z * m33 z * pderiv4 1 J.g22 z) / (8 * Δ₀ * (J.Ω₀ z) ^ 2)
  else 0
private lemma stage2DeltaGamma4_ricci_algebra {J : DoubleNullJetData4}
    {m22 m23 m33 : Vec4 → ℝ} {z : Vec4}
    (hΩ_d : DifferentiableAt ℝ J.Ω₀ z)
    (hm22_d : DifferentiableAt ℝ m22 z)
    (hm23_d : DifferentiableAt ℝ m23 z)
    (hm33_d : DifferentiableAt ℝ m33 z)
    (hΩ_ne : J.Ω₀ z ≠ 0)
    (hdet_ne : J.g22 z * J.g33 z - (J.g23 z) ^ 2 ≠ 0)
    {Γ_bg : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hΓ_bg : ∀ {σ a b : Fin 4},
      ((σ = 0 ∧ a ≠ 0 ∧ b ≠ 0) ∨
       (σ = 0 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) ∨
       (σ = 1 ∧ a = 1 ∧ b = 1) ∨
       ((σ = 2 ∨ σ = 3) ∧ a ≠ 0 ∧ b ≠ 0)) →
      Γ_bg σ a b = stage0Gamma4 J z σ a b)
    {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    (if μ = 2 ∧ ν = 2 then pderiv4 1 m22 z / (4 * (J.Ω₀ z) ^ 2)
     else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then pderiv4 1 m23 z / (4 * (J.Ω₀ z) ^ 2)
     else if μ = 3 ∧ ν = 3 then pderiv4 1 m33 z / (4 * (J.Ω₀ z) ^ 2)
     else 0) +
    pderiv4 1 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 ν μ) z +
    pderiv4 2 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 2 ν μ) z +
    pderiv4 3 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 3 ν μ) z -
    (∑ σ : Fin 4, pderiv4 ν (fun w => stage2DeltaGamma4 J m22 m23 m33 w σ σ μ) z) +
    ∑ σ : Fin 4, ∑ lam : Fin 4,
      ((stage2DeltaGamma4 J m22 m23 m33 z σ σ lam * Γ_bg lam ν μ +
          Γ_bg σ σ lam * stage2DeltaGamma4 J m22 m23 m33 z lam ν μ) -
       (stage2DeltaGamma4 J m22 m23 m33 z σ ν lam * Γ_bg lam σ μ +
          Γ_bg σ ν lam * stage2DeltaGamma4 J m22 m23 m33 z lam σ μ)) =
    stage2RicOp J m22 m23 m33 z μ ν := by
  have hp2 : pderiv4 2 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 2 ν μ) z = 0 := by
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w 2 ν μ) = fun _ => 0 := by
      ext w; simp [stage2DeltaGamma4, hμ, hν]
    rw [hfn, pderiv4_const]
  have hp3 : pderiv4 3 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 3 ν μ) z = 0 := by
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w 3 ν μ) = fun _ => 0 := by
      ext w; simp [stage2DeltaGamma4, hμ, hν]
    rw [hfn, pderiv4_const]
  have htr : ∀ σ : Fin 4, pderiv4 ν (fun w => stage2DeltaGamma4 J m22 m23 m33 w σ σ μ) z = 0 := by
    intro σ
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w σ σ μ) = fun _ => 0 := by
      ext w; fin_cases σ <;> simp [stage2DeltaGamma4, hμ]
    rw [hfn, pderiv4_const]
  rw [hp2, hp3, Fin.sum_univ_four, htr 0, htr 1, htr 2, htr 3]
  have hp1_22 : pderiv4 1 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 2 2) z =
      (J.Ω₀ z * pderiv4 1 m22 z - 2 * m22 z * pderiv4 1 J.Ω₀ z) / (4 * (J.Ω₀ z) ^ 3) := by
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 2 2) =
        fun w => m22 w / (4 * (J.Ω₀ w) ^ 2) := by ext w; simp [stage2DeltaGamma4]
    rw [hfn, pderiv4_div_four_sq hm22_d hΩ_d hΩ_ne 1]
  have hp1_23 : pderiv4 1 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 2 3) z =
      (J.Ω₀ z * pderiv4 1 m23 z - 2 * m23 z * pderiv4 1 J.Ω₀ z) / (4 * (J.Ω₀ z) ^ 3) := by
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 2 3) =
        fun w => m23 w / (4 * (J.Ω₀ w) ^ 2) := by ext w; simp [stage2DeltaGamma4]
    rw [hfn, pderiv4_div_four_sq hm23_d hΩ_d hΩ_ne 1]
  have hp1_32 : pderiv4 1 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 3 2) z =
      (J.Ω₀ z * pderiv4 1 m23 z - 2 * m23 z * pderiv4 1 J.Ω₀ z) / (4 * (J.Ω₀ z) ^ 3) := by
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 3 2) =
        fun w => m23 w / (4 * (J.Ω₀ w) ^ 2) := by ext w; simp [stage2DeltaGamma4]
    rw [hfn, pderiv4_div_four_sq hm23_d hΩ_d hΩ_ne 1]
  have hp1_33 : pderiv4 1 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 3 3) z =
      (J.Ω₀ z * pderiv4 1 m33 z - 2 * m33 z * pderiv4 1 J.Ω₀ z) / (4 * (J.Ω₀ z) ^ 3) := by
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 3 3) =
        fun w => m33 w / (4 * (J.Ω₀ w) ^ 2) := by ext w; simp [stage2DeltaGamma4]
    rw [hfn, pderiv4_div_four_sq hm33_d hΩ_d hΩ_ne 1]
  have hp1_1 : ∀ a b : Fin 4, a = 1 ∨ b = 1 →
      pderiv4 1 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 a b) z = 0 := by
    intro a b hab
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 a b) = fun _ => 0 := by
      ext w
      rcases hab with rfl | rfl
      · fin_cases b <;> simp [stage2DeltaGamma4]
      · fin_cases a <;> simp [stage2DeltaGamma4]
    rw [hfn, pderiv4_const]
  -- Pre-rewrite all needed `Γ_bg` entries to `stage0Gamma4`:
  have hdet_ne' : J.g33 z * J.g22 z - (J.g23 z) ^ 2 ≠ 0 := by
    rw [mul_comm (J.g33 z)]; exact hdet_ne
  have hbg_001 : Γ_bg 0 0 1 = stage0Gamma4 J z 0 0 1 := hΓ_bg (by decide)
  have hbg_111 : Γ_bg 1 1 1 = stage0Gamma4 J z 1 1 1 := hΓ_bg (by decide)
  have hbg_0 : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → Γ_bg 0 a b = stage0Gamma4 J z 0 a b :=
    fun a b ha hb => hΓ_bg (Or.inl ⟨rfl, ha, hb⟩)
  have hbg_2 : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → Γ_bg 2 a b = stage0Gamma4 J z 2 a b :=
    fun a b ha hb => hΓ_bg (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, ha, hb⟩)))
  have hbg_3 : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → Γ_bg 3 a b = stage0Gamma4 J z 3 a b :=
    fun a b ha hb => hΓ_bg (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, ha, hb⟩)))
  fin_cases μ <;> fin_cases ν <;> (try contradiction)
  · -- (1, 1)
    simp only [Fin.mk_one]
    rw [hp1_1 1 1 (Or.inl rfl)]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_0 1 1 (by decide) (by decide), hbg_0 2 1 (by decide) (by decide),
      hbg_0 3 1 (by decide) (by decide), hbg_0 1 2 (by decide) (by decide),
      hbg_0 1 3 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  · -- (1, 2)
    simp only [Fin.mk_one, Fin.reduceFinMk]
    rw [hp1_1 2 1 (Or.inr rfl)]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_0 2 1 (by decide) (by decide), hbg_0 3 1 (by decide) (by decide),
      hbg_2 1 1 (by decide) (by decide), hbg_3 1 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  · -- (1, 3)
    simp only [Fin.mk_one, Fin.reduceFinMk]
    rw [hp1_1 3 1 (Or.inr rfl)]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_0 2 1 (by decide) (by decide), hbg_0 3 1 (by decide) (by decide),
      hbg_2 1 1 (by decide) (by decide), hbg_3 1 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  · -- (2, 1)
    simp only [Fin.mk_one, Fin.reduceFinMk]
    rw [hp1_1 1 2 (Or.inl rfl)]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_0 1 2 (by decide) (by decide), hbg_0 1 3 (by decide) (by decide),
      hbg_2 1 1 (by decide) (by decide), hbg_3 1 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  · -- (2, 2)
    simp only [Fin.reduceFinMk]
    rw [hp1_22]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_001, hbg_111,
      hbg_0 2 2 (by decide) (by decide), hbg_0 2 3 (by decide) (by decide),
      hbg_0 3 2 (by decide) (by decide), hbg_0 3 3 (by decide) (by decide),
      hbg_2 2 1 (by decide) (by decide), hbg_3 3 1 (by decide) (by decide),
      hbg_2 1 2 (by decide) (by decide), hbg_3 1 2 (by decide) (by decide),
      hbg_2 3 1 (by decide) (by decide), hbg_3 2 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self, inv_eq_one_div]
    field_simp [hΩ_ne, hdet_ne, hdet_ne']; ring
  · -- (2, 3)
    simp only [Fin.reduceFinMk]
    rw [hp1_32]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_001, hbg_111,
      hbg_0 2 2 (by decide) (by decide), hbg_0 2 3 (by decide) (by decide),
      hbg_0 3 2 (by decide) (by decide), hbg_0 3 3 (by decide) (by decide),
      hbg_2 2 1 (by decide) (by decide), hbg_3 3 1 (by decide) (by decide),
      hbg_2 1 2 (by decide) (by decide), hbg_3 1 2 (by decide) (by decide),
      hbg_2 1 3 (by decide) (by decide), hbg_3 1 3 (by decide) (by decide),
      hbg_2 3 1 (by decide) (by decide), hbg_3 2 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self, inv_eq_one_div]
    field_simp [hΩ_ne, hdet_ne, hdet_ne']; ring
  · -- (3, 1)
    simp only [Fin.mk_one, Fin.reduceFinMk]
    rw [hp1_1 1 3 (Or.inl rfl)]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_0 1 2 (by decide) (by decide), hbg_0 1 3 (by decide) (by decide),
      hbg_2 1 1 (by decide) (by decide), hbg_3 1 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  · -- (3, 2)
    simp only [Fin.reduceFinMk]
    rw [hp1_23]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_001, hbg_111,
      hbg_0 2 2 (by decide) (by decide), hbg_0 2 3 (by decide) (by decide),
      hbg_0 3 2 (by decide) (by decide), hbg_0 3 3 (by decide) (by decide),
      hbg_2 2 1 (by decide) (by decide), hbg_3 3 1 (by decide) (by decide),
      hbg_2 1 2 (by decide) (by decide), hbg_3 1 2 (by decide) (by decide),
      hbg_2 1 3 (by decide) (by decide), hbg_3 1 3 (by decide) (by decide),
      hbg_2 3 1 (by decide) (by decide), hbg_3 2 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self, inv_eq_one_div]
    field_simp [hΩ_ne, hdet_ne, hdet_ne']; ring
  · -- (3, 3)
    simp only [Fin.reduceFinMk]
    rw [hp1_33]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_001, hbg_111,
      hbg_0 2 2 (by decide) (by decide), hbg_0 2 3 (by decide) (by decide),
      hbg_0 3 2 (by decide) (by decide), hbg_0 3 3 (by decide) (by decide),
      hbg_2 2 1 (by decide) (by decide), hbg_3 3 1 (by decide) (by decide),
      hbg_2 1 3 (by decide) (by decide), hbg_3 1 3 (by decide) (by decide),
      hbg_2 3 1 (by decide) (by decide), hbg_3 2 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self, inv_eq_one_div]
    field_simp [hΩ_ne, hdet_ne, hdet_ne']; ring

/-! #### Chain Step D1 (`J.toStage2` vs `J.toStage1`, solving Stage 2 `k1`) -/

private lemma christoffel4_toStage2_sub_toStage1_on_H {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 1 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {w : Vec4} (hw : w ∈ cylH4 v_lo v_hi) (hw0 : w 0 = 0) (σ a b : Fin 4) :
    christoffel4 (jetDoubleNullMetric4 J.toStage2) w σ a b -
      christoffel4 (jetDoubleNullMetric4 J.toStage1) w σ a b =
      stage2DeltaGamma4 J J.k22 J.k23 J.k33 w σ a b := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage2 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage1
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage2).inter (isOpen_jetDoubleNullDomain4 hJ.toStage1)
  have hw_U : w ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22_pos w hw) (hdet0_pos w hw),
     mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22_pos w hw) (hdet0_pos w hw)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hu => hu.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage2
  let h₂ := jetDoubleNullMetric4 J.toStage1
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₁ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage2 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₂ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage1 p q).mono hU_sub
  have h0_eq : ∀ u ∈ U, u 0 = 0 → h₁ u = h₂ u := by
    intro u _ hu0
    dsimp only [h₁, h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage2 hu0, jetDoubleNullMetric4_at_zero J.toStage1 hu0]
    rfl
  have hsub := christoffel4_sub_on_H_of_jet0_eq hU_open hc₁ hc₂ h0_eq hw_U hw0 σ a b
  dsimp only at hsub
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hpw : projH4 w = w := projH4_eq_self hw0
  have hd0_22 : pderiv4 0 (fun u => h₁ u 2 2 - h₂ u 2 2) w = J.k22 w := by
    have hfn : (fun u => h₁ u 2 2 - h₂ u 2 2) = fun u => (u 0 : ℝ) * J.k22 (projH4 u) := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
        DoubleNullJetData4.toStage1, doubleNullMetric4, jetGamma22]
    rw [hfn]
    simpa [hpw] using (pderiv4_of_u_mul hopen_cyl (contDiffOn_comp_projH4 hJ.hk22) w hw hw0).2 0
  have hd0_23 : pderiv4 0 (fun u => h₁ u 2 3 - h₂ u 2 3) w = J.k23 w := by
    have hfn : (fun u => h₁ u 2 3 - h₂ u 2 3) = fun u => (u 0 : ℝ) * J.k23 (projH4 u) := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
        DoubleNullJetData4.toStage1, doubleNullMetric4, jetGamma23]
    rw [hfn]
    simpa [hpw] using (pderiv4_of_u_mul hopen_cyl (contDiffOn_comp_projH4 hJ.hk23) w hw hw0).2 0
  have hd0_32 : pderiv4 0 (fun u => h₁ u 3 2 - h₂ u 3 2) w = J.k23 w := by
    have hfn : (fun u => h₁ u 3 2 - h₂ u 3 2) = fun u => h₁ u 2 3 - h₂ u 2 3 := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
    rw [hfn, hd0_23]
  have hd0_33 : pderiv4 0 (fun u => h₁ u 3 3 - h₂ u 3 3) w = J.k33 w := by
    have hfn : (fun u => h₁ u 3 3 - h₂ u 3 3) = fun u => (u 0 : ℝ) * J.k33 (projH4 u) := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
        DoubleNullJetData4.toStage1, doubleNullMetric4, jetGamma33]
    rw [hfn]
    simpa [hpw] using (pderiv4_of_u_mul hopen_cyl (contDiffOn_comp_projH4 hJ.hk33) w hw hw0).2 0
  have hd0_11 : pderiv4 0 (fun u => h₁ u 1 1 - h₂ u 1 1) w = 0 := by
    have hd1 : DifferentiableAt ℝ (fun u => h₁ u 1 1) w :=
      ((hc₁ 1 1).contDiffAt (hU_open.mem_nhds hw_U)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun u => h₂ u 1 1) w :=
      ((hc₂ 1 1).contDiffAt (hU_open.mem_nhds hw_U)).differentiableAt one_ne_zero
    rw [pderiv4_sub hd1 hd2 0, pderiv4_zero_jet_one_one hJ.toStage2 hw hw0,
      pderiv4_zero_jet_one_one hJ.toStage1 hw hw0, sub_self]
  have hd0_12 : pderiv4 0 (fun u => h₁ u 1 2 - h₂ u 1 2) w = 0 := by
    have hd : DifferentiableAt ℝ (fun u => h₁ u 1 2 - h₂ u 1 2) w :=
      (((hc₁ 1 2).sub (hc₂ 1 2)).contDiffAt (hU_open.mem_nhds hw_U)).differentiableAt one_ne_zero
    refine pderiv4_zero_eq_of_line (c₁ := 0)
      (φ := fun _ => -(J.k22 w * J.b12 w + J.k23 w * J.b13 w)) hd (by fun_prop)
      (Filter.Eventually.of_forall fun t => ?_)
    simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
      doubleNullMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23,
      projH4_add_smul_basis0, hpw, basisVec4_apply, hw0]
    ring
  have hd0_21 : pderiv4 0 (fun u => h₁ u 2 1 - h₂ u 2 1) w = 0 := by
    have hfn : (fun u => h₁ u 2 1 - h₂ u 2 1) = fun u => h₁ u 1 2 - h₂ u 1 2 := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
    rw [hfn, hd0_12]
  have hd0_13 : pderiv4 0 (fun u => h₁ u 1 3 - h₂ u 1 3) w = 0 := by
    have hd : DifferentiableAt ℝ (fun u => h₁ u 1 3 - h₂ u 1 3) w :=
      (((hc₁ 1 3).sub (hc₂ 1 3)).contDiffAt (hU_open.mem_nhds hw_U)).differentiableAt one_ne_zero
    refine pderiv4_zero_eq_of_line (c₁ := 0)
      (φ := fun _ => -(J.k23 w * J.b12 w + J.k33 w * J.b13 w)) hd (by fun_prop)
      (Filter.Eventually.of_forall fun t => ?_)
    simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
      doubleNullMetric4, jetBeta2, jetBeta3, jetGamma23, jetGamma33,
      projH4_add_smul_basis0, hpw, basisVec4_apply, hw0]
    ring
  have hd0_31 : pderiv4 0 (fun u => h₁ u 3 1 - h₂ u 3 1) w = 0 := by
    have hfn : (fun u => h₁ u 3 1 - h₂ u 3 1) = fun u => h₁ u 1 3 - h₂ u 1 3 := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
    rw [hfn, hd0_13]
  have hd0_all : ∀ p q : Fin 4,
      pderiv4 0 (fun u => h₁ u p q - h₂ u p q) w =
        if p = 2 ∧ q = 2 then J.k22 w
        else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then J.k23 w
        else if p = 3 ∧ q = 3 then J.k33 w
        else 0 := by
    intro p q
    by_cases hpq0 : p = 0 ∨ q = 0
    · have hfn : (fun u => h₁ u p q - h₂ u p q) = fun _ => 0 := by
        ext u
        rcases hpq0 with rfl | rfl
        · fin_cases q <;> simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetOmega4]
        · fin_cases p <;> simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetOmega4]
      rcases hpq0 with rfl | rfl <;>
        simp [hfn, pderiv4_const]
    · rw [not_or] at hpq0
      rcases hpq0 with ⟨hp, hq⟩
      fin_cases p <;> fin_cases q <;> (try contradiction) <;>
        simp [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          hd0_11, hd0_12, hd0_21, hd0_13, hd0_31, hd0_22, hd0_23, hd0_32, hd0_33]
  have hinv_w : (h₂ w)⁻¹ =
      doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 w := by
    dsimp only [h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage1 hw0]
    dsimp only [DoubleNullJetData4.toStage1]
    exact inv_doubleNullMetric4 (ne_of_gt (hΩ₀_pos w hw)) (ne_of_gt (hdet0_pos w hw))
  have hΩ_ne : J.Ω₀ w ≠ 0 := ne_of_gt (hΩ₀_pos w hw)
  have hdet_ne : J.g22 w * J.g33 w - (J.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos w hw)
  have hdet_ne' : J.g33 w * J.g22 w - (J.g23 w) ^ 2 ≠ 0 := by
    rw [mul_comm (J.g33 w)]; exact hdet_ne
  rw [hsub, hinv_w]
  simp only [hd0_all]
  unfold stage2DeltaGamma4
  fin_cases σ <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  all_goals
    field_simp [hΩ_ne, hdet_ne, hdet_ne']
  all_goals ring
/-- **Chain Step D1 (`J.toStage2` vs `J.toStage1` along `{u = 0}`)**:
Introducing Stage-2 incoming shear `(k22, k23, k33)` leaves `Ric_{1 1}`, `Ric_{1 2}`, `Ric_{1 3}`
(and `Ric_{2 1}`, `Ric_{3 1}`) invariant (`0`), and shifts `Ric_{A B}` (`A, B ∈ {2, 3}`) by the
first-order `v`-transport operator `stage2RicOp J J.k22 J.k23 J.k33 z A B`. -/
theorem ricci4_jet_toStage2_sub_toStage1 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0)
    {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    ricci4 (jetDoubleNullMetric4 J.toStage2) z μ ν -
      ricci4 (jetDoubleNullMetric4 J.toStage1) z μ ν =
      stage2RicOp J J.k22 J.k23 J.k33 z μ ν := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage2 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage1
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage2).inter (isOpen_jetDoubleNullDomain4 hJ.toStage1)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage2
  let h₂ := jetDoubleNullMetric4 J.toStage1
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage2 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage1 p q).mono hU_sub
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage2) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage1) hΩ₀_pos hw.2
  have hΔΓ_on_H : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b - christoffel4 h₂ w σ a b =
        stage2DeltaGamma4 J J.k22 J.k23 J.k33 w σ a b :=
    fun w hw hw0 σ a b =>
      christoffel4_toStage2_sub_toStage1_on_H (hJ.of_le (by norm_num)) hΩ₀_pos hg22_pos hdet0_pos
        (hU_sub hw) hw0 σ a b
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hΩ_d : DifferentiableAt ℝ J.Ω₀ z :=
    (hJ.hΩ₀.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg22_d : DifferentiableAt ℝ J.g22 z :=
    (hJ.hg22.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg23_d : DifferentiableAt ℝ J.g23 z :=
    (hJ.hg23.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg33_d : DifferentiableAt ℝ J.g33 z :=
    (hJ.hg33.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hk22_d : DifferentiableAt ℝ J.k22 z :=
    (hJ.hk22.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hk23_d : DifferentiableAt ℝ J.k23 z :=
    (hJ.hk23.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hk33_d : DifferentiableAt ℝ J.k33 z :=
    (hJ.hk33.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hb12_d : DifferentiableAt ℝ J.b12 z :=
    (hJ.hb12.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hb13_d : DifferentiableAt ℝ J.b13 z :=
    (hJ.hb13.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hΩ_ne : J.Ω₀ z ≠ 0 := ne_of_gt (hΩ₀_pos z hz)
  have hdet_ne : J.g22 z * J.g33 z - (J.g23 z) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos z hz)
  have hdenΩ_d : DifferentiableAt ℝ (fun w => 4 * (J.Ω₀ w) ^ 2) z := (hΩ_d.pow 2).const_mul 4
  have hdenΩ_ne : 4 * (J.Ω₀ z) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
  have hdenΔ_d : DifferentiableAt ℝ (fun w => 2 * (J.g22 w * J.g33 w - (J.g23 w) ^ 2)) z :=
    ((hg22_d.fun_mul hg33_d).sub (hg23_d.pow 2)).const_mul 2
  have hdenΔ_ne : 2 * (J.g22 z * J.g33 z - (J.g23 z) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hdet_ne
  have hΔΓ_diff : ∀ σ a b : Fin 4,
      DifferentiableAt ℝ (fun w => stage2DeltaGamma4 J J.k22 J.k23 J.k33 w σ a b) z := by
    intro σ a b
    fin_cases σ <;> fin_cases a <;> fin_cases b <;>
      simp only [stage2DeltaGamma4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
        or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
    all_goals
      first
      | exact differentiableAt_const 0
      | exact diffAt_div4 hk22_d hdenΩ_d hdenΩ_ne
      | exact diffAt_div4 hk23_d hdenΩ_d hdenΩ_ne
      | exact diffAt_div4 hk33_d hdenΩ_d hdenΩ_ne
      | exact diffAt_div4 ((hg33_d.fun_mul hk22_d).sub (hg23_d.fun_mul hk23_d)) hdenΔ_d hdenΔ_ne
      | exact diffAt_div4 ((hg33_d.fun_mul hk23_d).sub (hg23_d.fun_mul hk33_d)) hdenΔ_d hdenΔ_ne
      | exact diffAt_div4 ((hg23_d.neg.fun_mul hk22_d).add (hg22_d.fun_mul hk23_d)) hdenΔ_d hdenΔ_ne
      | exact diffAt_div4 ((hg23_d.neg.fun_mul hk23_d).add (hg22_d.fun_mul hk33_d)) hdenΔ_d hdenΔ_ne
  -- Compute `pderiv4 0 (christoffel4 h₁ · 0 ν μ - christoffel4 h₂ · 0 ν μ) z`:
  have hp0_row0 : pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) z =
      if μ = 2 ∧ ν = 2 then pderiv4 1 J.k22 z / (4 * (J.Ω₀ z) ^ 2)
      else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then pderiv4 1 J.k23 z / (4 * (J.Ω₀ z) ^ 2)
      else if μ = 3 ∧ ν = 3 then pderiv4 1 J.k33 z / (4 * (J.Ω₀ z) ^ 2)
      else 0 := by
    have hF_d : DifferentiableAt ℝ (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) z :=
      (((contDiffOn_christoffel4_nat 1 hU_open (fun p q => (hc₁ p q).of_le (by norm_num)) hdet₁
          0 ν μ).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero).sub
      (((contDiffOn_christoffel4_nat 1 hU_open (fun p q => (hc₂ p q).of_le (by norm_num)) hdet₂
          0 ν μ).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero)
    let δh : Vec4 → Fin 4 → Fin 4 → ℝ := fun u p q => h₁ u p q - h₂ u p q
    let K11 : Vec4 → ℝ := fun y =>
      J.k22 y * (J.b12 y) ^ 2 + 2 * J.k23 y * J.b12 y * J.b13 y + J.k33 y * (J.b13 y) ^ 2
    let K12 : Vec4 → ℝ := fun y => -(J.k22 y * J.b12 y + J.k23 y * J.b13 y)
    let K13 : Vec4 → ℝ := fun y => -(J.k23 y * J.b12 y + J.k33 y * J.b13 y)
    have hK11_d : DifferentiableAt ℝ K11 z :=
      (((hk22_d.fun_mul (hb12_d.pow 2)).add
        (((hk23_d.const_mul 2).fun_mul hb12_d).fun_mul hb13_d)).add
        (hk33_d.fun_mul (hb13_d.pow 2)))
    have hK12_d : DifferentiableAt ℝ K12 z :=
      ((hk22_d.fun_mul hb12_d).add (hk23_d.fun_mul hb13_d)).neg
    have hK13_d : DifferentiableAt ℝ K13 z :=
      ((hk23_d.fun_mul hb12_d).add (hk33_d.fun_mul hb13_d)).neg
    let γ : ℝ → Vec4 := fun t => z + t • basisVec4 0
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ_U : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
      hγ_cont.continuousAt.preimage_mem_nhds (hU_open.mem_nhds (by simpa [γ] using hz_U))
    have hpz : projH4 z = z := projH4_eq_self hz0
    have hδ_line : ∀ (t : ℝ) (m p q : Fin 4), m ≠ 0 → p ≠ 0 → q ≠ 0 →
        pderiv4 m (fun u => δh u p q) (γ t) =
          if p = 1 ∧ q = 1 then t ^ 3 * pderiv4 m K11 z
          else if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then t ^ 2 * pderiv4 m K12 z
          else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then t ^ 2 * pderiv4 m K13 z
          else if p = 2 ∧ q = 2 then t * pderiv4 m J.k22 z
          else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then t * pderiv4 m J.k23 z
          else t * pderiv4 m J.k33 z := by
      intro t m p q hm hp hq
      fin_cases p <;> fin_cases q <;> (try contradiction)
      · have hfn : (fun u => δh u 1 1) = fun u => (u 0 : ℝ) ^ 3 * K11 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, K11, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetBeta2, jetBeta3,
            jetGamma22, jetGamma23, jetGamma33]; ring
        simp only [Fin.mk_one, Fin.isValue, and_self, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 3 hz0 hK11_d hm t]
      · have hfn : (fun u => δh u 1 2) = fun u => (u 0 : ℝ) ^ 2 * K12 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, K12, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetBeta2, jetBeta3,
            jetGamma22, jetGamma23]; ring
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, and_false,
          and_self, true_or, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hK12_d hm t]
      · have hfn : (fun u => δh u 1 3) = fun u => (u 0 : ℝ) ^ 2 * K13 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, K13, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetBeta2, jetBeta3,
            jetGamma23, jetGamma33]; ring
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, and_false,
          and_self, or_false, true_or, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hK13_d hm t]
      · have hfn : (fun u => δh u 2 1) = fun u => (u 0 : ℝ) ^ 2 * K12 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, K12, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetBeta2, jetBeta3,
            jetGamma22, jetGamma23]; ring
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, false_and,
          and_self, or_true, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hK12_d hm t]
      · have hfn : (fun u => δh u 2 2) = fun u => (u 0 : ℝ) ^ 1 * J.k22 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetGamma22]
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hk22_d hm t, pow_one]
      · have hfn : (fun u => δh u 2 3) = fun u => (u 0 : ℝ) ^ 1 * J.k23 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetGamma23]
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hk23_d hm t, pow_one]
      · have hfn : (fun u => δh u 3 1) = fun u => (u 0 : ℝ) ^ 2 * K13 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, K13, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetBeta2, jetBeta3,
            jetGamma23, jetGamma33]; ring
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hK13_d hm t]
      · have hfn : (fun u => δh u 3 2) = fun u => (u 0 : ℝ) ^ 1 * J.k23 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetGamma23]
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hk23_d hm t, pow_one]
      · have hfn : (fun u => δh u 3 3) = fun u => (u 0 : ℝ) ^ 1 * J.k33 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetGamma33]
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hk33_d hm t, pow_one]
    have hΓ_line : ∀ {t : ℝ}, γ t ∈ U →
        christoffel4 h₁ (γ t) 0 ν μ - christoffel4 h₂ (γ t) 0 ν μ =
          -(1 / (4 * (J.Ω₀ z) ^ 2)) *
            ((pderiv4 ν (fun u => δh u μ 1) (γ t) + pderiv4 μ (fun u => δh u ν 1) (γ t) -
                pderiv4 1 (fun u => δh u ν μ) (γ t)) +
             (t * J.b12 z) *
               (pderiv4 ν (fun u => δh u μ 2) (γ t) + pderiv4 μ (fun u => δh u ν 2) (γ t) -
                 pderiv4 2 (fun u => δh u ν μ) (γ t)) +
             (t * J.b13 z) *
               (pderiv4 ν (fun u => δh u μ 3) (γ t) + pderiv4 μ (fun u => δh u ν 3) (γ t) -
                 pderiv4 3 (fun u => δh u ν μ) (γ t))) := by
      intro t htU
      have hp : projH4 (γ t) = z := by simp [γ, projH4_add_smul_basis0, hpz]
      have hγ0 : (γ t) 0 = t := by simp [γ, basisVec4_apply, hz0]
      have hmem : projH4 (γ t) ∈ cylH4 v_lo v_hi := by rw [hp]; exact hz
      have hΩ1 : jetOmega4 J.toStage2 (γ t) ≠ 0 :=
        ne_of_gt (mul_pos (hΩ₀_pos _ hmem) (Real.exp_pos _))
      have hΩ2 : jetOmega4 J.toStage1 (γ t) ≠ 0 :=
        ne_of_gt (mul_pos (hΩ₀_pos _ hmem) (Real.exp_pos _))
      have hinv1 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage2) (β2 := jetBeta2 J.toStage2)
        (β3 := jetBeta3 J.toStage2) (γ22 := jetGamma22 J.toStage2) (γ23 := jetGamma23 J.toStage2)
        (γ33 := jetGamma33 J.toStage2) (z := γ t) hΩ1 (ne_of_gt htU.1.2.2)
      have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage1) (β2 := jetBeta2 J.toStage1)
        (β3 := jetBeta3 J.toStage1) (γ22 := jetGamma22 J.toStage1) (γ23 := jetGamma23 J.toStage1)
        (γ33 := jetGamma33 J.toStage1) (z := γ t) hΩ2 (ne_of_gt htU.2.2.2)
      change (h₁ (γ t))⁻¹ = _ at hinv1
      change (h₂ (γ t))⁻¹ = _ at hinv2
      have hd1 : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₁ u p q) (γ t) :=
        fun p q => ((hc₁ p q).contDiffAt (hU_open.mem_nhds htU)).differentiableAt (by norm_num)
      have hd2 : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₂ u p q) (γ t) :=
        fun p q => ((hc₂ p q).contDiffAt (hU_open.mem_nhds htU)).differentiableAt (by norm_num)
      have hpsub : ∀ m p q : Fin 4,
          pderiv4 m (fun u => δh u p q) (γ t) =
            pderiv4 m (fun u => h₁ u p q) (γ t) - pderiv4 m (fun u => h₂ u p q) (γ t) :=
        fun m p q => pderiv4_sub (hd1 p q) (hd2 p q) m
      unfold christoffel4
      rw [hinv1, hinv2]
      simp only [Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
        jetOmega4, jetBeta2, jetBeta3, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
        hp, hγ0, mul_one, mul_zero, add_zero, Real.exp_zero, hpsub]
      ring
    let d1_rem : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ := fun t m p q =>
      if p = 1 ∧ q = 1 then t * pderiv4 m K11 z
      else if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then pderiv4 m K12 z
      else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then pderiv4 m K13 z
      else 0
    let d0_rem : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ := fun t m p q =>
      if p = 1 ∧ q = 1 then t ^ 2 * pderiv4 m K11 z
      else if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then t * pderiv4 m K12 z
      else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then t * pderiv4 m K13 z
      else if p = 2 ∧ q = 2 then pderiv4 m J.k22 z
      else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then pderiv4 m J.k23 z
      else pderiv4 m J.k33 z
    let R_rem : Fin 4 → Fin 4 → ℝ → ℝ := fun a b t =>
      -(1 / (4 * (J.Ω₀ z) ^ 2)) *
        ((d1_rem t b a 1 + d1_rem t a b 1 - d1_rem t 1 b a) +
          J.b12 z * (d0_rem t b a 2 + d0_rem t a b 2 - d0_rem t 2 b a) +
          J.b13 z * (d0_rem t b a 3 + d0_rem t a b 3 - d0_rem t 3 b a))
    have hR_diff : DifferentiableAt ℝ (R_rem μ ν) 0 := by
      fin_cases μ <;> fin_cases ν <;> (try contradiction) <;>
        (dsimp only [R_rem, d1_rem, d0_rem];
         simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
           and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or,
           ↓reduceIte];
         fun_prop)
    refine pderiv4_zero_eq_of_line hF_d hR_diff ?_
    filter_upwards [hγ_U] with t htU
    rw [hΓ_line htU,
      hδ_line t ν μ 1 hν hμ (by decide), hδ_line t μ ν 1 hμ hν (by decide),
      hδ_line t 1 ν μ (by decide) hν hμ,
      hδ_line t ν μ 2 hν hμ (by decide), hδ_line t μ ν 2 hμ hν (by decide),
      hδ_line t 2 ν μ (by decide) hν hμ,
      hδ_line t ν μ 3 hν hμ (by decide), hδ_line t μ ν 3 hμ hν (by decide),
      hδ_line t 3 ν μ (by decide) hν hμ]
    fin_cases μ <;> fin_cases ν <;> (try contradiction) <;>
      (dsimp only [R_rem, d1_rem, d0_rem];
       simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte];
       ring)
  rw [ricci4_sub_of_deltaGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂ hΔΓ_on_H hz_U hz0 hΔΓ_diff μ hν,
    hp0_row0]
  have hquad_eq :
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        ((stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ σ lam * christoffel4 h₂ z lam ν μ +
            christoffel4 h₂ z σ σ lam * stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam ν μ +
            stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ σ lam *
              stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam ν μ) -
         (stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ ν lam * christoffel4 h₂ z lam σ μ +
            christoffel4 h₂ z σ ν lam * stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam σ μ +
            stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ ν lam *
              stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam σ μ))) =
      ∑ σ : Fin 4, ∑ lam : Fin 4,
        ((stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ σ lam * christoffel4 h₂ z lam ν μ +
            christoffel4 h₂ z σ σ lam * stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam ν μ) -
         (stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ ν lam * christoffel4 h₂ z lam σ μ +
            christoffel4 h₂ z σ ν lam * stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam σ μ)) := by
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ => ?_
    have hq1 : stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ σ lam *
        stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam ν μ = 0 := by
      fin_cases σ <;> fin_cases lam <;>
        simp [stage2DeltaGamma4, hμ, hν]
    have hq2 : stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ ν lam *
        stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam σ μ = 0 := by
      fin_cases σ <;> fin_cases lam <;>
        simp [stage2DeltaGamma4, hμ, hν]
    rw [hq1, hq2]; ring
  rw [hquad_eq, ← add_sub_assoc, ← add_assoc, ← add_assoc]
  exact stage2DeltaGamma4_ricci_algebra hΩ_d hk22_d hk23_d hk33_d hΩ_ne hdet_ne
    (fun hidx => christoffel4_jet_tangential_eq_stage0
      (hJ.of_le (by norm_num)).toStage1 hΩ₀_pos hg22_pos hdet0_pos hz hz0 hidx)
    hμ hν

/-! #### Chain Step D2 (`J.toStage5` vs `J.toStage4` for `∂_u ricci4`, solving Stage 5b `h2`) -/

private lemma dGamma_jet_toStage5_sub_toStage4 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 3 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2) :
    let U := jetDoubleNullDomain4 v_lo v_hi J.toStage5 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage4
    let h₁ := jetDoubleNullMetric4 J.toStage5
    let h₂ := jetDoubleNullMetric4 J.toStage4
    ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b = christoffel4 h₂ w σ a b ∧
      pderiv4 0 (fun u => christoffel4 h₁ u σ a b - christoffel4 h₂ u σ a b) w =
        stage2DeltaGamma4 J J.h22 J.h23 J.h33 w σ a b := by
  intro U h₁ h₂
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage5).inter (isOpen_jetDoubleNullDomain4 hJ.toStage4)
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  have hc₁_2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U :=
    fun p q => ((contDiffOn_jetDoubleNullMetric4 hJ.toStage5 p q).mono hU_sub).of_le (by norm_num)
  have hc₂_2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => ((contDiffOn_jetDoubleNullMetric4 hJ.toStage4 p q).mono hU_sub).of_le (by norm_num)
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage5) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage4) hΩ₀_pos hw.2
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  let B2_4 : Vec4 → ℝ := fun u => J.b12 (projH4 u) + (1 / 2 : ℝ) * (u 0 : ℝ) * J.b22 (projH4 u)
  let B3_4 : Vec4 → ℝ := fun u => J.b13 (projH4 u) + (1 / 2 : ℝ) * (u 0 : ℝ) * J.b23 (projH4 u)
  let G12 : Vec4 → ℝ := fun u =>
    -(1 / 2 : ℝ) * (J.h22 (projH4 u) * B2_4 u + J.h23 (projH4 u) * B3_4 u)
  let G13 : Vec4 → ℝ := fun u =>
    -(1 / 2 : ℝ) * (J.h23 (projH4 u) * B2_4 u + J.h33 (projH4 u) * B3_4 u)
  let G11 : Vec4 → ℝ := fun u =>
    (1 / 2 : ℝ) * (u 0 : ℝ) *
      (J.h22 (projH4 u) * (B2_4 u) ^ 2 +
        2 * J.h23 (projH4 u) * B2_4 u * B3_4 u +
        J.h33 (projH4 u) * (B3_4 u) ^ 2)
  have hu3_c := contDiffOn_coord4 (n := (3 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
  have hB2_cd : ContDiffOn ℝ 3 B2_4 (cylH4 v_lo v_hi) :=
    (contDiffOn_comp_projH4 hJ.hb12).add
      ((contDiffOn_const.mul hu3_c).mul (contDiffOn_comp_projH4 hJ.hb22))
  have hB3_cd : ContDiffOn ℝ 3 B3_4 (cylH4 v_lo v_hi) :=
    (contDiffOn_comp_projH4 hJ.hb13).add
      ((contDiffOn_const.mul hu3_c).mul (contDiffOn_comp_projH4 hJ.hb23))
  have hG12_cd : ContDiffOn ℝ 3 G12 (cylH4 v_lo v_hi) :=
    contDiffOn_const.mul
      (((contDiffOn_comp_projH4 hJ.hh22).mul hB2_cd).add
        ((contDiffOn_comp_projH4 hJ.hh23).mul hB3_cd))
  have hG13_cd : ContDiffOn ℝ 3 G13 (cylH4 v_lo v_hi) :=
    contDiffOn_const.mul
      (((contDiffOn_comp_projH4 hJ.hh23).mul hB2_cd).add
        ((contDiffOn_comp_projH4 hJ.hh33).mul hB3_cd))
  have hG11_cd : ContDiffOn ℝ 3 G11 (cylH4 v_lo v_hi) :=
    (contDiffOn_const.mul hu3_c).mul
      ((((contDiffOn_comp_projH4 hJ.hh22).mul (hB2_cd.pow 2)).add
        (((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.hh23)).mul hB2_cd).mul hB3_cd)).add
        ((contDiffOn_comp_projH4 hJ.hh33).mul (hB3_cd.pow 2)))
  let δh : Vec4 → Fin 4 → Fin 4 → ℝ := fun u p q => h₁ u p q - h₂ u p q
  have hδ_11 : (fun u => δh u 1 1) = fun u => (u 0 : ℝ) ^ 3 * G11 u := by
    ext u; simp [δh, h₁, h₂, G11, B2_4, B3_4, jetDoubleNullMetric4,
      DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4,
      jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]; ring
  have hδ_12 : (fun u => δh u 1 2) = fun u => (u 0 : ℝ) ^ 3 * G12 u := by
    ext u; simp [δh, h₁, h₂, G12, B2_4, B3_4, jetDoubleNullMetric4,
      DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4,
      jetBeta2, jetBeta3, jetGamma22, jetGamma23]; ring
  have hδ_21 : (fun u => δh u 2 1) = fun u => (u 0 : ℝ) ^ 3 * G12 u := by
    ext u; rw [← congr_fun hδ_12 u]; simp [δh, h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
  have hδ_13 : (fun u => δh u 1 3) = fun u => (u 0 : ℝ) ^ 3 * G13 u := by
    ext u; simp [δh, h₁, h₂, G13, B2_4, B3_4, jetDoubleNullMetric4,
      DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4,
      jetBeta2, jetBeta3, jetGamma23, jetGamma33]; ring
  have hδ_31 : (fun u => δh u 3 1) = fun u => (u 0 : ℝ) ^ 3 * G13 u := by
    ext u; rw [← congr_fun hδ_13 u]; simp [δh, h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
  have hδ_22 : (fun u => δh u 2 2) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h22 (projH4 u)) := by
    ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage5,
      DoubleNullJetData4.toStage4, doubleNullMetric4, jetGamma22]; ring
  have hδ_23 : (fun u => δh u 2 3) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h23 (projH4 u)) := by
    ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage5,
      DoubleNullJetData4.toStage4, doubleNullMetric4, jetGamma23]; ring
  have hδ_32 : (fun u => δh u 3 2) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h23 (projH4 u)) := by
    ext u; rw [← congr_fun hδ_23 u]; simp [δh, h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
  have hδ_33 : (fun u => δh u 3 3) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h33 (projH4 u)) := by
    ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage5,
      DoubleNullJetData4.toStage4, doubleNullMetric4, jetGamma33]; ring
  have hδ_0 : ∀ p q : Fin 4, p = 0 ∨ q = 0 → (fun u => δh u p q) = fun _ => 0 := by
    intro p q hpq
    ext u
    rcases hpq with rfl | rfl
    · fin_cases q <;> simp [δh, h₁, h₂, jetDoubleNullMetric4,
        DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4, jetOmega4]
    · fin_cases p <;> simp [δh, h₁, h₂, jetDoubleNullMetric4,
        DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4, jetOmega4]
  have h0_eq : ∀ w ∈ U, w 0 = 0 → h₁ w = h₂ w := by
    intro w _ hw0
    dsimp only [h₁, h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage5 hw0, jetDoubleNullMetric4_at_zero J.toStage4 hw0]
    rfl
  have hjet_11 := jet_of_u_cubed_mul hopen_cyl hG11_cd
  have hjet_12 := jet_of_u_cubed_mul hopen_cyl hG12_cd
  have hjet_13 := jet_of_u_cubed_mul hopen_cyl hG13_cd
  have hjet_22 := jet_of_u_sq_mul hopen_cyl
    ((contDiffOn_const (c := (1 / 2 : ℝ))).mul
      ((contDiffOn_comp_projH4 hJ.hh22).of_le (by norm_num)))
  have hjet_23 := jet_of_u_sq_mul hopen_cyl
    ((contDiffOn_const (c := (1 / 2 : ℝ))).mul
      ((contDiffOn_comp_projH4 hJ.hh23).of_le (by norm_num)))
  have hjet_33 := jet_of_u_sq_mul hopen_cyl
    ((contDiffOn_const (c := (1 / 2 : ℝ))).mul
      ((contDiffOn_comp_projH4 hJ.hh33).of_le (by norm_num)))
  have h1_eq : ∀ w ∈ U, w 0 = 0 → ∀ a p q : Fin 4,
      pderiv4 a (fun u => h₁ u p q) w = pderiv4 a (fun u => h₂ u p q) w := by
    intro w hw hw0 a p q
    have hw_c := hU_sub hw
    have hd1 : DifferentiableAt ℝ (fun u => h₁ u p q) w :=
      ((hc₁_2 p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (fun u => h₂ u p q) w :=
      ((hc₂_2 p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
    suffices h0s : pderiv4 a (fun u => δh u p q) w = 0 by
      dsimp only [δh] at h0s; rw [pderiv4_sub hd1 hd2 a] at h0s; linarith
    by_cases hpq0 : p = 0 ∨ q = 0
    · rw [hδ_0 p q hpq0, pderiv4_const]
    · rw [not_or] at hpq0
      rcases hpq0 with ⟨hp, hq⟩
      fin_cases p <;> fin_cases q <;> (try contradiction)
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_11]; exact (hjet_11.1 w hw_c hw0).2.1 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_12]; exact (hjet_12.1 w hw_c hw0).2.1 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_13]; exact (hjet_13.1 w hw_c hw0).2.1 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_21]; exact (hjet_12.1 w hw_c hw0).2.1 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_22]; exact (hjet_22.1 w hw_c hw0).2 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_23]; exact (hjet_23.1 w hw_c hw0).2 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_31]; exact (hjet_13.1 w hw_c hw0).2.1 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_32]; exact (hjet_23.1 w hw_c hw0).2 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_33]; exact (hjet_33.1 w hw_c hw0).2 a
  intro w hw hw0 σ a b
  have hw_c := hU_sub hw
  obtain ⟨hΓe, hdΓe⟩ := pderiv4_zero_christoffel4_sub_on_H_of_jet1_eq hU_open hc₁_2 hc₂_2
    hdet₁ hdet₂ h0_eq h1_eq hw hw0 σ a b
  refine ⟨hΓe, ?_⟩
  dsimp only at hdΓe
  have hpw : projH4 w = w := projH4_eq_self hw0
  have hd2_all : ∀ p q : Fin 4,
      pderiv4 0 (pderiv4 0 (fun u => h₁ u p q - h₂ u p q)) w =
        if p = 2 ∧ q = 2 then J.h22 w
        else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then J.h23 w
        else if p = 3 ∧ q = 3 then J.h33 w
        else 0 := by
    intro p q
    change pderiv4 0 (pderiv4 0 (fun u => δh u p q)) w = _
    by_cases hpq0 : p = 0 ∨ q = 0
    · rcases hpq0 with rfl | rfl <;>
      · simp only [Fin.isValue, Fin.reduceEq, false_and, and_false, or_self, ↓reduceIte]
        rw [hδ_0 _ _ (by simp), show pderiv4 0 (fun _ : Vec4 => (0 : ℝ)) = fun _ => 0 from by
          ext u; exact pderiv4_const 0 0 u, pderiv4_const]
    · rw [not_or] at hpq0
      rcases hpq0 with ⟨hp, hq⟩
      fin_cases p <;> fin_cases q <;> (try contradiction)
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, ↓reduceIte]
        rw [hδ_11]; exact (hjet_11.1 w hw_c hw0).2.2 0 0
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, ↓reduceIte]
        rw [hδ_12]; exact (hjet_12.1 w hw_c hw0).2.2 0 0
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, ↓reduceIte]
        rw [hδ_13]; exact (hjet_13.1 w hw_c hw0).2.2 0 0
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, ↓reduceIte]
        rw [hδ_21]; exact (hjet_12.1 w hw_c hw0).2.2 0 0
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte]
        rw [hδ_22, hjet_22.2 w hw_c hw0, hpw]; ring
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte]
        rw [hδ_23, hjet_23.2 w hw_c hw0, hpw]; ring
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, ↓reduceIte]
        rw [hδ_31]; exact (hjet_13.1 w hw_c hw0).2.2 0 0
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte]
        rw [hδ_32, hjet_23.2 w hw_c hw0, hpw]; ring
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte]
        rw [hδ_33, hjet_33.2 w hw_c hw0, hpw]; ring
  have hinv_w : (h₂ w)⁻¹ =
      doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 w := by
    dsimp only [h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage4 hw0]
    dsimp only [DoubleNullJetData4.toStage4, DoubleNullJetData4.toStage3,
      DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0]
    exact inv_doubleNullMetric4 (ne_of_gt (hΩ₀_pos w hw_c)) (ne_of_gt (hdet0_pos w hw_c))
  have hΩ_ne : J.Ω₀ w ≠ 0 := ne_of_gt (hΩ₀_pos w hw_c)
  have hdet_ne : J.g22 w * J.g33 w - (J.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos w hw_c)
  have hdet_ne' : J.g33 w * J.g22 w - (J.g23 w) ^ 2 ≠ 0 := by
    rw [mul_comm (J.g33 w)]; exact hdet_ne
  rw [hdΓe, hinv_w]
  simp only [hd2_all]
  unfold stage2DeltaGamma4
  fin_cases σ <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  all_goals
    field_simp [hΩ_ne, hdet_ne, hdet_ne']
  all_goals ring

/-- **Chain Step D2 (`J.toStage5` vs `J.toStage4` for `∂_u ricci4` along `{u = 0}`)**:
Introducing Stage-5 second-order transverse metric `(h22, h23, h33)` leaves `∂_u Ric_{1 1}`,
`∂_u Ric_{1 2}`, `∂_u Ric_{1 3}` (and `∂_u Ric_{2 1}`, `∂_u Ric_{3 1}`) invariant (`0`), and shifts
`∂_u Ric_{A B}` (`A, B ∈ {2, 3}`) by `stage2RicOp J J.h22 J.h23 J.h33 z A B`. -/
theorem pderiv4_zero_ricci4_jet_toStage5_sub_toStage4 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 3 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0)
    {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J.toStage5) w μ ν) z -
      pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J.toStage4) w μ ν) z =
      stage2RicOp J J.h22 J.h23 J.h33 z μ ν := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage5 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage4
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage5).inter (isOpen_jetDoubleNullDomain4 hJ.toStage4)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage5
  let h₂ := jetDoubleNullMetric4 J.toStage4
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage5 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage4 p q).mono hU_sub
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage5) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage4) hΩ₀_pos hw.2
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  let B2_4 : Vec4 → ℝ := fun u => J.b12 (projH4 u) + (1 / 2 : ℝ) * (u 0 : ℝ) * J.b22 (projH4 u)
  let B3_4 : Vec4 → ℝ := fun u => J.b13 (projH4 u) + (1 / 2 : ℝ) * (u 0 : ℝ) * J.b23 (projH4 u)
  let G12 : Vec4 → ℝ := fun u =>
    -(1 / 2 : ℝ) * (J.h22 (projH4 u) * B2_4 u + J.h23 (projH4 u) * B3_4 u)
  let G13 : Vec4 → ℝ := fun u =>
    -(1 / 2 : ℝ) * (J.h23 (projH4 u) * B2_4 u + J.h33 (projH4 u) * B3_4 u)
  let G11 : Vec4 → ℝ := fun u =>
    (1 / 2 : ℝ) * (u 0 : ℝ) *
      (J.h22 (projH4 u) * (B2_4 u) ^ 2 +
        2 * J.h23 (projH4 u) * B2_4 u * B3_4 u +
        J.h33 (projH4 u) * (B3_4 u) ^ 2)
  have hu3_c := contDiffOn_coord4 (n := (3 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
  have hB2_cd : ContDiffOn ℝ 3 B2_4 (cylH4 v_lo v_hi) :=
    (contDiffOn_comp_projH4 hJ.hb12).add
      ((contDiffOn_const.mul hu3_c).mul (contDiffOn_comp_projH4 hJ.hb22))
  have hB3_cd : ContDiffOn ℝ 3 B3_4 (cylH4 v_lo v_hi) :=
    (contDiffOn_comp_projH4 hJ.hb13).add
      ((contDiffOn_const.mul hu3_c).mul (contDiffOn_comp_projH4 hJ.hb23))
  have hG12_cd : ContDiffOn ℝ 3 G12 (cylH4 v_lo v_hi) :=
    contDiffOn_const.mul
      (((contDiffOn_comp_projH4 hJ.hh22).mul hB2_cd).add
        ((contDiffOn_comp_projH4 hJ.hh23).mul hB3_cd))
  have hG13_cd : ContDiffOn ℝ 3 G13 (cylH4 v_lo v_hi) :=
    contDiffOn_const.mul
      (((contDiffOn_comp_projH4 hJ.hh23).mul hB2_cd).add
        ((contDiffOn_comp_projH4 hJ.hh33).mul hB3_cd))
  have hG11_cd : ContDiffOn ℝ 3 G11 (cylH4 v_lo v_hi) :=
    (contDiffOn_const.mul hu3_c).mul
      ((((contDiffOn_comp_projH4 hJ.hh22).mul (hB2_cd.pow 2)).add
        (((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.hh23)).mul hB2_cd).mul hB3_cd)).add
        ((contDiffOn_comp_projH4 hJ.hh33).mul (hB3_cd.pow 2)))
  let δh : Vec4 → Fin 4 → Fin 4 → ℝ := fun u p q => h₁ u p q - h₂ u p q
  have hδ_11 : (fun u => δh u 1 1) = fun u => (u 0 : ℝ) ^ 3 * G11 u := by
    ext u; simp [δh, h₁, h₂, G11, B2_4, B3_4, jetDoubleNullMetric4,
      DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4,
      jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]; ring
  have hδ_12 : (fun u => δh u 1 2) = fun u => (u 0 : ℝ) ^ 3 * G12 u := by
    ext u; simp [δh, h₁, h₂, G12, B2_4, B3_4, jetDoubleNullMetric4,
      DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4,
      jetBeta2, jetBeta3, jetGamma22, jetGamma23]; ring
  have hδ_21 : (fun u => δh u 2 1) = fun u => (u 0 : ℝ) ^ 3 * G12 u := by
    ext u; rw [← congr_fun hδ_12 u]; simp [δh, h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
  have hδ_13 : (fun u => δh u 1 3) = fun u => (u 0 : ℝ) ^ 3 * G13 u := by
    ext u; simp [δh, h₁, h₂, G13, B2_4, B3_4, jetDoubleNullMetric4,
      DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4,
      jetBeta2, jetBeta3, jetGamma23, jetGamma33]; ring
  have hδ_31 : (fun u => δh u 3 1) = fun u => (u 0 : ℝ) ^ 3 * G13 u := by
    ext u; rw [← congr_fun hδ_13 u]; simp [δh, h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
  have hδ_22 : (fun u => δh u 2 2) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h22 (projH4 u)) := by
    ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage5,
      DoubleNullJetData4.toStage4, doubleNullMetric4, jetGamma22]; ring
  have hδ_23 : (fun u => δh u 2 3) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h23 (projH4 u)) := by
    ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage5,
      DoubleNullJetData4.toStage4, doubleNullMetric4, jetGamma23]; ring
  have hδ_32 : (fun u => δh u 3 2) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h23 (projH4 u)) := by
    ext u; rw [← congr_fun hδ_23 u]; simp [δh, h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
  have hδ_33 : (fun u => δh u 3 3) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h33 (projH4 u)) := by
    ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage5,
      DoubleNullJetData4.toStage4, doubleNullMetric4, jetGamma33]; ring
  have hΓ_DΓ := dGamma_jet_toStage5_sub_toStage4 hJ hΩ₀_pos hdet0_pos
  have hΩ_d : DifferentiableAt ℝ J.Ω₀ z :=
    (hJ.hΩ₀.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg22_d : DifferentiableAt ℝ J.g22 z :=
    (hJ.hg22.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg23_d : DifferentiableAt ℝ J.g23 z :=
    (hJ.hg23.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg33_d : DifferentiableAt ℝ J.g33 z :=
    (hJ.hg33.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hh22_d : DifferentiableAt ℝ J.h22 z :=
    (hJ.hh22.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hh23_d : DifferentiableAt ℝ J.h23 z :=
    (hJ.hh23.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hh33_d : DifferentiableAt ℝ J.h33 z :=
    (hJ.hh33.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hΩ_ne : J.Ω₀ z ≠ 0 := ne_of_gt (hΩ₀_pos z hz)
  have hdet_ne : J.g22 z * J.g33 z - (J.g23 z) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos z hz)
  have hdenΩ_d : DifferentiableAt ℝ (fun w => 4 * (J.Ω₀ w) ^ 2) z := (hΩ_d.pow 2).const_mul 4
  have hdenΩ_ne : 4 * (J.Ω₀ z) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
  have hdenΔ_d : DifferentiableAt ℝ (fun w => 2 * (J.g22 w * J.g33 w - (J.g23 w) ^ 2)) z :=
    ((hg22_d.fun_mul hg33_d).sub (hg23_d.pow 2)).const_mul 2
  have hdenΔ_ne : 2 * (J.g22 z * J.g33 z - (J.g23 z) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hdet_ne
  have hDΓ_diff : ∀ σ a b : Fin 4,
      DifferentiableAt ℝ (fun w => stage2DeltaGamma4 J J.h22 J.h23 J.h33 w σ a b) z := by
    intro σ a b
    fin_cases σ <;> fin_cases a <;> fin_cases b <;>
      simp only [stage2DeltaGamma4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
        or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
    all_goals
      first
      | exact differentiableAt_const 0
      | exact diffAt_div4 hh22_d hdenΩ_d hdenΩ_ne
      | exact diffAt_div4 hh23_d hdenΩ_d hdenΩ_ne
      | exact diffAt_div4 hh33_d hdenΩ_d hdenΩ_ne
      | exact diffAt_div4 ((hg33_d.fun_mul hh22_d).sub (hg23_d.fun_mul hh23_d)) hdenΔ_d hdenΔ_ne
      | exact diffAt_div4 ((hg33_d.fun_mul hh23_d).sub (hg23_d.fun_mul hh33_d)) hdenΔ_d hdenΔ_ne
      | exact diffAt_div4 ((hg23_d.neg.fun_mul hh22_d).add (hg22_d.fun_mul hh23_d)) hdenΔ_d hdenΔ_ne
      | exact diffAt_div4 ((hg23_d.neg.fun_mul hh23_d).add (hg22_d.fun_mul hh33_d)) hdenΔ_d hdenΔ_ne
  -- Compute `pderiv4 0 (pderiv4 0 (christoffel4 h₁ · 0 ν μ - christoffel4 h₂ · 0 ν μ)) z`:
  have hp2_row0 :
      pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ)) z =
        if μ = 2 ∧ ν = 2 then pderiv4 1 J.h22 z / (4 * (J.Ω₀ z) ^ 2)
        else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then pderiv4 1 J.h23 z / (4 * (J.Ω₀ z) ^ 2)
        else if μ = 3 ∧ ν = 3 then pderiv4 1 J.h33 z / (4 * (J.Ω₀ z) ^ 2)
        else 0 := by
    have hF_cd : ContDiffOn ℝ 2
        (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) U :=
      (contDiffOn_christoffel4_nat 2 hU_open hc₁ hdet₁ 0 ν μ).sub
        (contDiffOn_christoffel4_nat 2 hU_open hc₂ hdet₂ 0 ν μ)
    let γ : ℝ → Vec4 := fun t => z + t • basisVec4 0
    have hγ_cd : ContDiff ℝ 2 γ :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hpz : projH4 z = z := projH4_eq_self hz0
    have hγ_cyl : ∀ t : ℝ, γ t ∈ cylH4 v_lo v_hi := fun t => by
      rw [← projH4_mem_cylH4]; simp [γ, projH4_add_smul_basis0, hpz, hz]
    have hγ_U : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
      hγ_cd.continuous.continuousAt.preimage_mem_nhds (hU_open.mem_nhds (by simpa [γ] using hz_U))
    have hG11_line : ∀ m : Fin 4, ContDiff ℝ 2 (fun t : ℝ => pderiv4 m G11 (γ t)) :=
      fun m => (contDiffOn_pderiv4_of_open 2 m hopen_cyl hG11_cd).comp_contDiff hγ_cd hγ_cyl
    have hG12_line : ∀ m : Fin 4, ContDiff ℝ 2 (fun t : ℝ => pderiv4 m G12 (γ t)) :=
      fun m => (contDiffOn_pderiv4_of_open 2 m hopen_cyl hG12_cd).comp_contDiff hγ_cd hγ_cyl
    have hG13_line : ∀ m : Fin 4, ContDiff ℝ 2 (fun t : ℝ => pderiv4 m G13 (γ t)) :=
      fun m => (contDiffOn_pderiv4_of_open 2 m hopen_cyl hG13_cd).comp_contDiff hγ_cd hγ_cyl
    have hδ_line : ∀ (t : ℝ) (m p q : Fin 4), m ≠ 0 → p ≠ 0 → q ≠ 0 →
        pderiv4 m (fun u => δh u p q) (γ t) =
          if p = 1 ∧ q = 1 then t ^ 3 * pderiv4 m G11 (γ t)
          else if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then t ^ 3 * pderiv4 m G12 (γ t)
          else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then t ^ 3 * pderiv4 m G13 (γ t)
          else if p = 2 ∧ q = 2 then t ^ 2 * ((1 / 2 : ℝ) * pderiv4 m J.h22 z)
          else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then t ^ 2 * ((1 / 2 : ℝ) * pderiv4 m J.h23 z)
          else t ^ 2 * ((1 / 2 : ℝ) * pderiv4 m J.h33 z) := by
      intro t m p q hm hp hq
      have ht_c := hγ_cyl t
      fin_cases p <;> fin_cases q <;> (try contradiction)
      · simp only [Fin.mk_one, Fin.isValue, and_self, ↓reduceIte]
        rw [hδ_11, pderiv4_ne_zero_u_pow_mul_general 3 hopen_cyl (hG11_cd.of_le (by norm_num))
          hz0 hm ht_c]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, and_false,
          and_self, true_or, ↓reduceIte]
        rw [hδ_12, pderiv4_ne_zero_u_pow_mul_general 3 hopen_cyl (hG12_cd.of_le (by norm_num))
          hz0 hm ht_c]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, and_false,
          and_self, or_false, true_or, ↓reduceIte]
        rw [hδ_13, pderiv4_ne_zero_u_pow_mul_general 3 hopen_cyl (hG13_cd.of_le (by norm_num))
          hz0 hm ht_c]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, false_and,
          and_self, or_true, ↓reduceIte]
        rw [hδ_21, pderiv4_ne_zero_u_pow_mul_general 3 hopen_cyl (hG12_cd.of_le (by norm_num))
          hz0 hm ht_c]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hδ_22, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 (hh22_d.const_mul _) hm t,
          pderiv4_const_mul hh22_d (1 / 2) m]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hδ_23, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 (hh23_d.const_mul _) hm t,
          pderiv4_const_mul hh23_d (1 / 2) m]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hδ_31, pderiv4_ne_zero_u_pow_mul_general 3 hopen_cyl (hG13_cd.of_le (by norm_num))
          hz0 hm ht_c]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hδ_32, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 (hh23_d.const_mul _) hm t,
          pderiv4_const_mul hh23_d (1 / 2) m]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hδ_33, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 (hh33_d.const_mul _) hm t,
          pderiv4_const_mul hh33_d (1 / 2) m]
    have hΓ_line : ∀ {t : ℝ}, γ t ∈ U →
        christoffel4 h₁ (γ t) 0 ν μ - christoffel4 h₂ (γ t) 0 ν μ =
          -(1 / (4 * (J.Ω₀ z) ^ 2)) * Real.exp (-2 * t * J.w1 z) *
            ((pderiv4 ν (fun u => δh u μ 1) (γ t) + pderiv4 μ (fun u => δh u ν 1) (γ t) -
                pderiv4 1 (fun u => δh u ν μ) (γ t)) +
             (t * J.b12 z + (1 / 2 : ℝ) * t ^ 2 * J.b22 z) *
               (pderiv4 ν (fun u => δh u μ 2) (γ t) + pderiv4 μ (fun u => δh u ν 2) (γ t) -
                 pderiv4 2 (fun u => δh u ν μ) (γ t)) +
             (t * J.b13 z + (1 / 2 : ℝ) * t ^ 2 * J.b23 z) *
               (pderiv4 ν (fun u => δh u μ 3) (γ t) + pderiv4 μ (fun u => δh u ν 3) (γ t) -
                 pderiv4 3 (fun u => δh u ν μ) (γ t))) := by
      intro t htU
      have hp : projH4 (γ t) = z := by simp [γ, projH4_add_smul_basis0, hpz]
      have hγ0 : (γ t) 0 = t := by simp [γ, basisVec4_apply, hz0]
      have hmem : projH4 (γ t) ∈ cylH4 v_lo v_hi := by rw [hp]; exact hz
      have hΩ1 : jetOmega4 J.toStage5 (γ t) ≠ 0 :=
        ne_of_gt (mul_pos (hΩ₀_pos _ hmem) (Real.exp_pos _))
      have hΩ2 : jetOmega4 J.toStage4 (γ t) ≠ 0 :=
        ne_of_gt (mul_pos (hΩ₀_pos _ hmem) (Real.exp_pos _))
      have hinv1 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage5) (β2 := jetBeta2 J.toStage5)
        (β3 := jetBeta3 J.toStage5) (γ22 := jetGamma22 J.toStage5) (γ23 := jetGamma23 J.toStage5)
        (γ33 := jetGamma33 J.toStage5) (z := γ t) hΩ1 (ne_of_gt htU.1.2.2)
      have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage4) (β2 := jetBeta2 J.toStage4)
        (β3 := jetBeta3 J.toStage4) (γ22 := jetGamma22 J.toStage4) (γ23 := jetGamma23 J.toStage4)
        (γ33 := jetGamma33 J.toStage4) (z := γ t) hΩ2 (ne_of_gt htU.2.2.2)
      change (h₁ (γ t))⁻¹ = _ at hinv1
      change (h₂ (γ t))⁻¹ = _ at hinv2
      have hd1 : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₁ u p q) (γ t) :=
        fun p q => ((hc₁ p q).contDiffAt (hU_open.mem_nhds htU)).differentiableAt (by norm_num)
      have hd2 : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₂ u p q) (γ t) :=
        fun p q => ((hc₂ p q).contDiffAt (hU_open.mem_nhds htU)).differentiableAt (by norm_num)
      have hpsub : ∀ m p q : Fin 4,
          pderiv4 m (fun u => δh u p q) (γ t) =
            pderiv4 m (fun u => h₁ u p q) (γ t) - pderiv4 m (fun u => h₂ u p q) (γ t) :=
        fun m p q => pderiv4_sub (hd1 p q) (hd2 p q) m
      have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
        rw [sq, ← Real.exp_add]; ring_nf
      have hexp_inv : (2 * ((J.Ω₀ z) ^ 2 * Real.exp (2 * (t * J.w1 z))))⁻¹ =
          (1 / (2 * (J.Ω₀ z) ^ 2)) * Real.exp (-2 * t * J.w1 z) := by
        have h1 : Real.exp (-2 * t * J.w1 z) = (Real.exp (2 * (t * J.w1 z)))⁻¹ := by
          rw [show -2 * t * J.w1 z = -(2 * (t * J.w1 z)) by ring, Real.exp_neg]
        have h2 : Real.exp (2 * (t * J.w1 z)) ≠ 0 := Real.exp_ne_zero _
        rw [h1]; field_simp [hΩ_ne, h2]
      unfold christoffel4
      rw [hinv1, hinv2]
      simp only [Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
        jetOmega4, jetBeta2, jetBeta3, DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4,
        hp, hγ0, mul_one, mul_zero, add_zero,
        mul_pow, hsq_exp, one_div, hexp_inv, hpsub]
      ring
    let c₂_val : ℝ :=
      if μ = 2 ∧ ν = 2 then pderiv4 1 J.h22 z / (8 * (J.Ω₀ z) ^ 2)
      else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then pderiv4 1 J.h23 z / (8 * (J.Ω₀ z) ^ 2)
      else if μ = 3 ∧ ν = 3 then pderiv4 1 J.h33 z / (8 * (J.Ω₀ z) ^ 2)
      else 0
    let d3_rem : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ := fun t m p q =>
      if p = 1 ∧ q = 1 then pderiv4 m G11 (γ t)
      else if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then pderiv4 m G12 (γ t)
      else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then pderiv4 m G13 (γ t)
      else 0
    let d2_rem : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ := fun t m p q =>
      if p = 1 ∧ q = 1 then t * pderiv4 m G11 (γ t)
      else if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then t * pderiv4 m G12 (γ t)
      else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then t * pderiv4 m G13 (γ t)
      else if p = 2 ∧ q = 2 then (1 / 2 : ℝ) * pderiv4 m J.h22 z
      else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then (1 / 2 : ℝ) * pderiv4 m J.h23 z
      else (1 / 2 : ℝ) * pderiv4 m J.h33 z
    let ψ_rem : Fin 4 → Fin 4 → ℝ → ℝ := fun a b t =>
      -(1 / (4 * (J.Ω₀ z) ^ 2)) * Real.exp (-2 * t * J.w1 z) *
        ((d3_rem t b a 1 + d3_rem t a b 1 - d3_rem t 1 b a) +
          (J.b12 z + (1 / 2 : ℝ) * t * J.b22 z) *
            (d2_rem t b a 2 + d2_rem t a b 2 - d2_rem t 2 b a) +
          (J.b13 z + (1 / 2 : ℝ) * t * J.b23 z) *
            (d2_rem t b a 3 + d2_rem t a b 3 - d2_rem t 3 b a))
    have hψ_cd : ContDiff ℝ 2 (ψ_rem μ ν) := by
      have hexp_c : ContDiff ℝ 2 (fun t : ℝ =>
          -(1 / (4 * (J.Ω₀ z) ^ 2)) * Real.exp (-2 * t * J.w1 z)) := by fun_prop
      have hb2_c : ContDiff ℝ 2 (fun t : ℝ => J.b12 z + (1 / 2 : ℝ) * t * J.b22 z) := by fun_prop
      have hb3_c : ContDiff ℝ 2 (fun t : ℝ => J.b13 z + (1 / 2 : ℝ) * t * J.b23 z) := by fun_prop
      have hd3_c : ∀ m p q : Fin 4, ContDiff ℝ 2 (fun t : ℝ => d3_rem t m p q) := by
        intro m p q
        dsimp only [d3_rem]
        fin_cases p <;> fin_cases q <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
            and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or,
            ↓reduceIte] <;>
          first
          | exact contDiff_const
          | exact hG11_line m
          | exact hG12_line m
          | exact hG13_line m
      have hd2_c : ∀ m p q : Fin 4, ContDiff ℝ 2 (fun t : ℝ => d2_rem t m p q) := by
        intro m p q
        dsimp only [d2_rem]
        fin_cases p <;> fin_cases q <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
            and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or,
            ↓reduceIte] <;>
          first
          | exact contDiff_const
          | exact contDiff_id.mul (hG11_line m)
          | exact contDiff_id.mul (hG12_line m)
          | exact contDiff_id.mul (hG13_line m)
      dsimp only [ψ_rem]
      exact hexp_c.mul
        ((((hd3_c ν μ 1).add (hd3_c μ ν 1)).sub (hd3_c 1 ν μ)).add
          (hb2_c.mul (((hd2_c ν μ 2).add (hd2_c μ ν 2)).sub (hd2_c 2 ν μ))) |>.add
          (hb3_c.mul (((hd2_c ν μ 3).add (hd2_c μ ν 3)).sub (hd2_c 3 ν μ))))
    have h2c : pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ)) z =
        2 * c₂_val := by
      refine pderiv4_zero_two_eq_of_line hU_open hF_cd hz_U (α := -2 * J.w1 z) hψ_cd ?_
      filter_upwards [hγ_U] with t htU
      rw [hΓ_line htU,
        hδ_line t ν μ 1 hν hμ (by decide), hδ_line t μ ν 1 hμ hν (by decide),
        hδ_line t 1 ν μ (by decide) hν hμ,
        hδ_line t ν μ 2 hν hμ (by decide), hδ_line t μ ν 2 hμ hν (by decide),
        hδ_line t 2 ν μ (by decide) hν hμ,
        hδ_line t ν μ 3 hν hμ (by decide), hδ_line t μ ν 3 hμ hν (by decide),
        hδ_line t 3 ν μ (by decide) hν hμ]
      rw [show (-2 * J.w1 z) * t = -2 * t * J.w1 z by ring]
      fin_cases μ <;> fin_cases ν <;> (try contradiction) <;>
        (dsimp only [c₂_val, ψ_rem, d3_rem, d2_rem];
         generalize pderiv4 1 G11 (γ t) = g11_1, pderiv4 2 G11 (γ t) = g11_2,
           pderiv4 3 G11 (γ t) = g11_3, pderiv4 1 G12 (γ t) = g12_1,
           pderiv4 2 G12 (γ t) = g12_2, pderiv4 3 G12 (γ t) = g12_3,
           pderiv4 1 G13 (γ t) = g13_1, pderiv4 2 G13 (γ t) = g13_2,
           pderiv4 3 G13 (γ t) = g13_3, Real.exp (-2 * t * J.w1 z) = eexp;
         simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
           and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or,
           ↓reduceIte];
         ring)
    rw [h2c]
    dsimp only [c₂_val]
    split_ifs <;> ring
  rw [pderiv4_zero_ricci4_sub_of_dGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂
    (fun w hw hw0 σ a b => (hΓ_DΓ w hw hw0 σ a b).1)
    (fun w hw hw0 σ a b => (hΓ_DΓ w hw hw0 σ a b).2) hz_U hz0 hDΓ_diff μ hν,
    hp2_row0, ← add_sub_assoc, ← add_assoc, ← add_assoc]
  exact stage2DeltaGamma4_ricci_algebra hΩ_d hh22_d hh23_d hh33_d hΩ_ne hdet_ne
    (fun hidx => christoffel4_jet_tangential_eq_stage0
      (hJ.of_le (by norm_num)).toStage4 hΩ₀_pos hg22_pos hdet0_pos hz hz0 hidx)
    hμ hν

end TruthMines.SubextremalKerrHorizonGluing
