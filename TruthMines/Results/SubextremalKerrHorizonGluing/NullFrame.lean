module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarMatching

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 2. Null-Frame Gram Solver and Polynomial Pullback Perturbation Identities -/

/-- Tangent vector fields `V_i(w) = ∂_i Φ₀(projH4 w)` (`i ∈ {1, 2, 3}`) along a `projH4`-invariant
hypersurface map `Φ₀ : Vec4 → Vec4`. -/
def sliceTangentVec4 (Φ₀ : Vec4 → Vec4) (i : Fin 4) (w : Vec4) : Vec4 :=
  WithLp.toLp 2 fun α : Fin 4 => pderiv4 i (fun u => Φ₀ u α) (projH4 w)

lemma sliceTangentVec4_projH4 (Φ₀ : Vec4 → Vec4) (i : Fin 4) (w : Vec4) :
    sliceTangentVec4 Φ₀ i (projH4 w) = sliceTangentVec4 Φ₀ i w := by
  simp [sliceTangentVec4]

lemma contDiffOn_sliceTangentVec4 {r : ℕ} {v_lo v_hi : ℝ} {Φ₀ : Vec4 → Vec4}
    (hΦ₀ : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ₀ (cylH4 v_lo v_hi)) (i : Fin 4) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (sliceTangentVec4 Φ₀ i) (cylH4 v_lo v_hi) := by
  have hopen := isOpen_cylH4 v_lo v_hi
  have hcomp : ∀ α : Fin 4,
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
        (fun w => pderiv4 i (fun u => Φ₀ u α) (projH4 w)) (cylH4 v_lo v_hi) := fun α => by
    have hα : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun u => Φ₀ u α)
        (cylH4 v_lo v_hi) := (coordCLM4 α).contDiff.comp_contDiffOn hΦ₀
    exact cd_projH4 (contDiffOn_pderiv4_of_open r i hopen hα)
  have heq : sliceTangentVec4 Φ₀ i =
      fun w => ∑ α : Fin 4, (pderiv4 i (fun u => Φ₀ u α) (projH4 w)) • basisVec4 α := by
    ext w β
    simp [sliceTangentVec4, Fin.sum_univ_four, basisVec4_apply]
    fin_cases β <;> simp
  rw [heq]
  exact ContDiffOn.sum fun α _ => (hcomp α).smul contDiffOn_const

/-- Induced bilinear pairing `⟨A, B⟩_{g_K(Φ₀(projH4 w))}` along `Φ₀`. -/
def slicePair4 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) (A B : Vec4) : ℝ :=
  bilinForm4 (g_K (Φ₀ (projH4 w))) A B

lemma slicePair4_projH4 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) (A B : Vec4) :
    slicePair4 g_K Φ₀ (projH4 w) A B = slicePair4 g_K Φ₀ w A B := by
  simp [slicePair4]

lemma slicePair4_symm {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm) (A B : Vec4) :
    slicePair4 g_K Φ₀ w A B = slicePair4 g_K Φ₀ w B A := by
  unfold slicePair4 bilinForm4
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  have h1 : g_K (Φ₀ (projH4 w)) β α = g_K (Φ₀ (projH4 w)) α β :=
    congr_fun (congr_fun hsym α) β
  rw [h1]; ring

lemma slicePair4_add_left (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) (A₁ A₂ B : Vec4) :
    slicePair4 g_K Φ₀ w (A₁ + A₂) B = slicePair4 g_K Φ₀ w A₁ B + slicePair4 g_K Φ₀ w A₂ B := by
  unfold slicePair4 bilinForm4
  simp only [PiLp.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => by ring

lemma slicePair4_sub_left (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) (A₁ A₂ B : Vec4) :
    slicePair4 g_K Φ₀ w (A₁ - A₂) B = slicePair4 g_K Φ₀ w A₁ B - slicePair4 g_K Φ₀ w A₂ B := by
  unfold slicePair4 bilinForm4
  simp only [PiLp.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => by ring

lemma slicePair4_smul_left (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) (c : ℝ) (A B : Vec4) :
    slicePair4 g_K Φ₀ w (c • A) B = c * slicePair4 g_K Φ₀ w A B := by
  unfold slicePair4 bilinForm4
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

lemma contDiffOn_slicePair4 {r : WithTop ℕ∞} {W : Set Vec4} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {A B : Vec4 → Vec4}
    (hgK : ∀ α β : Fin 4, ContDiffOn ℝ r (fun z => g_K z α β) U_K)
    (hΦ₀ : ContDiffOn ℝ r (fun w => Φ₀ (projH4 w)) W)
    (hmaps : MapsTo (fun w => Φ₀ (projH4 w)) W U_K)
    (hA : ContDiffOn ℝ r A W) (hB : ContDiffOn ℝ r B W) :
    ContDiffOn ℝ r (fun w => slicePair4 g_K Φ₀ w (A w) (B w)) W := by
  unfold slicePair4 bilinForm4
  refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
  have hgαβ := (hgK α β).comp hΦ₀ hmaps
  have hAα := (coordCLM4 α).contDiff.comp_contDiffOn hA
  have hBβ := (coordCLM4 β).contDiff.comp_contDiffOn hB
  exact (hgαβ.mul hAα).mul hBβ

/-- Unique ingoing null normal `Φ₁(w)` along `Φ₀` built from `e_r = basisVec4 1` and lapse `Ω₀(w)`:
satisfies `⟨Φ₁, Φ₁⟩ = 0`, `⟨Φ₁, V₁⟩ = -2 Ω₀²`, `⟨Φ₁, V₂⟩ = 0`, `⟨Φ₁, V₃⟩ = 0`. -/
def nullSlicePhi1 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (Ω₀ : Vec4 → ℝ) (w : Vec4) : Vec4 :=
  let p := projH4 w
  let V₁ := sliceTangentVec4 Φ₀ 1 p
  let V₂ := sliceTangentVec4 Φ₀ 2 p
  let V₃ := sliceTangentVec4 Φ₀ 3 p
  let g22 := slicePair4 g_K Φ₀ p V₂ V₂
  let g23 := slicePair4 g_K Φ₀ p V₂ V₃
  let g33 := slicePair4 g_K Φ₀ p V₃ V₃
  let Δ₀ := g22 * g33 - g23 ^ 2
  let er := basisVec4 1
  let er2 := slicePair4 g_K Φ₀ p er V₂
  let er3 := slicePair4 g_K Φ₀ p er V₃
  let c2 := (g33 * er2 - g23 * er3) / Δ₀
  let c3 := (-g23 * er2 + g22 * er3) / Δ₀
  let er_perp := er - c2 • V₂ - c3 • V₃
  let cr := slicePair4 g_K Φ₀ p er V₁
  let E_tilde := (-2 * (Ω₀ p) ^ 2 / cr) • er_perp
  E_tilde + (slicePair4 g_K Φ₀ p E_tilde E_tilde / (4 * (Ω₀ p) ^ 2)) • V₁

lemma nullSlicePhi1_projH4 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (Ω₀ : Vec4 → ℝ) (w : Vec4) :
    nullSlicePhi1 g_K Φ₀ Ω₀ (projH4 w) = nullSlicePhi1 g_K Φ₀ Ω₀ w := by
  simp [nullSlicePhi1]

lemma nullSlicePhi1_pairings {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {Ω₀ : Vec4 → ℝ} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm)
    (hΩ : Ω₀ (projH4 w) ≠ 0)
    (hV11 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 1 w) = 0)
    (hV12 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 2 w) = 0)
    (hV13 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 3 w) = 0)
    (hdet0 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 2 w) *
        slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 3 w) (sliceTangentVec4 Φ₀ 3 w) -
      (slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 3 w)) ^ 2 ≠ 0)
    (hcr : slicePair4 g_K Φ₀ w (basisVec4 1) (sliceTangentVec4 Φ₀ 1 w) ≠ 0) :
    let Φ₁ := nullSlicePhi1 g_K Φ₀ Ω₀ w
    slicePair4 g_K Φ₀ w Φ₁ Φ₁ = 0 ∧
    slicePair4 g_K Φ₀ w Φ₁ (sliceTangentVec4 Φ₀ 1 w) = -2 * (Ω₀ (projH4 w)) ^ 2 ∧
    slicePair4 g_K Φ₀ w Φ₁ (sliceTangentVec4 Φ₀ 2 w) = 0 ∧
    slicePair4 g_K Φ₀ w Φ₁ (sliceTangentVec4 Φ₀ 3 w) = 0 := by
  intro Φ₁
  have hsp : ∀ A B, slicePair4 g_K Φ₀ (projH4 w) A B = slicePair4 g_K Φ₀ w A B :=
    fun A B => slicePair4_projH4 g_K Φ₀ w A B
  have hVp : ∀ i, sliceTangentVec4 Φ₀ i (projH4 w) = sliceTangentVec4 Φ₀ i w :=
    fun i => sliceTangentVec4_projH4 Φ₀ i w
  let p := projH4 w
  set V₁ := sliceTangentVec4 Φ₀ 1 w
  set V₂ := sliceTangentVec4 Φ₀ 2 w
  set V₃ := sliceTangentVec4 Φ₀ 3 w
  have hV21 : slicePair4 g_K Φ₀ w V₂ V₁ = 0 := (slicePair4_symm hsym V₂ V₁).trans hV12
  have hV31 : slicePair4 g_K Φ₀ w V₃ V₁ = 0 := (slicePair4_symm hsym V₃ V₁).trans hV13
  set g22 := slicePair4 g_K Φ₀ w V₂ V₂
  set g23 := slicePair4 g_K Φ₀ w V₂ V₃
  set g33 := slicePair4 g_K Φ₀ w V₃ V₃
  have hg32 : slicePair4 g_K Φ₀ w V₃ V₂ = g23 := slicePair4_symm hsym V₃ V₂
  set Δ₀ := g22 * g33 - g23 ^ 2
  set er := basisVec4 1
  set er2 := slicePair4 g_K Φ₀ w er V₂
  set er3 := slicePair4 g_K Φ₀ w er V₃
  set c2 := (g33 * er2 - g23 * er3) / Δ₀
  set c3 := (-g23 * er2 + g22 * er3) / Δ₀
  set er_perp := er - c2 • V₂ - c3 • V₃
  set cr := slicePair4 g_K Φ₀ w er V₁
  set E_tilde := (-2 * (Ω₀ p) ^ 2 / cr) • er_perp
  set lam := slicePair4 g_K Φ₀ w E_tilde E_tilde / (4 * (Ω₀ p) ^ 2)
  have hΦ₁_eq : Φ₁ = E_tilde + lam • V₁ := by
    simp only [Φ₁, nullSlicePhi1, hVp, hsp]; rfl
  have her_p1 : slicePair4 g_K Φ₀ w er_perp V₁ = cr := by
    dsimp only [er_perp]
    rw [slicePair4_sub_left, slicePair4_sub_left, slicePair4_smul_left, slicePair4_smul_left,
      hV21, hV31]
    ring
  have her_p2 : slicePair4 g_K Φ₀ w er_perp V₂ = 0 := by
    dsimp only [er_perp, c2, c3]
    rw [slicePair4_sub_left, slicePair4_sub_left, slicePair4_smul_left, slicePair4_smul_left, hg32]
    change er2 - ((g33 * er2 - g23 * er3) / Δ₀) * g22 - ((-g23 * er2 + g22 * er3) / Δ₀) * g23 = 0
    have hΔ : Δ₀ = g22 * g33 - g23 ^ 2 := rfl
    field_simp [hdet0]; rw [hΔ]; ring
  have her_p3 : slicePair4 g_K Φ₀ w er_perp V₃ = 0 := by
    dsimp only [er_perp, c2, c3]
    rw [slicePair4_sub_left, slicePair4_sub_left, slicePair4_smul_left, slicePair4_smul_left]
    change er3 - ((g33 * er2 - g23 * er3) / Δ₀) * g23 - ((-g23 * er2 + g22 * er3) / Δ₀) * g33 = 0
    have hΔ : Δ₀ = g22 * g33 - g23 ^ 2 := rfl
    field_simp [hdet0]; rw [hΔ]; ring
  have hEt_1 : slicePair4 g_K Φ₀ w E_tilde V₁ = -2 * (Ω₀ p) ^ 2 := by
    dsimp only [E_tilde]
    rw [slicePair4_smul_left, her_p1]
    field_simp [hcr]
  have hEt_2 : slicePair4 g_K Φ₀ w E_tilde V₂ = 0 := by
    dsimp only [E_tilde]; rw [slicePair4_smul_left, her_p2, mul_zero]
  have hEt_3 : slicePair4 g_K Φ₀ w E_tilde V₃ = 0 := by
    dsimp only [E_tilde]; rw [slicePair4_smul_left, her_p3, mul_zero]
  have h1 : slicePair4 g_K Φ₀ w Φ₁ V₁ = -2 * (Ω₀ p) ^ 2 := by
    rw [hΦ₁_eq, slicePair4_add_left, hEt_1, slicePair4_smul_left, hV11]; ring
  have h2 : slicePair4 g_K Φ₀ w Φ₁ V₂ = 0 := by
    rw [hΦ₁_eq, slicePair4_add_left, hEt_2, slicePair4_smul_left, hV12]; ring
  have h3 : slicePair4 g_K Φ₀ w Φ₁ V₃ = 0 := by
    rw [hΦ₁_eq, slicePair4_add_left, hEt_3, slicePair4_smul_left, hV13]; ring
  have h0 : slicePair4 g_K Φ₀ w Φ₁ Φ₁ = 0 := by
    have hΩ4 : 4 * (Ω₀ p) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ)
    rw [hΦ₁_eq, slicePair4_add_left,
      slicePair4_symm hsym E_tilde (E_tilde + lam • V₁), slicePair4_add_left,
      slicePair4_smul_left _ _ _ lam V₁,
      slicePair4_smul_left _ _ _ lam V₁,
      slicePair4_symm hsym V₁ (E_tilde + lam • V₁), slicePair4_add_left,
      slicePair4_smul_left _ _ _ lam V₁,
      slicePair4_symm hsym V₁ E_tilde, hEt_1, hV11]
    dsimp only [lam, p] at *
    field_simp [hΩ, hΩ4]; ring
  exact ⟨h0, h1, h2, h3⟩

/-- Explicit `4 × 4` Gram solver reconstructing the unique vector `W` in `span(Φ₁, V₁, V₂, V₃)`
with prescribed pairings `⟨W, Φ₁⟩ = a₀`, `⟨W, V₁⟩ = a₁`, `⟨W, V₂⟩ = a₂`, `⟨W, V₃⟩ = a₃`. -/
def gramSolve4 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (Ω₀ : Vec4 → ℝ)
    (w : Vec4) (a₀ a₁ a₂ a₃ : ℝ) : Vec4 :=
  let p := projH4 w
  let Φ₁ := nullSlicePhi1 g_K Φ₀ Ω₀ p
  let V₁ := sliceTangentVec4 Φ₀ 1 p
  let V₂ := sliceTangentVec4 Φ₀ 2 p
  let V₃ := sliceTangentVec4 Φ₀ 3 p
  let g22 := slicePair4 g_K Φ₀ p V₂ V₂
  let g23 := slicePair4 g_K Φ₀ p V₂ V₃
  let g33 := slicePair4 g_K Φ₀ p V₃ V₃
  let Δ₀ := g22 * g33 - g23 ^ 2
  (-a₁ / (2 * (Ω₀ p) ^ 2)) • Φ₁ +
    (-a₀ / (2 * (Ω₀ p) ^ 2)) • V₁ +
    ((g33 * a₂ - g23 * a₃) / Δ₀) • V₂ +
    ((-g23 * a₂ + g22 * a₃) / Δ₀) • V₃

lemma gramSolve4_pairings {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {Ω₀ : Vec4 → ℝ} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm)
    (hΩ : Ω₀ (projH4 w) ≠ 0)
    (hV11 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 1 w) = 0)
    (hV12 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 2 w) = 0)
    (hV13 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 3 w) = 0)
    (hdet0 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 2 w) *
        slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 3 w) (sliceTangentVec4 Φ₀ 3 w) -
      (slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 3 w)) ^ 2 ≠ 0)
    (hcr : slicePair4 g_K Φ₀ w (basisVec4 1) (sliceTangentVec4 Φ₀ 1 w) ≠ 0)
    (a₀ a₁ a₂ a₃ : ℝ) :
    let W := gramSolve4 g_K Φ₀ Ω₀ w a₀ a₁ a₂ a₃
    slicePair4 g_K Φ₀ w W (nullSlicePhi1 g_K Φ₀ Ω₀ w) = a₀ ∧
    slicePair4 g_K Φ₀ w W (sliceTangentVec4 Φ₀ 1 w) = a₁ ∧
    slicePair4 g_K Φ₀ w W (sliceTangentVec4 Φ₀ 2 w) = a₂ ∧
    slicePair4 g_K Φ₀ w W (sliceTangentVec4 Φ₀ 3 w) = a₃ := by
  intro W
  obtain ⟨hΦ00, hΦ01, hΦ02, hΦ03⟩ :=
    nullSlicePhi1_pairings hsym hΩ hV11 hV12 hV13 hdet0 hcr
  have hsp : ∀ A B, slicePair4 g_K Φ₀ (projH4 w) A B = slicePair4 g_K Φ₀ w A B :=
    fun A B => slicePair4_projH4 g_K Φ₀ w A B
  have hVp : ∀ i, sliceTangentVec4 Φ₀ i (projH4 w) = sliceTangentVec4 Φ₀ i w :=
    fun i => sliceTangentVec4_projH4 Φ₀ i w
  have hΦp : nullSlicePhi1 g_K Φ₀ Ω₀ (projH4 w) = nullSlicePhi1 g_K Φ₀ Ω₀ w :=
    nullSlicePhi1_projH4 g_K Φ₀ Ω₀ w
  let p := projH4 w
  have h2Ω : 2 * (Ω₀ p) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ)
  set Φ₁ := nullSlicePhi1 g_K Φ₀ Ω₀ w
  set V₁ := sliceTangentVec4 Φ₀ 1 w
  set V₂ := sliceTangentVec4 Φ₀ 2 w
  set V₃ := sliceTangentVec4 Φ₀ 3 w
  have hV10 : slicePair4 g_K Φ₀ w V₁ Φ₁ = -2 * (Ω₀ p) ^ 2 :=
    (slicePair4_symm hsym V₁ Φ₁).trans hΦ01
  have hV20 : slicePair4 g_K Φ₀ w V₂ Φ₁ = 0 := (slicePair4_symm hsym V₂ Φ₁).trans hΦ02
  have hV30 : slicePair4 g_K Φ₀ w V₃ Φ₁ = 0 := (slicePair4_symm hsym V₃ Φ₁).trans hΦ03
  have hV21 : slicePair4 g_K Φ₀ w V₂ V₁ = 0 := (slicePair4_symm hsym V₂ V₁).trans hV12
  have hV31 : slicePair4 g_K Φ₀ w V₃ V₁ = 0 := (slicePair4_symm hsym V₃ V₁).trans hV13
  set g22 := slicePair4 g_K Φ₀ w V₂ V₂
  set g23 := slicePair4 g_K Φ₀ w V₂ V₃
  set g33 := slicePair4 g_K Φ₀ w V₃ V₃
  have hg32 : slicePair4 g_K Φ₀ w V₃ V₂ = g23 := slicePair4_symm hsym V₃ V₂
  set Δ₀ := g22 * g33 - g23 ^ 2
  have hW_eq : W = (-a₁ / (2 * (Ω₀ p) ^ 2)) • Φ₁ + (-a₀ / (2 * (Ω₀ p) ^ 2)) • V₁ +
      ((g33 * a₂ - g23 * a₃) / Δ₀) • V₂ + ((-g23 * a₂ + g22 * a₃) / Δ₀) • V₃ := by
    simp only [W, gramSolve4, hVp, hsp, hΦp]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hW_eq, slicePair4_add_left, slicePair4_add_left, slicePair4_add_left,
      slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left,
      hΦ00, hV10, hV20, hV30]
    dsimp only [p] at *
    field_simp [hΩ, h2Ω]; ring
  · rw [hW_eq, slicePair4_add_left, slicePair4_add_left, slicePair4_add_left,
      slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left,
      hΦ01, hV11, hV21, hV31]
    dsimp only [p] at *
    field_simp [hΩ, h2Ω]; ring
  · rw [hW_eq, slicePair4_add_left, slicePair4_add_left, slicePair4_add_left,
      slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left,
      hΦ02, hV12, hg32]
    change _ + _ + ((g33 * a₂ - g23 * a₃) / Δ₀) * g22 + ((-g23 * a₂ + g22 * a₃) / Δ₀) * g23 = a₂
    have hΔ : Δ₀ = g22 * g33 - g23 ^ 2 := rfl
    field_simp [hdet0]; rw [hΔ]; ring
  · rw [hW_eq, slicePair4_add_left, slicePair4_add_left, slicePair4_add_left,
      slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left,
      hΦ03, hV13]
    change _ + _ + ((g33 * a₂ - g23 * a₃) / Δ₀) * g23 + ((-g23 * a₂ + g22 * a₃) / Δ₀) * g33 = a₃
    have hΔ : Δ₀ = g22 * g33 - g23 ^ 2 := rfl
    field_simp [hdet0]; rw [hΔ]; ring

/-- Nondegeneracy / uniqueness in `span(Φ₁, V₁, V₂, V₃)`: if `(g_K (Φ₀ (projH4 w))).det ≠ 0` and a
vector `Z : Vec4` pairs to zero with `Φ₁, V₁, V₂, V₃`, then `Z = 0`. -/
lemma eq_zero_of_slicePair4_zero {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4} {Ω₀ : Vec4 → ℝ} {w : Vec4}
    (hsym : (g_K (Φ₀ (projH4 w))).IsSymm)
    (hdet_gK : (g_K (Φ₀ (projH4 w))).det ≠ 0)
    (hΩ : Ω₀ (projH4 w) ≠ 0)
    (hV11 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 1 w) = 0)
    (hV12 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 2 w) = 0)
    (hV13 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 1 w) (sliceTangentVec4 Φ₀ 3 w) = 0)
    (hdet0 : slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 2 w) *
        slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 3 w) (sliceTangentVec4 Φ₀ 3 w) -
      (slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 3 w)) ^ 2 ≠ 0)
    (hcr : slicePair4 g_K Φ₀ w (basisVec4 1) (sliceTangentVec4 Φ₀ 1 w) ≠ 0)
    {Z : Vec4}
    (hZ0 : slicePair4 g_K Φ₀ w Z (nullSlicePhi1 g_K Φ₀ Ω₀ w) = 0)
    (hZ1 : slicePair4 g_K Φ₀ w Z (sliceTangentVec4 Φ₀ 1 w) = 0)
    (hZ2 : slicePair4 g_K Φ₀ w Z (sliceTangentVec4 Φ₀ 2 w) = 0)
    (hZ3 : slicePair4 g_K Φ₀ w Z (sliceTangentVec4 Φ₀ 3 w) = 0) :
    Z = 0 := by
  set G := g_K (Φ₀ (projH4 w))
  let F_vec : Fin 4 → Vec4 :=
    ![nullSlicePhi1 g_K Φ₀ Ω₀ w, sliceTangentVec4 Φ₀ 1 w,
      sliceTangentVec4 Φ₀ 2 w, sliceTangentVec4 Φ₀ 3 w]
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun α j => F_vec j α
  obtain ⟨hΦ00, hΦ01, hΦ02, hΦ03⟩ :=
    nullSlicePhi1_pairings hsym hΩ hV11 hV12 hV13 hdet0 hcr
  let M_gram : Matrix (Fin 4) (Fin 4) ℝ := Bᵀ * G * B
  have hM_eq : M_gram =
      doubleNullMetric4 (fun _ => Ω₀ (projH4 w)) (fun _ => 0) (fun _ => 0)
        (fun _ => slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 2 w))
        (fun _ => slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 3 w))
        (fun _ => slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 3 w) (sliceTangentVec4 Φ₀ 3 w)) w := by
    ext i j
    have hpair : M_gram i j = slicePair4 g_K Φ₀ w (F_vec i) (F_vec j) := by
      simp only [M_gram, B, slicePair4, bilinForm4, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hpair]
    fin_cases i <;> fin_cases j <;>
      dsimp only [F_vec, doubleNullMetric4] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply,
        zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, neg_zero]
    · exact hΦ00
    · exact hΦ01
    · exact hΦ02
    · exact hΦ03
    · exact (slicePair4_symm hsym _ _).trans hΦ01
    · exact hV11
    · exact hV12
    · exact hV13
    · exact (slicePair4_symm hsym _ _).trans hΦ02
    · exact (slicePair4_symm hsym _ _).trans hV12
    · rfl
    · rfl
    · exact (slicePair4_symm hsym _ _).trans hΦ03
    · exact (slicePair4_symm hsym _ _).trans hV13
    · exact slicePair4_symm hsym _ _
    · rfl
  have hM_det : M_gram.det ≠ 0 := by
    have hdet_val : M_gram.det =
        -4 * (Ω₀ (projH4 w)) ^ 4 *
          (slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 2 w) *
           slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 3 w) (sliceTangentVec4 Φ₀ 3 w) -
           (slicePair4 g_K Φ₀ w (sliceTangentVec4 Φ₀ 2 w) (sliceTangentVec4 Φ₀ 3 w)) ^ 2) := by
      rw [hM_eq, Matrix.det_succ_row_zero]
      simp [doubleNullMetric4, Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
      ring
    rw [hdet_val]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hΩ)) hdet0
  have hB_det : B.det ≠ 0 := by
    intro hB0
    apply hM_det
    dsimp [M_gram]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hB0, zero_mul, zero_mul]
  let z_vec : Fin 4 → ℝ := fun α => Z α
  have hGB_unit : IsUnit (G * B).det := by
    rw [Matrix.det_mul]
    exact IsUnit.mul (isUnit_iff_ne_zero.mpr hdet_gK) (isUnit_iff_ne_zero.mpr hB_det)
  have hmul0 : z_vec ᵥ* (G * B) = 0 := by
    ext j
    change ∑ α : Fin 4, Z α * (∑ β : Fin 4, G α β * F_vec j β) = 0
    have hrw : (∑ α : Fin 4, Z α * (∑ β : Fin 4, G α β * F_vec j β)) =
        slicePair4 g_K Φ₀ w Z (F_vec j) := by
      unfold slicePair4 bilinForm4
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by dsimp [G]; ring
    rw [hrw]
    fin_cases j
    · exact hZ0
    · exact hZ1
    · exact hZ2
    · exact hZ3
  have hz0 : z_vec = 0 := by
    calc z_vec = z_vec ᵥ* (1 : Matrix (Fin 4) (Fin 4) ℝ) := (Matrix.vecMul_one z_vec).symm
      _ = z_vec ᵥ* ((G * B) * (G * B)⁻¹) := by rw [Matrix.mul_nonsing_inv (G * B) hGB_unit]
      _ = (z_vec ᵥ* (G * B)) ᵥ* (G * B)⁻¹ := (Matrix.vecMul_vecMul z_vec (G * B) (G * B)⁻¹).symm
      _ = 0 ᵥ* (G * B)⁻¹ := by rw [hmul0]
      _ = 0 := Matrix.zero_vecMul _
  ext α
  exact congr_fun hz0 α

/-- Covariant curve acceleration `(∇_{V₁} V₁)^σ = ∂₁ V₁^σ + Γ^σ_{αβ}(g_K, Φ₀(p)) V₁^α V₁^β` along
`v ↦ Φ₀(0, v, X, Y)` (`p = projH4 w`). -/
def covAccel1Vec4 (g_K : Sym2Field4) (Φ₀ : Vec4 → Vec4) (w : Vec4) : Vec4 :=
  let p := projH4 w
  let V₁ := sliceTangentVec4 Φ₀ 1 p
  WithLp.toLp 2 fun σ : Fin 4 =>
    pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u σ) p +
      ∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β

/-- **Universal Covariant-Acceleration Pairing Identity**:
For any `C^1` vector field `W : Vec4 → Vec4` on `cylH4 v_lo v_hi`, if `Φ₀` maps `cylH4 v_lo v_hi`
smoothly into `U_K` (`g_K` symmetric, `C^1`, invertible on `U_K`) and satisfies
`Φ₀ (projH4 u) = Φ₀ u` and `covAccel1Vec4 g_K Φ₀ p = κ • V₁ p`, then at `p = projH4 w`:
`∑_{μ,α,β} ∂_μ(g_K)_{αβ}(Φ₀ p) W^μ(p) V₁^α(p) V₁^β(p) + 2 ∑_{α,β} (g_K(Φ₀ p))_{αβ} ∂₁ W^α(p) V₁^β(p)
  = 2 (∂₁ ⟨W, V₁⟩(p) - κ ⟨W, V₁⟩(p))`. -/
lemma covAccel1_pairing_identity4 {v_lo v_hi κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ W : Vec4 → Vec4}
    (hUK : IsOpen U_K)
    (hgK_cd : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun z => g_K z α β) U_K)
    (hgK_symm : ∀ z ∈ U_K, (g_K z).IsSymm)
    (hgK_det : ∀ z ∈ U_K, (g_K z).det ≠ 0)
    (hΦ₀_proj : ∀ u : Vec4, Φ₀ (projH4 u) = Φ₀ u)
    (hΦ₀_cd : ContDiffOn ℝ 2 Φ₀ (cylH4 v_lo v_hi))
    (hΦ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K)
    (hW_cd : ContDiffOn ℝ 1 W (cylH4 v_lo v_hi))
    {p : Vec4} (hp : p ∈ cylH4 v_lo v_hi) (hp0 : p 0 = 0)
    (hacc : covAccel1Vec4 g_K Φ₀ p = κ • sliceTangentVec4 Φ₀ 1 p) :
    let V₁ := sliceTangentVec4 Φ₀ 1 p
    let f_W : Vec4 → ℝ := fun u => slicePair4 g_K Φ₀ u (W u) (sliceTangentVec4 Φ₀ 1 u)
    (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W p μ * V₁ α * V₁ β) +
    2 * (∑ α : Fin 4, ∑ β : Fin 4,
      g_K (Φ₀ p) α β * pderiv4 1 (fun u => W u α) p * V₁ β) =
    2 * (pderiv4 1 f_W p - κ * f_W p) := by
  intro V₁ f_W
  have hopen := isOpen_cylH4 v_lo v_hi
  have hpp : projH4 p = p := projH4_eq_self hp0
  have hΦp_mem : Φ₀ p ∈ U_K := hΦ₀_maps hp
  have hd_Φ₀ : DifferentiableAt ℝ Φ₀ p :=
    ((hΦ₀_cd.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
  have hd_gK : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z => g_K z α β) (Φ₀ p) := fun α β =>
    ((hgK_cd α β).contDiffAt (hUK.mem_nhds hΦp_mem)).differentiableAt one_ne_zero
  have hd_W : ∀ α : Fin 4, DifferentiableAt ℝ (fun u => W u α) p := fun α =>
    ((coordCLM4 α).contDiff.comp_contDiffOn hW_cd |>.contDiffAt
      (hopen.mem_nhds hp)).differentiableAt one_ne_zero
  have hV₁_cd : ContDiffOn ℝ 1 (sliceTangentVec4 Φ₀ 1) (cylH4 v_lo v_hi) :=
    contDiffOn_sliceTangentVec4 (r := 1) hΦ₀_cd 1
  have hd_V₁ : ∀ β : Fin 4, DifferentiableAt ℝ (fun u => sliceTangentVec4 Φ₀ 1 u β) p := fun β =>
    ((coordCLM4 β).contDiff.comp_contDiffOn hV₁_cd |>.contDiffAt
      (hopen.mem_nhds hp)).differentiableAt one_ne_zero
  -- Differentiate `f_W u = ∑ α, ∑ β, g_K (Φ₀ u) α β * W u α * V₁ u β` at `p` wrt coordinate `1`:
  have hfW_eq : f_W = fun u => ∑ α : Fin 4, ∑ β : Fin 4,
      g_K (Φ₀ u) α β * W u α * sliceTangentVec4 Φ₀ 1 u β := by
    ext u; simp [f_W, slicePair4, bilinForm4, hΦ₀_proj]
  have hd_gcomp : ∀ α β : Fin 4, DifferentiableAt ℝ (fun u => g_K (Φ₀ u) α β) p := fun α β =>
    (hd_gK α β).comp p hd_Φ₀
  have hp_gcomp : ∀ α β : Fin 4,
      pderiv4 1 (fun u => g_K (Φ₀ u) α β) p =
        ∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ μ := fun α β => by
    rw [pderiv4_comp_vec4 (hd_gK α β) hd_Φ₀ 1]
    refine Finset.sum_congr rfl fun μ _ => ?_
    dsimp [V₁, sliceTangentVec4, jacobianMat4]; rw [hpp, mul_comm]
  have hpfW : pderiv4 1 f_W p =
      ∑ α : Fin 4, ∑ β : Fin 4,
        ((∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ μ) * W p α * V₁ β +
         g_K (Φ₀ p) α β * pderiv4 1 (fun u => W u α) p * V₁ β +
         g_K (Φ₀ p) α β * W p α * pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u β) p) := by
    rw [hfW_eq, pderiv4_sum Finset.univ
      (f := fun α u => ∑ β : Fin 4, g_K (Φ₀ u) α β * W u α * sliceTangentVec4 Φ₀ 1 u β)
      (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((hd_gcomp α β).mul (hd_W α)).mul (hd_V₁ β)) 1]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv4_sum Finset.univ
      (f := fun β u => g_K (Φ₀ u) α β * W u α * sliceTangentVec4 Φ₀ 1 u β)
      (fun β _ => ((hd_gcomp α β).mul (hd_W α)).mul (hd_V₁ β)) 1]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [pderiv4_mul (f₁ := fun u => g_K (Φ₀ u) α β * W u α)
        (f₂ := fun u => sliceTangentVec4 Φ₀ 1 u β)
        ((hd_gcomp α β).mul (hd_W α)) (hd_V₁ β) 1,
      pderiv4_mul (f₁ := fun u => g_K (Φ₀ u) α β) (f₂ := fun u => W u α)
        (hd_gcomp α β) (hd_W α) 1, hp_gcomp α β]
    dsimp [V₁]; ring
  -- Lowered Christoffel contraction `2 * ∑ σ, g_K (Φ₀ p) μ σ * Γ^σ_{αβ} = ∂_α g_{βμ} + ∂_β g_{αμ} - ∂_μ g_{αβ}`:
  have hG_inv : g_K (Φ₀ p) * (g_K (Φ₀ p))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hgK_det _ hΦp_mem))
  have hsym_p : (g_K (Φ₀ p)).IsSymm := hgK_symm _ hΦp_mem
  have hchris_low : ∀ μ : Fin 4,
      2 * (∑ σ : Fin 4, g_K (Φ₀ p) μ σ *
        (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β)) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) -
          pderiv4 μ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β := by
    intro μ
    have h1 : ∀ σ α β : Fin 4,
        2 * (g_K (Φ₀ p) μ σ * (christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β)) =
        ∑ ρ : Fin 4, (g_K (Φ₀ p) μ σ * (g_K (Φ₀ p))⁻¹ σ ρ) *
          ((pderiv4 α (fun z => g_K z β ρ) (Φ₀ p) +
            pderiv4 β (fun z => g_K z α ρ) (Φ₀ p) -
            pderiv4 ρ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β) := by
      intro σ α β
      unfold christoffel4
      have hpull :
          2 * (g_K (Φ₀ p) μ σ * (((1 / 2 : ℝ) * ∑ ρ : Fin 4,
            (g_K (Φ₀ p))⁻¹ σ ρ *
              (pderiv4 α (fun z => g_K z β ρ) (Φ₀ p) +
                pderiv4 β (fun z => g_K z α ρ) (Φ₀ p) -
                pderiv4 ρ (fun z => g_K z α β) (Φ₀ p))) * V₁ α * V₁ β)) =
          g_K (Φ₀ p) μ σ * ((∑ ρ : Fin 4,
            (g_K (Φ₀ p))⁻¹ σ ρ *
              (pderiv4 α (fun z => g_K z β ρ) (Φ₀ p) +
                pderiv4 β (fun z => g_K z α ρ) (Φ₀ p) -
                pderiv4 ρ (fun z => g_K z α β) (Φ₀ p))) * (V₁ α * V₁ β)) := by ring
      rw [hpull, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    calc 2 * (∑ σ : Fin 4, g_K (Φ₀ p) μ σ *
            (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β))
        = ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
            2 * (g_K (Φ₀ p) μ σ * (christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β)) := by
            rw [Finset.mul_sum]
            trans ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              2 * (g_K (Φ₀ p) μ σ * (christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β))
            · refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
            (∑ σ : Fin 4, g_K (Φ₀ p) μ σ * (g_K (Φ₀ p))⁻¹ σ ρ) *
              ((pderiv4 α (fun z => g_K z β ρ) (Φ₀ p) +
                pderiv4 β (fun z => g_K z α ρ) (Φ₀ p) -
                pderiv4 ρ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β) := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ => by rw [← Finset.sum_mul]
      _ = ∑ α : Fin 4, ∑ β : Fin 4,
            (pderiv4 α (fun z => g_K z β μ) (Φ₀ p) +
             pderiv4 β (fun z => g_K z α μ) (Φ₀ p) -
             pderiv4 μ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            have hkr : ∀ ρ : Fin 4,
                (∑ σ : Fin 4, g_K (Φ₀ p) μ σ * (g_K (Φ₀ p))⁻¹ σ ρ) =
                  if μ = ρ then 1 else 0 := fun ρ => by
              have hm := congr_fun (congr_fun hG_inv μ) ρ
              simpa [Matrix.mul_apply, Matrix.one_apply] using hm
            simp_rw [hkr]
            simp
      _ = ∑ α : Fin 4, ∑ β : Fin 4,
            (2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) -
              pderiv4 μ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β := by
            have hsym_der : ∀ r a b : Fin 4,
                pderiv4 r (fun z => g_K z b a) (Φ₀ p) =
                  pderiv4 r (fun z => g_K z a b) (Φ₀ p) := fun r a b => by
              refine pderiv4_eq_of_eventuallyEq ?_ r
              filter_upwards [hUK.mem_nhds hΦp_mem] with z hz
              exact (hgK_symm z hz).apply a b
            have hswap : (∑ α : Fin 4, ∑ β : Fin 4,
                  pderiv4 β (fun z => g_K z α μ) (Φ₀ p) * V₁ α * V₁ β) =
                ∑ α : Fin 4, ∑ β : Fin 4,
                  pderiv4 α (fun z => g_K z μ β) (Φ₀ p) * V₁ α * V₁ β := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
              rw [hsym_der α β μ]; ring
            calc ∑ α : Fin 4, ∑ β : Fin 4,
                  (pderiv4 α (fun z => g_K z β μ) (Φ₀ p) +
                   pderiv4 β (fun z => g_K z α μ) (Φ₀ p) -
                   pderiv4 μ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β
                = (∑ α : Fin 4, ∑ β : Fin 4,
                    pderiv4 α (fun z => g_K z μ β) (Φ₀ p) * V₁ α * V₁ β) +
                  (∑ α : Fin 4, ∑ β : Fin 4,
                    pderiv4 β (fun z => g_K z α μ) (Φ₀ p) * V₁ α * V₁ β) -
                  (∑ α : Fin 4, ∑ β : Fin 4,
                    pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ α * V₁ β) := by
                    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
                    congr 1; congr 1
                    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
                    rw [hsym_der α β μ]
              _ = ∑ α : Fin 4, ∑ β : Fin 4,
                    (2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) -
                      pderiv4 μ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β := by
                    rw [hswap]
                    simp only [sub_mul, two_mul, add_mul, Finset.sum_sub_distrib,
                      Finset.sum_add_distrib]
  -- Contract `hacc : covAccel1Vec4 g_K Φ₀ p = κ • V₁` with `2 * ∑ μ, W p μ * g_K (Φ₀ p) μ σ`:
  have hacc_σ : ∀ σ : Fin 4,
      pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u σ) p =
        κ * V₁ σ - ∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β := by
    intro σ
    have hσ := congr_arg (fun v : Vec4 => v σ) hacc
    simp only [covAccel1Vec4, hpp, PiLp.smul_apply, smul_eq_mul] at hσ
    dsimp only [V₁] at hσ ⊢
    linarith
  have hV1_term :
      2 * (∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ₀ p) α β * W p α * pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u β) p) =
      2 * κ * f_W p -
        ∑ μ : Fin 4, W p μ *
          (∑ α : Fin 4, ∑ β : Fin 4,
            (2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) -
              pderiv4 μ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β) := by
    have hsub1 :
        2 * (∑ μ : Fin 4, ∑ σ : Fin 4,
          g_K (Φ₀ p) μ σ * W p μ * pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u σ) p) =
        2 * κ * (∑ μ : Fin 4, ∑ σ : Fin 4, g_K (Φ₀ p) μ σ * W p μ * V₁ σ) -
          ∑ μ : Fin 4, W p μ *
            (2 * (∑ σ : Fin 4, g_K (Φ₀ p) μ σ *
              (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β))) := by
      simp_rw [hacc_σ]
      rw [Finset.mul_sum, Finset.mul_sum]
      trans (∑ μ : Fin 4, ∑ σ : Fin 4, 2 * κ * (g_K (Φ₀ p) μ σ * W p μ * V₁ σ)) -
        (∑ μ : Fin 4, ∑ σ : Fin 4, W p μ * (2 * (g_K (Φ₀ p) μ σ *
          (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K (Φ₀ p) σ α β * V₁ α * V₁ β))))
      · rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ => by ring
      · congr 1
        · refine Finset.sum_congr rfl fun μ _ => by rw [Finset.mul_sum]
        · refine Finset.sum_congr rfl fun μ _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsub1]
    simp_rw [hchris_low]
    have hfW_p : f_W p = ∑ μ : Fin 4, ∑ σ : Fin 4, g_K (Φ₀ p) μ σ * W p μ * V₁ σ := by
      simp [f_W, slicePair4, bilinForm4, hpp, V₁]
    rw [hfW_p]
  rw [hpfW]
  -- Expand `2 * pderiv4 1 f_W p` and substitute `hV1_term`:
  have hexp :
      2 * (∑ α : Fin 4, ∑ β : Fin 4,
        ((∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ μ) * W p α * V₁ β +
         g_K (Φ₀ p) α β * pderiv4 1 (fun u => W u α) p * V₁ β +
         g_K (Φ₀ p) α β * W p α * pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u β) p)) =
      2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4,
        pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ μ * W p α * V₁ β) +
      2 * (∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ₀ p) α β * pderiv4 1 (fun u => W u α) p * V₁ β) +
      2 * (∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ₀ p) α β * W p α * pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u β) p) := by
    simp only [Finset.sum_add_distrib, Finset.sum_mul]
    ring
  rw [mul_sub, hexp, hV1_term]
  have hreidx1 :
      2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4,
        pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ μ * W p α * V₁ β) =
      ∑ μ : Fin 4, W p μ *
        (∑ α : Fin 4, ∑ β : Fin 4,
          2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) * V₁ α * V₁ β) := by
    calc 2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ μ * W p α * V₁ β)
        = ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4,
            2 * (pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ μ * W p α * V₁ β) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => Finset.mul_sum _ _ _
      _ = ∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            W p μ * (2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) * V₁ α * V₁ β) := by
            refine Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ μ : Fin 4, W p μ *
            (∑ α : Fin 4, ∑ β : Fin 4,
              2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) * V₁ α * V₁ β) := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => by rw [Finset.mul_sum]
  have hsplitD :
      (∑ μ : Fin 4, W p μ *
        (∑ α : Fin 4, ∑ β : Fin 4,
          (2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) -
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p)) * V₁ α * V₁ β)) =
      (∑ μ : Fin 4, W p μ *
        (∑ α : Fin 4, ∑ β : Fin 4,
          2 * pderiv4 α (fun z => g_K z μ β) (Φ₀ p) * V₁ α * V₁ β)) -
      (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W p μ * V₁ α * V₁ β) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => by ring
  rw [hreidx1, hsplitD]
  ring

end TruthMines.SubextremalKerrHorizonGluing
