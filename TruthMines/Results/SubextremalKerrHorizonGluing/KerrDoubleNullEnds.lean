module

public import TruthMines.Results.SubextremalKerrHorizonGluing.BoyerLindquistFlow

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### 4D. Isometry Pushforward of Geodesics and `boyerLindquistCollarEnd_spec` -/

/-- Lowered Christoffel quadratic identity:
`∑_σ h_{ρ σ} Γ^σ_{α κ} V^α V^κ = ∑_{α,κ} ∂_α h_{κ ρ} V^α V^κ - (1/2) ∑_{α,κ} ∂_ρ h_{α κ} V^α V^κ`. -/
lemma sum_metric_mul_christoffel4_quad {h : Sym2Field4} {y : Vec4}
    (hdet : (h y).det ≠ 0) (V : Fin 4 → ℝ) (ρ : Fin 4) :
    (∑ σ : Fin 4, h y ρ σ *
      (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 h y σ α κ * V α * V κ)) =
    (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (fun z => h z κ ρ) y * V α * V κ) -
    (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 ρ (fun z => h z α κ) y * V α * V κ) := by
  have hunit : IsUnit (h y).det := isUnit_iff_ne_zero.mpr hdet
  have hmul_inv : h y * (h y)⁻¹ = 1 := Matrix.mul_nonsing_inv (h y) hunit
  have hrow : ∀ μ : Fin 4, (∑ σ : Fin 4, h y ρ σ * (h y)⁻¹ σ μ) = if ρ = μ then 1 else 0 := by
    intro μ
    have he := congr_arg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M ρ μ) hmul_inv
    simpa [Matrix.mul_apply, Matrix.one_apply] using he
  have hchrist : ∀ α κ : Fin 4,
      (∑ σ : Fin 4, h y ρ σ * christoffel4 h y σ α κ) =
        (1 / 2 : ℝ) * (pderiv4 α (fun z => h z κ ρ) y +
          pderiv4 κ (fun z => h z α ρ) y - pderiv4 ρ (fun z => h z α κ) y) := by
    intro α κ
    unfold christoffel4
    have hpull : (∑ σ : Fin 4, h y ρ σ *
          ((1 / 2 : ℝ) * ∑ μ : Fin 4, (h y)⁻¹ σ μ *
            (pderiv4 α (fun z => h z κ μ) y + pderiv4 κ (fun z => h z α μ) y -
              pderiv4 μ (fun z => h z α κ) y))) =
        ∑ σ : Fin 4, ∑ μ : Fin 4,
          (1 / 2 : ℝ) * (h y ρ σ * (h y)⁻¹ σ μ) *
            (pderiv4 α (fun z => h z κ μ) y + pderiv4 κ (fun z => h z α μ) y -
              pderiv4 μ (fun z => h z α κ) y) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hpull, Finset.sum_comm]
    have hcollapse : (∑ μ : Fin 4, ∑ σ : Fin 4,
          (1 / 2 : ℝ) * (h y ρ σ * (h y)⁻¹ σ μ) *
            (pderiv4 α (fun z => h z κ μ) y + pderiv4 κ (fun z => h z α μ) y -
              pderiv4 μ (fun z => h z α κ) y)) =
        ∑ μ : Fin 4, (1 / 2 : ℝ) * (if ρ = μ then 1 else 0) *
          (pderiv4 α (fun z => h z κ μ) y + pderiv4 κ (fun z => h z α μ) y -
            pderiv4 μ (fun z => h z α κ) y) := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← hrow μ, Finset.mul_sum, Finset.sum_mul]
    rw [hcollapse]
    simp
  have hlhs : (∑ σ : Fin 4, h y ρ σ *
      (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 h y σ α κ * V α * V κ)) =
      ∑ α : Fin 4, ∑ κ : Fin 4,
        ((∑ σ : Fin 4, h y ρ σ * christoffel4 h y σ α κ) * V α * V κ) := by
    have h1 : (∑ σ : Fin 4, h y ρ σ *
        (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 h y σ α κ * V α * V κ)) =
        ∑ σ : Fin 4, ∑ α : Fin 4, ∑ κ : Fin 4,
          (h y ρ σ * christoffel4 h y σ α κ) * V α * V κ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ => by ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp only [Finset.sum_mul]
  rw [hlhs]
  simp_rw [hchrist]
  have hswap : (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 κ (fun z => h z α ρ) y * V α * V κ) =
      ∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (fun z => h z κ ρ) y * V α * V κ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => by ring
  calc (∑ α : Fin 4, ∑ κ : Fin 4,
        (1 / 2 : ℝ) * (pderiv4 α (fun z => h z κ ρ) y + pderiv4 κ (fun z => h z α ρ) y -
          pderiv4 ρ (fun z => h z α κ) y) * V α * V κ)
      = (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (fun z => h z κ ρ) y * V α * V κ) +
        (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 κ (fun z => h z α ρ) y * V α * V κ) -
        (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 ρ (fun z => h z α κ) y * V α * V κ) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => by ring
    _ = _ := by rw [hswap]; ring

/-- Pointwise transformation of the quadratic geodesic acceleration term under a `C²` local
isometry `T` (`pullbackSym2_4 T g₂ = g₁` on open `U_src`). -/
lemma christoffel4_pullback_quadratic {U_src U_tgt : Set Vec4}
    (hU_src : IsOpen U_src) (hU_tgt : IsOpen U_tgt)
    {T : Vec4 → Vec4} (hT_cd : ContDiffOn ℝ 2 T U_src) (hT_maps : MapsTo T U_src U_tgt)
    {g₁ g₂ : Sym2Field4}
    (hg₂_cd : ∀ μ σ : Fin 4, ContDiffOn ℝ 1 (fun y => g₂ y μ σ) U_tgt)
    (hg₂_symm : ∀ y ∈ U_tgt, (g₂ y).IsSymm)
    (hg₂_det : ∀ y ∈ U_tgt, (g₂ y).det ≠ 0)
    (hpb : ∀ w ∈ U_src, pullbackSym2_4 T g₂ w = g₁ w)
    {z : Vec4} (hz : z ∈ U_src) (hJT_det : (jacobianMat4 T z).det ≠ 0)
    (V : Fin 4 → ℝ) (ν : Fin 4) :
    let JT := jacobianMat4 T z
    let W := JT *ᵥ V
    (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (pderiv4 κ (fun w => T w ν)) z * V α * V κ) -
      (∑ β : Fin 4, JT ν β *
        (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 g₁ z β α κ * V α * V κ)) =
    - (∑ μ : Fin 4, ∑ σ : Fin 4, christoffel4 g₂ (T z) ν μ σ * W μ * W σ) := by
  intro JT W
  have hTz : T z ∈ U_tgt := hT_maps hz
  have hsym₂ : (g₂ (T z)).IsSymm := hg₂_symm (T z) hTz
  have hdet₂ : (g₂ (T z)).det ≠ 0 := hg₂_det (T z) hTz
  have hg₁_eq : g₁ z = JTᵀ * g₂ (T z) * JT := (hpb z hz).symm
  have hdet₁ : (g₁ z).det ≠ 0 := by
    rw [hg₁_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJT_det hdet₂) hJT_det
  let M_mat : Matrix (Fin 4) (Fin 4) ℝ := JTᵀ * g₂ (T z)
  have hM_det : M_mat.det ≠ 0 := by
    dsimp [M_mat]; rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hJT_det hdet₂
  have hd_T : DifferentiableAt ℝ T z :=
    (hT_cd.contDiffAt (hU_src.mem_nhds hz)).differentiableAt (by norm_num)
  have hd_JT : ∀ μ a : Fin 4, DifferentiableAt ℝ (fun w => jacobianMat4 T w μ a) z := fun μ a =>
    ((contDiffOn_pderiv4_of_open 1 a hU_src
      ((coordCLM4 μ).contDiff.comp_contDiffOn hT_cd)).contDiffAt
      (hU_src.mem_nhds hz)).differentiableAt one_ne_zero
  have hd_g₂ : ∀ μ σ : Fin 4, DifferentiableAt ℝ (fun y => g₂ y μ σ) (T z) := fun μ σ =>
    ((hg₂_cd μ σ).contDiffAt (hU_tgt.mem_nhds hTz)).differentiableAt one_ne_zero
  have hp_g₁ : ∀ d a b : Fin 4,
      pderiv4 d (fun w => g₁ w a b) z =
        ∑ μ : Fin 4, ∑ σ : Fin 4,
          (pderiv4 d (pderiv4 a (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ b +
           JT μ a * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam d) * JT σ b +
           JT μ a * g₂ (T z) μ σ * pderiv4 d (pderiv4 b (fun w => T w σ)) z) := by
    intro d a b
    have hev : (fun w => g₁ w a b) =ᶠ[𝓝 z]
        fun w => ∑ μ : Fin 4, ∑ σ : Fin 4,
          jacobianMat4 T w μ a * g₂ (T w) μ σ * jacobianMat4 T w σ b := by
      filter_upwards [hU_src.mem_nhds hz] with w hw
      rw [← hpb w hw, pullbackSym2_4_apply]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => by
        dsimp [jacobianMat4]; ring
    have hp_eq : pderiv4 d (fun w => g₁ w a b) z =
        pderiv4 d (fun w => ∑ μ : Fin 4, ∑ σ : Fin 4,
          jacobianMat4 T w μ a * g₂ (T w) μ σ * jacobianMat4 T w σ b) z := by
      unfold pderiv4; rw [hev.fderiv_eq]
    rw [hp_eq, pderiv4_sum Finset.univ
      (f := fun μ w => ∑ σ : Fin 4, jacobianMat4 T w μ a * g₂ (T w) μ σ * jacobianMat4 T w σ b)
      (fun μ _ => DifferentiableAt.fun_sum fun σ _ =>
        ((hd_JT μ a).mul ((hd_g₂ μ σ).comp z hd_T)).mul (hd_JT σ b)) d]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pderiv4_sum Finset.univ
      (f := fun σ w => jacobianMat4 T w μ a * g₂ (T w) μ σ * jacobianMat4 T w σ b)
      (fun σ _ => ((hd_JT μ a).mul ((hd_g₂ μ σ).comp z hd_T)).mul (hd_JT σ b)) d]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pderiv4_mul (f₁ := fun w => jacobianMat4 T w μ a * g₂ (T w) μ σ)
        (f₂ := fun w => jacobianMat4 T w σ b)
        ((hd_JT μ a).mul ((hd_g₂ μ σ).comp z hd_T)) (hd_JT σ b) d,
      pderiv4_mul (f₁ := fun w => jacobianMat4 T w μ a)
        (f₂ := fun w => g₂ (T w) μ σ)
        (hd_JT μ a) ((hd_g₂ μ σ).comp z hd_T) d,
      pderiv4_comp_vec4 (hd_g₂ μ σ) hd_T d]
    dsimp [JT, jacobianMat4]; ring
  have hT_comm : ∀ μ d a : Fin 4,
      pderiv4 d (pderiv4 a (fun w => T w μ)) z = pderiv4 a (pderiv4 d (fun w => T w μ)) z :=
    fun μ d a => pderiv4_comm_of_c2 hU_src ((coordCLM4 μ).contDiff.comp_contDiffOn hT_cd) hz d a
  have hW_def : ∀ μ : Fin 4, (∑ a : Fin 4, JT μ a * V a) = W μ := fun μ => rfl
  let lhsVec : Fin 4 → ℝ := fun n =>
    (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (pderiv4 κ (fun w => T w n)) z * V α * V κ) -
      (∑ β : Fin 4, JT n β *
        (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 g₁ z β α κ * V α * V κ))
  let rhsVec : Fin 4 → ℝ := fun n =>
    - (∑ μ : Fin 4, ∑ σ : Fin 4, christoffel4 g₂ (T z) n μ σ * W μ * W σ)
  have hM_eq : ∀ ρ : Fin 4, (M_mat *ᵥ lhsVec) ρ = (M_mat *ᵥ rhsVec) ρ := by
    intro ρ
    have hrhs_ρ : (M_mat *ᵥ rhsVec) ρ =
        - ∑ lam : Fin 4, JT lam ρ *
            ((∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 μ (fun y => g₂ y σ lam) (T z) * W μ * W σ) -
             (1 / 2 : ℝ) * (∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * W μ * W σ)) := by
      have h1 : (M_mat *ᵥ rhsVec) ρ =
          - ∑ lam : Fin 4, JT lam ρ *
              (∑ n : Fin 4, g₂ (T z) lam n *
                (∑ μ : Fin 4, ∑ σ : Fin 4, christoffel4 g₂ (T z) n μ σ * W μ * W σ)) := by
        simp only [M_mat, rhsVec, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.transpose_apply, mul_neg, Finset.sum_neg_distrib]
        congr 1
        have hstep : (∑ n : Fin 4, (∑ lam : Fin 4, JT lam ρ * g₂ (T z) lam n) *
            (∑ μ : Fin 4, ∑ σ : Fin 4, christoffel4 g₂ (T z) n μ σ * W μ * W σ)) =
            ∑ n : Fin 4, ∑ lam : Fin 4,
              JT lam ρ * (g₂ (T z) lam n *
                (∑ μ : Fin 4, ∑ σ : Fin 4, christoffel4 g₂ (T z) n μ σ * W μ * W σ)) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun lam _ => by ring
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun lam _ => (Finset.mul_sum _ _ _).symm
      rw [h1]
      refine congr_arg Neg.neg (Finset.sum_congr rfl fun lam _ => ?_)
      rw [sum_metric_mul_christoffel4_quad hdet₂ W lam]
    have hlhs_ρ : (M_mat *ᵥ lhsVec) ρ =
        (∑ n : Fin 4, M_mat ρ n *
          (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (pderiv4 κ (fun w => T w n)) z * V α * V κ)) -
        ((∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (fun w => g₁ w κ ρ) z * V α * V κ) -
         (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 ρ (fun w => g₁ w α κ) z * V α * V κ)) := by
      have h2 : (∑ n : Fin 4, M_mat ρ n *
          (∑ β : Fin 4, JT n β *
            (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 g₁ z β α κ * V α * V κ))) =
          ∑ β : Fin 4, g₁ z ρ β *
            (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 g₁ z β α κ * V α * V κ) := by
        have hMJ : M_mat * JT = g₁ z := hg₁_eq.symm
        have hstep : (∑ n : Fin 4, M_mat ρ n *
            (∑ β : Fin 4, JT n β *
              (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 g₁ z β α κ * V α * V κ))) =
            ∑ n : Fin 4, ∑ β : Fin 4,
              (M_mat ρ n * JT n β) *
                (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 g₁ z β α κ * V α * V κ) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => by ring
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Finset.sum_mul]
        have he := congr_arg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A ρ β) hMJ
        dsimp [Matrix.mul_apply] at he
        rw [he]
      calc (M_mat *ᵥ lhsVec) ρ
          = (∑ n : Fin 4, M_mat ρ n *
              (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (pderiv4 κ (fun w => T w n)) z * V α * V κ)) -
            (∑ n : Fin 4, M_mat ρ n *
              (∑ β : Fin 4, JT n β *
                (∑ α : Fin 4, ∑ κ : Fin 4, christoffel4 g₁ z β α κ * V α * V κ))) := by
              simp only [lhsVec, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
        _ = _ := by
              rw [h2, sum_metric_mul_christoffel4_quad hdet₁ V ρ]
    -- Now decompose the two derivative sums in `hlhs_ρ` using `hp_g₁`:
    let T0 := ∑ n : Fin 4, M_mat ρ n *
      (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (pderiv4 κ (fun w => T w n)) z * V α * V κ)
    let C_hess := ∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
      JT μ κ * g₂ (T z) μ σ * pderiv4 α (pderiv4 ρ (fun w => T w σ)) z * V α * V κ
    have hsum_A : (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (fun w => g₁ w κ ρ) z * V α * V κ) =
        T0 +
        (∑ lam : Fin 4, JT lam ρ *
          (∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 μ (fun y => g₂ y σ lam) (T z) * W μ * W σ)) +
        C_hess := by
      simp_rw [hp_g₁]
      have hsplit : (∑ α : Fin 4, ∑ κ : Fin 4,
          (∑ μ : Fin 4, ∑ σ : Fin 4,
            (pderiv4 α (pderiv4 κ (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ ρ +
             JT μ κ * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam α) * JT σ ρ +
             JT μ κ * g₂ (T z) μ σ * pderiv4 α (pderiv4 ρ (fun w => T w σ)) z)) * V α * V κ) =
          (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            pderiv4 α (pderiv4 κ (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ ρ * V α * V κ) +
          (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            JT μ κ * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam α) * JT σ ρ * V α * V κ) +
          C_hess := by
        dsimp only [C_hess]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        have hm : (∑ μ : Fin 4, (∑ σ : Fin 4,
            (pderiv4 α (pderiv4 κ (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ ρ +
             JT μ κ * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam α) * JT σ ρ +
             JT μ κ * g₂ (T z) μ σ * pderiv4 α (pderiv4 ρ (fun w => T w σ)) z)) * V α * V κ) =
            ∑ μ : Fin 4, ∑ σ : Fin 4,
              (pderiv4 α (pderiv4 κ (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ ρ * V α * V κ +
               JT μ κ * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam α) * JT σ ρ * V α * V κ +
               JT μ κ * g₂ (T z) μ σ * pderiv4 α (pderiv4 ρ (fun w => T w σ)) z * V α * V κ) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => by ring
        rw [hm]
      rw [hsplit]
      congr 2
      · -- First subterm = `T0`:
        dsimp only [T0, M_mat]
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        calc (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
              pderiv4 α (pderiv4 κ (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ ρ * V α * V κ)
            = ∑ α : Fin 4, ∑ μ : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                pderiv4 α (pderiv4 κ (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ ρ * V α * V κ :=
                Finset.sum_congr rfl fun α _ => Finset.sum_comm
          _ = ∑ μ : Fin 4, ∑ α : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                pderiv4 α (pderiv4 κ (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ ρ * V α * V κ :=
                Finset.sum_comm
          _ = ∑ n : Fin 4, (∑ σ : Fin 4, JT σ ρ * g₂ (T z) σ n) *
                (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (pderiv4 κ (fun w => T w n)) z * V α * V κ) := by
                refine Finset.sum_congr rfl fun n _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun κ _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun σ _ => by rw [hsym₂.apply n σ]; ring
      · -- Middle subterm = `∑_{lam,μ,σ} JT lam ρ * ∂_μ g₂_{σ lam} * W μ * W σ`:
        -- Factor `(∑_α JT a α * V α) = W a` and `(∑_κ JT b κ * V κ) = W b`:
        calc (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
              JT μ κ * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam α) * JT σ ρ * V α * V κ)
            = ∑ α : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ lam : Fin 4,
                JT σ ρ * pderiv4 lam (fun y => g₂ y μ σ) (T z) * (JT lam α * V α) * (JT μ κ * V κ) := by
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun μ _ => ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun lam _ => by ring
          _ = ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ lam : Fin 4,
                JT σ ρ * pderiv4 lam (fun y => g₂ y μ σ) (T z) * W lam * W μ := by
              -- Push `∑ α` and `∑ κ` inside:
              calc _ = ∑ κ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ lam : Fin 4,
                    JT σ ρ * pderiv4 lam (fun y => g₂ y μ σ) (T z) * W lam * (JT μ κ * V κ) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun κ _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun σ _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun μ _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun lam _ => ?_
                    rw [← hW_def lam, Finset.mul_sum, Finset.sum_mul]
                _ = _ := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun σ _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun μ _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun lam _ => ?_
                    rw [← hW_def μ, Finset.mul_sum]
          _ = ∑ lam : Fin 4, JT lam ρ *
                (∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 μ (fun y => g₂ y σ lam) (T z) * W μ * W σ) := by
              refine Finset.sum_congr rfl fun lam _ => ?_
              rw [Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun μ _ => by ring
    have hsum_B : (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 ρ (fun w => g₁ w α κ) z * V α * V κ) =
        2 * C_hess +
        (∑ lam : Fin 4, JT lam ρ *
          (∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * W μ * W σ)) := by
      simp_rw [hp_g₁]
      have hsplit : (∑ α : Fin 4, ∑ κ : Fin 4,
          (∑ μ : Fin 4, ∑ σ : Fin 4,
            (pderiv4 ρ (pderiv4 α (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ κ +
             JT μ α * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam ρ) * JT σ κ +
             JT μ α * g₂ (T z) μ σ * pderiv4 ρ (pderiv4 κ (fun w => T w σ)) z)) * V α * V κ) =
          (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            pderiv4 ρ (pderiv4 α (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ κ * V α * V κ) +
          (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            JT μ α * g₂ (T z) μ σ * pderiv4 ρ (pderiv4 κ (fun w => T w σ)) z * V α * V κ) +
          (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            JT μ α * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam ρ) * JT σ κ * V α * V κ) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        have hm : (∑ μ : Fin 4, (∑ σ : Fin 4,
            (pderiv4 ρ (pderiv4 α (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ κ +
             JT μ α * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam ρ) * JT σ κ +
             JT μ α * g₂ (T z) μ σ * pderiv4 ρ (pderiv4 κ (fun w => T w σ)) z)) * V α * V κ) =
            ∑ μ : Fin 4, ∑ σ : Fin 4,
              (pderiv4 ρ (pderiv4 α (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ κ * V α * V κ +
               JT μ α * g₂ (T z) μ σ * pderiv4 ρ (pderiv4 κ (fun w => T w σ)) z * V α * V κ +
               JT μ α * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam ρ) * JT σ κ * V α * V κ) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => by ring
        rw [hm]
      rw [hsplit]
      have hB1 : (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            pderiv4 ρ (pderiv4 α (fun w => T w μ)) z * g₂ (T z) μ σ * JT σ κ * V α * V κ) = C_hess := by
        dsimp only [C_hess]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun μ _ => ?_
        rw [hT_comm μ ρ α, hsym₂.apply μ σ]; ring
      have hB2 : (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            JT μ α * g₂ (T z) μ σ * pderiv4 ρ (pderiv4 κ (fun w => T w σ)) z * V α * V κ) = C_hess := by
        dsimp only [C_hess]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [hT_comm σ ρ κ]; ring
      have hB3 : (∑ α : Fin 4, ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            JT μ α * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam ρ) * JT σ κ * V α * V κ) =
          ∑ lam : Fin 4, JT lam ρ *
            (∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * W μ * W σ) := by
        calc _ = ∑ α : Fin 4, ∑ κ : Fin 4, ∑ lam : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
              JT lam ρ * pderiv4 lam (fun y => g₂ y μ σ) (T z) * (JT μ α * V α) * (JT σ κ * V κ) := by
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => ?_
              have hinner : (∑ μ : Fin 4, ∑ σ : Fin 4,
                  JT μ α * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam ρ) * JT σ κ * V α * V κ) =
                  ∑ μ : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
                    JT lam ρ * pderiv4 lam (fun y => g₂ y μ σ) (T z) * (JT μ α * V α) * (JT σ κ * V κ) := by
                refine Finset.sum_congr rfl fun μ _ => ?_
                have hσl : (∑ σ : Fin 4,
                    JT μ α * (∑ lam : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * JT lam ρ) * JT σ κ * V α * V κ) =
                    ∑ σ : Fin 4, ∑ lam : Fin 4,
                      JT lam ρ * pderiv4 lam (fun y => g₂ y μ σ) (T z) * (JT μ α * V α) * (JT σ κ * V κ) := by
                  refine Finset.sum_congr rfl fun σ _ => ?_
                  simp only [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun lam _ => by ring
                rw [hσl, Finset.sum_comm]
              rw [hinner, Finset.sum_comm]
          _ = ∑ κ : Fin 4, ∑ lam : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
                JT lam ρ * pderiv4 lam (fun y => g₂ y μ σ) (T z) * W μ * (JT σ κ * V κ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun κ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun lam _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [← hW_def μ, Finset.mul_sum, Finset.sum_mul]
          _ = ∑ lam : Fin 4, JT lam ρ *
                (∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * W μ * W σ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun lam _ => ?_
              rw [Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => ?_
              simp only [← hW_def σ, Finset.mul_sum]
              refine Finset.sum_congr rfl fun κ _ => by ring
      rw [hB1, hB2, hB3]; ring
    rw [hlhs_ρ, hrhs_ρ]
    change T0 - ((∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 α (fun w => g₁ w κ ρ) z * V α * V κ) -
      (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ κ : Fin 4, pderiv4 ρ (fun w => g₁ w α κ) z * V α * V κ)) = _
    rw [hsum_A, hsum_B]
    have hrw : ∀ lam : Fin 4,
        JT lam ρ * (1 / 2 * ∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * W μ * W σ) =
        (1 / 2) * (JT lam ρ * ∑ μ : Fin 4, ∑ σ : Fin 4, pderiv4 lam (fun y => g₂ y μ σ) (T z) * W μ * W σ) :=
      fun _ => by ring
    simp only [mul_sub, Finset.sum_sub_distrib, hrw, ← Finset.mul_sum]
    ring
  have hunit_M : IsUnit M_mat.det := isUnit_iff_ne_zero.mpr hM_det
  have hdiff0 : M_mat *ᵥ (lhsVec - rhsVec) = 0 := by
    ext ρ
    rw [Matrix.mulVec_sub, Pi.sub_apply, hM_eq ρ, sub_self, Pi.zero_apply]
  have hzero : lhsVec - rhsVec = 0 := by
    calc lhsVec - rhsVec
        = (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ (lhsVec - rhsVec) := (Matrix.one_mulVec _).symm
      _ = (M_mat⁻¹ * M_mat) *ᵥ (lhsVec - rhsVec) := by rw [Matrix.nonsing_inv_mul M_mat hunit_M]
      _ = M_mat⁻¹ *ᵥ (M_mat *ᵥ (lhsVec - rhsVec)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = M_mat⁻¹ *ᵥ 0 := by rw [hdiff0]
      _ = 0 := Matrix.mulVec_zero _
  exact sub_eq_zero.mp (congr_fun hzero ν)

/-- Pushing a Picard geodesic curve `γV` of `kerrIngoingPolarMetric4 b₁ M₁ a₁` forward by any `C²`
local isometry `T : U_src → kerrPositiveRadiusDomain4` produces a Picard geodesic curve of
`kerrIngoingPolarMetric4 b₂ M₁ a₁`. -/
lemma geodPicard_pushforward_isometry
    (b₁ b₂ : Bool) (M₁ a₁ : ℝ)
    {U_src : Set Vec4} (hU_src : IsOpen U_src) (hU_sub : U_src ⊆ kerrPositiveRadiusDomain4)
    {T : Vec4 → Vec4} (hT_cd : ContDiffOn ℝ 2 T U_src)
    (hT_maps : MapsTo T U_src kerrPositiveRadiusDomain4)
    (hJT_det : ∀ z ∈ U_src, (jacobianMat4 T z).det ≠ 0)
    (hpb : ∀ z ∈ U_src,
      pullbackSym2_4 T (kerrIngoingPolarMetric4 b₂ M₁ a₁) z =
        kerrIngoingPolarMetric4 b₁ M₁ a₁ z)
    {τ : ℝ} {x₀ L₀ : Vec4} {γV : GeodStateBCF}
    (hγ_in : ∀ s : UnitInterval01, vecAtBCF01 γV.1 s ∈ U_src)
    (hsol : γV = (fun i => constBCF01 (x₀ i), fun i => constBCF01 (L₀ i)) +
      τ • intGeodState (geodRHS_BCF b₁ M₁ a₁ γV)) :
    ∃ γV_T : GeodStateBCF,
      γV_T ∈ geodPosDomainBCF ∧
      (∀ s : UnitInterval01, vecAtBCF01 γV_T.1 s = T (vecAtBCF01 γV.1 s)) ∧
      γV_T =
        (fun i => constBCF01 (T x₀ i),
         fun i => constBCF01 ((jacobianMat4 T x₀ *ᵥ fun j => L₀ j) i)) +
        τ • intGeodState (geodRHS_BCF b₂ M₁ a₁ γV_T) := by
  have hpos₁ : γV ∈ geodPosDomainBCF := fun s => hU_sub (hγ_in s)
  have hγ_cont : Continuous (fun s : UnitInterval01 => vecAtBCF01 γV.1 s) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
      (continuous_pi fun i => (γV.1 i).continuous)
  have hJT_cd1 : ∀ ν β : Fin 4, ContDiffOn ℝ 1 (fun z => jacobianMat4 T z ν β) U_src :=
    fun ν β => contDiffOn_pderiv4_of_open 1 β hU_src
      ((coordCLM4 ν).contDiff.comp_contDiffOn hT_cd)
  let γV_T : GeodStateBCF :=
    (fun i => BoundedContinuousFunction.mkOfCompact
      ⟨fun s : UnitInterval01 => T (vecAtBCF01 γV.1 s) i,
       ((coordCLM4 i).continuous.comp_continuousOn hT_cd.continuousOn).comp_continuous hγ_cont hγ_in⟩,
     fun ν => BoundedContinuousFunction.mkOfCompact
      ⟨fun s : UnitInterval01 => ∑ β : Fin 4, jacobianMat4 T (vecAtBCF01 γV.1 s) ν β * γV.2 β s,
       continuous_finsetSum Finset.univ fun β _ =>
         (((hJT_cd1 ν β).continuousOn.comp_continuous hγ_cont hγ_in).mul (γV.2 β).continuous)⟩)
  have hpos₂ : γV_T ∈ geodPosDomainBCF := fun s => hT_maps (hγ_in s)
  have hvec_T : ∀ s : UnitInterval01, vecAtBCF01 γV_T.1 s = T (vecAtBCF01 γV.1 s) := by
    intro s; ext i; rfl
  let s0 : UnitInterval01 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hγ0 : vecAtBCF01 γV.1 s0 = x₀ := by
    ext i
    have h1 := congr_arg (fun q : GeodStateBCF => q.1 i s0) hsol
    simpa [s0] using h1
  have hV0 : (fun j : Fin 4 => γV.2 j s0) = fun j => L₀ j := by
    ext j
    have h2 := congr_arg (fun q : GeodStateBCF => q.2 j s0) hsol
    simpa [s0] using h2
  -- Extend `γ` and `V` globally to `ℝ` via `rawIntBCF01` so derivatives on `[0, 1]` are two-sided:
  let γ_ext : ℝ → Vec4 := fun u =>
    WithLp.toLp 2 fun i => x₀ i + τ * rawIntBCF01 ((geodRHS_BCF b₁ M₁ a₁ γV).1 i) u
  let V_ext : ℝ → Fin 4 → ℝ := fun u j =>
    L₀ j + τ * rawIntBCF01 ((geodRHS_BCF b₁ M₁ a₁ γV).2 j) u
  have hγ_ext_mem : ∀ {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1), γ_ext u = vecAtBCF01 γV.1 ⟨u, hu⟩ := by
    intro u hu; ext i
    have h1 := congr_arg (fun q : GeodStateBCF => q.1 i ⟨u, hu⟩) hsol
    simpa [γ_ext] using h1.symm
  have hV_ext_mem : ∀ {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (j : Fin 4),
      V_ext u j = γV.2 j ⟨u, hu⟩ := by
    intro u hu j
    have h2 := congr_arg (fun q : GeodStateBCF => q.2 j ⟨u, hu⟩) hsol
    simpa [V_ext] using h2.symm
  have hγ_ext_deriv : ∀ {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1),
      HasDerivAt γ_ext (WithLp.toLp 2 fun i => τ * γV.2 i ⟨u, hu⟩) u := by
    intro u hu
    let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    refine (eLp.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_pi.mpr fun i =>
      (((hasStrictDerivAt_rawIntBCF01 ((geodRHS_BCF b₁ M₁ a₁ γV).1 i) u).hasDerivAt.const_mul τ).const_add (x₀ i)))).congr_deriv ?_
    ext i
    simp [eLp, geodRHS_BCF, extBCF01_of_mem _ hu]
  have hV_ext_deriv : ∀ {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (β : Fin 4),
      HasDerivAt (fun r => V_ext r β)
        (-τ * ∑ α : Fin 4, ∑ κ : Fin 4,
          christoffel4 (kerrIngoingPolarMetric4 b₁ M₁ a₁) (vecAtBCF01 γV.1 ⟨u, hu⟩) β α κ *
            γV.2 α ⟨u, hu⟩ * γV.2 κ ⟨u, hu⟩) u := by
    intro u hu β
    refine (((hasStrictDerivAt_rawIntBCF01 ((geodRHS_BCF b₁ M₁ a₁ γV).2 β) u).hasDerivAt.const_mul τ).const_add (L₀ β)).congr_deriv ?_
    rw [extBCF01_of_mem _ hu]
    let su : UnitInterval01 := ⟨u, hu⟩
    have hRHS_β : (geodRHS_BCF b₁ M₁ a₁ γV).2 β su =
        - ∑ α : Fin 4, ∑ κ : Fin 4,
          christoffel4 (kerrIngoingPolarMetric4 b₁ M₁ a₁) (vecAtBCF01 γV.1 su) β α κ *
            γV.2 α su * γV.2 κ su := by
      show (-(∑ α : Fin 4, ∑ κ : Fin 4, chrisBCF b₁ M₁ a₁ β α κ γV.1 * γV.2 α * γV.2 κ)) su = _
      simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply,
        BoundedContinuousFunction.coe_sum, Finset.sum_apply,
        BoundedContinuousFunction.coe_mul, Pi.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => ?_
      rw [chrisBCF_apply b₁ M₁ a₁ β α κ hpos₁ su]
    change τ * (geodRHS_BCF b₁ M₁ a₁ γV).2 β su = _
    rw [hRHS_β]; ring
  have hvac₂ := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 b₂ M₁ a₁
  -- Verify integral equations for `γV_T.1` and `γV_T.2` via 1D Grönwall (`K = 0, ε = 0`) on `[0, 1]`:
  refine ⟨γV_T, hpos₂, hvec_T, Prod.ext (funext fun i => ?_) (funext fun ν => ?_)⟩
  · ext s
    let diff1 : ℝ → ℝ := fun u =>
      T (γ_ext u) i - (T x₀ i + τ * rawIntBCF01 ((geodRHS_BCF b₂ M₁ a₁ γV_T).1 i) u)
    have hdiff1_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt diff1 0 u := by
      intro u hu
      let su : UnitInterval01 := ⟨u, hu⟩
      have hTi_d : DifferentiableAt ℝ (fun z => T z i) (γ_ext u) := by
        rw [hγ_ext_mem hu]
        exact (((coordCLM4 i).contDiff.comp_contDiffOn hT_cd).contDiffAt
          (hU_src.mem_nhds (hγ_in su))).differentiableAt (by norm_num)
      have hd_left := hTi_d.hasFDerivAt.comp_hasDerivAt u (hγ_ext_deriv hu)
      have hd_right := (((hasStrictDerivAt_rawIntBCF01 ((geodRHS_BCF b₂ M₁ a₁ γV_T).1 i) u).hasDerivAt).const_mul τ).const_add (T x₀ i)
      refine (hd_left.sub hd_right).congr_deriv ?_
      have hl_val : fderiv ℝ (fun z => T z i) (γ_ext u) (WithLp.toLp 2 fun j => τ * γV.2 j su) =
          τ * ∑ β : Fin 4, jacobianMat4 T (vecAtBCF01 γV.1 su) i β * γV.2 β su := by
        have hdecomp : (WithLp.toLp 2 fun j : Fin 4 => τ * γV.2 j su) =
            ∑ β : Fin 4, (τ * γV.2 β su) • basisVec4 β := by
          ext j; simp [basisVec4_apply]
        rw [hdecomp, hγ_ext_mem hu, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [map_smul, smul_eq_mul]; dsimp [jacobianMat4, pderiv4]; ring
      rw [hl_val, extBCF01_of_mem _ hu]
      change τ * (∑ β : Fin 4, jacobianMat4 T (vecAtBCF01 γV.1 su) i β * γV.2 β su) -
        τ * (γV_T.2 i su) = 0
      dsimp [γV_T]; ring
    have hcont1 : ContinuousOn diff1 (Icc 0 1) :=
      fun u hu =>
        (hdiff1_deriv u hu).continuousAt.continuousWithinAt
    have h0_1 : ‖diff1 0‖ ≤ 0 := by
      have hz : diff1 0 = 0 := by
        have h00 : γ_ext 0 = x₀ := by
          rw [hγ_ext_mem (left_mem_Icc.mpr zero_le_one), hγ0]
        simp [diff1, h00]
      simp [hz]
    have hgr1 := norm_le_gronwallBound_of_norm_deriv_right_le (K := 0) (ε := 0) hcont1
      (fun u hu => (hdiff1_deriv u ⟨hu.1, le_of_lt hu.2⟩).hasDerivWithinAt)
      h0_1 (fun _ _ => by simp) s.1 s.2
    rw [gronwallBound_ε0_δ0] at hgr1
    have hzero1 : diff1 s.1 = 0 := norm_le_zero_iff.mp hgr1
    dsimp [diff1] at hzero1
    rw [hγ_ext_mem s.2] at hzero1
    exact sub_eq_zero.mp hzero1
  · ext s
    let diff2 : ℝ → ℝ := fun u =>
      (∑ β : Fin 4, jacobianMat4 T (γ_ext u) ν β * V_ext u β) -
        ((jacobianMat4 T x₀ *ᵥ fun j => L₀ j) ν +
          τ * rawIntBCF01 ((geodRHS_BCF b₂ M₁ a₁ γV_T).2 ν) u)
    have hdiff2_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt diff2 0 u := by
      intro u hu
      let su : UnitInterval01 := ⟨u, hu⟩
      have hd_sum : HasDerivAt (fun r => ∑ β : Fin 4, jacobianMat4 T (γ_ext r) ν β * V_ext r β)
          (τ * ((∑ α : Fin 4, ∑ κ : Fin 4,
              pderiv4 α (pderiv4 κ (fun w => T w ν)) (vecAtBCF01 γV.1 su) * γV.2 α su * γV.2 κ su) -
            (∑ β : Fin 4, jacobianMat4 T (vecAtBCF01 γV.1 su) ν β *
              (∑ α : Fin 4, ∑ κ : Fin 4,
                christoffel4 (kerrIngoingPolarMetric4 b₁ M₁ a₁) (vecAtBCF01 γV.1 su) β α κ *
                  γV.2 α su * γV.2 κ su)))) u := by
        have heach : ∀ β : Fin 4,
            HasDerivAt (fun r => jacobianMat4 T (γ_ext r) ν β * V_ext r β)
              ((∑ α : Fin 4, pderiv4 α (pderiv4 β (fun w => T w ν)) (vecAtBCF01 γV.1 su) *
                  (τ * γV.2 α su)) * γV.2 β su +
               jacobianMat4 T (vecAtBCF01 γV.1 su) ν β *
                 (-τ * ∑ α : Fin 4, ∑ κ : Fin 4,
                   christoffel4 (kerrIngoingPolarMetric4 b₁ M₁ a₁) (vecAtBCF01 γV.1 su) β α κ *
                     γV.2 α su * γV.2 κ su)) u := by
          intro β
          have hJ_d : DifferentiableAt ℝ (fun z => jacobianMat4 T z ν β) (γ_ext u) := by
            rw [hγ_ext_mem hu]
            exact ((hJT_cd1 ν β).contDiffAt (hU_src.mem_nhds (hγ_in su))).differentiableAt one_ne_zero
          have hdJ : HasDerivAt (fun r => jacobianMat4 T (γ_ext r) ν β)
              (∑ α : Fin 4, pderiv4 α (pderiv4 β (fun w => T w ν)) (vecAtBCF01 γV.1 su) *
                (τ * γV.2 α su)) u := by
            refine (hJ_d.hasFDerivAt.comp_hasDerivAt u (hγ_ext_deriv hu)).congr_deriv ?_
            have hdecomp : (WithLp.toLp 2 fun j : Fin 4 => τ * γV.2 j su) =
                ∑ α : Fin 4, (τ * γV.2 α su) • basisVec4 α := by
              ext j; simp [basisVec4_apply]
            rw [hdecomp, hγ_ext_mem hu, map_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [map_smul, smul_eq_mul]
            change (τ * γV.2 α su) * pderiv4 α (pderiv4 β (fun w => T w ν)) (vecAtBCF01 γV.1 su) = _
            ring
          refine (hdJ.mul (hV_ext_deriv hu β)).congr_deriv ?_
          rw [hγ_ext_mem hu, hV_ext_mem hu β]
        refine (HasDerivAt.fun_sum fun β _ => heach β).congr_deriv ?_
        rw [Finset.sum_add_distrib, mul_sub]
        have hp1 : (∑ β : Fin 4, (∑ α : Fin 4,
            pderiv4 α (pderiv4 β (fun w => T w ν)) (vecAtBCF01 γV.1 su) * (τ * γV.2 α su)) * γV.2 β su) =
            τ * ∑ α : Fin 4, ∑ κ : Fin 4,
              pderiv4 α (pderiv4 κ (fun w => T w ν)) (vecAtBCF01 γV.1 su) * γV.2 α su * γV.2 κ su := by
          have hs1 : (∑ β : Fin 4, (∑ α : Fin 4,
              pderiv4 α (pderiv4 β (fun w => T w ν)) (vecAtBCF01 γV.1 su) * (τ * γV.2 α su)) * γV.2 β su) =
              ∑ β : Fin 4, ∑ α : Fin 4,
                τ * (pderiv4 α (pderiv4 β (fun w => T w ν)) (vecAtBCF01 γV.1 su) * γV.2 α su * γV.2 β su) := by
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => by ring
          rw [hs1, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => (Finset.mul_sum _ _ _).symm
        have hp2 : (∑ β : Fin 4, jacobianMat4 T (vecAtBCF01 γV.1 su) ν β *
            (-τ * ∑ α : Fin 4, ∑ κ : Fin 4,
              christoffel4 (kerrIngoingPolarMetric4 b₁ M₁ a₁) (vecAtBCF01 γV.1 su) β α κ *
                γV.2 α su * γV.2 κ su)) =
            -(τ * ∑ β : Fin 4, jacobianMat4 T (vecAtBCF01 γV.1 su) ν β *
              (∑ α : Fin 4, ∑ κ : Fin 4,
                christoffel4 (kerrIngoingPolarMetric4 b₁ M₁ a₁) (vecAtBCF01 γV.1 su) β α κ *
                  γV.2 α su * γV.2 κ su)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun β _ => by ring
        rw [hp1, hp2]; ring
      have hd_right := (((hasStrictDerivAt_rawIntBCF01 ((geodRHS_BCF b₂ M₁ a₁ γV_T).2 ν) u).hasDerivAt).const_mul τ).const_add ((jacobianMat4 T x₀ *ᵥ fun j => L₀ j) ν)
      refine (hd_sum.sub hd_right).congr_deriv ?_
      have hquad := christoffel4_pullback_quadratic hU_src isOpen_kerrPositiveRadiusDomain4
        hT_cd hT_maps (fun μ σ => (hvac₂.smooth μ σ).of_le (by simp))
        (fun y hy => (hvac₂.lorentzian y hy).isSymm)
        (fun y hy => ne_of_lt (hvac₂.lorentzian y hy).det_neg)
        hpb (hγ_in su) (hJT_det _ (hγ_in su)) (fun j => γV.2 j su) ν
      dsimp only at hquad
      rw [hquad, extBCF01_of_mem _ hu]
      have hRHS₂ : (geodRHS_BCF b₂ M₁ a₁ γV_T).2 ν su =
          - ∑ μ : Fin 4, ∑ σ : Fin 4,
            christoffel4 (kerrIngoingPolarMetric4 b₂ M₁ a₁) (T (vecAtBCF01 γV.1 su)) ν μ σ *
              (jacobianMat4 T (vecAtBCF01 γV.1 su) *ᵥ fun j => γV.2 j su) μ *
              (jacobianMat4 T (vecAtBCF01 γV.1 su) *ᵥ fun j => γV.2 j su) σ := by
        show (-(∑ μ : Fin 4, ∑ σ : Fin 4, chrisBCF b₂ M₁ a₁ ν μ σ γV_T.1 * γV_T.2 μ * γV_T.2 σ)) su = _
        simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply,
          BoundedContinuousFunction.coe_sum, Finset.sum_apply,
          BoundedContinuousFunction.coe_mul, Pi.mul_apply]
        congr 1
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [chrisBCF_apply b₂ M₁ a₁ ν μ σ hpos₂ su, hvec_T su]
        rfl
      change τ * (- ∑ μ : Fin 4, ∑ σ : Fin 4,
          christoffel4 (kerrIngoingPolarMetric4 b₂ M₁ a₁) (T (vecAtBCF01 γV.1 su)) ν μ σ *
            (jacobianMat4 T (vecAtBCF01 γV.1 su) *ᵥ fun j => γV.2 j su) μ *
            (jacobianMat4 T (vecAtBCF01 γV.1 su) *ᵥ fun j => γV.2 j su) σ) -
        τ * (geodRHS_BCF b₂ M₁ a₁ γV_T).2 ν su = 0
      rw [hRHS₂]; ring
    have hcont2 : ContinuousOn diff2 (Icc 0 1) :=
      fun u hu =>
        (hdiff2_deriv u hu).continuousAt.continuousWithinAt
    have h0_2 : ‖diff2 0‖ ≤ 0 := by
      have hz : diff2 0 = 0 := by
        have h00 : γ_ext 0 = x₀ := by
          rw [hγ_ext_mem (left_mem_Icc.mpr zero_le_one), hγ0]
        have hV00 : ∀ β : Fin 4, V_ext 0 β = L₀ β := fun β => by
          rw [hV_ext_mem (left_mem_Icc.mpr zero_le_one) β]
          exact congr_fun hV0 β
        simp [diff2, h00, hV00, Matrix.mulVec, dotProduct]
      simp [hz]
    have hgr2 := norm_le_gronwallBound_of_norm_deriv_right_le (K := 0) (ε := 0) hcont2
      (fun u hu => (hdiff2_deriv u ⟨hu.1, le_of_lt hu.2⟩).hasDerivWithinAt)
      h0_2 (fun _ _ => by simp) s.1 s.2
    rw [gronwallBound_ε0_δ0] at hgr2
    have hzero2 : diff2 s.1 = 0 := norm_le_zero_iff.mp hgr2
    dsimp [diff2] at hzero2
    rw [hγ_ext_mem s.2] at hzero2
    simp_rw [hV_ext_mem s.2] at hzero2
    exact sub_eq_zero.mp hzero2


lemma blSlicePhi0_halfTurn (isNorth : Bool) (M₁ a₁ v₁ vK₁ r₁ : ℝ)
    {δ_ode : ℝ}
    (hspec : ∀ p : ℝ × ℝ × ℝ, |p.1| < δ_ode → p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 →
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol isNorth M₁ a₁ vK₁ r₁) p ∧
      blGeodSol isNorth M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
      blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, blGeodSol isNorth M₁ a₁ vK₁ r₁ p) = 0)
    {w : Vec4} (hτ : |w 1 - v₁| < δ_ode) (hXY : (w 2) ^ 2 + (w 3) ^ 2 ≤ 4) :
    halfTurnPolar4 (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ w) =
      blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ (halfTurnPolar4 w) := by
  let p := (w 1 - v₁, w 2, w 3)
  let p_ht := (w 1 - v₁, -w 2, -w 3)
  obtain ⟨_, hpos, hsol⟩ := hspec p hτ hXY
  have hht_cd : ContDiff ℝ 2 halfTurnPolar4 := by
    let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    change ContDiff ℝ 2 (fun z : Vec4 => eLp ![z 0, z 1, -z 2, -z 3])
    refine eLp.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i <;> simp
    · exact (coordCLM4 0).contDiff
    · exact (coordCLM4 1).contDiff
    · exact (coordCLM4 2).contDiff.neg
    · exact (coordCLM4 3).contDiff.neg
  have hJ_det : ∀ z ∈ kerrPositiveRadiusDomain4, (jacobianMat4 halfTurnPolar4 z).det ≠ 0 := by
    intro z _
    rw [jacobianMat4_halfTurnPolar4 z, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
  obtain ⟨γV_T, hpos_T, hvec_T, hsol_T⟩ :=
    geodPicard_pushforward_isometry isNorth isNorth M₁ a₁
      isOpen_kerrPositiveRadiusDomain4 Subset.rfl hht_cd.contDiffOn
      (fun z hz => by have hz1 : 0 < z 1 := hz; show 0 < (halfTurnPolar4 z) 1; simpa [halfTurnPolar4] using hz1)
      hJ_det (fun z _ => pullback_halfTurnPolar4_kerrIngoingPolarMetric4 isNorth M₁ a₁ z)
      (x₀ := mkVec4 vK₁ r₁ (w 2) (w 3))
      (L₀ := blOutgoingNullVec4 isNorth M₁ a₁ r₁ (w 2) (w 3))
      hpos ((blPicardMap_eq_zero_iff isNorth M₁ a₁ vK₁ r₁ p _).mp hsol)
  have hinit_T :
      (fun i => constBCF01 (halfTurnPolar4 (mkVec4 vK₁ r₁ (w 2) (w 3)) i),
       fun i => constBCF01 ((jacobianMat4 halfTurnPolar4 (mkVec4 vK₁ r₁ (w 2) (w 3)) *ᵥ
         fun j => blOutgoingNullVec4 isNorth M₁ a₁ r₁ (w 2) (w 3) j) i)) =
      blInitGeodState isNorth M₁ a₁ vK₁ r₁ p_ht := by
    have hL_ht := blOutgoingNullVec4_halfTurn isNorth M₁ a₁ r₁ (w 2) (w 3)
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · ext s; fin_cases i <;> simp [blInitGeodState, halfTurnPolar4, p_ht]
    · ext s
      rw [jacobianMat4_halfTurnPolar4]
      have hhi := congr_arg (fun v : Vec4 => v i) hL_ht.symm
      fin_cases i <;>
        simp [blInitGeodState, Matrix.mulVec, dotProduct, Fin.sum_univ_four, p_ht] at hhi ⊢ <;>
        simpa [halfTurnPolar4] using hhi
  rw [hinit_T] at hsol_T
  have hsol_ht : blGeodSol isNorth M₁ a₁ vK₁ r₁ p_ht = γV_T :=
    blGeodSol_eq_of_sol isNorth M₁ a₁ vK₁ r₁ p_ht hpos_T
      ((blPicardMap_eq_zero_iff isNorth M₁ a₁ vK₁ r₁ p_ht γV_T).mpr hsol_T)
  have harg : ((halfTurnPolar4 w) 1 - v₁, (halfTurnPolar4 w) 2, (halfTurnPolar4 w) 3) = p_ht := by
    simp [halfTurnPolar4, p_ht]
  unfold blSlicePhi0
  rw [harg, hsol_ht, hvec_T sOne01]

lemma blSlicePhi0_stereoTransition (M₁ a₁ v₁ vK₁ r₁ : ℝ)
    {δ_ode : ℝ}
    (hspecT : ∀ p : ℝ × ℝ × ℝ, |p.1| < δ_ode → p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 →
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol true M₁ a₁ vK₁ r₁) p ∧
      blGeodSol true M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
      blPicardMap true M₁ a₁ vK₁ r₁ (p, blGeodSol true M₁ a₁ vK₁ r₁ p) = 0)
    {w : Vec4} (hτ : |w 1 - v₁| < δ_ode)
    (hXY_lo : (1 / 4 : ℝ) < (w 2) ^ 2 + (w 3) ^ 2) (hXY_hi : (w 2) ^ 2 + (w 3) ^ 2 < 4)
    (hcurve_ne : ∀ s : UnitInterval01,
      let γ := (blGeodSol true M₁ a₁ vK₁ r₁ (w 1 - v₁, w 2, w 3)).1
      (γ 2 s) ^ 2 + (γ 3 s) ^ 2 ≠ 0) :
    stereoTransition4 (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w) =
      blSlicePhi0 false M₁ a₁ v₁ vK₁ r₁ (stereoTransition4 w) := by
  let p := (w 1 - v₁, w 2, w 3)
  let ρ2 := (w 2) ^ 2 + (w 3) ^ 2
  have hρ2_ne : ρ2 ≠ 0 := ne_of_gt (by linarith)
  let p_st := (w 1 - v₁, w 2 / ρ2, w 3 / ρ2)
  obtain ⟨_, hpos, hsol⟩ := hspecT p hτ (le_of_lt hXY_hi)
  let U_src : Set Vec4 := {z ∈ kerrPositiveRadiusDomain4 | (z 2) ^ 2 + (z 3) ^ 2 ≠ 0}
  have hU_src_open : IsOpen U_src :=
    isOpen_kerrPositiveRadiusDomain4.inter
      (isOpen_ne_fun (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
        continuous_const)
  have hJ_det : ∀ z ∈ U_src, (jacobianMat4 stereoTransition4 z).det ≠ 0 := by
    intro z hz
    have hρz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 := hz.2
    rw [jacobianMat4_stereoTransition4 hρz, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
    intro h0
    apply div_ne_zero (by norm_num : (-1 : ℝ) ≠ 0) (pow_ne_zero 2 hρz)
    rw [← h0]
    field_simp [hρz]
    ring
  obtain ⟨γV_T, hpos_T, hvec_T, hsol_T⟩ :=
    geodPicard_pushforward_isometry true false M₁ a₁
      hU_src_open (fun _ hz => hz.1)
      (contDiffOn_stereoTransition4.mono fun _ hz => hz.2)
      (fun z hz => by have hz1 : 0 < z 1 := hz.1; show 0 < (stereoTransition4 z) 1; simpa [stereoTransition4] using hz1)
      hJ_det (fun z hz => pullback_stereoTransition4_kerrIngoingPolarMetric4 M₁ a₁ hz.2)
      (x₀ := mkVec4 vK₁ r₁ (w 2) (w 3))
      (L₀ := blOutgoingNullVec4 true M₁ a₁ r₁ (w 2) (w 3))
      (fun s => ⟨hpos s, hcurve_ne s⟩)
      ((blPicardMap_eq_zero_iff true M₁ a₁ vK₁ r₁ p _).mp hsol)
  have hinit_T :
      (fun i => constBCF01 (stereoTransition4 (mkVec4 vK₁ r₁ (w 2) (w 3)) i),
       fun i => constBCF01 ((jacobianMat4 stereoTransition4 (mkVec4 vK₁ r₁ (w 2) (w 3)) *ᵥ
         fun j => blOutgoingNullVec4 true M₁ a₁ r₁ (w 2) (w 3) j) i)) =
      blInitGeodState false M₁ a₁ vK₁ r₁ p_st := by
    have hL_st := blOutgoingNullVec4_stereoTransition M₁ a₁ vK₁ r₁ hρ2_ne
    dsimp only at hL_st
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · ext s; fin_cases i <;> simp [blInitGeodState, stereoTransition4, p_st, ρ2]
    · ext s
      have hhi := congr_fun hL_st i
      simpa [blInitGeodState, p_st, ρ2] using hhi
  rw [hinit_T] at hsol_T
  have hsol_st : blGeodSol false M₁ a₁ vK₁ r₁ p_st = γV_T :=
    blGeodSol_eq_of_sol false M₁ a₁ vK₁ r₁ p_st hpos_T
      ((blPicardMap_eq_zero_iff false M₁ a₁ vK₁ r₁ p_st γV_T).mpr hsol_T)
  have harg : ((stereoTransition4 w) 1 - v₁, (stereoTransition4 w) 2, (stereoTransition4 w) 3) = p_st := by
    simp [stereoTransition4, p_st, ρ2]
  unfold blSlicePhi0
  rw [harg, hsol_st, hvec_T sOne01]

/-- **Uniform Exterior Boyer–Lindquist Outgoing Null Slice Package (`0 ≤ M₁`, `|a₁| ≤ M₁`,
`r₁ > r_+(M₁, a₁)`, including flat 4D Minkowski `M₁ = a₁ = 0`)**:
Produces a uniform collar half-width `δ₁ > 0` around `v = v₁` on which `blSlicePhi0` satisfies
`OutgoingNullSliceData4` (with `κ = 0`), `halfTurnPolar4` equivariance, `stereoTransition4`
intertwining on `annulusCylH4`, and initial Boyer–Lindquist sphere embedding `{v_K = vK₁, r = r₁}`
with radial velocity `blOutgoingRdot > 0`. -/
theorem exists_boyerLindquistOutgoingSliceData4 {M₁ a₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (ha₁ : |a₁| ≤ M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁ < r₁)
    (v₁ vK₁ : ℝ) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧
      (∀ isNorth : Bool,
        OutgoingNullSliceData4 (v₁ - δ₁) (v₁ + δ₁) v₁ 0
          kerrPositiveRadiusDomain4
          (kerrIngoingPolarMetric4 isNorth M₁ a₁)
          (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁)) ∧
      (∀ (isNorth : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁),
        halfTurnPolar4 (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ w) =
          blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ (halfTurnPolar4 w)) ∧
      (∀ w ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ),
        (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w 2) ^ 2 +
          (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w 3) ^ 2 ≠ 0 ∧
        stereoTransition4 (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w) =
          blSlicePhi0 false M₁ a₁ v₁ vK₁ r₁ (stereoTransition4 w)) ∧
      (∀ (isNorth : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁), w 1 = v₁ →
        blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ w = mkVec4 vK₁ r₁ (w 2) (w 3) ∧
        sliceTangentVec4 (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁) 1 w =
          blOutgoingNullVec4 isNorth M₁ a₁ r₁ (w 2) (w 3)) := by
  have hr_pos : 0 < r₁ := pos_of_gt_kerrOuterHorizonRadius hM₁ hr₁
  obtain ⟨δ_ode, hδ_ode_pos, hspec⟩ := exists_blGeodDelta hM₁ ha₁ hr₁ vK₁
  let δ₀ : ℝ := δ_ode / 4
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
  have h2δ₀ : 2 * δ₀ ≤ δ_ode := by dsimp [δ₀]; linarith
  -- Open neighborhood `Cyl₀ = cylH4 (v₁ - δ₀) (v₁ + δ₀)`? Wait: to cover the COMPACT closed disk
  -- `K_disk = {XY | XY.1² + XY.2² ≤ 4}`, we need `Φ₀` and its tangents to be continuous on an
  -- OPEN neighborhood of `{0} × {v₁} × K_disk`!
  --Wait: `exists_blGeodDelta` gave `ContDiffAt ℝ ω (blGeodSol b ...)` at EVERY `p` with
  -- `|p.1| < δ_ode` and `p.2.1² + p.2.2² ≤ 4`!
  -- Therefore `blSlicePhi0 b ...` is `ContDiffAt ℝ ω` at EVERY `z = mkVec4 0 v₁ X Y` with `X² + Y² ≤ 4`!
  let Φ₀ := fun b => blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁
  let g_K := fun b => kerrIngoingPolarMetric4 b M₁ a₁
  have hAt_v1 : ∀ (b : Bool) (XY : ℝ × ℝ), XY.1 ^ 2 + XY.2 ^ 2 ≤ 4 →
      ∃ r_xy : ℝ, 0 < r_xy ∧ r_xy ≤ δ₀ ∧
        ∀ u : Vec4, |u 1 - v₁| < r_xy → dist (u 2, u 3) XY < r_xy →
          0 < slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 2 u) ∧
          0 < slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 2 u) *
                slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 3 u) (sliceTangentVec4 (Φ₀ b) 3 u) -
              (slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 3 u)) ^ 2 ∧
          0 < slicePair4 (g_K b) (Φ₀ b) u (basisVec4 1) (sliceTangentVec4 (Φ₀ b) 1 u) ∧
          (let V₁ := sliceTangentVec4 (Φ₀ b) 1 u
           let V₂ := sliceTangentVec4 (Φ₀ b) 2 u
           let V₃ := sliceTangentVec4 (Φ₀ b) 3 u
           0 < V₁ 0 * (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2) -
               V₂ 0 * (V₁ 2 * V₃ 3 - V₁ 3 * V₃ 2) +
               V₃ 0 * (V₁ 2 * V₂ 3 - V₁ 3 * V₂ 2)) ∧
          ‖(blGeodSol b M₁ a₁ vK₁ r₁ (u 1 - v₁, u 2, u 3)).1 -
            (blInitGeodState b M₁ a₁ vK₁ r₁ (u 1 - v₁, u 2, u 3)).1‖ < (1 / 8 : ℝ) := by
    intro b XY hXY
    let z₀ := mkVec4 0 v₁ XY.1 XY.2
    let p₀ : ℝ × ℝ × ℝ := (0, XY.1, XY.2)
    have hp₀_cd := (hspec b p₀ (by simp [p₀, hδ_ode_pos]) hXY).1
    have hΦ_z₀ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (Φ₀ b) z₀ :=
      (contDiffAt_blSlicePhi0_and_Vel b M₁ a₁ v₁ vK₁ r₁
        (by simpa [z₀, p₀] using hp₀_cd)).1
    -- Values of `Φ₀ b` and `sliceTangentVec4 (Φ₀ b) j` at `z₀`:
    have hz₀_0 : z₀ 0 = 0 := by simp [z₀]
    have hz₀_1 : z₀ 1 = v₁ := by simp [z₀]
    have hproj_z₀ : projH4 z₀ = z₀ := projH4_eq_self hz₀_0
    have hΦ_val : Φ₀ b z₀ = mkVec4 vK₁ r₁ XY.1 XY.2 := by
      simpa [Φ₀, z₀] using (blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁).1 z₀ hz₀_1
    -- Compute `sliceTangentVec4 (Φ₀ b) j z₀` for `j = 1, 2, 3` (works even at `X² + Y² = 4`!):
    have hV1_z₀ : sliceTangentVec4 (Φ₀ b) 1 z₀ = blOutgoingNullVec4 b M₁ a₁ r₁ XY.1 XY.2 := by
      -- Approach `z₀` along `(X, Y) ↦ c • (X, Y)` for `c < 1` (`c → 1`), where `z_c ∈ cylH4`!
      have hV1_cont : ContinuousAt (sliceTangentVec4 (Φ₀ b) 1) z₀ := by
        have hV_cd : ContDiffAt ℝ 1 (sliceTangentVec4 (Φ₀ b) 1) z₀ := by
          let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
          have h1 : ∀ i : Fin 4, ContDiffAt ℝ 1 (pderiv4 1 (fun u => Φ₀ b u i)) z₀ := fun i =>
            contDiffAt_pderiv4 (n := 1) 1
              (((coordCLM4 i).contDiff.contDiffAt.comp z₀ hΦ_z₀).of_le (le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ⊤)) (by norm_num)
          change ContDiffAt ℝ 1 (fun w => eLp fun i => pderiv4 1 (fun u => Φ₀ b u i) (projH4 w)) z₀
          refine eLp.contDiff.contDiffAt.comp z₀ (contDiffAt_pi.mpr fun i => ?_)
          have h1i : ContDiffAt ℝ 1 (pderiv4 1 (fun u => Φ₀ b u i)) (projH4 z₀) := by
            rw [hproj_z₀]; exact h1 i
          exact h1i.comp z₀ contDiff_projH4.contDiffAt
        exact hV_cd.continuousAt
      have hL_cont : ContinuousAt (fun w : Vec4 => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3)) z₀ :=
        ((contDiff_blOutgoingNullVec4 (n := 1) b hM₁ hr_pos a₁).continuous.comp
          (((coordCLM4 2).continuous).prodMk (coordCLM4 3).continuous)).continuousAt
      let z_seq : ℝ → Vec4 := fun c => mkVec4 0 v₁ (c * XY.1) (c * XY.2)
      have hseq_tend : Filter.Tendsto z_seq (𝓝[<] (1 : ℝ)) (𝓝 z₀) := by
        have hc : Continuous z_seq := by
          let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
          change Continuous (fun c : ℝ => eLp ![0, v₁, c * XY.1, c * XY.2])
          refine eLp.continuous.comp (continuous_pi fun i => ?_)
          fin_cases i <;> simp
          · exact continuous_const
          · exact continuous_const
          · exact continuous_id.mul continuous_const
          · exact continuous_id.mul continuous_const
        exact (hc.tendsto' 1 z₀ (by ext i; fin_cases i <;> simp [z_seq, z₀])).mono_left nhdsWithin_le_nhds
      have hnt : (𝓝[<] (1 : ℝ)).NeBot := inferInstance
      have hev : (fun c : ℝ => sliceTangentVec4 (Φ₀ b) 1 (z_seq c)) =ᶠ[𝓝[<] (1 : ℝ)]
          fun c : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z_seq c) 2) ((z_seq c) 3) := by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with c hc
        have hzc_cyl : z_seq c ∈ cylH4 (v₁ - δ₀) (v₁ + δ₀) := by
          refine ⟨⟨by show v₁ - δ₀ < v₁; linarith, by show v₁ < v₁ + δ₀; linarith⟩, ?_⟩
          show (c * XY.1) ^ 2 + (c * XY.2) ^ 2 < 4
          have hc2 : c ^ 2 < 1 := by nlinarith [hc.1, hc.2]
          calc (c * XY.1) ^ 2 + (c * XY.2) ^ 2 = c ^ 2 * (XY.1 ^ 2 + XY.2 ^ 2) := by ring
            _ ≤ c ^ 2 * 4 := mul_le_mul_of_nonneg_left hXY (sq_nonneg c)
            _ < 1 * 4 := by linarith
            _ = 4 := one_mul 4
        exact ((blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁).2 hδ₀_pos h2δ₀ (hspec b)
          (z_seq c) hzc_cyl (by simp [z_seq])).1
      simpa [z₀] using tendsto_nhds_unique
        ((hV1_cont.tendsto.comp hseq_tend).congr' hev)
        (hL_cont.tendsto.comp hseq_tend)
    have hV2_z₀ : sliceTangentVec4 (Φ₀ b) 2 z₀ = basisVec4 2 := by
      ext i
      show pderiv4 2 (fun u => Φ₀ b u i) (projH4 z₀) = basisVec4 2 i
      rw [hproj_z₀]
      have hd : DifferentiableAt ℝ (fun u => Φ₀ b u i) z₀ :=
        (((coordCLM4 i).contDiff.contDiffAt.comp z₀ hΦ_z₀).differentiableAt (by simp))
      refine pderiv4_eq_of_hasDerivAt hd ?_
      have hline : (fun t : ℝ => Φ₀ b (z₀ + t • basisVec4 2) i) =
          fun t : ℝ => (mkVec4 vK₁ r₁ (XY.1 + t) XY.2) i := by
        ext t
        dsimp [Φ₀]; rw [(blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁).1 (z₀ + t • basisVec4 2)
          (by simp [z₀, basisVec4_apply])]
        simp [z₀, basisVec4_apply]
      rw [hline]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply, Fin.reduceEq, ↓reduceIte]
      · exact hasDerivAt_const 0 vK₁
      · exact hasDerivAt_const 0 r₁
      · exact ((hasDerivAt_id (0 : ℝ)).const_add XY.1).congr_deriv (by ring)
      · exact hasDerivAt_const 0 XY.2
    have hV3_z₀ : sliceTangentVec4 (Φ₀ b) 3 z₀ = basisVec4 3 := by
      ext i
      show pderiv4 3 (fun u => Φ₀ b u i) (projH4 z₀) = basisVec4 3 i
      rw [hproj_z₀]
      have hd : DifferentiableAt ℝ (fun u => Φ₀ b u i) z₀ :=
        (((coordCLM4 i).contDiff.contDiffAt.comp z₀ hΦ_z₀).differentiableAt (by simp))
      refine pderiv4_eq_of_hasDerivAt hd ?_
      have hline : (fun t : ℝ => Φ₀ b (z₀ + t • basisVec4 3) i) =
          fun t : ℝ => (mkVec4 vK₁ r₁ XY.1 (XY.2 + t)) i := by
        ext t
        dsimp [Φ₀]; rw [(blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁).1 (z₀ + t • basisVec4 3)
          (by simp [z₀, basisVec4_apply])]
        simp [z₀, basisVec4_apply]
      rw [hline]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply, Fin.reduceEq, ↓reduceIte]
      · exact hasDerivAt_const 0 vK₁
      · exact hasDerivAt_const 0 r₁
      · exact hasDerivAt_const 0 XY.1
      · exact ((hasDerivAt_id (0 : ℝ)).const_add XY.2).congr_deriv (by ring)
    -- Continuity in `(τ, X, Y)` at `p₀ = (0, XY.1, XY.2)` (independent of `u 0`!):
    let embP : ℝ × ℝ × ℝ → Vec4 := fun p => mkVec4 0 (v₁ + p.1) p.2.1 p.2.2
    have hembP_cd : ContDiff ℝ (⊤ : WithTop ℕ∞) embP := by
      let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
      have hp2 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ × ℝ => p.2) := contDiff_snd
      change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ × ℝ => eLp ![0, v₁ + p.1, p.2.1, p.2.2])
      refine eLp.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i <;> simp
      · exact contDiff_const
      · exact contDiff_const.add contDiff_fst
      · exact contDiff_fst.comp hp2
      · exact contDiff_snd.comp hp2
    have hembP_0 : embP p₀ = z₀ := by ext i; fin_cases i <;> simp [embP, p₀, z₀]
    have hVj_cont_p : ∀ j : Fin 4,
        ContinuousAt (fun p : ℝ × ℝ × ℝ => sliceTangentVec4 (Φ₀ b) j (embP p)) p₀ := by
      intro j
      let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
      have h1 : ∀ i : Fin 4, ContDiffAt ℝ 1 (pderiv4 j (fun u => Φ₀ b u i)) z₀ := fun i =>
        contDiffAt_pderiv4 (n := 1) j
          (((coordCLM4 i).contDiff.contDiffAt.comp z₀ hΦ_z₀).of_le (le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ⊤)) (by norm_num)
      have hVj_z₀ : ContinuousAt (sliceTangentVec4 (Φ₀ b) j) z₀ := by
        have hcd : ContDiffAt ℝ 1 (sliceTangentVec4 (Φ₀ b) j) z₀ := by
          change ContDiffAt ℝ 1 (fun w => eLp fun i => pderiv4 j (fun u => Φ₀ b u i) (projH4 w)) z₀
          refine eLp.contDiff.contDiffAt.comp z₀ (contDiffAt_pi.mpr fun i => ?_)
          have h1i : ContDiffAt ℝ 1 (pderiv4 j (fun u => Φ₀ b u i)) (projH4 z₀) := by
            rw [hproj_z₀]; exact h1 i
          exact h1i.comp z₀ contDiff_projH4.contDiffAt
        exact hcd.continuousAt
      have hVj_emb : ContinuousAt (sliceTangentVec4 (Φ₀ b) j) (embP p₀) := by
        rw [hembP_0]; exact hVj_z₀
      exact hVj_emb.comp hembP_cd.continuous.continuousAt
    have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 b M₁ a₁
    have hg_cont_p : ∀ α β : Fin 4,
        ContinuousAt (fun p : ℝ × ℝ × ℝ => g_K b (Φ₀ b (embP p)) α β) p₀ := fun α β => by
      have hpos_z₀ : 0 < (Φ₀ b z₀) 1 := by rw [hΦ_val]; simpa using hr_pos
      have hg_at : ContinuousAt (fun y => g_K b y α β) (Φ₀ b (embP p₀)) := by
        rw [hembP_0]
        exact ((hvac.smooth α β).contDiffAt
          (isOpen_kerrPositiveRadiusDomain4.mem_nhds hpos_z₀)).continuousAt
      have hΦ_p : ContinuousAt (fun p => Φ₀ b (embP p)) p₀ := by
        have hc1 : ContinuousAt (Φ₀ b) (embP p₀) := by rw [hembP_0]; exact hΦ_z₀.continuousAt
        exact hc1.comp hembP_cd.continuous.continuousAt
      exact hg_at.tendsto.comp hΦ_p.tendsto
    have hpair_cont : ∀ (A B : ℝ × ℝ × ℝ → Vec4),
        ContinuousAt A p₀ → ContinuousAt B p₀ →
        ContinuousAt (fun p => slicePair4 (g_K b) (Φ₀ b) (embP p) (A p) (B p)) p₀ := by
      intro A B hA hB
      have hfn : (fun p => slicePair4 (g_K b) (Φ₀ b) (embP p) (A p) (B p)) =
          fun p => ∑ α : Fin 4, ∑ β : Fin 4, g_K b (Φ₀ b (embP p)) α β * A p α * B p β := by
        ext p; dsimp [Φ₀]; simp [slicePair4, bilinForm4, blSlicePhi0_projH4]
      rw [hfn]
      exact tendsto_finsetSum Finset.univ fun α _ =>
        tendsto_finsetSum Finset.univ fun β _ =>
          (((hg_cont_p α β).mul (((coordCLM4 α).continuous.continuousAt).comp hA)).mul
            (((coordCLM4 β).continuous.continuousAt).comp hB)).tendsto
    -- Check strict positivity of all 4 invariants and `< 1 / 8` norm bound at `p₀`:
    have hang := kerrIngoingPolarMetric4_angular_pos b hM₁ a₁
      (z := mkVec4 vK₁ r₁ XY.1 XY.2) (by simpa using hr_pos)
      (V₂ := basisVec4 2) (V₃ := basisVec4 3)
      (by simp [basisVec4_apply]) (by simp [basisVec4_apply])
      (by simp [basisVec4_apply]) (by simp [basisVec4_apply])
    have hg22_0 : 0 < slicePair4 (g_K b) (Φ₀ b) (embP p₀)
        (sliceTangentVec4 (Φ₀ b) 2 (embP p₀)) (sliceTangentVec4 (Φ₀ b) 2 (embP p₀)) := by
      rw [hembP_0]; unfold slicePair4
      rw [hproj_z₀, hΦ_val, hV2_z₀]
      exact hang.1 (by simp [basisVec4_apply])
    have hdet0_0 : 0 < slicePair4 (g_K b) (Φ₀ b) (embP p₀)
          (sliceTangentVec4 (Φ₀ b) 2 (embP p₀)) (sliceTangentVec4 (Φ₀ b) 2 (embP p₀)) *
        slicePair4 (g_K b) (Φ₀ b) (embP p₀)
          (sliceTangentVec4 (Φ₀ b) 3 (embP p₀)) (sliceTangentVec4 (Φ₀ b) 3 (embP p₀)) -
        (slicePair4 (g_K b) (Φ₀ b) (embP p₀)
          (sliceTangentVec4 (Φ₀ b) 2 (embP p₀)) (sliceTangentVec4 (Φ₀ b) 3 (embP p₀))) ^ 2 := by
      rw [hembP_0]; unfold slicePair4
      rw [hproj_z₀, hΦ_val, hV2_z₀, hV3_z₀]
      exact hang.2 (by simp [basisVec4_apply])
    have hcr_0 : 0 < slicePair4 (g_K b) (Φ₀ b) (embP p₀)
        (basisVec4 1) (sliceTangentVec4 (Φ₀ b) 1 (embP p₀)) := by
      rw [hembP_0]; unfold slicePair4
      rw [hproj_z₀, hΦ_val, hV1_z₀]
      exact blOutgoingNull_cr_pos b hM₁ hr_pos a₁ vK₁ XY.1 XY.2
    let orientFn : ℝ × ℝ × ℝ → ℝ := fun p =>
      let V₁ := sliceTangentVec4 (Φ₀ b) 1 (embP p)
      let V₂ := sliceTangentVec4 (Φ₀ b) 2 (embP p)
      let V₃ := sliceTangentVec4 (Φ₀ b) 3 (embP p)
      V₁ 0 * (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2) -
        V₂ 0 * (V₁ 2 * V₃ 3 - V₁ 3 * V₃ 2) +
        V₃ 0 * (V₁ 2 * V₂ 3 - V₁ 3 * V₂ 2)
    have horient_cont : ContinuousAt orientFn p₀ := by
      have hc : ∀ (j c : Fin 4), ContinuousAt (fun p => sliceTangentVec4 (Φ₀ b) j (embP p) c) p₀ :=
        fun j c => ((coordCLM4 c).continuous.continuousAt).comp (hVj_cont_p j)
      exact ((((hc 1 0).mul (((hc 2 2).mul (hc 3 3)).sub ((hc 2 3).mul (hc 3 2)))).sub
        ((hc 2 0).mul (((hc 1 2).mul (hc 3 3)).sub ((hc 1 3).mul (hc 3 2))))).add
        ((hc 3 0).mul (((hc 1 2).mul (hc 2 3)).sub ((hc 1 3).mul (hc 2 2)))))
    have horient_0 : 0 < orientFn p₀ := by
      dsimp only [orientFn]
      rw [hembP_0, hV1_z₀, hV2_z₀, hV3_z₀]
      simp [blOutgoingNullVec4, basisVec4_apply]
    let normDiffFn : ℝ × ℝ × ℝ → ℝ := fun p =>
      ‖(blGeodSol b M₁ a₁ vK₁ r₁ p).1 - (blInitGeodState b M₁ a₁ vK₁ r₁ p).1‖
    have hnorm_cont : ContinuousAt normDiffFn p₀ :=
      (((continuous_fst.continuousAt).comp hp₀_cd.continuousAt).sub
        ((continuous_fst.continuousAt).comp
          (contDiff_blInitGeodState b hM₁ hr_pos a₁ vK₁).continuous.continuousAt)).norm
    have hnorm_0 : normDiffFn p₀ < (1 / 8 : ℝ) := by
      dsimp [normDiffFn, p₀]
      rw [blGeodSol_zero b hM₁ hr_pos a₁ vK₁ XY.1 XY.2, sub_self, norm_zero]
      norm_num
    have hev1 : ∀ᶠ p in 𝓝 p₀,
        0 < slicePair4 (g_K b) (Φ₀ b) (embP p)
          (sliceTangentVec4 (Φ₀ b) 2 (embP p)) (sliceTangentVec4 (Φ₀ b) 2 (embP p)) :=
      (hpair_cont _ _ (hVj_cont_p 2) (hVj_cont_p 2)).eventually (Ioi_mem_nhds hg22_0)
    have hev2 : ∀ᶠ p in 𝓝 p₀,
        0 < slicePair4 (g_K b) (Φ₀ b) (embP p)
              (sliceTangentVec4 (Φ₀ b) 2 (embP p)) (sliceTangentVec4 (Φ₀ b) 2 (embP p)) *
            slicePair4 (g_K b) (Φ₀ b) (embP p)
              (sliceTangentVec4 (Φ₀ b) 3 (embP p)) (sliceTangentVec4 (Φ₀ b) 3 (embP p)) -
          (slicePair4 (g_K b) (Φ₀ b) (embP p)
            (sliceTangentVec4 (Φ₀ b) 2 (embP p)) (sliceTangentVec4 (Φ₀ b) 3 (embP p))) ^ 2 :=
      (((hpair_cont _ _ (hVj_cont_p 2) (hVj_cont_p 2)).mul
        (hpair_cont _ _ (hVj_cont_p 3) (hVj_cont_p 3))).sub
        ((hpair_cont _ _ (hVj_cont_p 2) (hVj_cont_p 3)).pow 2)).eventually (Ioi_mem_nhds hdet0_0)
    have hev3 : ∀ᶠ p in 𝓝 p₀,
        0 < slicePair4 (g_K b) (Φ₀ b) (embP p)
          (basisVec4 1) (sliceTangentVec4 (Φ₀ b) 1 (embP p)) :=
      (hpair_cont _ _ continuousAt_const (hVj_cont_p 1)).eventually (Ioi_mem_nhds hcr_0)
    have hev4 : ∀ᶠ p in 𝓝 p₀, 0 < orientFn p :=
      horient_cont.eventually (Ioi_mem_nhds horient_0)
    have hev5 : ∀ᶠ p in 𝓝 p₀, normDiffFn p < (1 / 8 : ℝ) :=
      hnorm_cont.eventually (Iio_mem_nhds hnorm_0)
    obtain ⟨r_b, hr_b_pos, hball⟩ :=
      Metric.eventually_nhds_iff_ball.mp (hev1.and (hev2.and (hev3.and (hev4.and hev5))))
    let r_xy := min r_b δ₀
    refine ⟨r_xy, lt_min hr_b_pos hδ₀_pos, min_le_right _ _, fun u hu_τ hu_xy => ?_⟩
    let pu : ℝ × ℝ × ℝ := (u 1 - v₁, u 2, u 3)
    have hpu_ball : pu ∈ Metric.ball p₀ r_b := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt
        (by simpa [pu, p₀, Real.dist_eq] using lt_of_lt_of_le hu_τ (min_le_left _ _))
        (lt_of_lt_of_le hu_xy (min_le_left _ _))
    have hproj_eq : projH4 (embP pu) = projH4 u := by
      ext i; fin_cases i <;> simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply, embP, pu]
    have hV_eq : ∀ j : Fin 4, sliceTangentVec4 (Φ₀ b) j (embP pu) = sliceTangentVec4 (Φ₀ b) j u := by
      intro j
      rw [← sliceTangentVec4_projH4 (Φ₀ b) j (embP pu), hproj_eq, sliceTangentVec4_projH4]
    have hsp_eq : ∀ A B : Vec4,
        slicePair4 (g_K b) (Φ₀ b) (embP pu) A B = slicePair4 (g_K b) (Φ₀ b) u A B := by
      intro A B
      rw [← slicePair4_projH4 (g_K b) (Φ₀ b) (embP pu) A B, hproj_eq, slicePair4_projH4]
    rcases hball pu hpu_ball with ⟨h1, h2, h3, h4, h5⟩
    simp only [hV_eq, hsp_eq, orientFn] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4, h5⟩
  -- Finite subcover over compact `K_disk = {XY | XY.1² + XY.2² ≤ 4}` across `Bool`:
  let K_disk : Set (ℝ × ℝ) := {XY | XY.1 ^ 2 + XY.2 ^ 2 ≤ 4}
  have hK_closed : IsClosed K_disk :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hK_bdd : Bornology.IsBounded K_disk := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨3, fun XY hXY => ?_⟩
    have hXY' : XY.1 ^ 2 + XY.2 ^ 2 ≤ 4 := hXY
    rw [Metric.mem_closedBall, Prod.dist_eq]
    have h1 : |XY.1| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg XY.2, hXY'],
      by nlinarith [sq_nonneg XY.2, hXY']⟩
    have h2 : |XY.2| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg XY.1, hXY'],
      by nlinarith [sq_nonneg XY.1, hXY']⟩
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    exact max_le (by linarith) (by linarith)
  have hK_comp : IsCompact K_disk := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  choose r_xy hr_xy_pos hr_xy_le hr_xy_spec using fun XY : {q : ℝ × ℝ // q ∈ K_disk} =>
    show ∃ r : ℝ, 0 < r ∧ r ≤ δ₀ ∧ ∀ (b : Bool) (u : Vec4),
        |u 1 - v₁| < r → dist (u 2, u 3) XY.1 < r →
          0 < slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 2 u) ∧
          0 < slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 2 u) *
                slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 3 u) (sliceTangentVec4 (Φ₀ b) 3 u) -
              (slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 3 u)) ^ 2 ∧
          0 < slicePair4 (g_K b) (Φ₀ b) u (basisVec4 1) (sliceTangentVec4 (Φ₀ b) 1 u) ∧
          (let V₁ := sliceTangentVec4 (Φ₀ b) 1 u
           let V₂ := sliceTangentVec4 (Φ₀ b) 2 u
           let V₃ := sliceTangentVec4 (Φ₀ b) 3 u
           0 < V₁ 0 * (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2) -
               V₂ 0 * (V₁ 2 * V₃ 3 - V₁ 3 * V₃ 2) +
               V₃ 0 * (V₁ 2 * V₂ 3 - V₁ 3 * V₂ 2)) ∧
          ‖(blGeodSol b M₁ a₁ vK₁ r₁ (u 1 - v₁, u 2, u 3)).1 -
            (blInitGeodState b M₁ a₁ vK₁ r₁ (u 1 - v₁, u 2, u 3)).1‖ < (1 / 8 : ℝ) from by
      obtain ⟨rT, hrT_pos, hrT_le, hT⟩ := hAt_v1 true XY.1 XY.2
      obtain ⟨rF, hrF_pos, hrF_le, hF⟩ := hAt_v1 false XY.1 XY.2
      refine ⟨min rT rF, lt_min hrT_pos hrF_pos, le_trans (min_le_left _ _) hrT_le,
        fun b u hτ hxy => ?_⟩
      cases b
      · exact hF u (lt_of_lt_of_le hτ (min_le_right _ _)) (lt_of_lt_of_le hxy (min_le_right _ _))
      · exact hT u (lt_of_lt_of_le hτ (min_le_left _ _)) (lt_of_lt_of_le hxy (min_le_left _ _))
  let ball_sub : (ℝ × ℝ) → Set (ℝ × ℝ) := fun XY =>
    if h : XY ∈ K_disk then Metric.ball XY (r_xy ⟨XY, h⟩) else Set.univ
  obtain ⟨t_fin, ht_sub, hcover⟩ :=
    hK_comp.elim_nhds_subcover ball_sub fun XY hXY => by
      dsimp [ball_sub]; rw [dite_eq_left_of_eq_true (eq_true hXY)]; exact Metric.ball_mem_nhds XY (hr_xy_pos ⟨XY, hXY⟩)
  have ht_ne : t_fin.Nonempty := by
    have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ K_disk := by show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 4; norm_num
    have hu := hcover h0_mem
    rw [Set.mem_iUnion₂] at hu
    rcases hu with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  let r_on_fin : (ℝ × ℝ) → ℝ := fun XY => if h : XY ∈ K_disk then r_xy ⟨XY, h⟩ else δ₀
  let δ₁ : ℝ := t_fin.inf' ht_ne r_on_fin
  have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff ht_ne).mpr fun XY hXY => by
    dsimp [r_on_fin]; rw [dite_eq_left_of_eq_true (eq_true (ht_sub XY hXY))]; exact hr_xy_pos _
  have hδ₁_le_δ₀ : δ₁ ≤ δ₀ := by
    rcases ht_ne with ⟨XY₀, hXY₀⟩
    refine le_trans (Finset.inf'_le r_on_fin hXY₀) ?_
    dsimp [r_on_fin]; rw [dite_eq_left_of_eq_true (eq_true (ht_sub XY₀ hXY₀))]; exact hr_xy_le _
  have h2δ₁ : 2 * δ₁ ≤ δ_ode := by linarith
  have hpos_all : ∀ (b : Bool), ∀ u ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁),
      0 < slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 2 u) ∧
      0 < slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 2 u) *
            slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 3 u) (sliceTangentVec4 (Φ₀ b) 3 u) -
          (slicePair4 (g_K b) (Φ₀ b) u (sliceTangentVec4 (Φ₀ b) 2 u) (sliceTangentVec4 (Φ₀ b) 3 u)) ^ 2 ∧
      0 < slicePair4 (g_K b) (Φ₀ b) u (basisVec4 1) (sliceTangentVec4 (Φ₀ b) 1 u) ∧
      (let V₁ := sliceTangentVec4 (Φ₀ b) 1 u
       let V₂ := sliceTangentVec4 (Φ₀ b) 2 u
       let V₃ := sliceTangentVec4 (Φ₀ b) 3 u
       0 < V₁ 0 * (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2) -
           V₂ 0 * (V₁ 2 * V₃ 3 - V₁ 3 * V₃ 2) +
           V₃ 0 * (V₁ 2 * V₂ 3 - V₁ 3 * V₂ 2)) ∧
      ‖(blGeodSol b M₁ a₁ vK₁ r₁ (u 1 - v₁, u 2, u 3)).1 -
        (blInitGeodState b M₁ a₁ vK₁ r₁ (u 1 - v₁, u 2, u 3)).1‖ < (1 / 8 : ℝ) := by
    intro b u hu
    have hXY_mem : (u 2, u 3) ∈ K_disk := le_of_lt hu.2
    have hcov := hcover hXY_mem
    rw [Set.mem_iUnion₂] at hcov
    rcases hcov with ⟨XY₀, hXY₀_t, hball_mem⟩
    have hXY₀_K : XY₀ ∈ K_disk := ht_sub XY₀ hXY₀_t
    dsimp [ball_sub] at hball_mem
    rw [dite_eq_left_of_eq_true (eq_true hXY₀_K)] at hball_mem
    have hδ₁_le : δ₁ ≤ r_xy ⟨XY₀, hXY₀_K⟩ := by
      have h1 := Finset.inf'_le r_on_fin hXY₀_t
      dsimp [r_on_fin] at h1; rwa [dite_eq_left_of_eq_true (eq_true hXY₀_K)] at h1
    have hτ : |u 1 - v₁| < r_xy ⟨XY₀, hXY₀_K⟩ :=
      lt_of_lt_of_le (abs_lt.mpr ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩) hδ₁_le
    exact hr_xy_spec ⟨XY₀, hXY₀_K⟩ b u hτ (Metric.mem_ball.mp hball_mem)
  refine ⟨δ₁, hδ₁_pos, fun b => ?_, fun b w hw => ?_, fun w hw => ?_, fun b w hw hw1 => ?_⟩
  · have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 b M₁ a₁
    have hmem_ode : ∀ u ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁),
        |u 1 - v₁| < δ_ode ∧ (u 2) ^ 2 + (u 3) ^ 2 ≤ 4 := fun u hu =>
      ⟨by rw [abs_lt]; constructor <;> linarith [hu.1.1, hu.1.2], le_of_lt hu.2⟩
    have hgauss := blSlicePhi0_gauss_null b hM₁ hr_pos a₁ v₁ vK₁ hδ₁_pos h2δ₁ (hspec b)
    have hacc := (blSlicePhi0_tangent1_and_covAccel b M₁ a₁ v₁ vK₁ r₁ hδ₁_pos h2δ₁ (hspec b)).2
    exact
      { v₀_mem := ⟨by linarith, by linarith⟩
        isOpen_UK := isOpen_kerrPositiveRadiusDomain4
        convex_UK := convex_kerrPositiveRadiusDomain4
        gK_cd := fun s α β => (hvac.smooth α β).of_le (by simp)
        gK_symm := fun z hz => (hvac.lorentzian z hz).isSymm
        gK_det := fun z hz => ne_of_lt (hvac.lorentzian z hz).det_neg
        gK_ric := fun z hz μ ν => hvac.ricci_zero z hz μ ν
        Φ₀_proj := blSlicePhi0_projH4 b M₁ a₁ v₁ vK₁ r₁
        Φ₀_cd := fun s u hu =>
          (((contDiffAt_blSlicePhi0_and_Vel b M₁ a₁ v₁ vK₁ r₁
            (hspec b _ (hmem_ode u hu).1 (hmem_ode u hu).2).1).1).of_le (by simp)).contDiffWithinAt
        Φ₀_maps := fun u hu => (hspec b _ (hmem_ode u hu).1 (hmem_ode u hu).2).2.1 sOne01
        null_11 := fun u hu => (hgauss u hu).1
        null_12 := fun u hu => (hgauss u hu).2.1
        null_13 := fun u hu => (hgauss u hu).2.2
        g22_pos := fun u hu => (hpos_all b u hu).1
        det0_pos := fun u hu => (hpos_all b u hu).2.1
        cr_pos := fun u hu => (hpos_all b u hu).2.2.1
        orient_pos := fun u hu => (hpos_all b u hu).2.2.2.1
        covAccel := fun p hp hp0 => hacc p hp hp0 }
  · exact blSlicePhi0_halfTurn b M₁ a₁ v₁ vK₁ r₁ (hspec b)
      (by rw [abs_lt]; constructor <;> linarith [hw.1.1, hw.1.2]) (le_of_lt hw.2)
  · have hcurve_ne : ∀ s : UnitInterval01,
        let γ := (blGeodSol true M₁ a₁ vK₁ r₁ (w 1 - v₁, w 2, w 3)).1
        (γ 2 s) ^ 2 + (γ 3 s) ^ 2 ≠ 0 := by
      intro s
      let γ := (blGeodSol true M₁ a₁ vK₁ r₁ (w 1 - v₁, w 2, w 3)).1
      let init := (blInitGeodState true M₁ a₁ vK₁ r₁ (w 1 - v₁, w 2, w 3)).1
      have hnbd : ‖γ - init‖ < (1 / 8 : ℝ) := (hpos_all true w hw.1).2.2.2.2
      have hd2 : |γ 2 s - w 2| < (1 / 8 : ℝ) := by
        have h1 : |γ 2 s - init 2 s| ≤ ‖γ 2 - init 2‖ := by
          simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (γ 2 - init 2) s
        have h2 : ‖γ 2 - init 2‖ ≤ ‖γ - init‖ := norm_le_pi_norm (γ - init) 2
        have hi : init 2 s = w 2 := rfl
        rw [hi] at h1; linarith
      have hd3 : |γ 3 s - w 3| < (1 / 8 : ℝ) := by
        have h1 : |γ 3 s - init 3 s| ≤ ‖γ 3 - init 3‖ := by
          simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (γ 3 - init 3) s
        have h2 : ‖γ 3 - init 3‖ ≤ ‖γ - init‖ := norm_le_pi_norm (γ - init) 3
        have hi : init 3 s = w 3 := rfl
        rw [hi] at h1; linarith
      have hmax : (1 / 3 : ℝ) < |w 2| ∨ (1 / 3 : ℝ) < |w 3| := by
        by_contra! hle
        have hsq2 : (w 2) ^ 2 ≤ (1 / 9 : ℝ) := by
          rw [← sq_abs]; nlinarith [abs_nonneg (w 2), hle.1]
        have hsq3 : (w 3) ^ 2 ≤ (1 / 9 : ℝ) := by
          rw [← sq_abs]; nlinarith [abs_nonneg (w 3), hle.2]
        linarith [hw.2]
      rcases hmax with h2 | h3
      · have hg2 : (0 : ℝ) < |γ 2 s| := by
          have htri : |w 2| - |γ 2 s| ≤ |γ 2 s - w 2| := by
            simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (w 2) (γ 2 s)
          linarith
        exact ne_of_gt (by nlinarith [sq_pos_of_pos hg2, sq_nonneg (γ 3 s), sq_abs (γ 2 s)])
      · have hg3 : (0 : ℝ) < |γ 3 s| := by
          have htri : |w 3| - |γ 3 s| ≤ |γ 3 s - w 3| := by
            simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (w 3) (γ 3 s)
          linarith
        exact ne_of_gt (by nlinarith [sq_pos_of_pos hg3, sq_nonneg (γ 2 s), sq_abs (γ 3 s)])
    refine ⟨hcurve_ne sOne01, ?_⟩
    exact blSlicePhi0_stereoTransition M₁ a₁ v₁ vK₁ r₁ (hspec true)
      (by rw [abs_lt]; constructor <;> linarith [hw.1.1.1, hw.1.1.2]) hw.2 hw.1.2 hcurve_ne
  · obtain ⟨hΦ_v1, hV_v1⟩ := blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁
    exact ⟨hΦ_v1 w hw1, (hV_v1 hδ₁_pos h2δ₁ (hspec b) w hw hw1).1⟩

/-- **Complete Initial-End Collar Specification (`boyerLindquistCollarEnd_spec`)**:
For any exterior Kerr, Schwarzschild, or flat Minkowski Boyer–Lindquist sphere `(M₁, a₁, r₁)`
(`0 ≤ M₁`, `|a₁| ≤ M₁`, `r₁ > r_+(M₁, a₁)`, explicitly including flat 4D Minkowski `M₁ = a₁ = 0`),
given the slice data from `exists_boyerLindquistOutgoingSliceData4` on `(v₁ - δ₁, v₁ + δ₁)` and any
collar half-width `0 < δ ≤ δ₁`, the unified cubic collar builder produces two-chart `C^{k+4}`
diffeomorphisms `Φ₁ : Bool → Vec4 → Vec4` and double-null jets `J₁ : Bool → DoubleNullJetData4`
satisfying:
* `halfTurnPolar4` (`R_π`) and `stereoTransition4` North-South compatibility,
* `MapsStartToBoyerLindquistSphere4 v₁ vK₁ r₁ Φ₁` (`Φ₁(0, v₁, X, Y) = (vK₁, r₁, X, Y)` and
  `∂_v r = blOutgoingRdot > 0`), and
* `MatchesMetricTwoJetAlong4 k v₁ δ` (`j ≤ 2` Fréchet derivatives in all 4 spacetime directions)
  against `(M₁, a₁)`-Kerr for any vacuum double-null bridge jet `J_bridge` matching `J₁`'s Stage-0
  data on `|v - v₁| < δ` and 9-field initial data at `v = v₁`. -/
theorem boyerLindquistCollarEnd_spec {k : ℕ} (hk : 3 ≤ k)
    {v_lo' v_hi' v₁ vK₁ r₁ δ₁ δ M₁ a₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (ha₁ : |a₁| ≤ M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁ < r₁)
    (hδ : 0 < δ) (hδ_le : δ ≤ δ₁)
    (hlo' : v_lo' ≤ v₁ - δ) (hhi' : v₁ + δ ≤ v_hi')
    (hS : ∀ b : Bool,
      OutgoingNullSliceData4 (v₁ - δ₁) (v₁ + δ₁) v₁ 0
        kerrPositiveRadiusDomain4
        (kerrIngoingPolarMetric4 b M₁ a₁)
        (blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁))
    (hΦ₀_ht : ∀ (b : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁),
      halfTurnPolar4 (blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁ w) =
        blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁ (halfTurnPolar4 w))
    (hΦ₀_st : ∀ w ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ),
      (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w 2) ^ 2 +
        (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w 3) ^ 2 ≠ 0 ∧
      stereoTransition4 (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w) =
        blSlicePhi0 false M₁ a₁ v₁ vK₁ r₁ (stereoTransition4 w))
    (hΦ₀_v1 : ∀ (b : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁), w 1 = v₁ →
      blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁ w = mkVec4 vK₁ r₁ (w 2) (w 3) ∧
      sliceTangentVec4 (blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁) 1 w =
        blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3))
    {w1_init w2_init : Bool → Vec4 → ℝ}
    (hw1 : ∀ b : Bool,
      ContDiffOn ℝ (((k + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (w1_init b) (cylH4 (v₁ - δ₁) (v₁ + δ₁)))
    (hw2 : ∀ b : Bool,
      ContDiffOn ℝ (((k + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (w2_init b) (cylH4 (v₁ - δ₁) (v₁ + δ₁)))
    (hw1_ht : ∀ (b : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁), w 0 = 0 → w 1 = v₁ →
      w1_init b (halfTurnPolar4 w) = w1_init b w)
    (hw2_ht : ∀ (b : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁), w 0 = 0 → w 1 = v₁ →
      w2_init b (halfTurnPolar4 w) = w2_init b w)
    (hw1_st : ∀ w ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ), w 0 = 0 → w 1 = v₁ →
      w1_init true w = w1_init false (stereoTransition4 w))
    (hw2_st : ∀ w ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ), w 0 = 0 → w 1 = v₁ →
      w2_init true w = w2_init false (stereoTransition4 w)) :
    let Φ₁ := fun b => doubleNullCubicCollarPhi4 (hS b) (hw1 b) (w2_init b)
    let J₁ := fun b => doubleNullCubicCollarJet4 (hS b) (hw1 b) (w2_init b)
    (∀ b : Bool,
      ContDiffOn ℝ (((k + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (Φ₁ b) (cylH4 (v₁ - δ₁) (v₁ + δ₁)) ∧
      JetDataContDiffOn4 (k + 4) (v₁ - δ₁) (v₁ + δ₁) (J₁ b) ∧
      JetDataProjInvOn4 (cylH4 (v₁ - δ₁) (v₁ + δ₁)) (J₁ b)) ∧
    (∀ b : Bool,
      (∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁),
        (J₁ b).Ω₀ (halfTurnPolar4 w) = (J₁ b).Ω₀ w ∧
        (J₁ b).g22 (halfTurnPolar4 w) = (J₁ b).g22 w ∧
        (J₁ b).g23 (halfTurnPolar4 w) = (J₁ b).g23 w ∧
        (J₁ b).g33 (halfTurnPolar4 w) = (J₁ b).g33 w) ∧
      (∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁), w 0 = 0 → w 1 = v₁ →
        -(J₁ b).b12 (halfTurnPolar4 w) = (J₁ b).b12 w ∧
        -(J₁ b).b13 (halfTurnPolar4 w) = (J₁ b).b13 w ∧
        (J₁ b).k22 (halfTurnPolar4 w) = (J₁ b).k22 w ∧
        (J₁ b).k23 (halfTurnPolar4 w) = (J₁ b).k23 w ∧
        (J₁ b).k33 (halfTurnPolar4 w) = (J₁ b).k33 w ∧
        (J₁ b).w1 (halfTurnPolar4 w) = (J₁ b).w1 w ∧
        (J₁ b).h22 (halfTurnPolar4 w) = (J₁ b).h22 w ∧
        (J₁ b).h23 (halfTurnPolar4 w) = (J₁ b).h23 w ∧
        (J₁ b).w2 (halfTurnPolar4 w) = (J₁ b).w2 w)) ∧
    (let J' := stereoPullbackJetData4 (J₁ false);
      (∀ w ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ),
        (J₁ true).Ω₀ w = J'.Ω₀ w ∧ (J₁ true).g22 w = J'.g22 w ∧
        (J₁ true).g23 w = J'.g23 w ∧ (J₁ true).g33 w = J'.g33 w) ∧
      (∀ w ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ), w 0 = 0 → w 1 = v₁ →
        (J₁ true).b12 w = J'.b12 w ∧ (J₁ true).b13 w = J'.b13 w ∧
        (J₁ true).k22 w = J'.k22 w ∧ (J₁ true).k23 w = J'.k23 w ∧
        (J₁ true).k33 w = J'.k33 w ∧
        (J₁ true).w1 w = J'.w1 w ∧
        (J₁ true).h22 w = J'.h22 w ∧ (J₁ true).h23 w = J'.h23 w ∧
        (J₁ true).w2 w = J'.w2 w)) ∧
    MapsStartToBoyerLindquistSphere4 v₁ vK₁ r₁ Φ₁ ∧
    (∀ {J_bridge : Bool → DoubleNullJetData4},
      (∀ b : Bool, JetDataContDiffOn4 3 v_lo' v_hi' (J_bridge b)) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', 0 < (J_bridge b).Ω₀ w) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', 0 < (J_bridge b).g22 w) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi',
        0 < (J_bridge b).g22 w * (J_bridge b).g33 w - ((J_bridge b).g23 w) ^ 2) →
      (∀ b : Bool, JetDataProjInvOn4 (cylH4 v_lo' v_hi') (J_bridge b)) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
        ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 (J_bridge b)) w μ ν = 0) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
        pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 2 2) w = 0 ∧
        pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 2 3) w = 0 ∧
        pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 0 1) w = 0) →
      (∀ (b : Bool), ∀ w ∈ cylH4 (v₁ - δ) (v₁ + δ),
        (J_bridge b).Ω₀ w = (J₁ b).Ω₀ w ∧ (J_bridge b).g22 w = (J₁ b).g22 w ∧
        (J_bridge b).g23 w = (J₁ b).g23 w ∧ (J_bridge b).g33 w = (J₁ b).g33 w) →
      (∀ (b : Bool), ∀ w ∈ cylH4 (v₁ - δ) (v₁ + δ), w 0 = 0 → w 1 = v₁ →
        (J_bridge b).b12 w = (J₁ b).b12 w ∧ (J_bridge b).b13 w = (J₁ b).b13 w ∧
        (J_bridge b).k22 w = (J₁ b).k22 w ∧ (J_bridge b).k23 w = (J₁ b).k23 w ∧
        (J_bridge b).k33 w = (J₁ b).k33 w ∧
        (J_bridge b).w1 w = (J₁ b).w1 w ∧
        (J_bridge b).h22 w = (J₁ b).h22 w ∧ (J_bridge b).h23 w = (J₁ b).h23 w ∧
        (J_bridge b).w2 w = (J₁ b).w2 w) →
      MatchesMetricTwoJetAlong4 k v₁ δ
        (fun b => jetDoubleNullMetric4 (J_bridge b))
        (fun b => kerrIngoingPolarMetric4 b M₁ a₁)
        (fun b => jetDoubleNullDomain4 v_lo' v_hi' (J_bridge b))
        (fun _ => kerrPositiveRadiusDomain4)
        Φ₁) := by
  intro Φ₁ J₁
  let U_T_tgt : Set Vec4 := {y ∈ kerrPositiveRadiusDomain4 | (y 2) ^ 2 + (y 3) ^ 2 ≠ 0}
  have hUT_tgt_open : IsOpen U_T_tgt :=
    isOpen_kerrPositiveRadiusDomain4.inter
      (isOpen_ne_fun (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
        continuous_const)
  have hlo : v₁ - δ₁ ≤ v₁ - δ := by linarith
  have hhi : v₁ + δ ≤ v₁ + δ₁ := by linarith
  refine ⟨fun b => contDiffOn_doubleNullCubicCollar4 (hS b) (hw1 b) (hw2 b),
    fun b => doubleNullCubicCollarJet4_halfTurn_compat (hS b)
      (fun y hy => by have hy1 : 0 < y 1 := hy; show 0 < (halfTurnPolar4 y) 1; simpa [halfTurnPolar4] using hy1)
      (fun y _ => pullback_halfTurnPolar4_kerrIngoingPolarMetric4 b M₁ a₁ y)
      (hΦ₀_ht b)
      (hw1 b) (hw2 b) (hw1_ht b) (hw2_ht b),
    doubleNullCubicCollarJet4_stereoTransition_compat hS
      hUT_tgt_open (fun _ hy => hy.2)
      (fun y hy => by have hy1 : 0 < y 1 := hy.1; show 0 < (stereoTransition4 y) 1; simpa [stereoTransition4] using hy1)
      (fun w hw => ⟨(hS true).Φ₀_maps hw.1, (hΦ₀_st w hw).1⟩)
      (fun y hy => pullback_stereoTransition4_kerrIngoingPolarMetric4 M₁ a₁ hy.2)
      (fun w hw => (hΦ₀_st w hw).2)
      hw1 hw2 hw1_st hw2_st,
    ?_,
    fun hJb3 hΩb hg22b hdetb hprojb hRicb hdRicb hst0 hini =>
      matchesMetricTwoJetAlong4_of_doubleNullCubicCollar hk hδ hlo hhi hlo' hhi' hS
        (fun z _ hzv hz14 hz4 => by
          have habs := abs_lt.mp hzv
          have hz_ann : z ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ) :=
            ⟨⟨⟨by linarith, by linarith⟩, hz4⟩, hz14⟩
          exact (hΦ₀_st z hz_ann).2.symm)
        hw1 hw2 hJb3 hΩb hg22b hdetb hprojb hRicb hdRicb hst0
        (fun b w hw h0 h1 => cut_trace_of_equal (hini b w hw h0 h1))⟩
  -- Verify `MapsStartToBoyerLindquistSphere4 v₁ vK₁ r₁ Φ₁`:
  intro b X Y hXY
  let z := mkVec4 0 v₁ X Y
  have hδ₁_pos : 0 < δ₁ := lt_of_lt_of_le hδ hδ_le
  have hz_cyl : z ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁) :=
    ⟨⟨by show v₁ - δ₁ < v₁; linarith, by show v₁ < v₁ + δ₁; linarith⟩, by simpa [z] using hXY⟩
  have hz0 : z 0 = 0 := by simp [z]
  have hz1 : z 1 = v₁ := by simp [z]
  have hosc := doubleNullCubicCollar_osculation_at (hS b) (hw1 b) (hw2 b) hz_cyl hz0
  obtain ⟨hΦ0_z, hV1_z⟩ := hΦ₀_v1 b z hz_cyl hz1
  dsimp only at hosc
  refine ⟨?_, ?_⟩
  · show Φ₁ b z = mkVec4 vK₁ r₁ X Y
    dsimp [Φ₁]
    rw [hosc.1, hΦ0_z]; simp [z]
  · show 0 < jacobianMat4 (Φ₁ b) z 1 1
    dsimp [jacobianMat4, Φ₁]
    rw [hosc.2.2.1 1 (by decide) 1]
    have hV1_1 := congr_arg (fun v : Vec4 => v 1) hV1_z
    dsimp at hV1_1
    rw [hV1_1]
    simpa [blOutgoingNullVec4, z] using blOutgoingRdot_pos b hM₁ ha₁ hr₁ X Y

end TruthMines.SubextremalKerrHorizonGluing
