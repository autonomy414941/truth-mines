module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.ChartKillingExtension4

/-! # Natural transformation of the twist and Weyl one-forms under a chart change -/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Matrix Set
open scoped ContDiff Topology

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension
open RotatingDegenerateVacuumExterior4

lemma bilinForm4_pullback_mulVec_eq (Φ : Vec4 → Vec4) (G : Sym2Field4) (z u v : Vec4) :
    bilinForm4 (pullbackSym2_4 Φ G z) u v =
      bilinForm4 (G (Φ z)) ((jacobianMat4 Φ z).mulVec u) ((jacobianMat4 Φ z).mulVec v) := by
  have he (M : Matrix (Fin 4) (Fin 4) ℝ) (a b : Vec4) :
      bilinForm4 M a b = a ⬝ᵥ (M *ᵥ b) := by
    simp only [bilinForm4, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [he, he, pullbackSym2_4, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- General open-set pullback law for `twistOneForm4`: under any `C^∞` local diffeomorphism
`Φ : U_src → U_dst` pushing `X_src` forward to a Killing vector field `X_dst` of `g`,
`(Φ^* ω^{X_dst})_a = (det DΦ / |det DΦ|) * ω^{X_src}_a`. -/
lemma pullback_twistOneForm4_on_open
    {g : Sym2Field4} {U_src U_dst : Set Vec4} {Φ : Vec4 → Vec4}
    {X_src X_dst : VecField4}
    (hU_src : IsOpen U_src)
    (hg : IsSmoothLorentzianMetric4 g U_dst)
    (hX_dst : IsKillingField4 X_dst g U_dst)
    (hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_src)
    (hΦ_maps : MapsTo Φ U_src U_dst)
    (hJ_unit : ∀ z ∈ U_src, IsUnit (jacobianMat4 Φ z).det)
    (hX_src_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => X_src z μ) U_src)
    (hpush : ∀ z ∈ U_src, (jacobianMat4 Φ z).mulVec (X_src z) = X_dst (Φ z))
    {x : Vec4} (hx : x ∈ U_src) (a : Fin 4) :
    let J := jacobianMat4 Φ x
    (∑ σ : Fin 4, J σ a * twistOneForm4 g X_dst (Φ x) σ) =
      (J.det / |J.det|) * twistOneForm4 (pullbackSym2_4 Φ g) X_src x a := by
  intro J
  let h := pullbackSym2_4 Φ g
  have hh_lor : IsSmoothLorentzianMetric4 h U_src :=
    isSmoothLorentzianMetric4_pullback_on hU_src hg hΦ_cd hΦ_maps hJ_unit
  have hXs_kill : IsKillingField4 X_src h U_src :=
    isKillingField4_pullback_on hU_src hg hX_dst hΦ_cd hΦ_maps hJ_unit hX_src_cd hpush
  have hJu : IsUnit J.det := hJ_unit x hx
  have hJ_ne : J.det ≠ 0 := hJu.ne_zero
  have hJ_abs_ne : |J.det| ≠ 0 := abs_ne_zero.mpr hJ_ne
  have hΦx : Φ x ∈ U_dst := hΦ_maps hx
  have hdet_h : (h x).det = J.det ^ 2 * (g (Φ x)).det := by
    change ((jacobianMat4 Φ x).transpose * g (Φ x) * jacobianMat4 Φ x).det = _
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hsdet_g_pos : 0 < Real.sqrt (-(g (Φ x)).det) :=
    Real.sqrt_pos.mpr (neg_pos.mpr (hg.lorentzian (Φ x) hΦx).det_neg)
  have hsdet_g_ne : Real.sqrt (-(g (Φ x)).det) ≠ 0 := ne_of_gt hsdet_g_pos
  have hsdet_h :
      Real.sqrt (-(h x).det) = |J.det| * Real.sqrt (-(g (Φ x)).det) := by
    have h1 : -(h x).det = J.det ^ 2 * (-(g (Φ x)).det) := by rw [hdet_h]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg J.det), Real.sqrt_sq_eq_abs]
  -- 1. Lowered 1-form pullback:
  have hlow_eq : ∀ z ∈ U_src, ∀ b : Fin 4,
      covectorLower4 h X_src z b =
        ∑ μ : Fin 4, jacobianMat4 Φ z μ b * covectorLower4 g X_dst (Φ z) μ := by
    intro z hz b
    unfold covectorLower4 h
    simp_rw [pullbackSym2_4_apply]
    have hlhs :
        (∑ c : Fin 4,
          (∑ m : Fin 4, ∑ n : Fin 4, jacobianMat4 Φ z m b * g (Φ z) m n *
            jacobianMat4 Φ z n c) * X_src z c) =
        ∑ m : Fin 4, jacobianMat4 Φ z m b *
          ∑ n : Fin 4, g (Φ z) m n * ((jacobianMat4 Φ z).mulVec (X_src z)) n := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun n _ => by ring
    rw [hlhs, hpush z hz]
  -- 2. Covariant curl pullback via `covDerivCovec4_killing_eq_half_curl`:
  have hcurl_eq : ∀ c d : Fin 4,
      covDerivCovec4 h X_src x c d =
        ∑ γ : Fin 4, ∑ δ : Fin 4,
          J γ c * J δ d * covDerivCovec4 g X_dst (Φ x) γ δ := by
    intro c d
    rw [covDerivCovec4_killing_eq_half_curl hh_lor hXs_kill hx c d]
    have hXd_flat_cd : ∀ μ : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun w => covectorLower4 g X_dst w μ) U_dst :=
      fun μ => ContDiffOn.sum fun ρ _ => (hg.smooth μ ρ).mul (hX_dst.smooth ρ)
    have hΦ_d : DifferentiableAt ℝ Φ x :=
      ((hΦ_cd.contDiffAt (hU_src.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hp_low : ∀ p q : Fin 4,
        pderiv4 p (fun z => covectorLower4 h X_src z q) x =
          ∑ μ : Fin 4,
            (pderiv4 p (pderiv4 q (fun z => Φ z μ)) x * covectorLower4 g X_dst (Φ x) μ +
             J μ q * ∑ γ : Fin 4, J γ p *
               pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) := by
      intro p q
      have hev : (fun z => covectorLower4 h X_src z q) =ᶠ[nhds x]
          fun z => ∑ μ : Fin 4, pderiv4 q (fun u => Φ u μ) z *
            covectorLower4 g X_dst (Φ z) μ := by
        filter_upwards [hU_src.mem_nhds hx] with z hz using hlow_eq z hz q
      rw [pderiv4_eq_of_eventuallyEq hev p]
      have hterm_d : ∀ μ : Fin 4,
          DifferentiableAt ℝ (fun z => pderiv4 q (fun u => Φ u μ) z) x ∧
          DifferentiableAt ℝ (fun z => covectorLower4 g X_dst (Φ z) μ) x := by
        intro μ
        have hΦμ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => Φ u μ) U_src :=
          (coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd
        have h1 : DifferentiableAt ℝ (pderiv4 q (fun u => Φ u μ)) x :=
          (((contDiffOn_pderiv4_top q hU_src hΦμ_cd).contDiffAt
            (hU_src.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        have h2 : DifferentiableAt ℝ (fun w => covectorLower4 g X_dst w μ) (Φ x) :=
          (((hXd_flat_cd μ).contDiffAt (hg.open_domain.mem_nhds hΦx)).of_le
            (by simp)).differentiableAt one_ne_zero
        exact ⟨h1, h2.comp x hΦ_d⟩
      rw [pderiv4_sum Finset.univ (fun μ _ => (hterm_d μ).1.fun_mul (hterm_d μ).2) p]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pderiv4_mul (hterm_d μ).1 (hterm_d μ).2 p]
      have hXdμ_d : DifferentiableAt ℝ (fun w => covectorLower4 g X_dst w μ) (Φ x) :=
        (((hXd_flat_cd μ).contDiffAt (hg.open_domain.mem_nhds hΦx)).of_le
          (by simp)).differentiableAt one_ne_zero
      rw [pderiv4_comp_vec4 hXdμ_d hΦ_d p]
      have hcomm_mul :
          (∑ γ : Fin 4, pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x) *
            jacobianMat4 Φ x γ p) =
          ∑ γ : Fin 4, J γ p *
            pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x) :=
        Finset.sum_congr rfl fun γ _ => mul_comm _ _
      rw [hcomm_mul]; rfl
    rw [hp_low c d, hp_low d c]
    have hcomm_Φ : ∀ μ : Fin 4,
        pderiv4 c (pderiv4 d (fun z => Φ z μ)) x =
          pderiv4 d (pderiv4 c (fun z => Φ z μ)) x := fun μ =>
      pderiv4_comm c d
        ((((coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd).contDiffAt
          (hU_src.mem_nhds hx)).of_le (by simp))
    simp_rw [hcomm_Φ, ← Finset.sum_sub_distrib]
    have hsimp :
        (1 / 2 : ℝ) * (∑ μ : Fin 4,
          ((pderiv4 d (pderiv4 c (fun z => Φ z μ)) x * covectorLower4 g X_dst (Φ x) μ +
            J μ d * ∑ γ : Fin 4, J γ c *
              pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) -
           (pderiv4 d (pderiv4 c (fun z => Φ z μ)) x * covectorLower4 g X_dst (Φ x) μ +
            J μ c * ∑ γ : Fin 4, J γ d *
              pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)))) =
        ∑ γ : Fin 4, ∑ δ : Fin 4,
          J γ c * J δ d *
            ((1 / 2 : ℝ) *
              (pderiv4 γ (fun w => covectorLower4 g X_dst w δ) (Φ x) -
               pderiv4 δ (fun w => covectorLower4 g X_dst w γ) (Φ x))) := by
      have hsub : ∀ μ : Fin 4,
          (pderiv4 d (pderiv4 c (fun z => Φ z μ)) x * covectorLower4 g X_dst (Φ x) μ +
            J μ d * ∑ γ : Fin 4, J γ c *
              pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) -
          (pderiv4 d (pderiv4 c (fun z => Φ z μ)) x * covectorLower4 g X_dst (Φ x) μ +
            J μ c * ∑ γ : Fin 4, J γ d *
              pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) =
          (∑ γ : Fin 4, J γ c * J μ d *
            pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) -
          (∑ δ : Fin 4, J μ c * J δ d *
            pderiv4 δ (fun w => covectorLower4 g X_dst w μ) (Φ x)) := by
        intro μ
        have hcancel :
            (pderiv4 d (pderiv4 c (fun z => Φ z μ)) x * covectorLower4 g X_dst (Φ x) μ +
              J μ d * ∑ γ : Fin 4, J γ c *
                pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) -
            (pderiv4 d (pderiv4 c (fun z => Φ z μ)) x * covectorLower4 g X_dst (Φ x) μ +
              J μ c * ∑ γ : Fin 4, J γ d *
                pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) =
            J μ d * (∑ γ : Fin 4, J γ c *
              pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) -
            J μ c * (∑ γ : Fin 4, J γ d *
              pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) := by ring
        rw [hcancel]
        congr 1
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hsub, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
    rw [hsimp]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [← covDerivCovec4_killing_eq_half_curl hg hX_dst hΦx γ δ]
  -- 3. Contract with `leviCivita4` via `sum_leviCivita4_mul_four_eq_det`:
  have hnum_eq :
      (∑ p : Fin 4, h x a p * twistDualVec4 h X_src x p) =
      J.det * ∑ σ : Fin 4, J σ a *
        (∑ α : Fin 4, g (Φ x) σ α * twistDualVec4 g X_dst (Φ x) α) := by
    unfold twistDualVec4
    simp_rw [hlow_eq x hx, hcurl_eq]
    have hh_entry : ∀ p : Fin 4,
        h x a p = ∑ σ : Fin 4, ∑ α : Fin 4, J σ a * g (Φ x) σ α * J α p :=
      fun p => pullbackSym2_4_apply Φ g x a p
    simp_rw [hh_entry]
    let Z_low : Fin 4 → ℝ := covectorLower4 g X_dst (Φ x)
    let C_cov : Fin 4 → Fin 4 → ℝ := covDerivCovec4 g X_dst (Φ x)
    have hstep_cd : ∀ p m : Fin 4,
        (∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 p m c d * (∑ μ : Fin 4, J μ m * Z_low μ) *
            (∑ γ : Fin 4, ∑ δ : Fin 4, J γ c * J δ d * C_cov γ δ)) =
        (∑ μ : Fin 4, J μ m * Z_low μ) *
          ∑ γ : Fin 4, ∑ δ : Fin 4, C_cov γ δ *
            (∑ c : Fin 4, ∑ d : Fin 4, J γ c * J δ d * leviCivita4 p m c d) := by
      intro p m
      set L_m : ℝ := ∑ μ : Fin 4, J μ m * Z_low μ
      have h1 : ∀ c : Fin 4,
          (∑ d : Fin 4,
            leviCivita4 p m c d * L_m *
              (∑ γ : Fin 4, ∑ δ : Fin 4, J γ c * J δ d * C_cov γ δ)) =
          L_m * ∑ γ : Fin 4, ∑ δ : Fin 4, C_cov γ δ *
            (J γ c * ∑ d : Fin 4, J δ d * leviCivita4 p m c d) := by
        intro c
        have h2 : ∀ d : Fin 4,
            leviCivita4 p m c d * L_m *
              (∑ γ : Fin 4, ∑ δ : Fin 4, J γ c * J δ d * C_cov γ δ) =
            ∑ γ : Fin 4, ∑ δ : Fin 4,
              L_m * (C_cov γ δ * (J γ c * (J δ d * leviCivita4 p m c d))) := by
          intro d; simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [h2]; rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun δ _ => ?_
        simp only [Finset.mul_sum]
      simp_rw [h1, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    let S_cd : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun p m γ δ => ∑ c : Fin 4, ∑ d : Fin 4, J γ c * J δ d * leviCivita4 p m c d
    let T_mcd : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun p μ γ δ => ∑ m : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        J μ m * J γ c * J δ d * leviCivita4 p m c d
    have hstep_m : ∀ p : Fin 4,
        (∑ m : Fin 4,
          (∑ μ : Fin 4, J μ m * Z_low μ) *
            ∑ γ : Fin 4, ∑ δ : Fin 4, C_cov γ δ * S_cd p m γ δ) =
        ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (Z_low μ * C_cov γ δ) * T_mcd p μ γ δ := by
      intro p
      have h1 : ∀ m : Fin 4,
          (∑ μ : Fin 4, J μ m * Z_low μ) *
            (∑ γ : Fin 4, ∑ δ : Fin 4, C_cov γ δ * S_cd p m γ δ) =
          ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            (Z_low μ * C_cov γ δ) * (J μ m * S_cd p m γ δ) := by
        intro m; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ => ?_
      rw [← Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [S_cd]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hexp :
        (∑ p : Fin 4,
          (∑ σ : Fin 4, ∑ α : Fin 4, J σ a * g (Φ x) σ α * J α p) *
          ∑ m : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            leviCivita4 p m c d *
              (∑ μ : Fin 4, J μ m * Z_low μ) *
              (∑ γ : Fin 4, ∑ δ : Fin 4, J γ c * J δ d * C_cov γ δ)) =
        ∑ σ : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          (J σ a * g (Φ x) σ α * (Z_low μ * C_cov γ δ)) *
            (∑ p : Fin 4, J α p * T_mcd p μ γ δ) := by
      have h2 : ∀ p : Fin 4,
          (∑ σ : Fin 4, ∑ α : Fin 4, J σ a * g (Φ x) σ α * J α p) *
            (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (Z_low μ * C_cov γ δ) * T_mcd p μ γ δ) =
          ∑ σ : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            (J σ a * g (Φ x) σ α * (Z_low μ * C_cov γ δ)) * (J α p * T_mcd p μ γ δ) := by
        intro p; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hp_eq :
          (∑ p : Fin 4,
            (∑ σ : Fin 4, ∑ α : Fin 4, J σ a * g (Φ x) σ α * J α p) *
            ∑ m : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 p m c d *
                (∑ μ : Fin 4, J μ m * Z_low μ) *
                (∑ γ : Fin 4, ∑ δ : Fin 4, J γ c * J δ d * C_cov γ δ)) =
          ∑ p : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            (J σ a * g (Φ x) σ α * (Z_low μ * C_cov γ δ)) * (J α p * T_mcd p μ γ δ) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have hm_eq :
            (∑ m : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 p m c d *
                (∑ μ : Fin 4, J μ m * Z_low μ) *
                (∑ γ : Fin 4, ∑ δ : Fin 4, J γ c * J δ d * C_cov γ δ)) =
            ∑ m : Fin 4,
              (∑ μ : Fin 4, J μ m * Z_low μ) *
                ∑ γ : Fin 4, ∑ δ : Fin 4, C_cov γ δ * S_cd p m γ δ :=
          Finset.sum_congr rfl fun m _ => hstep_cd p m
        rw [hm_eq, hstep_m p, h2 p]
      rw [hp_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ => ?_
      rw [← Finset.mul_sum]
    rw [hexp]
    have hfour : ∀ α μ γ δ : Fin 4,
        (∑ p : Fin 4, J α p * T_mcd p μ γ δ) = leviCivita4 α μ γ δ * J.det := by
      intro α μ γ δ
      have hdet_J := sum_leviCivita4_mul_four_eq_det J α μ γ δ
      dsimp only [T_mcd]
      have hrew :
          (∑ p : Fin 4, J α p *
            ∑ m : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              J μ m * J γ c * J δ d * leviCivita4 p m c d) =
          ∑ p : Fin 4, ∑ m : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            J α p * J μ m * J γ c * J δ d * leviCivita4 p m c d := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew, hdet_J]
    simp_rw [hfour]
    dsimp only [Z_low, C_cov]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun γ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
  unfold twistOneForm4
  change (∑ σ : Fin 4, J σ a *
      (-(Real.sqrt (-(g (Φ x)).det))⁻¹ *
        ∑ α : Fin 4, g (Φ x) σ α * twistDualVec4 g X_dst (Φ x) α)) =
    (J.det / |J.det|) *
      (-(Real.sqrt (-(h x).det))⁻¹ * ∑ p : Fin 4, h x a p * twistDualVec4 h X_src x p)
  rw [hsdet_h, hnum_eq]
  have hpull_lhs :
      (∑ σ : Fin 4, J σ a *
        (-(Real.sqrt (-(g (Φ x)).det))⁻¹ *
          ∑ α : Fin 4, g (Φ x) σ α * twistDualVec4 g X_dst (Φ x) α)) =
      -(Real.sqrt (-(g (Φ x)).det))⁻¹ *
        (∑ σ : Fin 4, J σ a * (∑ α : Fin 4, g (Φ x) σ α * twistDualVec4 g X_dst (Φ x) α)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hpull_lhs]
  have hsq_abs : |J.det| ^ 2 = J.det ^ 2 := sq_abs J.det
  field_simp [hJ_ne, hJ_abs_ne, hsdet_g_ne]
  rw [hsq_abs]

/-- Cross-product quotient 1-form associated with an arbitrary scalar invariant `W_fn : Vec4 → ℝ`:
`crossQuotientForm4 g T Z W_fn x σ = -(√(-det g(x)) / (2 * W_fn x)) * ∑ ε_{μνασ} T^μ Z^ν g^{αλ} ∂_λ W_fn`.
When `W_fn = orbitAreaInvariant4 T Z g`, this agrees definitionally with
`weylConjugateOneForm4 g T Z`. -/
def crossQuotientForm4 (g : Sym2Field4) (T Z : VecField4) (W_fn : Vec4 → ℝ) (x : Vec4) : Vec4 :=
  fun σ =>
    -(Real.sqrt (-(g x).det) / (2 * W_fn x)) *
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
        leviCivita4 μ ν α σ * T x μ * Z x ν * (g x)⁻¹ α lam * pderiv4 lam W_fn x

/-- Covariant 4D Weyl conjugate 1-form `β_Weyl` of two commuting Killing vector fields `(T, Z)`:
`β_σ(x) = -(√(-det g(x)) / (2 * W²(x))) * ∑_{μ,ν,α,λ} ε_{μνασ} T^μ(x) Z^ν(x) (g(x)⁻¹)_{αλ} ∂_λ(W²)(x)`.
Off `{W² = 0}`, `β_Weyl` restricts in every block-diagonal circular orbit chart (up to the chart's
orientation sign `±1`) to `conjugacyForm q ρ` (`ρ = √(W²)`), and cancels `ρ²` smoothly across the
regular symmetry axis `{Z = 0}`. -/
def weylConjugateOneForm4 (g : Sym2Field4) (T Z : VecField4) (x : Vec4) : Vec4 :=
  crossQuotientForm4 g T Z (orbitAreaInvariant4 T Z g) x

lemma crossQuotientForm4_eq_weylConjugateOneForm4 (g : Sym2Field4) (T Z : VecField4) (x : Vec4) :
    crossQuotientForm4 g T Z (orbitAreaInvariant4 T Z g) x = weylConjugateOneForm4 g T Z x :=
  rfl

/-- Contracting three vectors with the alternating symbol gives a covector.
Evaluation on the fourth vector is the determinant with these four rows. -/
private lemma alternating_cofactor_eval4 (u v w t : Vec4) :
    (∑ σ : Fin 4, t σ * ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        leviCivita4 i j k σ * u i * v j * w k) = (Matrix.of ![u, v, w, t]).det := by
  have hd := sum_leviCivita4_mul_four_eq_det (Matrix.of ![u, v, w, t]) 0 1 2 3
  rw [leviCivita4_0123, one_mul] at hd
  rw [← hd]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => ?_
  change t σ * (leviCivita4 i j k σ * u i * v j * w k) =
    u i * v j * w k * t σ * leviCivita4 i j k σ
  ring

private lemma alternating_cofactor_pullback4
    (J : Matrix (Fin 4) (Fin 4) ℝ) (u v w : Vec4) (a : Fin 4) :
    (∑ σ : Fin 4, J σ a * ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      leviCivita4 i j k σ * (J.mulVec u) i * (J.mulVec v) j * (J.mulVec w) k) =
    J.det * ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      leviCivita4 i j k a * u i * v j * w k := by
  have h := alternating_cofactor_eval4 u v w (basisVec4 a)
  simp only [basisVec4_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  have hrows : Matrix.of ![J.mulVec u, J.mulVec v, J.mulVec w, fun σ => J σ a] =
      Matrix.of ![u, v, w, basisVec4 a] * J.transpose := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [alternating_cofactor_eval4 _ _ _ (fun σ => J σ a), hrows, Matrix.det_mul,
    Matrix.det_transpose, h, mul_comm]

/-- Oriented diffeomorphism pullback law for `crossQuotientForm4` with an arbitrary `C^∞` scalar
`W_dst`: `(J.det / |J.det|) * (Jᵀ * crossQuotientForm4 g T_dst Z_dst W_dst (Φ x))_a =
crossQuotientForm4 (pullbackSym2_4 Φ g) T_src Z_src (W_dst ∘ Φ) x a`. -/
lemma pullback_crossQuotientForm4_on_open
    {g : Sym2Field4} {U_src U_dst : Set Vec4} {Φ : Vec4 → Vec4}
    {T_src Z_src T_dst Z_dst : VecField4} {W_dst : Vec4 → ℝ}
    (hU_src : IsOpen U_src)
    (hg : IsSmoothLorentzianMetric4 g U_dst)
    (hW_dst_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_dst U_dst)
    (hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_src)
    (hΦ_maps : MapsTo Φ U_src U_dst)
    (hJ_unit : ∀ z ∈ U_src, IsUnit (jacobianMat4 Φ z).det)
    (hpush_T : ∀ z ∈ U_src, (jacobianMat4 Φ z).mulVec (T_src z) = T_dst (Φ z))
    (hpush_Z : ∀ z ∈ U_src, (jacobianMat4 Φ z).mulVec (Z_src z) = Z_dst (Φ z))
    {x : Vec4} (hx : x ∈ U_src) (a : Fin 4) :
    let J := jacobianMat4 Φ x
    (J.det / |J.det|) *
      (∑ σ : Fin 4, J σ a * crossQuotientForm4 g T_dst Z_dst W_dst (Φ x) σ) =
    crossQuotientForm4 (pullbackSym2_4 Φ g) T_src Z_src (fun z => W_dst (Φ z)) x a := by
  intro J
  let h := pullbackSym2_4 Φ g
  have hJu : IsUnit J.det := hJ_unit x hx
  have hJ_ne : J.det ≠ 0 := hJu.ne_zero
  have hJ_abs_ne : |J.det| ≠ 0 := abs_ne_zero.mpr hJ_ne
  have hΦx : Φ x ∈ U_dst := hΦ_maps hx
  have hGu : IsUnit (g (Φ x)).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian (Φ x) hΦx).det_neg)
  have hdet_h : (h x).det = J.det ^ 2 * (g (Φ x)).det := by
    change ((jacobianMat4 Φ x).transpose * g (Φ x) * jacobianMat4 Φ x).det = _
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hsdet_h :
      Real.sqrt (-(h x).det) = |J.det| * Real.sqrt (-(g (Φ x)).det) := by
    have h1 : -(h x).det = J.det ^ 2 * (-(g (Φ x)).det) := by rw [hdet_h]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg J.det), Real.sqrt_sq_eq_abs]
  let W_src : Vec4 → ℝ := fun z => W_dst (Φ z)
  have hW_d_dst : DifferentiableAt ℝ W_dst (Φ x) :=
    ((hW_dst_cd.contDiffAt (hg.open_domain.mem_nhds hΦx)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hΦ_d : DifferentiableAt ℝ Φ x :=
    ((hΦ_cd.contDiffAt (hU_src.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hpW_pb : ∀ b : Fin 4,
      pderiv4 b W_src x = ∑ lam : Fin 4, pderiv4 lam W_dst (Φ x) * J lam b :=
    fun b => pderiv4_comp_vec4 hW_d_dst hΦ_d b
  let V_src : Vec4 := fun p => ∑ b : Fin 4, (h x)⁻¹ p b * pderiv4 b W_src x
  let V_dst : Vec4 := fun α => ∑ lam : Fin 4, (g (Φ x))⁻¹ α lam * pderiv4 lam W_dst (Φ x)
  have hJV : J.mulVec V_src = V_dst := by
    have hinv : (h x)⁻¹ = J⁻¹ * (g (Φ x))⁻¹ * (J⁻¹).transpose :=
      inv_pullbackSym2_4 hJu hGu
    have hdW : (fun b => pderiv4 b W_src x) =
        J.transpose.mulVec (fun lam => pderiv4 lam W_dst (Φ x)) := by
      ext b; rw [hpW_pb b]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    have hVs_eq : V_src = (h x)⁻¹.mulVec (fun b => pderiv4 b W_src x) := by
      ext p; simp [V_src, Matrix.mulVec, dotProduct]
    have hVd_eq : V_dst = (g (Φ x))⁻¹.mulVec (fun lam => pderiv4 lam W_dst (Φ x)) := by
      ext α; simp [V_dst, Matrix.mulVec, dotProduct]
    rw [hVs_eq, hVd_eq, hinv, hdW, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hJt : J * (J⁻¹ * (g (Φ x))⁻¹ * (J⁻¹).transpose) * J.transpose = (g (Φ x))⁻¹ := by
      have h1 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJu
      have h2 : (J⁻¹).transpose * J.transpose = 1 := by
        rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
      calc J * (J⁻¹ * (g (Φ x))⁻¹ * (J⁻¹).transpose) * J.transpose
          = (J * J⁻¹) * (g (Φ x))⁻¹ * ((J⁻¹).transpose * J.transpose) := by
            simp only [Matrix.mul_assoc]
        _ = (g (Φ x))⁻¹ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [hJt]
  have hlev_pull :
      (∑ σ : Fin 4, J σ a *
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
          leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν * V_dst α) =
      J.det *
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
          leviCivita4 p q r a * T_src x p * Z_src x q * V_src r := by
    rw [← hpush_T x hx, ← hpush_Z x hx, ← hJV]
    exact alternating_cofactor_pullback4 J (T_src x) (Z_src x) V_src a
  unfold crossQuotientForm4
  dsimp only [h, W_src] at hsdet_h V_src ⊢
  have hrew_dst :
      (∑ σ : Fin 4, J σ a *
        (-(Real.sqrt (-(g (Φ x)).det) / (2 * W_dst (Φ x))) *
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
            leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν *
              (g (Φ x))⁻¹ α lam * pderiv4 lam W_dst (Φ x))) =
      -(Real.sqrt (-(g (Φ x)).det) / (2 * W_dst (Φ x))) *
        (∑ σ : Fin 4, J σ a *
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
            leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν * V_dst α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
          leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν *
            (g (Φ x))⁻¹ α lam * pderiv4 lam W_dst (Φ x)) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
          leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν * V_dst α := by
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun α _ => ?_
      dsimp only [V_dst]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun lam _ => by ring
    rw [h1]; ring
  have hrew_src :
      (∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4,
        leviCivita4 p q r a * T_src x p * Z_src x q * (h x)⁻¹ r b * pderiv4 b W_src x) =
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
        leviCivita4 p q r a * T_src x p * Z_src x q * V_src r := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => ?_
    dsimp only [V_src]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hrew_dst, hlev_pull, hrew_src, hsdet_h]
  by_cases hW0 : W_dst (Φ x) = 0
  · simp [hW0]
  · have h2W : 2 * W_dst (Φ x) ≠ 0 := mul_ne_zero two_ne_zero hW0
    have hsq_abs : |J.det| ^ 2 = J.det ^ 2 := sq_abs J.det
    field_simp [hJ_ne, hJ_abs_ne, h2W]
    rw [hsq_abs]

/-- General open-set pullback law for `weylConjugateOneForm4`: under any `C^∞` local diffeomorphism
`Φ : U_src → U_dst` pushing `T_src` forward to `T_dst` and `Z_src` forward to `Z_dst`,
`(det DΦ / |det DΦ|) * (Φ^* β_Weyl)_a = β_Weyl(pullbackSym2_4 Φ g, T_src, Z_src)_a`. -/
lemma pullback_weylConjugateOneForm4_on_open
    {g : Sym2Field4} {U_src U_dst : Set Vec4} {Φ : Vec4 → Vec4}
    {T_src Z_src T_dst Z_dst : VecField4}
    (hU_src : IsOpen U_src)
    (hg : IsSmoothLorentzianMetric4 g U_dst)
    (hT_dst_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => T_dst w μ) U_dst)
    (hZ_dst_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => Z_dst w μ) U_dst)
    (hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_src)
    (hΦ_maps : MapsTo Φ U_src U_dst)
    (hJ_unit : ∀ z ∈ U_src, IsUnit (jacobianMat4 Φ z).det)
    (hpush_T : ∀ z ∈ U_src, (jacobianMat4 Φ z).mulVec (T_src z) = T_dst (Φ z))
    (hpush_Z : ∀ z ∈ U_src, (jacobianMat4 Φ z).mulVec (Z_src z) = Z_dst (Φ z))
    {x : Vec4} (hx : x ∈ U_src) (a : Fin 4) :
    let J := jacobianMat4 Φ x
    (J.det / |J.det|) *
      (∑ σ : Fin 4, J σ a * weylConjugateOneForm4 g T_dst Z_dst (Φ x) σ) =
    weylConjugateOneForm4 (pullbackSym2_4 Φ g) T_src Z_src x a := by
  intro J
  let h := pullbackSym2_4 Φ g
  let W2_src := orbitAreaInvariant4 T_src Z_src h
  let W2_dst := orbitAreaInvariant4 T_dst Z_dst g
  have hW2_eq : ∀ z ∈ U_src, W2_src z = W2_dst (Φ z) := by
    intro z hz
    unfold W2_src W2_dst orbitAreaInvariant4 killingNorm4 quadForm4
    rw [bilinForm4_pullback_mulVec_eq, bilinForm4_pullback_mulVec_eq,
      bilinForm4_pullback_mulVec_eq, hpush_T z hz, hpush_Z z hz]
  have hW2_dst_cd : ContDiffOn ℝ (⊤ : ℕ∞) W2_dst U_dst := by
    unfold W2_dst orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    refine ContDiffOn.sub ?_ ?_
    · exact (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((hT_dst_cd μ).mul (hg.smooth μ ν)).mul (hZ_dst_cd ν)).pow 2
    · refine ContDiffOn.mul ?_ ?_
      · exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ((hT_dst_cd μ).mul (hg.smooth μ ν)).mul (hT_dst_cd ν)
      · exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ((hZ_dst_cd μ).mul (hg.smooth μ ν)).mul (hZ_dst_cd ν)
  have hev : W2_src =ᶠ[𝓝 x] fun z => W2_dst (Φ z) := by
    filter_upwards [hU_src.mem_nhds hx] with z hz using hW2_eq z hz
  refine (pullback_crossQuotientForm4_on_open hU_src hg hW2_dst_cd hΦ_cd
    hΦ_maps hJ_unit hpush_T hpush_Z hx a).trans ?_
  change crossQuotientForm4 h T_src Z_src (fun z => W2_dst (Φ z)) x a =
    crossQuotientForm4 h T_src Z_src W2_src x a
  unfold crossQuotientForm4 pderiv4
  rw [hev.fderiv_eq, hev.self_of_nhds]

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
