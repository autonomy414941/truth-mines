module

public import TruthMines.Results.AsymptoticallyKasnerInextendibility.DiagonalCollarGeometry
public import TruthMines.Results.AsymptoticallyKasnerInextendibility.SliceLengthObstruction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Four-Dimensional Pure Einstein Vacuum (`Ric(g) = 0`) Satisfiability Witnesses

Unconditional four-dimensional pure Einstein vacuum (`LorentzianMetric.IsVacuum`) witnesses on
connected, non-compact `M = ℝ⁴` (`Vec4`) for Part 4 of
`Claim.asymptotically_kasner_c0_inextendibility`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Matrix BigOperators Classical

namespace TruthMines.Results.AsymptoticallyKasnerInextendibility

open TruthMines.Core.Geometry.Lorentzian

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ### 0. Shared Topological, Analytic, and Mean-Value Helpers -/

lemma noncompactSpace_vec4 : NoncompactSpace Vec4 := by
  refine ⟨fun hcomp => ?_⟩
  have hbnd : Bornology.IsBounded (Set.univ : Set Vec4) := hcomp.isBounded
  rw [Metric.isBounded_iff_subset_closedBall (0 : Vec4)] at hbnd
  rcases hbnd with ⟨R, hR⟩
  let N : ℝ := max R 0 + 1
  have hmem : N • basisVec4 0 ∈ Metric.closedBall (0 : Vec4) R := hR (Set.mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs] at hmem
  have hb0 : ‖basisVec4 0‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [basisVec4_apply]
  have hN_pos : 0 < N := by dsimp [N]; positivity
  rw [hb0, mul_one, abs_of_pos hN_pos] at hmem
  have hgt : R < N := by
    dsimp [N]
    linarith [le_max_left R 0]
  linarith

lemma abs_mul_log_le_two_sqrt {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) :
    |τ * Real.log τ| ≤ 2 * Real.sqrt τ := by
  have hs_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr h0
  have hinv_pos : 0 < (Real.sqrt τ)⁻¹ := inv_pos.mpr hs_pos
  have hlog_le : Real.log ((Real.sqrt τ)⁻¹) ≤ (Real.sqrt τ)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos hinv_pos
  have hlog_eq : Real.log ((Real.sqrt τ)⁻¹) = -(Real.log τ / 2) := by
    rw [Real.log_inv, Real.log_sqrt h0.le]
  have hneg_log : -Real.log τ ≤ 2 / Real.sqrt τ := by
    rw [div_eq_mul_inv]
    linarith
  have hlog_nonpos : Real.log τ ≤ 0 := Real.log_nonpos h0.le h1
  have habs : |τ * Real.log τ| = τ * (-Real.log τ) := by
    rw [abs_mul, abs_of_pos h0, abs_of_nonpos hlog_nonpos]
  rw [habs]
  calc τ * (-Real.log τ)
      ≤ τ * (2 / Real.sqrt τ) := mul_le_mul_of_nonneg_left hneg_log h0.le
    _ = 2 * Real.sqrt τ := by
        have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt h0.le
        field_simp [hs_pos.ne']
        linarith

lemma abs_mul_log_le_two {τ : ℝ} (h0 : 0 < τ) (h2 : τ < 2) :
    |τ * Real.log τ| ≤ 2 := by
  by_cases h1 : τ ≤ 1
  · have hsq : Real.sqrt τ ≤ 1 := by
      simpa using Real.sqrt_le_sqrt h1
    linarith [abs_mul_log_le_two_sqrt h0 h1]
  · have h1' : 1 < τ := lt_of_not_ge h1
    have hlog_nn : 0 ≤ Real.log τ := Real.log_nonneg h1'.le
    have hlog_le : Real.log τ ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos h0]
    rw [abs_mul, abs_of_pos h0, abs_of_nonneg hlog_nn]
    nlinarith

lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun τ : ℝ => τ * Real.log τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousAt (fun τ : ℝ => 2 * Real.sqrt τ) 0 :=
    continuousAt_const.mul Real.continuous_sqrt.continuousAt
  have h0 : 2 * Real.sqrt (0 : ℝ) = 0 := by simp
  rw [ContinuousAt, h0, Metric.tendsto_nhds] at hcont
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
    nhdsWithin_le_nhds (hcont ε hε)] with τ hτ_pos hτ_lt1 hsq_lt
  rw [Real.dist_eq, sub_zero] at hsq_lt ⊢
  have hsq_nn : 0 ≤ 2 * Real.sqrt τ := by positivity
  rw [abs_of_nonneg hsq_nn] at hsq_lt
  exact (abs_mul_log_le_two_sqrt hτ_pos (le_of_lt hτ_lt1)).trans_lt hsq_lt

lemma abs_sub_le_of_deriv_bound {g g' : ℝ → ℝ} {A B M : ℝ}
    (_hM : 0 ≤ M)
    (hderiv : ∀ t ∈ Set.Icc A B, HasDerivAt g (g' t) t ∧ |g' t| ≤ M)
    {u v : ℝ} (hu : u ∈ Set.Icc A B) (hv : v ∈ Set.Icc A B) :
    |g u - g v| ≤ M * |u - v| := by
  by_cases hAB : A < B
  · have hconv : Convex ℝ (Set.Icc A B) := convex_Icc A B
    have hdiff : DifferentiableOn ℝ g (Set.Icc A B) := fun t ht =>
      (hderiv t ht).1.differentiableAt.differentiableWithinAt
    have hbnd : ∀ t ∈ Set.Icc A B, ‖derivWithin g (Set.Icc A B) t‖ ≤ M := by
      intro t ht
      have huniq : UniqueDiffWithinAt ℝ (Set.Icc A B) t :=
        uniqueDiffOn_Icc hAB t ht
      rw [(hderiv t ht).1.hasDerivWithinAt.derivWithin huniq, Real.norm_eq_abs]
      exact (hderiv t ht).2
    simpa [Real.norm_eq_abs] using
      hconv.norm_image_sub_le_of_norm_derivWithin_le hdiff hbnd hv hu
  · have huv : u = v := by linarith [hu.1, hu.2, hv.1, hv.2]
    simp [huv]

lemma abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have h := abs_sub_le_of_deriv_bound (g := Real.sin) (g' := Real.cos)
    (A := min a b) (B := max a b) (M := 1) zero_le_one
    (fun t _ => ⟨Real.hasDerivAt_sin t, Real.abs_cos_le_one t⟩)
    ⟨min_le_left a b, le_max_left a b⟩ ⟨min_le_right a b, le_max_right a b⟩
  simpa using h

lemma abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have h := abs_sub_le_of_deriv_bound (g := Real.cos) (g' := fun t => -Real.sin t)
    (A := min a b) (B := max a b) (M := 1) zero_le_one
    (fun t _ => ⟨Real.hasDerivAt_cos t, by rw [abs_neg]; exact Real.abs_sin_le_one t⟩)
    ⟨min_le_left a b, le_max_left a b⟩ ⟨min_le_right a b, le_max_right a b⟩
  simpa using h

lemma abs_coord_sub_le_norm3 (x y : Vec3) (i : Fin 3) : |x i - y i| ≤ ‖x - y‖ := by
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - y) i)

/-! ### 1. Non-Diagonal 4D Vacuum Witness for `IsGlobalFournodavlosLukSpacetime4` (Part 4(b)) -/

/-- Exact 4D vacuum Kasner exponents `p = (-2/7, 3/7, 6/7)`. -/
def flKasnerExp (i : Fin 3) : ℝ :=
  if i = 0 then -2 / 7 else if i = 1 then 3 / 7 else 6 / 7

/-- Scalar coefficient of `log τ` in `kasnerDiagData`. -/
def kasnerLogWeight (μ : Fin 4) : ℝ :=
  if μ = 0 then 0 else if μ = 1 then -2 / 7 else if μ = 2 then 3 / 7 else 6 / 7

/-- Diagonal metric data on `(0, 1)_t × ℝ³` for 4D vacuum Kasner `(-2/7, 3/7, 6/7)`. -/
def kasnerDiagData : DiagCollarData4 where
  T₀ := 1
  hT₀_pos := zero_lt_one
  f μ τ _θ := kasnerLogWeight μ * Real.log τ
  df_τ μ τ _θ := kasnerLogWeight μ * τ⁻¹
  df_θ _ _ _ := 0
  d2f_ττ μ τ _θ := -(kasnerLogWeight μ / τ ^ 2)
  d2f_τθ _ _ _ := 0
  d2f_θθ _ _ _ := 0
  hf_smooth μ := by
    have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.log p.1)
        (Set.Ioo 0 1 ×ˢ Set.univ) := fun p hp =>
      ((Real.contDiffAt_log.mpr hp.1.1.ne').comp p contDiffAt_fst).contDiffWithinAt
    exact contDiffOn_const.mul hlog
  hdf_τ_smooth μ := by
    have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1⁻¹)
        (Set.Ioo 0 1 ×ˢ Set.univ) := fun p hp =>
      (contDiffAt_fst.inv hp.1.1.ne').contDiffWithinAt
    exact contDiffOn_const.mul hinv
  hdf_θ_smooth _ := contDiffOn_const
  hdf_τ μ _τ hτ _θ :=
    (Real.hasDerivAt_log hτ.1.ne').const_mul (kasnerLogWeight μ)
  hdf_θ μ τ _hτ θ := hasDerivAt_const θ (kasnerLogWeight μ * Real.log τ)
  hd2f_ττ μ τ hτ _θ := by
    have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(1 / τ ^ 2)) τ := by
      simpa [one_div] using hasDerivAt_inv hτ.1.ne'
    exact (hinv.const_mul (kasnerLogWeight μ)).congr_deriv (by ring)
  hd2f_τθ _ τ _hτ _θ := hasDerivAt_const τ (0 : ℝ)
  hd2f_θτ μ τ _hτ θ := hasDerivAt_const θ (kasnerLogWeight μ * τ⁻¹)
  hd2f_θθ _ _τ _hτ θ := hasDerivAt_const θ (0 : ℝ)

@[simp] lemma kasnerDiagData_T₀ : kasnerDiagData.T₀ = 1 := rfl
@[simp] lemma kasnerDiagData_f (μ : Fin 4) (τ θ : ℝ) :
    kasnerDiagData.f μ τ θ = kasnerLogWeight μ * Real.log τ := rfl
@[simp] lemma kasnerDiagData_df_τ (μ : Fin 4) (τ θ : ℝ) :
    kasnerDiagData.df_τ μ τ θ = kasnerLogWeight μ * τ⁻¹ := rfl
@[simp] lemma kasnerDiagData_df_θ (μ : Fin 4) (τ θ : ℝ) :
    kasnerDiagData.df_θ μ τ θ = 0 := rfl
@[simp] lemma kasnerDiagData_d2f_ττ (μ : Fin 4) (τ θ : ℝ) :
    kasnerDiagData.d2f_ττ μ τ θ = -(kasnerLogWeight μ / τ ^ 2) := rfl
@[simp] lemma kasnerDiagData_d2f_τθ (μ : Fin 4) (τ θ : ℝ) :
    kasnerDiagData.d2f_τθ μ τ θ = 0 := rfl
@[simp] lemma kasnerDiagData_d2f_θθ (μ : Fin 4) (τ θ : ℝ) :
    kasnerDiagData.d2f_θθ μ τ θ = 0 := rfl

private abbrev f4_0 : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
private abbrev f4_1 : Fin 4 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
private abbrev f4_2 : Fin 4 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
private abbrev f4_3 : Fin 4 :=
  ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))⟩

private lemma sum_fin4_mk (g : Fin 4 → ℝ) :
    ∑ a : Fin 4, g a = g f4_0 + g f4_1 + g f4_2 + g f4_3 := by
  rw [Fin.sum_univ_four]; rfl

private lemma fin4_mk_cases (u : Fin 4) :
    u = f4_0 ∨ u = f4_1 ∨ u = f4_2 ∨ u = f4_3 := by
  rcases u with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma ricciVal_expand_mk (E : DiagCollarData4) (τ θ : ℝ) (j i : Fin 4) :
    E.ricciVal τ θ j i =
      (E.dChristoffelVal τ θ f4_0 f4_0 i j - E.dChristoffelVal τ θ i f4_0 f4_0 j +
        ((E.christoffelVal τ θ f4_0 i j * E.christoffelVal τ θ f4_0 f4_0 f4_0 -
          E.christoffelVal τ θ f4_0 f4_0 j * E.christoffelVal τ θ f4_0 i f4_0) +
         (E.christoffelVal τ θ f4_1 i j * E.christoffelVal τ θ f4_0 f4_0 f4_1 -
          E.christoffelVal τ θ f4_1 f4_0 j * E.christoffelVal τ θ f4_0 i f4_1) +
         (E.christoffelVal τ θ f4_2 i j * E.christoffelVal τ θ f4_0 f4_0 f4_2 -
          E.christoffelVal τ θ f4_2 f4_0 j * E.christoffelVal τ θ f4_0 i f4_2) +
         (E.christoffelVal τ θ f4_3 i j * E.christoffelVal τ θ f4_0 f4_0 f4_3 -
          E.christoffelVal τ θ f4_3 f4_0 j * E.christoffelVal τ θ f4_0 i f4_3))) +
      (E.dChristoffelVal τ θ f4_1 f4_1 i j - E.dChristoffelVal τ θ i f4_1 f4_1 j +
        ((E.christoffelVal τ θ f4_0 i j * E.christoffelVal τ θ f4_1 f4_1 f4_0 -
          E.christoffelVal τ θ f4_0 f4_1 j * E.christoffelVal τ θ f4_1 i f4_0) +
         (E.christoffelVal τ θ f4_1 i j * E.christoffelVal τ θ f4_1 f4_1 f4_1 -
          E.christoffelVal τ θ f4_1 f4_1 j * E.christoffelVal τ θ f4_1 i f4_1) +
         (E.christoffelVal τ θ f4_2 i j * E.christoffelVal τ θ f4_1 f4_1 f4_2 -
          E.christoffelVal τ θ f4_2 f4_1 j * E.christoffelVal τ θ f4_1 i f4_2) +
         (E.christoffelVal τ θ f4_3 i j * E.christoffelVal τ θ f4_1 f4_1 f4_3 -
          E.christoffelVal τ θ f4_3 f4_1 j * E.christoffelVal τ θ f4_1 i f4_3))) +
      (E.dChristoffelVal τ θ f4_2 f4_2 i j - E.dChristoffelVal τ θ i f4_2 f4_2 j +
        ((E.christoffelVal τ θ f4_0 i j * E.christoffelVal τ θ f4_2 f4_2 f4_0 -
          E.christoffelVal τ θ f4_0 f4_2 j * E.christoffelVal τ θ f4_2 i f4_0) +
         (E.christoffelVal τ θ f4_1 i j * E.christoffelVal τ θ f4_2 f4_2 f4_1 -
          E.christoffelVal τ θ f4_1 f4_2 j * E.christoffelVal τ θ f4_2 i f4_1) +
         (E.christoffelVal τ θ f4_2 i j * E.christoffelVal τ θ f4_2 f4_2 f4_2 -
          E.christoffelVal τ θ f4_2 f4_2 j * E.christoffelVal τ θ f4_2 i f4_2) +
         (E.christoffelVal τ θ f4_3 i j * E.christoffelVal τ θ f4_2 f4_2 f4_3 -
          E.christoffelVal τ θ f4_3 f4_2 j * E.christoffelVal τ θ f4_2 i f4_3))) +
      (E.dChristoffelVal τ θ f4_3 f4_3 i j - E.dChristoffelVal τ θ i f4_3 f4_3 j +
        ((E.christoffelVal τ θ f4_0 i j * E.christoffelVal τ θ f4_3 f4_3 f4_0 -
          E.christoffelVal τ θ f4_0 f4_3 j * E.christoffelVal τ θ f4_3 i f4_0) +
         (E.christoffelVal τ θ f4_1 i j * E.christoffelVal τ θ f4_3 f4_3 f4_1 -
          E.christoffelVal τ θ f4_1 f4_3 j * E.christoffelVal τ θ f4_3 i f4_1) +
         (E.christoffelVal τ θ f4_2 i j * E.christoffelVal τ θ f4_3 f4_3 f4_2 -
          E.christoffelVal τ θ f4_2 f4_3 j * E.christoffelVal τ θ f4_3 i f4_2) +
         (E.christoffelVal τ θ f4_3 i j * E.christoffelVal τ θ f4_3 f4_3 f4_3 -
          E.christoffelVal τ θ f4_3 f4_3 j * E.christoffelVal τ θ f4_3 i f4_3))) := by
  unfold DiagCollarData4.ricciVal
  rw [sum_fin4_mk]
  unfold DiagCollarData4.riemannUpVal
  rw [sum_fin4_mk, sum_fin4_mk, sum_fin4_mk, sum_fin4_mk]

private lemma ricciVal_homog_r0 (E : DiagCollarData4)
    (hdfth : E.df_θ = fun _ _ _ => 0)
    (hd2ftth : E.d2f_τθ = fun _ _ _ => 0)
    (hd2fthth : E.d2f_θθ = fun _ _ _ => 0)
    {τ θ : ℝ} (hdft0 : E.df_τ 0 τ θ = 0) (hd2ftt0 : E.d2f_ττ 0 τ θ = 0)
    (h00 : E.d2f_ττ 1 τ θ + E.d2f_ττ 2 τ θ + E.d2f_ττ 3 τ θ +
      (E.df_τ 1 τ θ) ^ 2 + (E.df_τ 2 τ θ) ^ 2 + (E.df_τ 3 τ θ) ^ 2 = 0)
    (i : Fin 4) : E.ricciVal τ θ f4_0 i = 0 := by
  rw [ricciVal_expand_mk]
  rcases fin4_mk_cases i with rfl | rfl | rfl | rfl <;>
    dsimp only [DiagCollarData4.christoffelVal, DiagCollarData4.dChristoffelVal] <;>
    rw [hdfth, hd2ftth, hd2fthth] <;>
    dsimp only <;>
    simp only [mul_zero, zero_mul, add_zero, sub_zero, zero_sub, neg_zero]
  rw [hd2ftt0, hdft0]; linear_combination -h00

private lemma ricciVal_homog_r1 (E : DiagCollarData4)
    (hdfth : E.df_θ = fun _ _ _ => 0)
    (hd2ftth : E.d2f_τθ = fun _ _ _ => 0)
    (hd2fthth : E.d2f_θθ = fun _ _ _ => 0)
    {τ θ : ℝ} (hf0 : E.f 0 τ θ = 0) (hdft0 : E.df_τ 0 τ θ = 0)
    (h11 : E.d2f_ττ 1 τ θ + E.df_τ 1 τ θ * (E.df_τ 1 τ θ + E.df_τ 2 τ θ + E.df_τ 3 τ θ) = 0)
    (i : Fin 4) : E.ricciVal τ θ f4_1 i = 0 := by
  rw [ricciVal_expand_mk]
  rcases fin4_mk_cases i with rfl | rfl | rfl | rfl <;>
    dsimp only [DiagCollarData4.christoffelVal, DiagCollarData4.dChristoffelVal] <;>
    rw [hdfth, hd2ftth, hd2fthth] <;>
    dsimp only <;>
    simp only [mul_zero, zero_mul, add_zero, sub_zero, zero_sub, neg_zero]
  rw [hf0, hdft0]; linear_combination Real.exp (2 * E.f 1 τ θ - 2 * 0) * h11

private lemma ricciVal_homog_r2 (E : DiagCollarData4)
    (hdfth : E.df_θ = fun _ _ _ => 0)
    (hd2ftth : E.d2f_τθ = fun _ _ _ => 0)
    (hd2fthth : E.d2f_θθ = fun _ _ _ => 0)
    {τ θ : ℝ} (hf0 : E.f 0 τ θ = 0) (hdft0 : E.df_τ 0 τ θ = 0)
    (h22 : E.d2f_ττ 2 τ θ + E.df_τ 2 τ θ * (E.df_τ 1 τ θ + E.df_τ 2 τ θ + E.df_τ 3 τ θ) = 0)
    (i : Fin 4) : E.ricciVal τ θ f4_2 i = 0 := by
  rw [ricciVal_expand_mk]
  rcases fin4_mk_cases i with rfl | rfl | rfl | rfl <;>
    dsimp only [DiagCollarData4.christoffelVal, DiagCollarData4.dChristoffelVal] <;>
    rw [hdfth, hd2ftth, hd2fthth] <;>
    dsimp only <;>
    simp only [mul_zero, zero_mul, add_zero, sub_zero, zero_sub, neg_zero]
  rw [hf0, hdft0]; linear_combination Real.exp (2 * E.f 2 τ θ - 2 * 0) * h22

private lemma ricciVal_homog_r3 (E : DiagCollarData4)
    (hdfth : E.df_θ = fun _ _ _ => 0)
    (hd2ftth : E.d2f_τθ = fun _ _ _ => 0)
    (hd2fthth : E.d2f_θθ = fun _ _ _ => 0)
    {τ θ : ℝ} (hf0 : E.f 0 τ θ = 0) (hdft0 : E.df_τ 0 τ θ = 0)
    (h33 : E.d2f_ττ 3 τ θ + E.df_τ 3 τ θ * (E.df_τ 1 τ θ + E.df_τ 2 τ θ + E.df_τ 3 τ θ) = 0)
    (i : Fin 4) : E.ricciVal τ θ f4_3 i = 0 := by
  rw [ricciVal_expand_mk]
  rcases fin4_mk_cases i with rfl | rfl | rfl | rfl <;>
    dsimp only [DiagCollarData4.christoffelVal, DiagCollarData4.dChristoffelVal] <;>
    rw [hdfth, hd2ftth, hd2fthth] <;>
    dsimp only <;>
    simp only [mul_zero, zero_mul, add_zero, sub_zero, zero_sub, neg_zero]
  rw [hf0, hdft0]; linear_combination Real.exp (2 * E.f 3 τ θ - 2 * 0) * h33

/-- Abstract Einstein vacuum criterion for spatially homogeneous synchronous diagonal collar data
(`f₀ = 0` and all `θ`-derivatives `0`). -/
theorem isVacuum_of_spatially_homog (E : DiagCollarData4)
    (hdfth : E.df_θ = fun _ _ _ => 0)
    (hd2ftth : E.d2f_τθ = fun _ _ _ => 0)
    (hd2fthth : E.d2f_θθ = fun _ _ _ => 0)
    (hf0 : ∀ τ ∈ Set.Ioo 0 E.T₀, ∀ θ : ℝ, E.f 0 τ θ = 0)
    (hdft0 : ∀ τ ∈ Set.Ioo 0 E.T₀, ∀ θ : ℝ, E.df_τ 0 τ θ = 0)
    (hd2ftt0 : ∀ τ ∈ Set.Ioo 0 E.T₀, ∀ θ : ℝ, E.d2f_ττ 0 τ θ = 0)
    (h00 : ∀ τ ∈ Set.Ioo 0 E.T₀, ∀ θ : ℝ,
      E.d2f_ττ 1 τ θ + E.d2f_ττ 2 τ θ + E.d2f_ττ 3 τ θ +
        (E.df_τ 1 τ θ) ^ 2 + (E.df_τ 2 τ θ) ^ 2 + (E.df_τ 3 τ θ) ^ 2 = 0)
    (h11 : ∀ τ ∈ Set.Ioo 0 E.T₀, ∀ θ : ℝ,
      E.d2f_ττ 1 τ θ + E.df_τ 1 τ θ * (E.df_τ 1 τ θ + E.df_τ 2 τ θ + E.df_τ 3 τ θ) = 0)
    (h22 : ∀ τ ∈ Set.Ioo 0 E.T₀, ∀ θ : ℝ,
      E.d2f_ττ 2 τ θ + E.df_τ 2 τ θ * (E.df_τ 1 τ θ + E.df_τ 2 τ θ + E.df_τ 3 τ θ) = 0)
    (h33 : ∀ τ ∈ Set.Ioo 0 E.T₀, ∀ θ : ℝ,
      E.d2f_ττ 3 τ θ + E.df_τ 3 τ θ * (E.df_τ 1 τ θ + E.df_τ 2 τ θ + E.df_τ 3 τ θ) = 0) :
    E.metric.IsVacuum := by
  apply E.isVacuum_of_ricciVal_zero
  intro τ hτ θ i j
  rcases fin4_mk_cases j with rfl | rfl | rfl | rfl
  · exact ricciVal_homog_r0 E hdfth hd2ftth hd2fthth (hdft0 τ hτ θ) (hd2ftt0 τ hτ θ) (h00 τ hτ θ) i
  · exact ricciVal_homog_r1 E hdfth hd2ftth hd2fthth (hf0 τ hτ θ) (hdft0 τ hτ θ) (h11 τ hτ θ) i
  · exact ricciVal_homog_r2 E hdfth hd2ftth hd2fthth (hf0 τ hτ θ) (hdft0 τ hτ θ) (h22 τ hτ θ) i
  · exact ricciVal_homog_r3 E hdfth hd2ftth hd2fthth (hf0 τ hτ θ) (hdft0 τ hτ θ) (h33 τ hτ θ) i

theorem kasnerDiagData_isVacuum : kasnerDiagData.metric.IsVacuum := by
  apply isVacuum_of_spatially_homog kasnerDiagData rfl rfl rfl
  · intro τ _ θ; simp [kasnerLogWeight]
  · intro τ _ θ; simp [kasnerLogWeight]
  · intro τ _ θ; simp [kasnerLogWeight]
  · intro τ hτ θ
    have hτ_ne : τ ≠ 0 := hτ.1.ne'
    simp only [kasnerDiagData_d2f_ττ, kasnerDiagData_df_τ, kasnerLogWeight,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hτ_ne]; ring
  · intro τ hτ θ
    have hτ_ne : τ ≠ 0 := hτ.1.ne'
    simp only [kasnerDiagData_d2f_ττ, kasnerDiagData_df_τ, kasnerLogWeight,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hτ_ne]; ring
  · intro τ hτ θ
    have hτ_ne : τ ≠ 0 := hτ.1.ne'
    simp only [kasnerDiagData_d2f_ττ, kasnerDiagData_df_τ, kasnerLogWeight,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hτ_ne]; ring
  · intro τ hτ θ
    have hτ_ne : τ ≠ 0 := hτ.1.ne'
    simp only [kasnerDiagData_d2f_ττ, kasnerDiagData_df_τ, kasnerLogWeight,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hτ_ne]; ring

/-- Smooth spatial shear `ψ_sh(x₁, x₂) = (1/4) sin(x₁) cos(x₂)` creating non-diagonal `(1.4)`
metric coefficients with globally bounded derivatives on `ℝ³`. -/
def flShearPsi (x0 x1 : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.sin x0 * Real.cos x1

def flBeta0 (x : Vec3) : ℝ :=
  (1 / 4 : ℝ) * Real.cos (x 0) * Real.cos (x 1)

def flBeta1 (x : Vec3) : ℝ :=
  -(1 / 4 : ℝ) * Real.sin (x 0) * Real.sin (x 1)

lemma abs_flBeta0_le (x : Vec3) : |flBeta0 x| ≤ 1 / 4 := by
  unfold flBeta0
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  calc (1 / 4 : ℝ) * |Real.cos (x 0)| * |Real.cos (x 1)|
      ≤ (1 / 4 : ℝ) * 1 * 1 := by
        gcongr
        · exact Real.abs_cos_le_one (x 0)
        · exact Real.abs_cos_le_one (x 1)
    _ = 1 / 4 := by norm_num

lemma abs_flBeta1_le (x : Vec3) : |flBeta1 x| ≤ 1 / 4 := by
  unfold flBeta1
  have heq : -(1 / 4 : ℝ) * Real.sin (x 0) * Real.sin (x 1) =
      -((1 / 4 : ℝ) * Real.sin (x 0) * Real.sin (x 1)) := by ring
  rw [heq, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  calc (1 / 4 : ℝ) * |Real.sin (x 0)| * |Real.sin (x 1)|
      ≤ (1 / 4 : ℝ) * 1 * 1 := by
        gcongr
        · exact Real.abs_sin_le_one (x 0)
        · exact Real.abs_sin_le_one (x 1)
    _ = 1 / 4 := by norm_num

lemma abs_flBeta0_sub_le (x y : Vec3) : |flBeta0 x - flBeta0 y| ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  have hsplit : flBeta0 x - flBeta0 y =
      (1 / 4 : ℝ) * ((Real.cos (x 0) - Real.cos (y 0)) * Real.cos (x 1) +
        Real.cos (y 0) * (Real.cos (x 1) - Real.cos (y 1))) := by
    unfold flBeta0; ring
  rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have h1 : |(Real.cos (x 0) - Real.cos (y 0)) * Real.cos (x 1) +
      Real.cos (y 0) * (Real.cos (x 1) - Real.cos (y 1))| ≤
      |Real.cos (x 0) - Real.cos (y 0)| * 1 + 1 * |Real.cos (x 1) - Real.cos (y 1)| := by
    calc |(Real.cos (x 0) - Real.cos (y 0)) * Real.cos (x 1) +
            Real.cos (y 0) * (Real.cos (x 1) - Real.cos (y 1))|
        ≤ |(Real.cos (x 0) - Real.cos (y 0)) * Real.cos (x 1)| +
            |Real.cos (y 0) * (Real.cos (x 1) - Real.cos (y 1))| := abs_add_le _ _
      _ = |Real.cos (x 0) - Real.cos (y 0)| * |Real.cos (x 1)| +
            |Real.cos (y 0)| * |Real.cos (x 1) - Real.cos (y 1)| := by rw [abs_mul, abs_mul]
      _ ≤ |Real.cos (x 0) - Real.cos (y 0)| * 1 + 1 * |Real.cos (x 1) - Real.cos (y 1)| := by
          gcongr
          · exact Real.abs_cos_le_one (x 1)
          · exact Real.abs_cos_le_one (y 0)
  have h2 : |Real.cos (x 0) - Real.cos (y 0)| ≤ ‖x - y‖ :=
    (abs_cos_sub_cos_le (x 0) (y 0)).trans (abs_coord_sub_le_norm3 x y 0)
  have h3 : |Real.cos (x 1) - Real.cos (y 1)| ≤ ‖x - y‖ :=
    (abs_cos_sub_cos_le (x 1) (y 1)).trans (abs_coord_sub_le_norm3 x y 1)
  linarith

lemma abs_flBeta1_sub_le (x y : Vec3) : |flBeta1 x - flBeta1 y| ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  have hsplit : flBeta1 x - flBeta1 y =
      -((1 / 4 : ℝ) * ((Real.sin (x 0) - Real.sin (y 0)) * Real.sin (x 1) +
        Real.sin (y 0) * (Real.sin (x 1) - Real.sin (y 1)))) := by
    unfold flBeta1; ring
  rw [hsplit, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have h1 : |(Real.sin (x 0) - Real.sin (y 0)) * Real.sin (x 1) +
      Real.sin (y 0) * (Real.sin (x 1) - Real.sin (y 1))| ≤
      |Real.sin (x 0) - Real.sin (y 0)| * 1 + 1 * |Real.sin (x 1) - Real.sin (y 1)| := by
    calc |(Real.sin (x 0) - Real.sin (y 0)) * Real.sin (x 1) +
            Real.sin (y 0) * (Real.sin (x 1) - Real.sin (y 1))|
        ≤ |(Real.sin (x 0) - Real.sin (y 0)) * Real.sin (x 1)| +
            |Real.sin (y 0) * (Real.sin (x 1) - Real.sin (y 1))| := abs_add_le _ _
      _ = |Real.sin (x 0) - Real.sin (y 0)| * |Real.sin (x 1)| +
            |Real.sin (y 0)| * |Real.sin (x 1) - Real.sin (y 1)| := by rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (x 0) - Real.sin (y 0)| * 1 + 1 * |Real.sin (x 1) - Real.sin (y 1)| := by
          gcongr
          · exact Real.abs_sin_le_one (x 1)
          · exact Real.abs_sin_le_one (y 0)
  have h2 : |Real.sin (x 0) - Real.sin (y 0)| ≤ ‖x - y‖ :=
    (abs_sin_sub_sin_le (x 0) (y 0)).trans (abs_coord_sub_le_norm3 x y 0)
  have h3 : |Real.sin (x 1) - Real.sin (y 1)| ≤ ‖x - y‖ :=
    (abs_sin_sub_sin_le (x 1) (y 1)).trans (abs_coord_sub_le_norm3 x y 1)
  linarith

def flShearToFun (p : Vec4) : Vec4 :=
  sigmaCollar 1 (p 0) • basisVec4 0 +
    p 1 • basisVec4 1 +
    p 2 • basisVec4 2 +
    (p 3 - flShearPsi (p 1) (p 2)) • basisVec4 3

def flShearInvFun (y : Vec4) : Vec4 :=
  sigmaCollarInv 1 (y 0) • basisVec4 0 +
    y 1 • basisVec4 1 +
    y 2 • basisVec4 2 +
    (y 3 + flShearPsi (y 1) (y 2)) • basisVec4 3

lemma contDiff_flShearToFun : ContDiff ℝ (⊤ : ℕ∞) flShearToFun := by
  have hc : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec4 => p μ) :=
    fun μ => (coordCLM4 μ).contDiff
  have hpsi : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec4 => flShearPsi (p 1) (p 2)) :=
    ((contDiff_const.mul (Real.contDiff_sin.comp (hc 1))).mul (Real.contDiff_cos.comp (hc 2)))
  exact (((((contDiff_sigmaCollar 1).comp (hc 0)).smul contDiff_const).add
    ((hc 1).smul contDiff_const)).add ((hc 2).smul contDiff_const)).add
    (((hc 3).sub hpsi).smul contDiff_const)

lemma contDiffOn_flShearInvFun :
    ContDiffOn ℝ (⊤ : ℕ∞) flShearInvFun
      {y : Vec4 | y 0 ∈ Set.Ioo 0 1 ∧ spatialProj4 y ∈ (Set.univ : Set Vec3)} := by
  let U := {y : Vec4 | y 0 ∈ Set.Ioo 0 1 ∧ spatialProj4 y ∈ (Set.univ : Set Vec3)}
  have hc : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => y μ) U :=
    fun μ => (coordCLM4 μ).contDiff.contDiffOn
  have hs0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => sigmaCollarInv 1 (y 0)) U :=
    (contDiffOn_sigmaCollarInv 1).comp (hc 0) (fun _ hy => hy.1)
  have hpsi : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => flShearPsi (y 1) (y 2)) U :=
    ((contDiffOn_const.mul (Real.contDiff_sin.contDiffOn.comp (hc 1) (Set.mapsTo_univ _ _))).mul
      (Real.contDiff_cos.contDiffOn.comp (hc 2) (Set.mapsTo_univ _ _)))
  exact ((((hs0.smul contDiffOn_const).add ((hc 1).smul contDiffOn_const)).add
    ((hc 2).smul contDiffOn_const)).add (((hc 3).add hpsi).smul contDiffOn_const))

def flShearChart4 : OpenPartialHomeomorph Vec4 Vec4 where
  toFun := flShearToFun
  invFun := flShearInvFun
  source := Set.univ
  target := {y : Vec4 | y 0 ∈ Set.Ioo 0 1 ∧ spatialProj4 y ∈ (Set.univ : Set Vec3)}
  map_source' p _ := by
    refine ⟨?_, Set.mem_univ _⟩
    have h0 : flShearToFun p 0 = sigmaCollar 1 (p 0) := by
      simp [flShearToFun, basisVec4_apply]
    rw [h0]
    exact sigmaCollar_mem_Ioo zero_lt_one (p 0)
  map_target' _ _ := Set.mem_univ _
  left_inv' p _ := by
    ext ν
    fin_cases ν <;>
      simp [flShearInvFun, flShearToFun, basisVec4_apply, sigmaCollarInv_left zero_lt_one]
  right_inv' y hy := by
    ext ν
    fin_cases ν <;>
      simp [flShearInvFun, flShearToFun, basisVec4_apply, sigmaCollarInv_right hy.1]
  open_source := isOpen_univ
  open_target := (collarChart4 1 zero_lt_one).open_target
  continuousOn_toFun := contDiff_flShearToFun.continuous.continuousOn
  continuousOn_invFun := contDiffOn_flShearInvFun.continuousOn

lemma flShearChart4_mem_maximalAtlas :
    flShearChart4 ∈ IsManifold.maximalAtlas I₄ ∞ Vec4 := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact contDiff_flShearToFun.contDiffOn.contMDiffOn
  · exact contDiffOn_flShearInvFun.contMDiffOn

def flShearDerivCLM4 (p : Vec4) : Vec4 →L[ℝ] Vec4 :=
  (dsigmaCollar 1 (p 0)) • ((coordCLM4 0).smulRight (basisVec4 0)) +
    (coordCLM4 1).smulRight (basisVec4 1) +
    (coordCLM4 2).smulRight (basisVec4 2) +
    (coordCLM4 3 -
      (((1 / 4 : ℝ) * Real.cos (p 1) * Real.cos (p 2)) • coordCLM4 1 +
        (-(1 / 4 : ℝ) * Real.sin (p 1) * Real.sin (p 2)) • coordCLM4 2)).smulRight
        (basisVec4 3)

@[simp] private lemma coordCLM4_apply_val (ν : Fin 4) (w : Vec4) : coordCLM4 ν w = w ν := rfl

lemma flShearDerivCLM4_apply (p v : Vec4) :
    flShearDerivCLM4 p v =
      (dsigmaCollar 1 (p 0) * v 0) • basisVec4 0 +
        v 1 • basisVec4 1 +
        v 2 • basisVec4 2 +
        (v 3 - (((1 / 4 : ℝ) * Real.cos (p 1) * Real.cos (p 2)) * v 1 +
          (-(1 / 4 : ℝ) * Real.sin (p 1) * Real.sin (p 2)) * v 2)) • basisVec4 3 := by
  simp [flShearDerivCLM4, ContinuousLinearMap.smulRight_apply, smul_smul]

lemma hasFDerivAt_flShearChart4 (p : Vec4) :
    HasFDerivAt flShearChart4 (flShearDerivCLM4 p) p := by
  change HasFDerivAt flShearToFun (flShearDerivCLM4 p) p
  have hd0 : HasFDerivAt (fun q : Vec4 => sigmaCollar 1 (q 0))
      ((dsigmaCollar 1 (p 0)) • coordCLM4 0) p := by
    convert HasDerivAt.comp_hasFDerivAt p (hasDerivAt_sigmaCollar 1 (p 0))
      (coordCLM4 0).hasFDerivAt using 1
    ext v; simp
  have hsin1 : HasFDerivAt (fun q : Vec4 => Real.sin (q 1))
      (Real.cos (p 1) • coordCLM4 1) p := by
    convert HasDerivAt.comp_hasFDerivAt p (Real.hasDerivAt_sin (p 1))
      (coordCLM4 1).hasFDerivAt using 1
    ext v; simp
  have hcos2 : HasFDerivAt (fun q : Vec4 => Real.cos (q 2))
      ((-Real.sin (p 2)) • coordCLM4 2) p := by
    convert HasDerivAt.comp_hasFDerivAt p (Real.hasDerivAt_cos (p 2))
      (coordCLM4 2).hasFDerivAt using 1
    ext v; simp
  have hpsi : HasFDerivAt (fun q : Vec4 => flShearPsi (q 1) (q 2))
      (((1 / 4 : ℝ) * Real.cos (p 1) * Real.cos (p 2)) • coordCLM4 1 +
        (-(1 / 4 : ℝ) * Real.sin (p 1) * Real.sin (p 2)) • coordCLM4 2) p := by
    unfold flShearPsi
    convert ((hsin1.const_mul (1 / 4 : ℝ)).mul hcos2) using 1
    ext v; simp; ring
  have h0 : HasFDerivAt (fun q : Vec4 => sigmaCollar 1 (q 0) • basisVec4 0)
      ((dsigmaCollar 1 (p 0)) • ((coordCLM4 0).smulRight (basisVec4 0))) p := by
    convert hd0.smul_const (basisVec4 0) using 1
    ext v ν; simp [ContinuousLinearMap.smulRight_apply, mul_comm]
  have h1 : HasFDerivAt (fun q : Vec4 => q 1 • basisVec4 1)
      ((coordCLM4 1).smulRight (basisVec4 1)) p :=
    (coordCLM4 1).hasFDerivAt.smul_const (basisVec4 1)
  have h2 : HasFDerivAt (fun q : Vec4 => q 2 • basisVec4 2)
      ((coordCLM4 2).smulRight (basisVec4 2)) p :=
    (coordCLM4 2).hasFDerivAt.smul_const (basisVec4 2)
  have h3 : HasFDerivAt (fun q : Vec4 => (q 3 - flShearPsi (q 1) (q 2)) • basisVec4 3)
      ((coordCLM4 3 -
        (((1 / 4 : ℝ) * Real.cos (p 1) * Real.cos (p 2)) • coordCLM4 1 +
          (-(1 / 4 : ℝ) * Real.sin (p 1) * Real.sin (p 2)) • coordCLM4 2)).smulRight
        (basisVec4 3)) p :=
    ((coordCLM4 3).hasFDerivAt.sub hpsi).smul_const (basisVec4 3)
  exact ((h0.add h1).add h2).add h3

lemma flShearChart4_field_zero (p : Vec4) :
    AtlasChart.field flShearChart4 (basisVec4 0) p =
      (dsigmaCollar 1 (p 0))⁻¹ • basisVec4 0 := by
  have hc := flShearChart4_mem_maximalAtlas
  have hp : p ∈ flShearChart4.source := Set.mem_univ p
  apply (AtlasChart.deriv_invertible flShearChart4 hc hp).injective
  rw [AtlasChart.push_field flShearChart4 hc (basisVec4 0) hp]
  symm
  rw [(hasFDerivAt_flShearChart4 p).hasMFDerivAt.mfderiv]
  change flShearDerivCLM4 p ((dsigmaCollar 1 (p 0))⁻¹ • basisVec4 0) = basisVec4 0
  rw [flShearDerivCLM4_apply]
  have hds_ne : dsigmaCollar 1 (p 0) ≠ 0 := (dsigmaCollar_pos zero_lt_one (p 0)).ne'
  ext ν
  fin_cases ν <;> simp [basisVec4_apply, hds_ne]

lemma flShearChart4_field_one (p : Vec4) :
    AtlasChart.field flShearChart4 (basisVec4 1) p =
      basisVec4 1 + ((1 / 4 : ℝ) * Real.cos (p 1) * Real.cos (p 2)) • basisVec4 3 := by
  have hc := flShearChart4_mem_maximalAtlas
  have hp : p ∈ flShearChart4.source := Set.mem_univ p
  apply (AtlasChart.deriv_invertible flShearChart4 hc hp).injective
  rw [AtlasChart.push_field flShearChart4 hc (basisVec4 1) hp]
  symm
  rw [(hasFDerivAt_flShearChart4 p).hasMFDerivAt.mfderiv]
  change flShearDerivCLM4 p
    (basisVec4 1 + ((1 / 4 : ℝ) * Real.cos (p 1) * Real.cos (p 2)) • basisVec4 3) = basisVec4 1
  rw [flShearDerivCLM4_apply]
  ext ν
  fin_cases ν <;> simp [basisVec4_apply]

lemma flShearChart4_field_two (p : Vec4) :
    AtlasChart.field flShearChart4 (basisVec4 2) p =
      basisVec4 2 + (-(1 / 4 : ℝ) * Real.sin (p 1) * Real.sin (p 2)) • basisVec4 3 := by
  have hc := flShearChart4_mem_maximalAtlas
  have hp : p ∈ flShearChart4.source := Set.mem_univ p
  apply (AtlasChart.deriv_invertible flShearChart4 hc hp).injective
  rw [AtlasChart.push_field flShearChart4 hc (basisVec4 2) hp]
  symm
  rw [(hasFDerivAt_flShearChart4 p).hasMFDerivAt.mfderiv]
  change flShearDerivCLM4 p
    (basisVec4 2 + (-(1 / 4 : ℝ) * Real.sin (p 1) * Real.sin (p 2)) • basisVec4 3) = basisVec4 2
  rw [flShearDerivCLM4_apply]
  ext ν
  fin_cases ν <;> simp [basisVec4_apply]

lemma flShearChart4_field_three (p : Vec4) :
    AtlasChart.field flShearChart4 (basisVec4 3) p = basisVec4 3 := by
  have hc := flShearChart4_mem_maximalAtlas
  have hp : p ∈ flShearChart4.source := Set.mem_univ p
  apply (AtlasChart.deriv_invertible flShearChart4 hc hp).injective
  rw [AtlasChart.push_field flShearChart4 hc (basisVec4 3) hp]
  symm
  rw [(hasFDerivAt_flShearChart4 p).hasMFDerivAt.mfderiv]
  change flShearDerivCLM4 p (basisVec4 3) = basisVec4 3
  rw [flShearDerivCLM4_apply]
  ext ν
  fin_cases ν <;> simp [basisVec4_apply]

def flACoeff (t : ℝ) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  if i = 0 ∧ j = 0 then 1 + (flBeta0 x) ^ 2 * Real.rpow t (16 / 7 : ℝ)
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then flBeta0 x * flBeta1 x * Real.rpow t (6 / 7 : ℝ)
  else if i = 1 ∧ j = 1 then 1 + (flBeta1 x) ^ 2 * Real.rpow t (6 / 7 : ℝ)
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then flBeta0 x
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then flBeta1 x
  else 1

def flC0 (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  if i = 0 ∧ j = 0 then 1
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 0
  else if i = 1 ∧ j = 1 then 1
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then flBeta0 x
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then flBeta1 x
  else 1

private lemma rpow_add_pos {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    Real.rpow t a * Real.rpow t b = Real.rpow t (a + b) := by
  change t ^ a * t ^ b = t ^ (a + b)
  exact (Real.rpow_add ht a b).symm

/-- Global `FournodavlosLukCollar4` on `(Vec4, kasnerDiagData.metric)` via `flShearChart4`. -/
def flVacuumCollar : FournodavlosLukCollar4 kasnerDiagData.metric where
  chart := flShearChart4
  chart_mem := flShearChart4_mem_maximalAtlas
  T₀ := 1
  hT₀_pos := zero_lt_one
  U_sp := Set.univ
  hU_open := isOpen_univ
  htarget := rfl
  p_kasner i _x := flKasnerExp i
  a_coeff := flACoeff
  c₀ := flC0
  hmetric y hy := by
    dsimp only
    let t := y 0
    let x := spatialProj4 y
    let q := flShearChart4.symm y
    have ht_pos : 0 < t := hy.1.1
    have hq0 : sigmaCollar 1 (q 0) = t := by
      have h1 : q 0 = sigmaCollarInv 1 (y 0) := by
        simp [q, flShearChart4, flShearInvFun, basisVec4_apply]
      rw [h1]
      exact sigmaCollarInv_right hy.1
    have hq1 : q 1 = x 0 := by
      simp [q, x, flShearChart4, flShearInvFun, spatialProj4, basisVec4_apply]
    have hq2 : q 2 = x 1 := by
      simp [q, x, flShearChart4, flShearInvFun, spatialProj4, basisVec4_apply]
    have hds_ne : dsigmaCollar 1 (q 0) ≠ 0 := (dsigmaCollar_pos zero_lt_one (q 0)).ne'
    let v0 : Vec4 := AtlasChart.field flShearChart4 (basisVec4 0) q
    let v1 : Vec4 := AtlasChart.field flShearChart4 (basisVec4 1) q
    let v2 : Vec4 := AtlasChart.field flShearChart4 (basisVec4 2) q
    let v3 : Vec4 := AtlasChart.field flShearChart4 (basisVec4 3) q
    have he0 : v0 = (dsigmaCollar 1 (q 0))⁻¹ • basisVec4 0 := flShearChart4_field_zero q
    have he1 : v1 = basisVec4 1 + flBeta0 x • basisVec4 3 := by
      dsimp [v1]; rw [flShearChart4_field_one q, hq1, hq2]; rfl
    have he2 : v2 = basisVec4 2 + flBeta1 x • basisVec4 3 := by
      dsimp [v2]; rw [flShearChart4_field_two q, hq1, hq2]; rfl
    have he3 : v3 = basisVec4 3 := flShearChart4_field_three q
    have hsc0 : kasnerDiagData.modelScale 0 q = -(dsigmaCollar 1 (q 0)) ^ 2 := by
      simp [DiagCollarData4.modelScale, kasnerLogWeight]
    have hsc1 : kasnerDiagData.modelScale 1 q = Real.rpow t (-4 / 7 : ℝ) := by
      change kasnerDiagData.modelScale 1 q = t ^ (-4 / 7 : ℝ)
      simp only [DiagCollarData4.modelScale, kasnerDiagData_T₀, kasnerDiagData_f,
        kasnerLogWeight, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hq0, Real.rpow_def_of_pos ht_pos]
      congr 1; ring
    have hsc2 : kasnerDiagData.modelScale 2 q = Real.rpow t (6 / 7 : ℝ) := by
      change kasnerDiagData.modelScale 2 q = t ^ (6 / 7 : ℝ)
      simp only [DiagCollarData4.modelScale, kasnerDiagData_T₀, kasnerDiagData_f,
        kasnerLogWeight, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hq0, Real.rpow_def_of_pos ht_pos]
      congr 1; ring
    have hsc3 : kasnerDiagData.modelScale 3 q = Real.rpow t (12 / 7 : ℝ) := by
      change kasnerDiagData.modelScale 3 q = t ^ (12 / 7 : ℝ)
      simp only [DiagCollarData4.modelScale, kasnerDiagData_T₀, kasnerDiagData_f,
        kasnerLogWeight, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hq0, Real.rpow_def_of_pos ht_pos]
      congr 1; ring
    have hrp16 : t ^ (16 / 7 : ℝ) * t ^ (-4 / 7 : ℝ) = t ^ (12 / 7 : ℝ) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    have hrp6 : t ^ (6 / 7 : ℝ) * t ^ (6 / 7 : ℝ) = t ^ (12 / 7 : ℝ) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    refine ⟨?_, ?_, ?_⟩
    · change kasnerDiagData.formAt q v0 v0 = -1
      rw [kasnerDiagData.formAt_eval, he0]
      simp only [Fin.sum_univ_four, Fin.isValue, PiLp.smul_apply, smul_eq_mul,
        basisVec4_apply, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, mul_one, hsc0]
      field_simp [hds_ne]
    · intro i
      fin_cases i
      · change kasnerDiagData.formAt q v0 v1 = 0
        rw [kasnerDiagData.formAt_eval, he0, he1]
        simp [basisVec4_apply]
      · change kasnerDiagData.formAt q v0 v2 = 0
        rw [kasnerDiagData.formAt_eval, he0, he2]
        simp [basisVec4_apply]
      · change kasnerDiagData.formAt q v0 v3 = 0
        rw [kasnerDiagData.formAt_eval, he0, he3]
        simp [basisVec4_apply]
    · intro i j
      have hsp : ∀ a b : Fin 3,
          let va : Vec4 := if a = 0 then v1 else if a = 1 then v2 else v3
          let vb : Vec4 := if b = 0 then v1 else if b = 1 then v2 else v3
          kasnerDiagData.formAt q va vb =
            flACoeff t x a b * Real.rpow t (2 * flKasnerExp (max a b)) := by
        intro a b
        dsimp only
        rw [kasnerDiagData.formAt_eval]
        fin_cases a <;> fin_cases b <;>
          dsimp [flACoeff, flKasnerExp, max_def] <;>
          simp only [Fin.isValue, Fin.reduceEq, he1, he2, he3, Fin.sum_univ_four,
            hsc1, hsc2, hsc3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
            ↓reduceIte, Real.rpow_eq_pow] <;>
          (try rw [show (2 * (-2 / 7 : ℝ)) = (-4 / 7 : ℝ) by norm_num]) <;>
          (try rw [show (2 * (3 / 7 : ℝ)) = (6 / 7 : ℝ) by norm_num]) <;>
          (try rw [show (2 * (6 / 7 : ℝ)) = (12 / 7 : ℝ) by norm_num]) <;>
          simp only [mul_zero, add_zero, zero_add, mul_one, one_mul]
        · linear_combination -(flBeta0 x) ^ 2 * hrp16
        · linear_combination -(flBeta0 x * flBeta1 x) * hrp6
        · ring
        · linear_combination -(flBeta0 x * flBeta1 x) * hrp6
        · linear_combination -(flBeta1 x) ^ 2 * hrp6
        · ring
        · ring
        · ring
      fin_cases i <;> fin_cases j
      · exact hsp 0 0
      · exact hsp 0 1
      · exact hsp 0 2
      · exact hsp 1 0
      · exact hsp 1 1
      · exact hsp 1 2
      · exact hsp 2 0
      · exact hsp 2 1
      · exact hsp 2 2
  ha_symm t _ht x _hx i j := by
    fin_cases i <;> fin_cases j <;> rfl
  hp_locLip _ _ := by
    refine ⟨1, zero_lt_one, 0, Set.subset_univ _, fun i => ?_⟩
    exact (LipschitzWith.const' (flKasnerExp i)).lipschitzOnWith
  ha_locLogLip _ _ := by
    refine ⟨1, zero_lt_one, 1, ⟨zero_lt_one, le_refl 1⟩, 1, zero_le_one, Set.subset_univ _,
      fun t ht x _ y _ i j => ?_⟩
    have hlog_ge : 1 ≤ 1 + |Real.log t| := by linarith [abs_nonneg (Real.log t)]
    have h1_le : ‖x - y‖ ≤ 1 * (1 + |Real.log t|) * ‖x - y‖ := by
      have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
      nlinarith
    have hrp16_le : |Real.rpow t (16 / 7 : ℝ)| ≤ 1 := by
      change |t ^ (16 / 7 : ℝ)| ≤ 1
      rw [abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      exact Real.rpow_le_one ht.1.le ht.2.le (by norm_num)
    have hrp6_le : |Real.rpow t (6 / 7 : ℝ)| ≤ 1 := by
      change |t ^ (6 / 7 : ℝ)| ≤ 1
      rw [abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      exact Real.rpow_le_one ht.1.le ht.2.le (by norm_num)
    have hb0_sum : |flBeta0 x + flBeta0 y| ≤ 1 / 2 := by
      calc |flBeta0 x + flBeta0 y| ≤ |flBeta0 x| + |flBeta0 y| := abs_add_le _ _
        _ ≤ 1 / 4 + 1 / 4 := add_le_add (abs_flBeta0_le x) (abs_flBeta0_le y)
        _ = 1 / 2 := by norm_num
    have hb1_sum : |flBeta1 x + flBeta1 y| ≤ 1 / 2 := by
      calc |flBeta1 x + flBeta1 y| ≤ |flBeta1 x| + |flBeta1 y| := abs_add_le _ _
        _ ≤ 1 / 4 + 1 / 4 := add_le_add (abs_flBeta1_le x) (abs_flBeta1_le y)
        _ = 1 / 2 := by norm_num
    have h00 : |(flBeta0 x) ^ 2 * Real.rpow t (16 / 7 : ℝ) -
        (flBeta0 y) ^ 2 * Real.rpow t (16 / 7 : ℝ)| ≤ ‖x - y‖ := by
      have hfac : (flBeta0 x) ^ 2 * Real.rpow t (16 / 7 : ℝ) -
          (flBeta0 y) ^ 2 * Real.rpow t (16 / 7 : ℝ) =
          (flBeta0 x - flBeta0 y) * (flBeta0 x + flBeta0 y) * Real.rpow t (16 / 7 : ℝ) := by ring
      rw [hfac, abs_mul, abs_mul]
      calc |flBeta0 x - flBeta0 y| * |flBeta0 x + flBeta0 y| * |Real.rpow t (16 / 7 : ℝ)|
          ≤ ((1 / 2 : ℝ) * ‖x - y‖) * (1 / 2) * 1 := by
            gcongr
            · exact abs_flBeta0_sub_le x y
        _ ≤ ‖x - y‖ := by linarith [norm_nonneg (x - y)]
    have h11 : |(flBeta1 x) ^ 2 * Real.rpow t (6 / 7 : ℝ) -
        (flBeta1 y) ^ 2 * Real.rpow t (6 / 7 : ℝ)| ≤ ‖x - y‖ := by
      have hfac : (flBeta1 x) ^ 2 * Real.rpow t (6 / 7 : ℝ) -
          (flBeta1 y) ^ 2 * Real.rpow t (6 / 7 : ℝ) =
          (flBeta1 x - flBeta1 y) * (flBeta1 x + flBeta1 y) * Real.rpow t (6 / 7 : ℝ) := by ring
      rw [hfac, abs_mul, abs_mul]
      calc |flBeta1 x - flBeta1 y| * |flBeta1 x + flBeta1 y| * |Real.rpow t (6 / 7 : ℝ)|
          ≤ ((1 / 2 : ℝ) * ‖x - y‖) * (1 / 2) * 1 := by
            gcongr
            · exact abs_flBeta1_sub_le x y
        _ ≤ ‖x - y‖ := by linarith [norm_nonneg (x - y)]
    have h01 : |flBeta0 x * flBeta1 x * Real.rpow t (6 / 7 : ℝ) -
        flBeta0 y * flBeta1 y * Real.rpow t (6 / 7 : ℝ)| ≤ ‖x - y‖ := by
      have hfac : flBeta0 x * flBeta1 x * Real.rpow t (6 / 7 : ℝ) -
          flBeta0 y * flBeta1 y * Real.rpow t (6 / 7 : ℝ) =
          ((flBeta0 x - flBeta0 y) * flBeta1 x + flBeta0 y * (flBeta1 x - flBeta1 y)) *
            Real.rpow t (6 / 7 : ℝ) := by ring
      rw [hfac, abs_mul]
      have hmid : |(flBeta0 x - flBeta0 y) * flBeta1 x +
          flBeta0 y * (flBeta1 x - flBeta1 y)| ≤ ‖x - y‖ := by
        calc |(flBeta0 x - flBeta0 y) * flBeta1 x + flBeta0 y * (flBeta1 x - flBeta1 y)|
            ≤ |flBeta0 x - flBeta0 y| * |flBeta1 x| +
                |flBeta0 y| * |flBeta1 x - flBeta1 y| := by
              simpa [abs_mul] using abs_add_le
                ((flBeta0 x - flBeta0 y) * flBeta1 x)
                (flBeta0 y * (flBeta1 x - flBeta1 y))
          _ ≤ ((1 / 2 : ℝ) * ‖x - y‖) * (1 / 4) + (1 / 4) * ((1 / 2 : ℝ) * ‖x - y‖) := by
              gcongr
              · exact abs_flBeta0_sub_le x y
              · exact abs_flBeta1_le x
              · exact abs_flBeta0_le y
              · exact abs_flBeta1_sub_le x y
          _ ≤ ‖x - y‖ := by linarith [norm_nonneg (x - y)]
      calc |(flBeta0 x - flBeta0 y) * flBeta1 x + flBeta0 y * (flBeta1 x - flBeta1 y)| *
              |Real.rpow t (6 / 7 : ℝ)|
          ≤ ‖x - y‖ * 1 := by gcongr
        _ = ‖x - y‖ := mul_one _
    fin_cases i <;> fin_cases j <;>
      simp only [flACoeff, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceEq, and_self, or_true, true_or, or_self, false_and, and_false, ↓reduceIte]
    · simpa only [add_sub_add_left_eq_sub] using h00.trans h1_le
    · exact h01.trans h1_le
    · exact ((abs_flBeta0_sub_le x y).trans (by linarith [norm_nonneg (x - y)])).trans h1_le
    · exact h01.trans h1_le
    · simpa only [add_sub_add_left_eq_sub] using h11.trans h1_le
    · exact ((abs_flBeta1_sub_le x y).trans (by linarith [norm_nonneg (x - y)])).trans h1_le
    · exact ((abs_flBeta0_sub_le x y).trans (by linarith [norm_nonneg (x - y)])).trans h1_le
    · exact ((abs_flBeta1_sub_le x y).trans (by linarith [norm_nonneg (x - y)])).trans h1_le
    · simp; positivity
  hkasner_sum _ := by
    simp [Fin.sum_univ_three, flKasnerExp]; norm_num
  hkasner_sq _ := by
    simp [Fin.sum_univ_three, flKasnerExp]; norm_num
  hp_ordered _ := by
    dsimp [flKasnerExp]; norm_num
  ha_lim x_star _ i j := by
    have hc0 : Continuous (fun z : Vec3 => z 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
    have hc1 : Continuous (fun z : Vec3 => z 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
    have hc_b0 : Continuous flBeta0 :=
      (continuous_const.mul (Real.continuous_cos.comp hc0)).mul (Real.continuous_cos.comp hc1)
    have hc_b1 : Continuous flBeta1 :=
      (continuous_const.mul (Real.continuous_sin.comp hc0)).mul (Real.continuous_sin.comp hc1)
    have hb0_lim : Tendsto (fun p : ℝ × Vec3 => flBeta0 p.2)
        (nhdsWithin (0, x_star) (Set.Ioo 0 1 ×ˢ Set.univ)) (𝓝 (flBeta0 x_star)) :=
      ((hc_b0.comp continuous_snd).tendsto (0, x_star)).mono_left nhdsWithin_le_nhds
    have hb1_lim : Tendsto (fun p : ℝ × Vec3 => flBeta1 p.2)
        (nhdsWithin (0, x_star) (Set.Ioo 0 1 ×ˢ Set.univ)) (𝓝 (flBeta1 x_star)) :=
      ((hc_b1.comp continuous_snd).tendsto (0, x_star)).mono_left nhdsWithin_le_nhds
    have hrp16_lim : Tendsto (fun p : ℝ × Vec3 => Real.rpow p.1 (16 / 7 : ℝ))
        (nhdsWithin (0, x_star) (Set.Ioo 0 1 ×ˢ Set.univ)) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × Vec3 => p.1 ^ (16 / 7 : ℝ)) :=
        (Real.continuous_rpow_const (by norm_num)).comp continuous_fst
      have ht0 : Tendsto (fun p : ℝ × Vec3 => p.1 ^ (16 / 7 : ℝ))
          (nhdsWithin (0, x_star) (Set.Ioo 0 1 ×ˢ Set.univ)) (𝓝 ((0 : ℝ) ^ (16 / 7 : ℝ))) :=
        (hc.tendsto (0, x_star)).mono_left nhdsWithin_le_nhds
      rw [Real.zero_rpow (by norm_num)] at ht0
      exact ht0
    have hrp6_lim : Tendsto (fun p : ℝ × Vec3 => Real.rpow p.1 (6 / 7 : ℝ))
        (nhdsWithin (0, x_star) (Set.Ioo 0 1 ×ˢ Set.univ)) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × Vec3 => p.1 ^ (6 / 7 : ℝ)) :=
        (Real.continuous_rpow_const (by norm_num)).comp continuous_fst
      have ht0 : Tendsto (fun p : ℝ × Vec3 => p.1 ^ (6 / 7 : ℝ))
          (nhdsWithin (0, x_star) (Set.Ioo 0 1 ×ˢ Set.univ)) (𝓝 ((0 : ℝ) ^ (6 / 7 : ℝ))) :=
        (hc.tendsto (0, x_star)).mono_left nhdsWithin_le_nhds
      rw [Real.zero_rpow (by norm_num)] at ht0
      exact ht0
    fin_cases i <;> fin_cases j <;>
      dsimp [flACoeff, flC0]
    · simpa using tendsto_const_nhds.add ((hb0_lim.pow 2).mul hrp16_lim)
    · simpa using (hb0_lim.mul hb1_lim).mul hrp6_lim
    · exact hb0_lim
    · simpa using (hb0_lim.mul hb1_lim).mul hrp6_lim
    · simpa using tendsto_const_nhds.add ((hb1_lim.pow 2).mul hrp6_lim)
    · exact hb1_lim
    · exact hb0_lim
    · exact hb1_lim
    · exact tendsto_const_nhds
  hc₀_diag_pos _ _ i := by
    fin_cases i <;> dsimp [flC0] <;> norm_num
  hboundary_collar seq x_lim q hseq h0 hsp hx :=
    global_chart_hboundary_collar flShearChart4 rfl (fun _ hy => hy.1.1) seq x_lim q hseq h0 hsp hx

lemma isGlobalFournodavlosLuk_flVacuumCollar :
    IsGlobalFournodavlosLukSpacetime4 flVacuumCollar where
  hsource_univ := rfl
  hU_univ := rfl
  huniform_coercive := by
    refine ⟨1 / 7, by norm_num, 1 / 2, by norm_num, ?_, ?_⟩
    · intro _
      dsimp [flVacuumCollar, flKasnerExp]
      norm_num
    · intro t ht x ξ
      have ht_pos : 0 < t := ht.1
      have ht_le1 : t ≤ 1 := ht.2.le
      have hrp16 : Real.rpow t (16 / 7 : ℝ) * Real.rpow t (-4 / 7 : ℝ) =
          Real.rpow t (12 / 7 : ℝ) := by
        rw [rpow_add_pos ht_pos]; norm_num
      have hrp6 : Real.rpow t (6 / 7 : ℝ) * Real.rpow t (6 / 7 : ℝ) =
          Real.rpow t (12 / 7 : ℝ) := by
        rw [rpow_add_pos ht_pos]; norm_num
      let r0 := Real.rpow t (-4 / 7 : ℝ)
      let r1 := Real.rpow t (6 / 7 : ℝ)
      let r2 := Real.rpow t (12 / 7 : ℝ)
      have hr0_nn : 0 ≤ r0 := Real.rpow_nonneg ht_pos.le _
      have hr1_nn : 0 ≤ r1 := Real.rpow_nonneg ht_pos.le _
      have hr2_nn : 0 ≤ r2 := Real.rpow_nonneg ht_pos.le _
      have hr2_le_r0 : r2 ≤ r0 :=
        Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 (by norm_num)
      have hr2_le_r1 : r2 ≤ r1 :=
        Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 (by norm_num)
      have hquad : ∑ i : Fin 3, ∑ j : Fin 3,
          flVacuumCollar.a_coeff t x i j *
            Real.rpow t (2 * flVacuumCollar.p_kasner (max i j) x) * ξ i * ξ j =
          r0 * (ξ 0) ^ 2 + r1 * (ξ 1) ^ 2 + r2 * (ξ 2 + flBeta0 x * ξ 0 + flBeta1 x * ξ 1) ^ 2 := by
        simp only [Fin.sum_univ_three]
        dsimp [flVacuumCollar, flACoeff, flKasnerExp, max_def]
        rw [show (2 * (-2 / 7 : ℝ)) = (-4 / 7 : ℝ) by norm_num,
          show (2 * (3 / 7 : ℝ)) = (6 / 7 : ℝ) by norm_num,
          show (2 * (6 / 7 : ℝ)) = (12 / 7 : ℝ) by norm_num]
        dsimp only [r0, r1, r2]
        linear_combination (flBeta0 x) ^ 2 * (ξ 0) ^ 2 * hrp16 +
          2 * flBeta0 x * flBeta1 x * (ξ 0) * (ξ 1) * hrp6 +
          (flBeta1 x) ^ 2 * (ξ 1) ^ 2 * hrp6
      have hlhs : (1 / 2 : ℝ) *
          (∑ i : Fin 3, Real.rpow t (2 * flVacuumCollar.p_kasner i x) * (ξ i) ^ 2) =
          (1 / 2 : ℝ) * (r0 * (ξ 0) ^ 2 + r1 * (ξ 1) ^ 2 + r2 * (ξ 2) ^ 2) := by
        simp only [Fin.sum_univ_three]
        dsimp [flVacuumCollar, flKasnerExp]
        rw [show (2 * (-2 / 7 : ℝ)) = (-4 / 7 : ℝ) by norm_num,
          show (2 * (3 / 7 : ℝ)) = (6 / 7 : ℝ) by norm_num,
          show (2 * (6 / 7 : ℝ)) = (12 / 7 : ℝ) by norm_num]
        rfl
      rw [hquad, hlhs]
      let u := flBeta0 x * ξ 0 + flBeta1 x * ξ 1
      have hsq_u : (1 / 2 : ℝ) * (ξ 2) ^ 2 - u ^ 2 ≤ (ξ 2 + u) ^ 2 := by
        nlinarith [sq_nonneg (ξ 2 + 2 * u)]
      have hb0_sq : (flBeta0 x) ^ 2 ≤ 1 / 16 := by
        have h := abs_flBeta0_le x
        rw [← sq_abs]
        nlinarith [abs_nonneg (flBeta0 x)]
      have hb1_sq : (flBeta1 x) ^ 2 ≤ 1 / 16 := by
        have h := abs_flBeta1_le x
        rw [← sq_abs]
        nlinarith [abs_nonneg (flBeta1 x)]
      have hu_bound : u ^ 2 ≤ (1 / 8 : ℝ) * (ξ 0) ^ 2 + (1 / 8 : ℝ) * (ξ 1) ^ 2 := by
        have h2ab : u ^ 2 ≤ 2 * ((flBeta0 x) ^ 2 * (ξ 0) ^ 2 + (flBeta1 x) ^ 2 * (ξ 1) ^ 2) := by
          dsimp [u]
          nlinarith [sq_nonneg (flBeta0 x * ξ 0 - flBeta1 x * ξ 1)]
        nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      have hr2_u : r2 * u ^ 2 ≤ (1 / 8 : ℝ) * r0 * (ξ 0) ^ 2 + (1 / 8 : ℝ) * r1 * (ξ 1) ^ 2 := by
        calc r2 * u ^ 2
            ≤ r2 * ((1 / 8 : ℝ) * (ξ 0) ^ 2 + (1 / 8 : ℝ) * (ξ 1) ^ 2) :=
              mul_le_mul_of_nonneg_left hu_bound hr2_nn
          _ = (1 / 8 : ℝ) * (r2 * (ξ 0) ^ 2) + (1 / 8 : ℝ) * (r2 * (ξ 1) ^ 2) := by ring
          _ ≤ (1 / 8 : ℝ) * (r0 * (ξ 0) ^ 2) + (1 / 8 : ℝ) * (r1 * (ξ 1) ^ 2) := by
              have h0 : r2 * (ξ 0) ^ 2 ≤ r0 * (ξ 0) ^ 2 :=
                mul_le_mul_of_nonneg_right hr2_le_r0 (sq_nonneg _)
              have h1 : r2 * (ξ 1) ^ 2 ≤ r1 * (ξ 1) ^ 2 :=
                mul_le_mul_of_nonneg_right hr2_le_r1 (sq_nonneg _)
              linarith
          _ = (1 / 8 : ℝ) * r0 * (ξ 0) ^ 2 + (1 / 8 : ℝ) * r1 * (ξ 1) ^ 2 := by ring
      have hr2_xi2 : r2 * ((1 / 2 : ℝ) * (ξ 2) ^ 2 - u ^ 2) ≤ r2 * (ξ 2 + u) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_u hr2_nn
      nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]

/-- **Part 4(b) of the Headline Theorem (`exists_fournodavlosLuk_vacuum_witness`):**
Connected, non-compact smooth 4D pure Einstein vacuum witness inhabiting
`IsGlobalFournodavlosLukSpacetime4` with simultaneously nonzero off-diagonal limits
`c₀(x)_{0,2} ≠ 0 ∧ c₀(x)_{1,2} ≠ 0` and global future `C⁰`-inextendibility. -/
theorem exists_fournodavlosLuk_vacuum_witness :
    ∃ (M_FL : Type) (ts : TopologicalSpace M_FL),
      letI : TopologicalSpace M_FL := ts
      ∃ (_ : T2Space M_FL) (_ : ConnectedSpace M_FL) (_ : NoncompactSpace M_FL)
        (cs : ChartedSpace Vec4 M_FL),
        letI : ChartedSpace Vec4 M_FL := cs
        ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M_FL)
          (g_FL : LorentzianMetric 𝓘(ℝ, Vec4) M_FL) (T_FL : TimeOrientation g_FL)
          (F : FournodavlosLukCollar4 g_FL),
          g_FL.IsVacuum ∧
          IsGlobalFournodavlosLukSpacetime4 F ∧
          (∀ y ∈ F.chart.target,
            let q := F.chart.symm y
            g_FL.form q (T_FL.field q) (-AtlasChart.field F.chart (basisVec4 0) q) < 0) ∧
          (∃ x : Vec3, F.c₀ x 0 2 ≠ 0 ∧ F.c₀ x 1 2 ≠ 0) ∧
          ¬ IsFutureC0Extendible4 g_FL T_FL := by
  have hT_orient : ∀ y ∈ flVacuumCollar.chart.target,
      let q := flVacuumCollar.chart.symm y
      kasnerDiagData.metric.form q (kasnerDiagData.timeOrient.field q)
        (-AtlasChart.field flVacuumCollar.chart (basisVec4 0) q) < 0 := by
    intro y _hy
    let q := flVacuumCollar.chart.symm y
    let u_vec : Vec4 := -basisVec4 0
    let w_vec : Vec4 := AtlasChart.field flShearChart4 (basisVec4 0) q
    have hw : w_vec = (dsigmaCollar 1 (q 0))⁻¹ • basisVec4 0 := flShearChart4_field_zero q
    change kasnerDiagData.formAt q u_vec (-w_vec) < 0
    rw [kasnerDiagData.formAt_eval, hw]
    simp only [u_vec, Fin.sum_univ_four, Fin.isValue, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, basisVec4_apply, ↓reduceIte, Fin.reduceEq, mul_zero, mul_one]
    have h1 : kasnerDiagData.modelScale 0 q < 0 := kasnerDiagData.modelScale_zero_neg q
    have h2 : 0 < (dsigmaCollar 1 (q 0))⁻¹ := inv_pos.mpr (dsigmaCollar_pos zero_lt_one (q 0))
    nlinarith [mul_neg_of_neg_of_pos h1 h2]
  have hoff : ∃ x : Vec3, flVacuumCollar.c₀ x 0 2 ≠ 0 ∧ flVacuumCollar.c₀ x 1 2 ≠ 0 := by
    let x₀ : Vec3 := WithLp.toLp 2 ![Real.pi / 4, Real.pi / 4, 0]
    refine ⟨x₀, ?_, ?_⟩
    · dsimp [flVacuumCollar, flC0, flBeta0, x₀]
      rw [Real.cos_pi_div_four]
      exact ne_of_gt (by positivity)
    · dsimp [flVacuumCollar, flC0, flBeta1, x₀]
      rw [Real.sin_pi_div_four]
      have hpos : 0 < (1 / 4 : ℝ) * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) := by positivity
      exact ne_of_lt (by linarith)
  have hno_ext : ¬ IsFutureC0Extendible4 kasnerDiagData.metric kasnerDiagData.timeOrient :=
    ((fournodavlosLuk_c0_inextendibility kasnerDiagData.metric flVacuumCollar).1
      kasnerDiagData.timeOrient hT_orient).2 isGlobalFournodavlosLuk_flVacuumCollar
  exact ⟨Vec4, inferInstance, inferInstance, inferInstance, noncompactSpace_vec4,
    inferInstance, inferInstance, kasnerDiagData.metric, kasnerDiagData.timeOrient,
    flVacuumCollar, kasnerDiagData_isVacuum, isGlobalFournodavlosLuk_flVacuumCollar,
    hT_orient, hoff, hno_ext⟩

/-! ### 2. Inhomogeneous Polarized Gowdy 4D Pure Vacuum Witness (Part 4(a)) -/

private lemma ricciVal_conformal_r0 (E : DiagCollarData4)
    (hf2 : E.f 2 = E.f 0) (hdft2 : E.df_τ 2 = E.df_τ 0) (hdfth2 : E.df_θ 2 = E.df_θ 0)
    (hd2ftt2 : E.d2f_ττ 2 = E.d2f_ττ 0) (hd2ftth2 : E.d2f_τθ 2 = E.d2f_τθ 0)
    (hd2fthth2 : E.d2f_θθ 2 = E.d2f_θθ 0)
    {τ θ : ℝ}
    (h00 : E.d2f_θθ 0 τ θ - E.d2f_ττ 0 τ θ - E.d2f_ττ 1 τ θ - E.d2f_ττ 3 τ θ +
      E.df_τ 0 τ θ * E.df_τ 1 τ θ + E.df_τ 0 τ θ * E.df_τ 3 τ θ -
      (E.df_τ 1 τ θ) ^ 2 - (E.df_τ 3 τ θ) ^ 2 +
      E.df_θ 0 τ θ * E.df_θ 1 τ θ + E.df_θ 0 τ θ * E.df_θ 3 τ θ = 0)
    (h02 : -E.d2f_τθ 1 τ θ - E.d2f_τθ 3 τ θ +
      E.df_τ 0 τ θ * E.df_θ 1 τ θ + E.df_τ 0 τ θ * E.df_θ 3 τ θ +
      E.df_τ 1 τ θ * E.df_θ 0 τ θ - E.df_τ 1 τ θ * E.df_θ 1 τ θ +
      E.df_τ 3 τ θ * E.df_θ 0 τ θ - E.df_τ 3 τ θ * E.df_θ 3 τ θ = 0)
    (i : Fin 4) : E.ricciVal τ θ f4_0 i = 0 := by
  rw [ricciVal_expand_mk]
  rcases fin4_mk_cases i with rfl | rfl | rfl | rfl <;>
    dsimp only [DiagCollarData4.christoffelVal, DiagCollarData4.dChristoffelVal] <;>
    rw [hf2, hdft2, hdfth2, hd2ftt2, hd2ftth2, hd2fthth2] <;>
    simp only [sub_self, Real.exp_zero, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_sub, one_mul]
  · linear_combination h00
  · linear_combination h02

private lemma ricciVal_conformal_r1 (E : DiagCollarData4)
    (hf2 : E.f 2 = E.f 0) (hdft2 : E.df_τ 2 = E.df_τ 0) (hdfth2 : E.df_θ 2 = E.df_θ 0)
    (hd2ftt2 : E.d2f_ττ 2 = E.d2f_ττ 0) (hd2ftth2 : E.d2f_τθ 2 = E.d2f_τθ 0)
    (hd2fthth2 : E.d2f_θθ 2 = E.d2f_θθ 0)
    {τ θ : ℝ}
    (h11 : E.d2f_θθ 1 τ θ - E.d2f_ττ 1 τ θ -
      (E.df_τ 1 τ θ) ^ 2 - E.df_τ 1 τ θ * E.df_τ 3 τ θ +
      (E.df_θ 1 τ θ) ^ 2 + E.df_θ 1 τ θ * E.df_θ 3 τ θ = 0)
    (i : Fin 4) : E.ricciVal τ θ f4_1 i = 0 := by
  rw [ricciVal_expand_mk]
  rcases fin4_mk_cases i with rfl | rfl | rfl | rfl <;>
    dsimp only [DiagCollarData4.christoffelVal, DiagCollarData4.dChristoffelVal] <;>
    rw [hf2, hdft2, hdfth2, hd2ftt2, hd2ftth2, hd2fthth2] <;>
    simp only [sub_self, Real.exp_zero, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_sub, one_mul]
  linear_combination -Real.exp (2 * E.f 1 τ θ - 2 * E.f 0 τ θ) * h11

private lemma ricciVal_conformal_r2 (E : DiagCollarData4)
    (hf2 : E.f 2 = E.f 0) (hdft2 : E.df_τ 2 = E.df_τ 0) (hdfth2 : E.df_θ 2 = E.df_θ 0)
    (hd2ftt2 : E.d2f_ττ 2 = E.d2f_ττ 0) (hd2ftth2 : E.d2f_τθ 2 = E.d2f_τθ 0)
    (hd2fthth2 : E.d2f_θθ 2 = E.d2f_θθ 0)
    {τ θ : ℝ}
    (h02 : -E.d2f_τθ 1 τ θ - E.d2f_τθ 3 τ θ +
      E.df_τ 0 τ θ * E.df_θ 1 τ θ + E.df_τ 0 τ θ * E.df_θ 3 τ θ +
      E.df_τ 1 τ θ * E.df_θ 0 τ θ - E.df_τ 1 τ θ * E.df_θ 1 τ θ +
      E.df_τ 3 τ θ * E.df_θ 0 τ θ - E.df_τ 3 τ θ * E.df_θ 3 τ θ = 0)
    (h22 : -E.d2f_θθ 0 τ θ - E.d2f_θθ 1 τ θ - E.d2f_θθ 3 τ θ + E.d2f_ττ 0 τ θ +
      E.df_τ 0 τ θ * E.df_τ 1 τ θ + E.df_τ 0 τ θ * E.df_τ 3 τ θ +
      E.df_θ 0 τ θ * E.df_θ 1 τ θ + E.df_θ 0 τ θ * E.df_θ 3 τ θ -
      (E.df_θ 1 τ θ) ^ 2 - (E.df_θ 3 τ θ) ^ 2 = 0)
    (i : Fin 4) : E.ricciVal τ θ f4_2 i = 0 := by
  rw [ricciVal_expand_mk]
  rcases fin4_mk_cases i with rfl | rfl | rfl | rfl <;>
    dsimp only [DiagCollarData4.christoffelVal, DiagCollarData4.dChristoffelVal] <;>
    rw [hf2, hdft2, hdfth2, hd2ftt2, hd2ftth2, hd2fthth2] <;>
    simp only [sub_self, Real.exp_zero, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_sub, one_mul]
  · linear_combination h02
  · linear_combination h22

private lemma ricciVal_conformal_r3 (E : DiagCollarData4)
    (hf2 : E.f 2 = E.f 0) (hdft2 : E.df_τ 2 = E.df_τ 0) (hdfth2 : E.df_θ 2 = E.df_θ 0)
    (hd2ftt2 : E.d2f_ττ 2 = E.d2f_ττ 0) (hd2ftth2 : E.d2f_τθ 2 = E.d2f_τθ 0)
    (hd2fthth2 : E.d2f_θθ 2 = E.d2f_θθ 0)
    {τ θ : ℝ}
    (h33 : E.d2f_θθ 3 τ θ - E.d2f_ττ 3 τ θ -
      E.df_τ 1 τ θ * E.df_τ 3 τ θ - (E.df_τ 3 τ θ) ^ 2 +
      E.df_θ 1 τ θ * E.df_θ 3 τ θ + (E.df_θ 3 τ θ) ^ 2 = 0)
    (i : Fin 4) : E.ricciVal τ θ f4_3 i = 0 := by
  rw [ricciVal_expand_mk]
  rcases fin4_mk_cases i with rfl | rfl | rfl | rfl <;>
    dsimp only [DiagCollarData4.christoffelVal, DiagCollarData4.dChristoffelVal] <;>
    rw [hf2, hdft2, hdfth2, hd2ftt2, hd2ftth2, hd2fthth2] <;>
    simp only [sub_self, Real.exp_zero, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_sub, one_mul]
  linear_combination -Real.exp (2 * E.f 3 τ θ - 2 * E.f 0 τ θ) * h33

/-- Abstract pure Einstein vacuum criterion for conformal-gauge `(τ, θ)`-diagonal collar metrics
(`f₂ = f₀` with matching derivatives): reduces `E.metric.IsVacuum` to five exponential-free
polynomial PDEs in the first and second derivatives of `(f₀, f₁, f₃)`. -/
theorem isVacuum_of_conformal_diag (E : DiagCollarData4)
    (hf2 : E.f 2 = E.f 0) (hdft2 : E.df_τ 2 = E.df_τ 0) (hdfth2 : E.df_θ 2 = E.df_θ 0)
    (hd2ftt2 : E.d2f_ττ 2 = E.d2f_ττ 0) (hd2ftth2 : E.d2f_τθ 2 = E.d2f_τθ 0)
    (hd2fthth2 : E.d2f_θθ 2 = E.d2f_θθ 0)
    (h00 : ∀ τ ∈ Set.Ioo 0 E.T₀, ∀ θ : ℝ,
      E.d2f_θθ 0 τ θ - E.d2f_ττ 0 τ θ - E.d2f_ττ 1 τ θ - E.d2f_ττ 3 τ θ +
        E.df_τ 0 τ θ * E.df_τ 1 τ θ + E.df_τ 0 τ θ * E.df_τ 3 τ θ -
        (E.df_τ 1 τ θ) ^ 2 - (E.df_τ 3 τ θ) ^ 2 +
        E.df_θ 0 τ θ * E.df_θ 1 τ θ + E.df_θ 0 τ θ * E.df_θ 3 τ θ = 0)
    (h02 : ∀ τ ∈ Set.Ioo 0 E.T₀, ∀ θ : ℝ,
      -E.d2f_τθ 1 τ θ - E.d2f_τθ 3 τ θ +
        E.df_τ 0 τ θ * E.df_θ 1 τ θ + E.df_τ 0 τ θ * E.df_θ 3 τ θ +
        E.df_τ 1 τ θ * E.df_θ 0 τ θ - E.df_τ 1 τ θ * E.df_θ 1 τ θ +
        E.df_τ 3 τ θ * E.df_θ 0 τ θ - E.df_τ 3 τ θ * E.df_θ 3 τ θ = 0)
    (h22 : ∀ τ ∈ Set.Ioo 0 E.T₀, ∀ θ : ℝ,
      -E.d2f_θθ 0 τ θ - E.d2f_θθ 1 τ θ - E.d2f_θθ 3 τ θ + E.d2f_ττ 0 τ θ +
        E.df_τ 0 τ θ * E.df_τ 1 τ θ + E.df_τ 0 τ θ * E.df_τ 3 τ θ +
        E.df_θ 0 τ θ * E.df_θ 1 τ θ + E.df_θ 0 τ θ * E.df_θ 3 τ θ -
        (E.df_θ 1 τ θ) ^ 2 - (E.df_θ 3 τ θ) ^ 2 = 0)
    (h11 : ∀ τ ∈ Set.Ioo 0 E.T₀, ∀ θ : ℝ,
      E.d2f_θθ 1 τ θ - E.d2f_ττ 1 τ θ -
        (E.df_τ 1 τ θ) ^ 2 - E.df_τ 1 τ θ * E.df_τ 3 τ θ +
        (E.df_θ 1 τ θ) ^ 2 + E.df_θ 1 τ θ * E.df_θ 3 τ θ = 0)
    (h33 : ∀ τ ∈ Set.Ioo 0 E.T₀, ∀ θ : ℝ,
      E.d2f_θθ 3 τ θ - E.d2f_ττ 3 τ θ -
        E.df_τ 1 τ θ * E.df_τ 3 τ θ - (E.df_τ 3 τ θ) ^ 2 +
        E.df_θ 1 τ θ * E.df_θ 3 τ θ + (E.df_θ 3 τ θ) ^ 2 = 0) :
    E.metric.IsVacuum := by
  apply E.isVacuum_of_ricciVal_zero
  intro τ hτ θ i j
  rcases fin4_mk_cases j with rfl | rfl | rfl | rfl
  · exact ricciVal_conformal_r0 E hf2 hdft2 hdfth2 hd2ftt2 hd2ftth2 hd2fthth2
      (h00 τ hτ θ) (h02 τ hτ θ) i
  · exact ricciVal_conformal_r1 E hf2 hdft2 hdfth2 hd2ftt2 hd2ftth2 hd2fthth2
      (h11 τ hτ θ) i
  · exact ricciVal_conformal_r2 E hf2 hdft2 hdfth2 hd2ftt2 hd2ftth2 hd2fthth2
      (h02 τ hτ θ) (h22 τ hτ θ) i
  · exact ricciVal_conformal_r3 E hf2 hdft2 hdfth2 hd2ftt2 hd2ftth2 hd2fthth2
      (h33 τ hτ θ) i

private lemma bivectorSum_skew_expand (E : DiagCollarData4) (τ θ : ℝ)
    (B : Matrix (Fin 4) (Fin 4) ℝ) (hskew : ∀ c d : Fin 4, B d c = -B c d) (a b : Fin 4) :
    (∑ c : Fin 4, ∑ d : Fin 4, E.loweredRiemannVal τ θ a b c d * B c d) =
      (E.loweredRiemannVal τ θ a b f4_0 f4_1 - E.loweredRiemannVal τ θ a b f4_1 f4_0) *
        B f4_0 f4_1 +
      (E.loweredRiemannVal τ θ a b f4_0 f4_2 - E.loweredRiemannVal τ θ a b f4_2 f4_0) *
        B f4_0 f4_2 +
      (E.loweredRiemannVal τ θ a b f4_0 f4_3 - E.loweredRiemannVal τ θ a b f4_3 f4_0) *
        B f4_0 f4_3 +
      (E.loweredRiemannVal τ θ a b f4_1 f4_2 - E.loweredRiemannVal τ θ a b f4_2 f4_1) *
        B f4_1 f4_2 +
      (E.loweredRiemannVal τ θ a b f4_1 f4_3 - E.loweredRiemannVal τ θ a b f4_3 f4_1) *
        B f4_1 f4_3 +
      (E.loweredRiemannVal τ θ a b f4_2 f4_3 - E.loweredRiemannVal τ θ a b f4_3 f4_2) *
        B f4_2 f4_3 := by
  have h00 : B f4_0 f4_0 = 0 := by linarith [hskew f4_0 f4_0]
  have h11 : B f4_1 f4_1 = 0 := by linarith [hskew f4_1 f4_1]
  have h22 : B f4_2 f4_2 = 0 := by linarith [hskew f4_2 f4_2]
  have h33 : B f4_3 f4_3 = 0 := by linarith [hskew f4_3 f4_3]
  rw [sum_fin4_mk, sum_fin4_mk, sum_fin4_mk, sum_fin4_mk, sum_fin4_mk]
  rw [h00, h11, h22, h33,
    hskew f4_0 f4_1, hskew f4_0 f4_2, hskew f4_0 f4_3,
    hskew f4_1 f4_2, hskew f4_1 f4_3, hskew f4_2 f4_3]
  ring

private lemma loweredRiemannVal_expand_mk (E : DiagCollarData4) (τ θ : ℝ) (a b c d : Fin 4) :
    E.loweredRiemannVal τ θ a b c d =
      lorSign4 d * Real.exp (2 * E.f d τ θ) *
        (E.dChristoffelVal τ θ a d b c - E.dChristoffelVal τ θ b d a c +
          ((E.christoffelVal τ θ f4_0 b c * E.christoffelVal τ θ d a f4_0 -
            E.christoffelVal τ θ f4_0 a c * E.christoffelVal τ θ d b f4_0) +
           (E.christoffelVal τ θ f4_1 b c * E.christoffelVal τ θ d a f4_1 -
            E.christoffelVal τ θ f4_1 a c * E.christoffelVal τ θ d b f4_1) +
           (E.christoffelVal τ θ f4_2 b c * E.christoffelVal τ θ d a f4_2 -
            E.christoffelVal τ θ f4_2 a c * E.christoffelVal τ θ d b f4_2) +
           (E.christoffelVal τ θ f4_3 b c * E.christoffelVal τ θ d a f4_3 -
            E.christoffelVal τ θ f4_3 a c * E.christoffelVal τ θ d b f4_3))) := by
  unfold DiagCollarData4.loweredRiemannVal DiagCollarData4.riemannUpVal
  rw [sum_fin4_mk]

private lemma lorSign4_f4_0 : lorSign4 f4_0 = -1 := rfl
private lemma lorSign4_f4_1 : lorSign4 f4_1 = 1 := rfl
private lemma lorSign4_f4_2 : lorSign4 f4_2 = 1 := rfl
private lemma lorSign4_f4_3 : lorSign4 f4_3 = 1 := rfl

private lemma gowdy_point_eq02_13 (E : DiagCollarData4) {τ θ : ℝ}
    (B : Matrix (Fin 4) (Fin 4) ℝ) (hskew : ∀ c d : Fin 4, B d c = -B c d)
    (hf2 : E.f 2 = E.f 0)
    (hth : ∀ μ : Fin 4, E.df_θ μ τ θ = 0)
    (hthth : ∀ μ : Fin 4, E.d2f_θθ μ τ θ = 0)
    (ht0 : E.df_τ 0 τ θ = 65 / 64) (ht1 : E.df_τ 1 τ θ = -5 / 8)
    (ht2 : E.df_τ 2 τ θ = 65 / 64) (ht3 : E.df_τ 3 τ θ = 13 / 8)
    (htt2 : E.d2f_ττ 2 τ θ = -65 / 64)
    (hk02 : ∑ c : Fin 4, ∑ d : Fin 4, E.loweredRiemannVal τ θ f4_0 f4_2 c d * B c d = 0)
    (hk13 : ∑ c : Fin 4, ∑ d : Fin 4, E.loweredRiemannVal τ θ f4_1 f4_3 c d * B c d = 0) :
    B f4_0 f4_2 = 0 ∧ B f4_1 f4_3 = 0 := by
  have hea_pos : 0 < Real.exp (2 * E.f 0 τ θ) := Real.exp_pos _
  have hea_ne : Real.exp (2 * E.f 0 τ θ) ≠ 0 := hea_pos.ne'
  have he1_ne : Real.exp (2 * E.f 1 τ θ) ≠ 0 := (Real.exp_pos _).ne'
  have he3_ne : Real.exp (2 * E.f 3 τ θ) ≠ 0 := (Real.exp_pos _).ne'
  have hf2_eq : E.f f4_2 τ θ = E.f 0 τ θ := congrFun (congrFun hf2 τ) θ
  have hf0_eq : E.f f4_0 τ θ = E.f 0 τ θ := rfl
  have hf1_eq : E.f f4_1 τ θ = E.f 1 τ θ := rfl
  have hf3_eq : E.f f4_3 τ θ = E.f 3 τ θ := rfl
  rw [bivectorSum_skew_expand E τ θ B hskew] at hk02 hk13
  simp only [loweredRiemannVal_expand_mk] at hk02 hk13
  dsimp only [DiagCollarData4.christoffelVal, DiagCollarData4.dChristoffelVal] at hk02 hk13
  simp_rw [lorSign4_f4_0, lorSign4_f4_1, lorSign4_f4_2, lorSign4_f4_3,
    hf0_eq, hf1_eq, hf2_eq, hf3_eq, hf2, hth, hthth] at hk02 hk13
  (try rw [ht0] at hk02); (try rw [ht1] at hk02); (try rw [ht2] at hk02)
  (try rw [ht3] at hk02); (try rw [htt2] at hk02)
  (try rw [ht1] at hk13); (try rw [ht3] at hk13)
  simp only [Real.exp_sub] at hk02 hk13
  constructor
  · have hmul : Real.exp (2 * E.f 0 τ θ) * B f4_0 f4_2 = 0 := by
      field_simp [hea_ne, he1_ne, he3_ne] at hk02
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hea_ne
  · have hmul : (Real.exp (2 * E.f 1 τ θ) * Real.exp (2 * E.f 3 τ θ)) * B f4_1 f4_3 = 0 := by
      field_simp [hea_ne, he1_ne, he3_ne] at hk13
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero he1_ne he3_ne)

private lemma gowdy_point_eq01_12 (E : DiagCollarData4) {τ θ : ℝ}
    (B : Matrix (Fin 4) (Fin 4) ℝ) (hskew : ∀ c d : Fin 4, B d c = -B c d)
    (hf2 : E.f 2 = E.f 0)
    (hth : ∀ μ : Fin 4, E.df_θ μ τ θ = 0)
    (hthth : ∀ μ : Fin 4, E.d2f_θθ μ τ θ = 0)
    (ht0 : E.df_τ 0 τ θ = 65 / 64) (ht1 : E.df_τ 1 τ θ = -5 / 8)
    (ht2 : E.df_τ 2 τ θ = 65 / 64) (ht3 : E.df_τ 3 τ θ = 13 / 8)
    (htt1 : E.d2f_ττ 1 τ θ = 5 / 8) (htth1 : E.d2f_τθ 1 τ θ = -1 / 2)
    (hk01 : ∑ c : Fin 4, ∑ d : Fin 4, E.loweredRiemannVal τ θ f4_0 f4_1 c d * B c d = 0)
    (hk12 : ∑ c : Fin 4, ∑ d : Fin 4, E.loweredRiemannVal τ θ f4_1 f4_2 c d * B c d = 0) :
    B f4_0 f4_1 = 0 ∧ B f4_1 f4_2 = 0 := by
  have hea_ne : Real.exp (2 * E.f 0 τ θ) ≠ 0 := (Real.exp_pos _).ne'
  have he1_ne : Real.exp (2 * E.f 1 τ θ) ≠ 0 := (Real.exp_pos _).ne'
  have he3_ne : Real.exp (2 * E.f 3 τ θ) ≠ 0 := (Real.exp_pos _).ne'
  have hf2_eq : E.f f4_2 τ θ = E.f 0 τ θ := congrFun (congrFun hf2 τ) θ
  have hf0_eq : E.f f4_0 τ θ = E.f 0 τ θ := rfl
  have hf1_eq : E.f f4_1 τ θ = E.f 1 τ θ := rfl
  have hf3_eq : E.f f4_3 τ θ = E.f 3 τ θ := rfl
  rw [bivectorSum_skew_expand E τ θ B hskew] at hk01 hk12
  simp only [loweredRiemannVal_expand_mk] at hk01 hk12
  dsimp only [DiagCollarData4.christoffelVal, DiagCollarData4.dChristoffelVal] at hk01 hk12
  simp_rw [lorSign4_f4_0, lorSign4_f4_1, lorSign4_f4_2, lorSign4_f4_3,
    hf0_eq, hf1_eq, hf2_eq, hf3_eq, hf2, hth, hthth] at hk01 hk12
  (try rw [ht0] at hk01); (try rw [ht1] at hk01); (try rw [ht2] at hk01)
  (try rw [ht3] at hk01); (try rw [htt1] at hk01); (try rw [htth1] at hk01)
  (try rw [ht1] at hk12); (try rw [ht2] at hk12); (try rw [htth1] at hk12)
  simp only [Real.exp_sub] at hk01 hk12
  have hlin01 : 845 * B f4_0 f4_1 + 256 * B f4_1 f4_2 = 0 := by
    have hmul : (Real.exp (2 * E.f 0 τ θ) * Real.exp (2 * E.f 1 τ θ)) *
        (845 * B f4_0 f4_1 + 256 * B f4_1 f4_2) = 0 := by
      field_simp [hea_ne, he1_ne, he3_ne] at hk01
      linear_combination (1 / 32 : ℝ) * hk01
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hea_ne he1_ne)
  have hlin12 : 256 * B f4_0 f4_1 + 325 * B f4_1 f4_2 = 0 := by
    have hmul : (Real.exp (2 * E.f 0 τ θ) * Real.exp (2 * E.f 1 τ θ)) *
        (256 * B f4_0 f4_1 + 325 * B f4_1 f4_2) = 0 := by
      field_simp [hea_ne, he1_ne, he3_ne] at hk12
      linear_combination (1 / 4 : ℝ) * hk12
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hea_ne he1_ne)
  exact ⟨by linarith, by linarith⟩

private lemma gowdy_point_eq03_23 (E : DiagCollarData4) {τ θ : ℝ}
    (B : Matrix (Fin 4) (Fin 4) ℝ) (hskew : ∀ c d : Fin 4, B d c = -B c d)
    (hf2 : E.f 2 = E.f 0)
    (hth : ∀ μ : Fin 4, E.df_θ μ τ θ = 0)
    (hthth : ∀ μ : Fin 4, E.d2f_θθ μ τ θ = 0)
    (ht0 : E.df_τ 0 τ θ = 65 / 64) (ht1 : E.df_τ 1 τ θ = -5 / 8)
    (ht2 : E.df_τ 2 τ θ = 65 / 64) (ht3 : E.df_τ 3 τ θ = 13 / 8)
    (htt3 : E.d2f_ττ 3 τ θ = -13 / 8) (htth3 : E.d2f_τθ 3 τ θ = 1 / 2)
    (hk03 : ∑ c : Fin 4, ∑ d : Fin 4, E.loweredRiemannVal τ θ f4_0 f4_3 c d * B c d = 0)
    (hk23 : ∑ c : Fin 4, ∑ d : Fin 4, E.loweredRiemannVal τ θ f4_2 f4_3 c d * B c d = 0) :
    B f4_0 f4_3 = 0 ∧ B f4_2 f4_3 = 0 := by
  have hea_ne : Real.exp (2 * E.f 0 τ θ) ≠ 0 := (Real.exp_pos _).ne'
  have he1_ne : Real.exp (2 * E.f 1 τ θ) ≠ 0 := (Real.exp_pos _).ne'
  have he3_ne : Real.exp (2 * E.f 3 τ θ) ≠ 0 := (Real.exp_pos _).ne'
  have hf2_eq : E.f f4_2 τ θ = E.f 0 τ θ := congrFun (congrFun hf2 τ) θ
  have hf0_eq : E.f f4_0 τ θ = E.f 0 τ θ := rfl
  have hf1_eq : E.f f4_1 τ θ = E.f 1 τ θ := rfl
  have hf3_eq : E.f f4_3 τ θ = E.f 3 τ θ := rfl
  rw [bivectorSum_skew_expand E τ θ B hskew] at hk03 hk23
  simp only [loweredRiemannVal_expand_mk] at hk03 hk23
  dsimp only [DiagCollarData4.christoffelVal, DiagCollarData4.dChristoffelVal] at hk03 hk23
  simp_rw [lorSign4_f4_0, lorSign4_f4_1, lorSign4_f4_2, lorSign4_f4_3,
    hf0_eq, hf1_eq, hf2_eq, hf3_eq, hf2, hth, hthth] at hk03 hk23
  (try rw [ht0] at hk03); (try rw [ht1] at hk03); (try rw [ht2] at hk03)
  (try rw [ht3] at hk03); (try rw [htt3] at hk03); (try rw [htth3] at hk03)
  (try rw [ht2] at hk23); (try rw [ht3] at hk23); (try rw [htth3] at hk23)
  simp only [Real.exp_sub] at hk03 hk23
  have hlin03 : 325 * B f4_0 f4_3 - 256 * B f4_2 f4_3 = 0 := by
    have hmul : (Real.exp (2 * E.f 0 τ θ) * Real.exp (2 * E.f 3 τ θ)) *
        (325 * B f4_0 f4_3 - 256 * B f4_2 f4_3) = 0 := by
      field_simp [hea_ne, he1_ne, he3_ne] at hk03
      linear_combination (-1 / 32 : ℝ) * hk03
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hea_ne he3_ne)
  have hlin23 : 256 * B f4_0 f4_3 - 845 * B f4_2 f4_3 = 0 := by
    have hmul : (Real.exp (2 * E.f 0 τ θ) * Real.exp (2 * E.f 3 τ θ)) *
        (256 * B f4_0 f4_3 - 845 * B f4_2 f4_3) = 0 := by
      field_simp [hea_ne, he1_ne, he3_ne] at hk23
      linear_combination (1 / 4 : ℝ) * hk23
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hea_ne he3_ne)
  exact ⟨by linarith, by linarith⟩

/-- Pointwise holonomy criterion for conformal-gauge `E` when the first and second derivatives at
`y₀ ∈ E.chart.target` take the exact polarized Gowdy rational values at `(τ, θ) = (1, 1)`. -/
theorem hasNonspecialHolonomyAt4_of_gowdy_point (E : DiagCollarData4)
    {y₀ : Vec4} (hy₀ : y₀ ∈ E.chart.target)
    (hf2 : E.f 2 = E.f 0)
    (hdfth : ∀ μ : Fin 4, E.df_θ μ (y₀ 0) (y₀ 2) = 0)
    (hd2fthth : ∀ μ : Fin 4, E.d2f_θθ μ (y₀ 0) (y₀ 2) = 0)
    (hdft : E.df_τ 0 (y₀ 0) (y₀ 2) = 65 / 64 ∧ E.df_τ 1 (y₀ 0) (y₀ 2) = -5 / 8 ∧
      E.df_τ 2 (y₀ 0) (y₀ 2) = 65 / 64 ∧ E.df_τ 3 (y₀ 0) (y₀ 2) = 13 / 8)
    (hd2ftt : E.d2f_ττ 1 (y₀ 0) (y₀ 2) = 5 / 8 ∧ E.d2f_ττ 2 (y₀ 0) (y₀ 2) = -65 / 64 ∧
      E.d2f_ττ 3 (y₀ 0) (y₀ 2) = -13 / 8)
    (hd2ftth : E.d2f_τθ 1 (y₀ 0) (y₀ 2) = -1 / 2 ∧ E.d2f_τθ 3 (y₀ 0) (y₀ 2) = 1 / 2) :
    HasNonspecialHolonomyAt4 E.metric (E.chart.symm y₀) := by
  apply E.hasNonspecialHolonomyAt4_of_chart_ker_trivial hy₀
  intro B hskew hker
  rcases hdft with ⟨ht0, ht1, ht2, ht3⟩
  rcases hd2ftt with ⟨htt1, htt2, htt3⟩
  rcases hd2ftth with ⟨htth1, htth3⟩
  obtain ⟨hB02, hB13⟩ := gowdy_point_eq02_13 E B hskew hf2 hdfth hd2fthth
    ht0 ht1 ht2 ht3 htt2 (hker f4_0 f4_2) (hker f4_1 f4_3)
  obtain ⟨hB01, hB12⟩ := gowdy_point_eq01_12 E B hskew hf2 hdfth hd2fthth
    ht0 ht1 ht2 ht3 htt1 htth1 (hker f4_0 f4_1) (hker f4_1 f4_2)
  obtain ⟨hB03, hB23⟩ := gowdy_point_eq03_23 E B hskew hf2 hdfth hd2fthth
    ht0 ht1 ht2 ht3 htt3 htth3 (hker f4_0 f4_3) (hker f4_2 f4_3)
  ext c d
  change B c d = 0
  rcases fin4_mk_cases c with rfl | rfl | rfl | rfl <;>
    rcases fin4_mk_cases d with rfl | rfl | rfl | rfl
  · linarith [hskew f4_0 f4_0]
  · exact hB01
  · exact hB02
  · exact hB03
  · rw [hskew f4_0 f4_1, hB01, neg_zero]
  · linarith [hskew f4_1 f4_1]
  · exact hB12
  · exact hB13
  · rw [hskew f4_0 f4_2, hB02, neg_zero]
  · rw [hskew f4_1 f4_2, hB12, neg_zero]
  · linarith [hskew f4_2 f4_2]
  · exact hB23
  · rw [hskew f4_0 f4_3, hB03, neg_zero]
  · rw [hskew f4_1 f4_3, hB13, neg_zero]
  · rw [hskew f4_2 f4_3, hB23, neg_zero]
  · linarith [hskew f4_3 f4_3]

/-! ### 2B. Concrete Polarized Gowdy Inhomogeneous Vacuum Collar & Witness (Part 4(a)) -/

/-- Spatially inhomogeneous conformal lapse exponent `q(θ) = 3/4 + θ²/2 + θ⁴/16`. -/
def gowdyQ (θ : ℝ) : ℝ :=
  3 / 4 + θ ^ 2 / 2 + θ ^ 4 / 16

lemma gowdyQ_pos (θ : ℝ) : 0 < gowdyQ θ := by
  dsimp [gowdyQ]; positivity

lemma one_add_gowdyQ_pos (θ : ℝ) : 0 < 1 + gowdyQ θ := by
  linarith [gowdyQ_pos θ]

/-- Subleading `O(τ² |log τ|)` wave remainder `ψ_rem(τ) = (1/8) τ² (log τ - 1)`. -/
def gowdyPsiRem (τ : ℝ) : ℝ :=
  (1 / 8 : ℝ) * τ ^ 2 * (Real.log τ - 1)

/-- Subleading `O(τ² (log τ)²)` conformal remainder `a_rem(τ, θ)` solving the Gowdy constraints. -/
def gowdyARem (τ θ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * τ ^ 2 * (Real.log τ - 1) +
    (1 / 16 : ℝ) * τ ^ 2 * θ ^ 2 * (2 * (Real.log τ) ^ 2 - Real.log τ) +
    τ ^ 4 * ((Real.log τ) ^ 2 / 64 - 3 * Real.log τ / 128 + 5 / 512)

lemma gowdyPsiRem_eq_mul_log (τ : ℝ) :
    gowdyPsiRem τ = (1 / 8 : ℝ) * τ * (τ * Real.log τ) - (1 / 8 : ℝ) * τ ^ 2 := by
  dsimp [gowdyPsiRem]; ring

lemma gowdyARem_eq_mul_log (τ θ : ℝ) :
    gowdyARem τ θ =
      (1 / 4 : ℝ) * τ * (τ * Real.log τ) - (1 / 4 : ℝ) * τ ^ 2 +
        (1 / 16 : ℝ) * θ ^ 2 * (2 * (τ * Real.log τ) ^ 2 - τ * (τ * Real.log τ)) +
        (1 / 64 : ℝ) * τ ^ 2 * (τ * Real.log τ) ^ 2 -
        (3 / 128 : ℝ) * τ ^ 3 * (τ * Real.log τ) + (5 / 512 : ℝ) * τ ^ 4 := by
  dsimp [gowdyARem]; ring

lemma abs_gowdyPsiRem_le_one {τ : ℝ} (h0 : 0 < τ) (h2 : τ < 2) :
    |gowdyPsiRem τ| ≤ 1 := by
  have hu : |τ * Real.log τ| ≤ 2 := abs_mul_log_le_two h0 h2
  rw [gowdyPsiRem_eq_mul_log]
  have h1 : |(1 / 8 : ℝ) * τ * (τ * Real.log τ)| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos h0]
    nlinarith
  have h2' : |(1 / 8 : ℝ) * τ ^ 2| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  calc |(1 / 8 : ℝ) * τ * (τ * Real.log τ) - (1 / 8 : ℝ) * τ ^ 2|
      ≤ |(1 / 8 : ℝ) * τ * (τ * Real.log τ)| + |(1 / 8 : ℝ) * τ ^ 2| := abs_sub _ _
    _ ≤ 1 / 2 + 1 / 2 := add_le_add h1 h2'
    _ = 1 := by norm_num

lemma abs_gowdyARem_le {τ : ℝ} (h0 : 0 < τ) (h2 : τ < 2) (θ : ℝ) :
    |gowdyARem τ θ| ≤ 3 + θ ^ 2 := by
  let u := τ * Real.log τ
  have hu : |u| ≤ 2 := abs_mul_log_le_two h0 h2
  have hu2 : u ^ 2 ≤ 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg u]
  have hrew : gowdyARem τ θ =
      ((1 / 4 : ℝ) * τ * u - (1 / 4 : ℝ) * τ ^ 2) +
        (1 / 16 : ℝ) * θ ^ 2 * (2 * u ^ 2 - τ * u) +
        ((1 / 64 : ℝ) * τ ^ 2 * u ^ 2 - (3 / 128 : ℝ) * τ ^ 3 * u + (5 / 512 : ℝ) * τ ^ 4) := by
    dsimp [u]; rw [gowdyARem_eq_mul_log]; ring
  rw [hrew]
  have ht1 : |(1 / 4 : ℝ) * τ * u - (1 / 4 : ℝ) * τ ^ 2| ≤ 2 := by
    have ha : |(1 / 4 : ℝ) * τ * u| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos h0]
      nlinarith
    have hb : |(1 / 4 : ℝ) * τ ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    exact (abs_sub _ _).trans (by linarith)
  have ht2 : |(1 / 16 : ℝ) * θ ^ 2 * (2 * u ^ 2 - τ * u)| ≤ θ ^ 2 := by
    have hmid : |2 * u ^ 2 - τ * u| ≤ 12 := by
      have ha : |2 * u ^ 2| ≤ 8 := by
        rw [abs_of_nonneg (by positivity)]; linarith
      have hb : |τ * u| ≤ 4 := by
        rw [abs_mul, abs_of_pos h0]; nlinarith
      exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 16 : ℝ) * θ ^ 2)]
    nlinarith [sq_nonneg θ]
  have ht3 : |(1 / 64 : ℝ) * τ ^ 2 * u ^ 2 - (3 / 128 : ℝ) * τ ^ 3 * u +
      (5 / 512 : ℝ) * τ ^ 4| ≤ 1 := by
    have ha : |(1 / 64 : ℝ) * τ ^ 2 * u ^ 2| ≤ 1 / 4 := by
      rw [abs_of_nonneg (by positivity)]
      have hτ2 : τ ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg τ, sq_nonneg u]
    have hb : |(3 / 128 : ℝ) * τ ^ 3 * u| ≤ 3 / 8 := by
      have hτ3_pos : 0 < τ ^ 3 := pow_pos h0 3
      have hτ3_le : τ ^ 3 ≤ 8 := by nlinarith [sq_nonneg τ]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 128), abs_of_pos hτ3_pos]
      nlinarith
    have hc : |(5 / 512 : ℝ) * τ ^ 4| ≤ 5 / 32 := by
      have hτ2 : τ ^ 2 ≤ 4 := by nlinarith
      have hτ4_le : τ ^ 4 ≤ 16 := by
        calc τ ^ 4 = (τ ^ 2) ^ 2 := by ring
          _ ≤ 4 ^ 2 := by nlinarith [sq_nonneg τ]
          _ = 16 := by norm_num
      rw [abs_of_nonneg (by positivity)]
      linarith
    have hab : |(1 / 64 : ℝ) * τ ^ 2 * u ^ 2 - (3 / 128 : ℝ) * τ ^ 3 * u| ≤ 5 / 8 :=
      (abs_sub _ _).trans (by linarith)
    exact (abs_add_le _ _).trans (by linarith)
  have h12 : |((1 / 4 : ℝ) * τ * u - (1 / 4 : ℝ) * τ ^ 2) +
      (1 / 16 : ℝ) * θ ^ 2 * (2 * u ^ 2 - τ * u)| ≤ 2 + θ ^ 2 :=
    (abs_add_le _ _).trans (add_le_add ht1 ht2)
  exact (abs_add_le _ _).trans (by linarith)

/-- Polarized Gowdy log-scale functions `(f₀, f₁, f₂, f₃)` with `f₂ = f₀` definitionally. -/
def gowdyF (μ : Fin 4) (τ θ : ℝ) : ℝ :=
  if μ = 1 then (-1 / 2 - θ ^ 2 / 4) * Real.log τ - gowdyPsiRem τ
  else if μ = 3 then (3 / 2 + θ ^ 2 / 4) * Real.log τ + gowdyPsiRem τ
  else gowdyQ θ * Real.log τ + gowdyARem τ θ

def gowdyDfτ (μ : Fin 4) (τ θ : ℝ) : ℝ :=
  if μ = 1 then (-1 / 2 - θ ^ 2 / 4) * τ⁻¹ - ((1 / 4 : ℝ) * τ * Real.log τ - (1 / 8 : ℝ) * τ)
  else if μ = 3 then (3 / 2 + θ ^ 2 / 4) * τ⁻¹ + ((1 / 4 : ℝ) * τ * Real.log τ - (1 / 8 : ℝ) * τ)
  else gowdyQ θ * τ⁻¹ + ((1 / 2 : ℝ) * τ * Real.log τ - (1 / 4 : ℝ) * τ) +
    θ ^ 2 * ((1 / 4 : ℝ) * τ * (Real.log τ) ^ 2 + (1 / 8 : ℝ) * τ * Real.log τ - (1 / 16 : ℝ) * τ) +
    ((1 / 16 : ℝ) * τ ^ 3 * (Real.log τ) ^ 2 - (1 / 16 : ℝ) * τ ^ 3 * Real.log τ + (1 / 64 : ℝ) * τ ^ 3)

def gowdyDfθ (μ : Fin 4) (τ θ : ℝ) : ℝ :=
  if μ = 1 then -(θ / 2) * Real.log τ
  else if μ = 3 then (θ / 2) * Real.log τ
  else (θ + θ ^ 3 / 4) * Real.log τ +
    θ * ((1 / 4 : ℝ) * τ ^ 2 * (Real.log τ) ^ 2 - (1 / 8 : ℝ) * τ ^ 2 * Real.log τ)

def gowdyD2fττ (μ : Fin 4) (τ θ : ℝ) : ℝ :=
  if μ = 1 then -((-1 / 2 - θ ^ 2 / 4) / τ ^ 2) - ((1 / 4 : ℝ) * Real.log τ + 1 / 8)
  else if μ = 3 then -((3 / 2 + θ ^ 2 / 4) / τ ^ 2) + ((1 / 4 : ℝ) * Real.log τ + 1 / 8)
  else -(gowdyQ θ / τ ^ 2) + ((1 / 2 : ℝ) * Real.log τ + 1 / 4) +
    θ ^ 2 * ((1 / 4 : ℝ) * (Real.log τ) ^ 2 + (5 / 8 : ℝ) * Real.log τ + 1 / 16) +
    ((3 / 16 : ℝ) * τ ^ 2 * (Real.log τ) ^ 2 - (1 / 16 : ℝ) * τ ^ 2 * Real.log τ - (1 / 64 : ℝ) * τ ^ 2)

def gowdyD2fτθ (μ : Fin 4) (τ θ : ℝ) : ℝ :=
  if μ = 1 then -(θ / (2 * τ))
  else if μ = 3 then θ / (2 * τ)
  else (θ + θ ^ 3 / 4) * τ⁻¹ +
    θ * ((1 / 2 : ℝ) * τ * (Real.log τ) ^ 2 + (1 / 4 : ℝ) * τ * Real.log τ - (1 / 8 : ℝ) * τ)

def gowdyD2fθθ (μ : Fin 4) (τ θ : ℝ) : ℝ :=
  if μ = 1 then -(Real.log τ / 2)
  else if μ = 3 then Real.log τ / 2
  else (1 + 3 * θ ^ 2 / 4) * Real.log τ +
    ((1 / 4 : ℝ) * τ ^ 2 * (Real.log τ) ^ 2 - (1 / 8 : ℝ) * τ ^ 2 * Real.log τ)

private lemma hasDerivAt_log_sq {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (fun t : ℝ => (Real.log t) ^ 2) (2 * Real.log τ * τ⁻¹) τ :=
  ((Real.hasDerivAt_log hτ).pow 2).congr_deriv (by ring)

private lemma hasDerivAt_t_log {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log τ + 1) τ :=
  ((hasDerivAt_id' τ).mul (Real.hasDerivAt_log hτ)).congr_deriv (by field_simp [hτ])

private lemma hasDerivAt_t_log_sq {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (fun t : ℝ => t * (Real.log t) ^ 2) ((Real.log τ) ^ 2 + 2 * Real.log τ) τ :=
  ((hasDerivAt_id' τ).mul (hasDerivAt_log_sq hτ)).congr_deriv (by field_simp [hτ])

private lemma hasDerivAt_t2_log {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (fun t : ℝ => t ^ 2 * Real.log t) (2 * τ * Real.log τ + τ) τ :=
  ((hasDerivAt_pow 2 τ).mul (Real.hasDerivAt_log hτ)).congr_deriv (by field_simp [hτ]; ring)

private lemma hasDerivAt_t2_log_sq {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (fun t : ℝ => t ^ 2 * (Real.log t) ^ 2)
      (2 * τ * (Real.log τ) ^ 2 + 2 * τ * Real.log τ) τ :=
  ((hasDerivAt_pow 2 τ).mul (hasDerivAt_log_sq hτ)).congr_deriv (by field_simp [hτ]; ring)

private lemma hasDerivAt_t3_log {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (fun t : ℝ => t ^ 3 * Real.log t) (3 * τ ^ 2 * Real.log τ + τ ^ 2) τ :=
  ((hasDerivAt_pow 3 τ).mul (Real.hasDerivAt_log hτ)).congr_deriv (by field_simp [hτ]; ring)

private lemma hasDerivAt_t3_log_sq {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (fun t : ℝ => t ^ 3 * (Real.log t) ^ 2)
      (3 * τ ^ 2 * (Real.log τ) ^ 2 + 2 * τ ^ 2 * Real.log τ) τ :=
  ((hasDerivAt_pow 3 τ).mul (hasDerivAt_log_sq hτ)).congr_deriv (by field_simp [hτ]; ring)

private lemma hasDerivAt_gowdyPsiRem {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt gowdyPsiRem ((1 / 4 : ℝ) * τ * Real.log τ - (1 / 8 : ℝ) * τ) τ := by
  have heq : gowdyPsiRem = fun t : ℝ => (1 / 8 : ℝ) * (t ^ 2 * Real.log t) - (1 / 8 : ℝ) * t ^ 2 := by
    ext t; dsimp [gowdyPsiRem]; ring
  rw [heq]
  exact (((hasDerivAt_t2_log hτ).const_mul (1 / 8 : ℝ)).sub
    ((hasDerivAt_pow 2 τ).const_mul (1 / 8 : ℝ))).congr_deriv (by ring)

private lemma hasDerivAt_gowdyARem_τ {τ : ℝ} (hτ : τ ≠ 0) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => gowdyARem t θ)
      (((1 / 2 : ℝ) * τ * Real.log τ - (1 / 4 : ℝ) * τ) +
        θ ^ 2 * ((1 / 4 : ℝ) * τ * (Real.log τ) ^ 2 + (1 / 8 : ℝ) * τ * Real.log τ - (1 / 16 : ℝ) * τ) +
        ((1 / 16 : ℝ) * τ ^ 3 * (Real.log τ) ^ 2 - (1 / 16 : ℝ) * τ ^ 3 * Real.log τ + (1 / 64 : ℝ) * τ ^ 3)) τ := by
  have heq : (fun t : ℝ => gowdyARem t θ) = fun t : ℝ =>
      2 * gowdyPsiRem t +
        ((1 / 16 : ℝ) * θ ^ 2) * (2 * (t ^ 2 * (Real.log t) ^ 2) - t ^ 2 * Real.log t) +
        t ^ 4 * ((1 / 64 : ℝ) * (Real.log t) ^ 2 - (3 / 128 : ℝ) * Real.log t + 5 / 512) := by
    ext t; dsimp [gowdyARem, gowdyPsiRem]; ring
  rw [heq]
  have h1 := (hasDerivAt_gowdyPsiRem hτ).const_mul 2
  have h2 := (((hasDerivAt_t2_log_sq hτ).const_mul 2).sub (hasDerivAt_t2_log hτ)).const_mul
    ((1 / 16 : ℝ) * θ ^ 2)
  have h3 := (hasDerivAt_pow 4 τ).mul
    ((((hasDerivAt_log_sq hτ).const_mul (1 / 64 : ℝ)).sub
      ((Real.hasDerivAt_log hτ).const_mul (3 / 128 : ℝ))).add_const (5 / 512 : ℝ))
  exact ((h1.add h2).add h3).congr_deriv (by
    dsimp only [Pi.add_apply, Pi.sub_apply]
    field_simp [hτ]; ring)

private lemma hasDerivAt_gowdyQ (θ : ℝ) :
    HasDerivAt gowdyQ (θ + θ ^ 3 / 4) θ := by
  unfold gowdyQ
  exact (((hasDerivAt_const θ (3 / 4 : ℝ)).add ((hasDerivAt_pow 2 θ).div_const 2)).add
    ((hasDerivAt_pow 4 θ).div_const 16)).congr_deriv (by ring)

/-- Exact smooth inhomogeneous 4D polarized Gowdy `(τ, θ)`-diagonal collar data on `(0, 2) × ℝ³`. -/
def gowdyDiagData : DiagCollarData4 where
  T₀ := 2
  hT₀_pos := two_pos
  f := gowdyF
  df_τ := gowdyDfτ
  df_θ := gowdyDfθ
  d2f_ττ := gowdyD2fττ
  d2f_τθ := gowdyD2fτθ
  d2f_θθ := gowdyD2fθθ
  hf_smooth μ := by
    let S : Set (ℝ × ℝ) := Set.Ioo 0 2 ×ˢ Set.univ
    have hτ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1) S := contDiff_fst.contDiffOn
    have hθ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2) S := contDiff_snd.contDiffOn
    have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.log p.1) S := fun p hp =>
      ((Real.contDiffAt_log.mpr hp.1.1.ne').comp p contDiffAt_fst).contDiffWithinAt
    have hpsi : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => gowdyPsiRem p.1) S :=
      (contDiffOn_const.mul (hτ.pow 2)).mul (hlog.sub contDiffOn_const)
    have hQ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => gowdyQ p.2) S :=
      (contDiffOn_const.add ((hθ.pow 2).div_const 2)).add ((hθ.pow 4).div_const 16)
    have hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => gowdyARem p.1 p.2) S :=
      (((contDiffOn_const.mul (hτ.pow 2)).mul (hlog.sub contDiffOn_const)).add
        (((contDiffOn_const.mul (hτ.pow 2)).mul (hθ.pow 2)).mul
          ((contDiffOn_const.mul (hlog.pow 2)).sub hlog))).add
        ((hτ.pow 4).mul ((((hlog.pow 2).div_const 64).sub
          ((contDiffOn_const.mul hlog).div_const 128)).add contDiffOn_const))
    fin_cases μ <;> simp only [gowdyF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · exact (hQ.mul hlog).add hA
    · exact ((contDiffOn_const.sub ((hθ.pow 2).div_const 4)).mul hlog).sub hpsi
    · exact (hQ.mul hlog).add hA
    · exact ((contDiffOn_const.add ((hθ.pow 2).div_const 4)).mul hlog).add hpsi
  hdf_τ_smooth μ := by
    let S : Set (ℝ × ℝ) := Set.Ioo 0 2 ×ˢ Set.univ
    have hτ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1) S := contDiff_fst.contDiffOn
    have hθ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2) S := contDiff_snd.contDiffOn
    have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1⁻¹) S := fun p hp =>
      (contDiffAt_fst.inv hp.1.1.ne').contDiffWithinAt
    have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.log p.1) S := fun p hp =>
      ((Real.contDiffAt_log.mpr hp.1.1.ne').comp p contDiffAt_fst).contDiffWithinAt
    have hQ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => gowdyQ p.2) S :=
      (contDiffOn_const.add ((hθ.pow 2).div_const 2)).add ((hθ.pow 4).div_const 16)
    have h0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => gowdyDfτ 0 p.1 p.2) S := by
      dsimp only [gowdyDfτ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact (((hQ.mul hinv).add
        (((contDiffOn_const.mul hτ).mul hlog).sub (contDiffOn_const.mul hτ))).add
        ((hθ.pow 2).mul (((((contDiffOn_const.mul hτ).mul (hlog.pow 2)).add
          ((contDiffOn_const.mul hτ).mul hlog))).sub (contDiffOn_const.mul hτ)))).add
        ((((contDiffOn_const.mul (hτ.pow 3)).mul (hlog.pow 2)).sub
          ((contDiffOn_const.mul (hτ.pow 3)).mul hlog)).add (contDiffOn_const.mul (hτ.pow 3)))
    fin_cases μ
    · exact h0
    · dsimp only [gowdyDfτ, Fin.mk_one, Fin.isValue, ↓reduceIte]
      exact ((contDiffOn_const.sub ((hθ.pow 2).div_const 4)).mul hinv).sub
        (((contDiffOn_const.mul hτ).mul hlog).sub (contDiffOn_const.mul hτ))
    · exact h0
    · dsimp only [gowdyDfτ, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact ((contDiffOn_const.add ((hθ.pow 2).div_const 4)).mul hinv).add
        (((contDiffOn_const.mul hτ).mul hlog).sub (contDiffOn_const.mul hτ))
  hdf_θ_smooth μ := by
    let S : Set (ℝ × ℝ) := Set.Ioo 0 2 ×ˢ Set.univ
    have hτ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1) S := contDiff_fst.contDiffOn
    have hθ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2) S := contDiff_snd.contDiffOn
    have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.log p.1) S := fun p hp =>
      ((Real.contDiffAt_log.mpr hp.1.1.ne').comp p contDiffAt_fst).contDiffWithinAt
    have h0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => gowdyDfθ 0 p.1 p.2) S := by
      dsimp only [gowdyDfθ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact ((hθ.add ((hθ.pow 3).div_const 4)).mul hlog).add
        (hθ.mul (((contDiffOn_const.mul (hτ.pow 2)).mul (hlog.pow 2)).sub
          ((contDiffOn_const.mul (hτ.pow 2)).mul hlog)))
    fin_cases μ
    · exact h0
    · dsimp only [gowdyDfθ, Fin.mk_one, Fin.isValue, ↓reduceIte]
      exact ((hθ.div_const 2).neg).mul hlog
    · exact h0
    · dsimp only [gowdyDfθ, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact (hθ.div_const 2).mul hlog
  hdf_τ μ τ hτ θ := by
    have hne : τ ≠ 0 := hτ.1.ne'
    have h0 : HasDerivAt (fun t => gowdyF 0 t θ) (gowdyDfτ 0 τ θ) τ := by
      simp only [gowdyF, gowdyDfτ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact (((Real.hasDerivAt_log hne).const_mul (gowdyQ θ)).add
        (hasDerivAt_gowdyARem_τ hne θ)).congr_deriv (by ring)
    fin_cases μ
    · exact h0
    · simp only [Fin.mk_one, Fin.isValue, gowdyF, gowdyDfτ, ↓reduceIte]
      exact (((Real.hasDerivAt_log hne).const_mul (-1 / 2 - θ ^ 2 / 4)).sub
        (hasDerivAt_gowdyPsiRem hne)).congr_deriv (by ring)
    · exact h0
    · simp only [Fin.reduceFinMk, Fin.isValue, gowdyF, gowdyDfτ, Fin.reduceEq, ↓reduceIte]
      exact (((Real.hasDerivAt_log hne).const_mul (3 / 2 + θ ^ 2 / 4)).add
        (hasDerivAt_gowdyPsiRem hne)).congr_deriv (by ring)
  hdf_θ μ τ _hτ θ := by
    have h0 : HasDerivAt (fun u => gowdyF 0 τ u) (gowdyDfθ 0 τ θ) θ := by
      have heq : (fun u : ℝ => gowdyF 0 τ u) = fun u : ℝ =>
          gowdyQ u * Real.log τ + (1 / 4 : ℝ) * τ ^ 2 * (Real.log τ - 1) +
            u ^ 2 * ((1 / 16 : ℝ) * τ ^ 2 * (2 * (Real.log τ) ^ 2 - Real.log τ)) +
            τ ^ 4 * ((Real.log τ) ^ 2 / 64 - 3 * Real.log τ / 128 + 5 / 512) := by
        ext u
        simp only [gowdyF, Fin.isValue, Fin.reduceEq, ↓reduceIte, gowdyARem]
        ring
      rw [heq]; simp only [gowdyDfθ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact (((((hasDerivAt_gowdyQ θ).mul_const (Real.log τ)).add_const _).add
        ((hasDerivAt_pow 2 θ).mul_const _)).add_const _).congr_deriv (by ring)
    fin_cases μ
    · exact h0
    · simp only [Fin.mk_one, Fin.isValue, gowdyF, gowdyDfθ, ↓reduceIte]
      exact ((((hasDerivAt_const θ (-1 / 2 : ℝ)).sub
        ((hasDerivAt_pow 2 θ).div_const 4)).mul_const (Real.log τ)).sub_const _).congr_deriv
        (by ring)
    · exact h0
    · simp only [Fin.reduceFinMk, Fin.isValue, gowdyF, gowdyDfθ, Fin.reduceEq, ↓reduceIte]
      exact ((((hasDerivAt_const θ (3 / 2 : ℝ)).add
        ((hasDerivAt_pow 2 θ).div_const 4)).mul_const (Real.log τ)).add_const _).congr_deriv
        (by ring)
  hd2f_ττ μ τ hτ θ := by
    have hne : τ ≠ 0 := hτ.1.ne'
    have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(1 / τ ^ 2)) τ := by
      simpa [one_div] using hasDerivAt_inv hne
    have hlin : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * (t * Real.log t) - (1 / 8 : ℝ) * t)
        ((1 / 4 : ℝ) * Real.log τ + 1 / 8) τ :=
      (((hasDerivAt_t_log hne).const_mul (1 / 4 : ℝ)).sub
        ((hasDerivAt_id' τ).const_mul (1 / 8 : ℝ))).congr_deriv (by ring)
    have h0 : HasDerivAt (fun t => gowdyDfτ 0 t θ) (gowdyD2fττ 0 τ θ) τ := by
      have heq : (fun t : ℝ => gowdyDfτ 0 t θ) = fun t : ℝ =>
          gowdyQ θ * t⁻¹ + 2 * ((1 / 4 : ℝ) * (t * Real.log t) - (1 / 8 : ℝ) * t) +
            θ ^ 2 * ((1 / 4 : ℝ) * (t * (Real.log t) ^ 2) +
              (1 / 8 : ℝ) * (t * Real.log t) - (1 / 16 : ℝ) * t) +
            ((1 / 16 : ℝ) * (t ^ 3 * (Real.log t) ^ 2) -
              (1 / 16 : ℝ) * (t ^ 3 * Real.log t) + (1 / 64 : ℝ) * t ^ 3) := by
        ext t
        simp only [gowdyDfτ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
      rw [heq]; simp only [gowdyD2fττ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have ha := (hinv.const_mul (gowdyQ θ)).add (hlin.const_mul 2)
      have hb := ((((hasDerivAt_t_log_sq hne).const_mul (1 / 4 : ℝ)).add
        ((hasDerivAt_t_log hne).const_mul (1 / 8 : ℝ))).sub
        ((hasDerivAt_id' τ).const_mul (1 / 16 : ℝ))).const_mul (θ ^ 2)
      have hc := (((hasDerivAt_t3_log_sq hne).const_mul (1 / 16 : ℝ)).sub
        ((hasDerivAt_t3_log hne).const_mul (1 / 16 : ℝ))).add
        ((hasDerivAt_pow 3 τ).const_mul (1 / 64 : ℝ))
      exact ((ha.add hb).add hc).congr_deriv (by ring)
    fin_cases μ
    · exact h0
    · change HasDerivAt (fun t => gowdyDfτ 1 t θ) (gowdyD2fττ 1 τ θ) τ
      have heq : (fun t : ℝ => gowdyDfτ 1 t θ) = fun t : ℝ =>
          (-1 / 2 - θ ^ 2 / 4) * t⁻¹ - ((1 / 4 : ℝ) * (t * Real.log t) - (1 / 8 : ℝ) * t) := by
        ext t; simp only [gowdyDfτ, Fin.isValue, ↓reduceIte]; ring
      rw [heq]; simp only [gowdyD2fττ, Fin.isValue, ↓reduceIte]
      exact ((hinv.const_mul (-1 / 2 - θ ^ 2 / 4)).sub hlin).congr_deriv (by ring)
    · exact h0
    · change HasDerivAt (fun t => gowdyDfτ 3 t θ) (gowdyD2fττ 3 τ θ) τ
      have heq : (fun t : ℝ => gowdyDfτ 3 t θ) = fun t : ℝ =>
          (3 / 2 + θ ^ 2 / 4) * t⁻¹ + ((1 / 4 : ℝ) * (t * Real.log t) - (1 / 8 : ℝ) * t) := by
        ext t; simp only [gowdyDfτ, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
      rw [heq]; simp only [gowdyD2fττ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact ((hinv.const_mul (3 / 2 + θ ^ 2 / 4)).add hlin).congr_deriv (by ring)
  hd2f_τθ μ τ hτ θ := by
    have hne : τ ≠ 0 := hτ.1.ne'
    have h0 : HasDerivAt (fun t => gowdyDfθ 0 t θ) (gowdyD2fτθ 0 τ θ) τ := by
      have heq : (fun t : ℝ => gowdyDfθ 0 t θ) = fun t : ℝ =>
          (θ + θ ^ 3 / 4) * Real.log t +
            θ * ((1 / 4 : ℝ) * (t ^ 2 * (Real.log t) ^ 2) - (1 / 8 : ℝ) * (t ^ 2 * Real.log t)) := by
        ext t; simp only [gowdyDfθ, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
      rw [heq]; simp only [gowdyD2fτθ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact (((Real.hasDerivAt_log hne).const_mul (θ + θ ^ 3 / 4)).add
        ((((hasDerivAt_t2_log_sq hne).const_mul (1 / 4 : ℝ)).sub
          ((hasDerivAt_t2_log hne).const_mul (1 / 8 : ℝ))).const_mul θ)).congr_deriv (by ring)
    fin_cases μ
    · exact h0
    · simp only [Fin.mk_one, Fin.isValue, gowdyDfθ, gowdyD2fτθ, ↓reduceIte]
      exact ((Real.hasDerivAt_log hne).const_mul (-(θ / 2))).congr_deriv
        (by field_simp [hne])
    · exact h0
    · simp only [Fin.reduceFinMk, Fin.isValue, gowdyDfθ, gowdyD2fτθ, Fin.reduceEq, ↓reduceIte]
      exact ((Real.hasDerivAt_log hne).const_mul (θ / 2)).congr_deriv
        (by field_simp [hne])
  hd2f_θτ μ τ _hτ θ := by
    have h0 : HasDerivAt (fun u => gowdyDfτ 0 τ u) (gowdyD2fτθ 0 τ θ) θ := by
      simp only [gowdyDfτ, gowdyD2fτθ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact (((((hasDerivAt_gowdyQ θ).mul_const τ⁻¹).add_const _).add
        ((hasDerivAt_pow 2 θ).mul_const _)).add_const _).congr_deriv (by ring)
    fin_cases μ
    · exact h0
    · simp only [Fin.mk_one, Fin.isValue, gowdyDfτ, gowdyD2fτθ, ↓reduceIte]
      exact ((((hasDerivAt_const θ (-1 / 2 : ℝ)).sub
        ((hasDerivAt_pow 2 θ).div_const 4)).mul_const τ⁻¹).sub_const _).congr_deriv
        (by ring)
    · exact h0
    · simp only [Fin.reduceFinMk, Fin.isValue, gowdyDfτ, gowdyD2fτθ, Fin.reduceEq, ↓reduceIte]
      exact ((((hasDerivAt_const θ (3 / 2 : ℝ)).add
        ((hasDerivAt_pow 2 θ).div_const 4)).mul_const τ⁻¹).add_const _).congr_deriv
        (by ring)
  hd2f_θθ μ τ _hτ θ := by
    have h0 : HasDerivAt (fun u => gowdyDfθ 0 τ u) (gowdyD2fθθ 0 τ θ) θ := by
      simp only [gowdyDfθ, gowdyD2fθθ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have hpoly : HasDerivAt (fun u : ℝ => u + u ^ 3 / 4) (1 + 3 * θ ^ 2 / 4) θ :=
        ((hasDerivAt_id' θ).add ((hasDerivAt_pow 3 θ).div_const 4)).congr_deriv (by ring)
      exact ((hpoly.mul_const (Real.log τ)).add
        ((hasDerivAt_id' θ).mul_const _)).congr_deriv (by ring)
    fin_cases μ
    · exact h0
    · simp only [Fin.mk_one, Fin.isValue, gowdyDfθ, gowdyD2fθθ, ↓reduceIte]
      exact ((((hasDerivAt_id' θ).div_const 2).neg).mul_const (Real.log τ)).congr_deriv (by ring)
    · exact h0
    · simp only [Fin.reduceFinMk, Fin.isValue, gowdyDfθ, gowdyD2fθθ, Fin.reduceEq, ↓reduceIte]
      exact (((hasDerivAt_id' θ).div_const 2).mul_const (Real.log τ)).congr_deriv (by ring)

@[simp] lemma gowdyDiagData_T₀ : gowdyDiagData.T₀ = 2 := rfl
@[simp] lemma gowdyDiagData_f : gowdyDiagData.f = gowdyF := rfl
@[simp] lemma gowdyDiagData_df_τ : gowdyDiagData.df_τ = gowdyDfτ := rfl
@[simp] lemma gowdyDiagData_df_θ : gowdyDiagData.df_θ = gowdyDfθ := rfl
@[simp] lemma gowdyDiagData_d2f_ττ : gowdyDiagData.d2f_ττ = gowdyD2fττ := rfl
@[simp] lemma gowdyDiagData_d2f_τθ : gowdyDiagData.d2f_τθ = gowdyD2fτθ := rfl
@[simp] lemma gowdyDiagData_d2f_θθ : gowdyDiagData.d2f_θθ = gowdyD2fθθ := rfl

/-- `gowdyDiagData.metric` is an exact 4D pure Einstein vacuum (`Ric(g) = 0`) spacetime on `ℝ⁴`. -/
theorem gowdyDiagData_isVacuum : gowdyDiagData.metric.IsVacuum := by
  apply isVacuum_of_conformal_diag gowdyDiagData rfl rfl rfl rfl rfl rfl
  · intro τ hτ θ
    have hne : τ ≠ 0 := hτ.1.ne'
    simp only [gowdyDiagData_df_τ, gowdyDiagData_df_θ, gowdyDiagData_d2f_ττ,
      gowdyDiagData_d2f_θθ, gowdyDfτ, gowdyDfθ, gowdyD2fττ, gowdyD2fθθ, gowdyQ,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hne]; ring
  · intro τ hτ θ
    have hne : τ ≠ 0 := hτ.1.ne'
    simp only [gowdyDiagData_df_τ, gowdyDiagData_df_θ, gowdyDiagData_d2f_τθ,
      gowdyDfτ, gowdyDfθ, gowdyD2fτθ, gowdyQ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hne]; ring
  · intro τ hτ θ
    have hne : τ ≠ 0 := hτ.1.ne'
    simp only [gowdyDiagData_df_τ, gowdyDiagData_df_θ, gowdyDiagData_d2f_ττ,
      gowdyDiagData_d2f_θθ, gowdyDfτ, gowdyDfθ, gowdyD2fττ, gowdyD2fθθ, gowdyQ,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hne]; ring
  · intro τ hτ θ
    have hne : τ ≠ 0 := hτ.1.ne'
    simp only [gowdyDiagData_df_τ, gowdyDiagData_df_θ, gowdyDiagData_d2f_ττ,
      gowdyDiagData_d2f_θθ, gowdyDfτ, gowdyDfθ, gowdyD2fττ, gowdyD2fθθ,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hne]; ring
  · intro τ hτ θ
    have hne : τ ≠ 0 := hτ.1.ne'
    simp only [gowdyDiagData_df_τ, gowdyDiagData_df_θ, gowdyDiagData_d2f_ττ,
      gowdyDiagData_d2f_θθ, gowdyDfτ, gowdyDfθ, gowdyD2fττ, gowdyD2fθθ,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hne]; ring

/-- Evaluation collar point `y₀ = (1, 0, 1, 0) ∈ (0, 2) × ℝ³` where `gowdyDiagData` has full
6-dimensional Riemann bivector image (`HasNonspecialHolonomyAt4`). -/
def gowdyHolonomyTargetPt : Vec4 :=
  WithLp.toLp 2 ![1, 0, 1, 0]

lemma gowdyHolonomyTargetPt_mem_target :
    gowdyHolonomyTargetPt ∈ gowdyDiagData.chart.target := by
  change gowdyHolonomyTargetPt 0 ∈ Set.Ioo 0 2 ∧
    spatialProj4 gowdyHolonomyTargetPt ∈ (Set.univ : Set Vec3)
  refine ⟨?_, Set.mem_univ _⟩
  change (1 : ℝ) ∈ Set.Ioo 0 2
  norm_num

theorem gowdyDiagData_hasNonspecialHolonomy :
    HasNonspecialHolonomyAt4 gowdyDiagData.metric
      (gowdyDiagData.chart.symm gowdyHolonomyTargetPt) := by
  have hy0 : gowdyHolonomyTargetPt 0 = 1 := rfl
  have hy2 : gowdyHolonomyTargetPt 2 = 1 := rfl
  apply hasNonspecialHolonomyAt4_of_gowdy_point gowdyDiagData
    gowdyHolonomyTargetPt_mem_target rfl
  · intro μ
    rw [hy0, hy2]
    fin_cases μ <;> simp [gowdyDfθ]
  · intro μ
    rw [hy0, hy2]
    fin_cases μ <;> simp [gowdyD2fθθ]
  · rw [hy0, hy2]
    simp [gowdyDfτ, gowdyQ]; norm_num
  · rw [hy0, hy2]
    simp [gowdyD2fττ, gowdyQ]; norm_num
  · rw [hy0, hy2]
    simp [gowdyD2fτθ]; norm_num

/-- Inhomogeneous unnormalized spatial exponents `α_i(x)` of the polarized Gowdy vacuum collar. -/
def gowdyAlpha (i : Fin 3) (x : Vec3) : ℝ :=
  if i = 0 then -1 / 2 - (x 1) ^ 2 / 4
  else if i = 1 then gowdyQ (x 1)
  else 3 / 2 + (x 1) ^ 2 / 4

/-- Lapse `N(τ, x) = exp(a_rem(τ, x₁))` of the polarized Gowdy vacuum collar. -/
def gowdyLapse (τ : ℝ) (x : Vec3) : ℝ :=
  Real.exp (gowdyARem τ (x 1))

/-- Diagonal spatial metric matrix `A_{ij}(τ, x)` of the polarized Gowdy vacuum collar. -/
def gowdyASp (τ : ℝ) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  if i = 0 ∧ j = 0 then Real.exp (-2 * gowdyPsiRem τ)
  else if i = 1 ∧ j = 1 then Real.exp (2 * gowdyARem τ (x 1))
  else if i = 2 ∧ j = 2 then Real.exp (2 * gowdyPsiRem τ)
  else 0

/-- Identity boundary limit matrix `A₀(x) = I₃`. -/
def gowdyA0 (_x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  if i = j then 1 else 0

private lemma abs_coord1_le_of_mem_ball {x_star z : Vec3} (hz : z ∈ Metric.ball x_star 1) :
    |z 1| ≤ |x_star 1| + 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hc : |z 1 - x_star 1| ≤ ‖z - x_star‖ := abs_coord_sub_le_norm3 z x_star 1
  have htri : |z 1| ≤ |x_star 1| + |z 1 - x_star 1| := by
    calc |z 1| = |x_star 1 + (z 1 - x_star 1)| := by ring_nf
      _ ≤ |x_star 1| + |z 1 - x_star 1| := abs_add_le (x_star 1) (z 1 - x_star 1)
  linarith

private lemma abs_sq_coord1_sub_le {x_star x y : Vec3}
    (hx : x ∈ Metric.ball x_star 1) (hy : y ∈ Metric.ball x_star 1) :
    |(x 1) ^ 2 - (y 1) ^ 2| ≤ 2 * (|x_star 1| + 1) * ‖x - y‖ := by
  let M := |x_star 1| + 1
  have hx1 : |x 1| ≤ M := abs_coord1_le_of_mem_ball hx
  have hy1 : |y 1| ≤ M := abs_coord1_le_of_mem_ball hy
  have hfac : (x 1) ^ 2 - (y 1) ^ 2 = (x 1 + y 1) * (x 1 - y 1) := by ring
  have hsum : |x 1 + y 1| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
  have hdiff : |x 1 - y 1| ≤ ‖x - y‖ := abs_coord_sub_le_norm3 x y 1
  rw [hfac, abs_mul]
  exact mul_le_mul hsum hdiff (abs_nonneg _) (by dsimp [M]; positivity)

private lemma abs_gowdyARem_exp_sub_le (x_star : Vec3) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 2)
    {x y : Vec3} (hx : x ∈ Metric.ball x_star 1) (hy : y ∈ Metric.ball x_star 1)
    {c : ℝ} (hc_pos : 0 ≤ c) (hc_le : c ≤ 2) :
    |Real.exp (c * gowdyARem τ (x 1)) - Real.exp (c * gowdyARem τ (y 1))| ≤
      (3 * (|x_star 1| + 1) * Real.exp (6 + 2 * (|x_star 1| + 1) ^ 2)) * ‖x - y‖ := by
  let M := |x_star 1| + 1
  let B := 6 + 2 * M ^ 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hx1 : |x 1| ≤ M := abs_coord1_le_of_mem_ball hx
  have hy1 : |y 1| ≤ M := abs_coord1_le_of_mem_ball hy
  have hx_sq : (x 1) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
  have hy_sq : (y 1) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (y 1)]
  have hAx : |c * gowdyARem τ (x 1)| ≤ B := by
    rw [abs_mul, abs_of_nonneg hc_pos]
    have h1 := abs_gowdyARem_le hτ.1 hτ.2 (x 1)
    dsimp [B]; nlinarith [abs_nonneg (gowdyARem τ (x 1))]
  have hAy : |c * gowdyARem τ (y 1)| ≤ B := by
    rw [abs_mul, abs_of_nonneg hc_pos]
    have h1 := abs_gowdyARem_le hτ.1 hτ.2 (y 1)
    dsimp [B]; nlinarith [abs_nonneg (gowdyARem τ (y 1))]
  have hexp_lip := abs_sub_le_of_deriv_bound (g := Real.exp) (g' := Real.exp)
    (A := -B) (B := B) (M := Real.exp B) (Real.exp_pos B).le
    (fun t ht => ⟨Real.hasDerivAt_exp t, by
      rw [abs_of_pos (Real.exp_pos t)]
      exact Real.exp_le_exp.mpr ht.2⟩)
    (abs_le.mp hAx) (abs_le.mp hAy)
  let u := τ * Real.log τ
  have hu : |u| ≤ 2 := abs_mul_log_le_two hτ.1 hτ.2
  have hu2 : u ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  have hmid : |2 * u ^ 2 - τ * u| ≤ 12 := by
    have ha : |2 * u ^ 2| ≤ 8 := by rw [abs_of_nonneg (by positivity)]; linarith
    have hb : |τ * u| ≤ 4 := by rw [abs_mul, abs_of_pos hτ.1]; nlinarith [hτ.2, abs_nonneg u]
    exact (abs_sub _ _).trans (by linarith)
  have hA_diff : |gowdyARem τ (x 1) - gowdyARem τ (y 1)| ≤ (3 / 2 : ℝ) * M * ‖x - y‖ := by
    have hfac : gowdyARem τ (x 1) - gowdyARem τ (y 1) =
        (1 / 16 : ℝ) * (2 * u ^ 2 - τ * u) * ((x 1) ^ 2 - (y 1) ^ 2) := by
      dsimp [u]
      rw [gowdyARem_eq_mul_log τ (x 1), gowdyARem_eq_mul_log τ (y 1)]
      ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
    have hsq_diff := abs_sq_coord1_sub_le hx hy
    calc (1 / 16 : ℝ) * |2 * u ^ 2 - τ * u| * |(x 1) ^ 2 - (y 1) ^ 2|
        ≤ (1 / 16 : ℝ) * 12 * (2 * M * ‖x - y‖) := by
          gcongr
      _ = (3 / 2 : ℝ) * M * ‖x - y‖ := by ring
  have hcA_diff : |c * gowdyARem τ (x 1) - c * gowdyARem τ (y 1)| ≤ 3 * M * ‖x - y‖ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc_pos]
    calc c * |gowdyARem τ (x 1) - gowdyARem τ (y 1)|
        ≤ 2 * ((3 / 2 : ℝ) * M * ‖x - y‖) := by gcongr
      _ = 3 * M * ‖x - y‖ := by ring
  calc |Real.exp (c * gowdyARem τ (x 1)) - Real.exp (c * gowdyARem τ (y 1))|
      ≤ Real.exp B * |c * gowdyARem τ (x 1) - c * gowdyARem τ (y 1)| := hexp_lip
    _ ≤ Real.exp B * (3 * M * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hcA_diff (Real.exp_pos B).le
    _ = (3 * M * Real.exp B) * ‖x - y‖ := by ring

/-- Global inhomogeneous `AsymptoticallyKasnerCollar4` structure on `(Vec4, gowdyDiagData.metric)`. -/
def gowdyKasnerCollar :
    AsymptoticallyKasnerCollar4 gowdyDiagData.metric gowdyDiagData.timeOrient where
  chart := gowdyDiagData.chart
  chart_mem := gowdyDiagData.chart_mem
  T₀ := 2
  hT₀_pos := two_pos
  U_sp := Set.univ
  hU_open := isOpen_univ
  htarget := rfl
  q_exp x := gowdyQ (x 1)
  α_exp := gowdyAlpha
  N_lapse := gowdyLapse
  A_sp := gowdyASp
  N₀ _ := 1
  A₀ := gowdyA0
  hN_pos _ _ _ _ := Real.exp_pos _
  hmetric y hy := by
    dsimp only
    let τ := y 0
    let p := gowdyDiagData.chart.symm y
    have hτ_pos : 0 < τ := hy.1.1
    refine ⟨?_, ?_, ?_⟩
    · rw [gowdyDiagData.chart_metric_eval hy 0 0]
      simp only [↓reduceIte, lorSign4, neg_one_mul, gowdyDiagData_f, gowdyF, Fin.isValue,
        Fin.reduceEq, gowdyLapse]
      change -Real.exp (2 * (gowdyQ (y 2) * Real.log τ + gowdyARem τ (y 2))) =
        -(τ ^ (2 * gowdyQ (y 2)) * Real.exp (gowdyARem τ (y 2)) ^ 2)
      rw [Real.rpow_def_of_pos hτ_pos, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2; push_cast; ring
    · intro i
      rw [gowdyDiagData.chart_metric_eval hy 0 i.succ]
      simp [(Fin.succ_ne_zero i).symm]
    · intro i j
      rw [gowdyDiagData.chart_metric_eval hy i.succ j.succ]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.succ_inj,
          Fin.reduceEq, ↓reduceIte, lorSign4, Fin.succ_ne_zero, one_mul, gowdyDiagData_f,
          gowdyF, gowdyAlpha, gowdyASp, and_self, false_and, and_false, mul_zero]
      · change Real.exp (2 * ((-1 / 2 - (y 2) ^ 2 / 4) * Real.log τ - gowdyPsiRem τ)) =
          τ ^ ((-1 / 2 - (y 2) ^ 2 / 4) + (-1 / 2 - (y 2) ^ 2 / 4)) *
            Real.exp (-2 * gowdyPsiRem τ)
        rw [Real.rpow_def_of_pos hτ_pos, ← Real.exp_add]
        congr 1; ring
      · change Real.exp (2 * (gowdyQ (y 2) * Real.log τ + gowdyARem τ (y 2))) =
          τ ^ (gowdyQ (y 2) + gowdyQ (y 2)) * Real.exp (2 * gowdyARem τ (y 2))
        rw [Real.rpow_def_of_pos hτ_pos, ← Real.exp_add]
        congr 1; ring
      · change Real.exp (2 * ((3 / 2 + (y 2) ^ 2 / 4) * Real.log τ + gowdyPsiRem τ)) =
          τ ^ ((3 / 2 + (y 2) ^ 2 / 4) + (3 / 2 + (y 2) ^ 2 / 4)) *
            Real.exp (2 * gowdyPsiRem τ)
        rw [Real.rpow_def_of_pos hτ_pos, ← Real.exp_add]
        congr 1; ring
  htime_orient y _hy := by
    let p := gowdyDiagData.chart.symm y
    let u_vec : Vec4 := -basisVec4 0
    let w_vec : Vec4 := AtlasChart.field gowdyDiagData.chart (basisVec4 0) p
    have hw : w_vec = (dsigmaCollar 2 (p 0))⁻¹ • basisVec4 0 := by
      have h := gowdyDiagData.chart_field_eq_vec 0 p
      simp only [↓reduceIte] at h
      exact h
    change gowdyDiagData.formAt p u_vec (-w_vec) < 0
    rw [gowdyDiagData.formAt_eval, hw]
    simp only [u_vec, Fin.sum_univ_four, Fin.isValue, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, basisVec4_apply, ↓reduceIte, Fin.reduceEq, mul_zero, mul_one]
    have h1 : gowdyDiagData.modelScale 0 p < 0 := gowdyDiagData.modelScale_zero_neg p
    have h2 : 0 < (dsigmaCollar 2 (p 0))⁻¹ := inv_pos.mpr (dsigmaCollar_pos two_pos (p 0))
    nlinarith [mul_neg_of_neg_of_pos h1 h2]
  hexp_locLip x_star _ := by
    let M := |x_star 1| + 1
    have hM_ge1 : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg (x_star 1)]
    let K_val : ℝ := M + M ^ 3 / 4
    have hK_nn : 0 ≤ K_val := by dsimp [K_val]; positivity
    let K : NNReal := ⟨K_val, hK_nn⟩
    have hQ_lip : LipschitzOnWith K (fun x : Vec3 => gowdyQ (x 1)) (Metric.ball x_star 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.dist_eq, dist_eq_norm]
      have hx1 : |x 1| ≤ M := abs_coord1_le_of_mem_ball hx
      have hy1 : |y 1| ≤ M := abs_coord1_le_of_mem_ball hy
      have hx2 : (x 1) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
      have hy2 : (y 1) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (y 1)]
      have hsq := abs_sq_coord1_sub_le hx hy
      have h4 : |(x 1) ^ 4 - (y 1) ^ 4| ≤ 4 * M ^ 3 * ‖x - y‖ := by
        have hfac : (x 1) ^ 4 - (y 1) ^ 4 = ((x 1) ^ 2 + (y 1) ^ 2) * ((x 1) ^ 2 - (y 1) ^ 2) := by
          ring
        rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x 1) ^ 2 + (y 1) ^ 2)]
        have hsum2 : (x 1) ^ 2 + (y 1) ^ 2 ≤ 2 * M ^ 2 := by linarith
        calc ((x 1) ^ 2 + (y 1) ^ 2) * |(x 1) ^ 2 - (y 1) ^ 2|
            ≤ (2 * M ^ 2) * (2 * M * ‖x - y‖) :=
              mul_le_mul hsum2 hsq (abs_nonneg _) (by positivity)
          _ = 4 * M ^ 3 * ‖x - y‖ := by ring
      have hrew : gowdyQ (x 1) - gowdyQ (y 1) =
          (1 / 2 : ℝ) * ((x 1) ^ 2 - (y 1) ^ 2) + (1 / 16 : ℝ) * ((x 1) ^ 4 - (y 1) ^ 4) := by
        dsimp [gowdyQ]; ring
      rw [hrew]
      have ha : |(1 / 2 : ℝ) * ((x 1) ^ 2 - (y 1) ^ 2)| ≤ M * ‖x - y‖ := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      have hb : |(1 / 16 : ℝ) * ((x 1) ^ 4 - (y 1) ^ 4)| ≤ (M ^ 3 / 4) * ‖x - y‖ := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]; linarith
      exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by
        change M * ‖x - y‖ + M ^ 3 / 4 * ‖x - y‖ = K_val * ‖x - y‖
        dsimp [K_val]; ring))
    refine ⟨1, zero_lt_one, K, Set.subset_univ _, hQ_lip, fun i => ?_⟩
    fin_cases i
    · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.dist_eq, dist_eq_norm]
      change |gowdyAlpha 0 x - gowdyAlpha 0 y| ≤ K_val * ‖x - y‖
      have hsq := abs_sq_coord1_sub_le hx hy
      have hrew : gowdyAlpha 0 x - gowdyAlpha 0 y = -(1 / 4 : ℝ) * ((x 1) ^ 2 - (y 1) ^ 2) := by
        dsimp [gowdyAlpha]; ring
      rw [hrew, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hM3_nn : 0 ≤ M ^ 3 / 4 := by dsimp [M]; positivity
      have hK_ge : (1 / 2 : ℝ) * M ≤ K_val := by dsimp [K_val]; linarith
      nlinarith [norm_nonneg (x - y)]
    · exact hQ_lip
    · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.dist_eq, dist_eq_norm]
      change |gowdyAlpha 2 x - gowdyAlpha 2 y| ≤ K_val * ‖x - y‖
      have hsq := abs_sq_coord1_sub_le hx hy
      have hrew : gowdyAlpha 2 x - gowdyAlpha 2 y = (1 / 4 : ℝ) * ((x 1) ^ 2 - (y 1) ^ 2) := by
        dsimp [gowdyAlpha]; ring
      rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hM3_nn : 0 ≤ M ^ 3 / 4 := by dsimp [M]; positivity
      have hK_ge : (1 / 2 : ℝ) * M ≤ K_val := by dsimp [K_val]; linarith
      nlinarith [norm_nonneg (x - y)]
  hcoeff_locLogLip x_star _ := by
    let M := |x_star 1| + 1
    let L : ℝ := 3 * M * Real.exp (6 + 2 * M ^ 2)
    have hL_nn : 0 ≤ L := by dsimp [L, M]; positivity
    refine ⟨1, zero_lt_one, 2, ⟨two_pos, le_refl 2⟩, L, hL_nn, Set.subset_univ _,
      fun τ hτ x hx y hy => ?_⟩
    have hlog_ge : 1 ≤ 1 + |Real.log τ| := by linarith [abs_nonneg (Real.log τ)]
    have hL_le : L * ‖x - y‖ ≤ L * (1 + |Real.log τ|) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hL_nn hlog_ge) (norm_nonneg (x - y))
    refine ⟨?_, fun i j => ?_⟩
    · have hN := abs_gowdyARem_exp_sub_le x_star hτ hx hy (c := 1) zero_le_one (by norm_num)
      simpa only [gowdyLapse, one_mul] using hN.trans hL_le
    · fin_cases i <;> fin_cases j <;>
        simp only [gowdyASp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Fin.reduceEq, and_self, false_and, and_false, ↓reduceIte, sub_self, abs_zero]
      · positivity
      · positivity
      · positivity
      · positivity
      · exact (abs_gowdyARem_exp_sub_le x_star hτ hx hy (c := 2) (by norm_num)
          (le_refl 2)).trans hL_le
      · positivity
      · positivity
      · positivity
      · positivity
  hexpanding_first x _ := by
    dsimp [gowdyAlpha]
    nlinarith [sq_nonneg (x 1)]
  hsubballistic x _ i := by
    fin_cases i <;> dsimp [gowdyAlpha, gowdyQ]
    · nlinarith [sq_nonneg (x 1), sq_nonneg ((x 1) ^ 2)]
    · norm_num
    · nlinarith [sq_nonneg (x 1), sq_nonneg ((x 1) ^ 2)]
  hN₀_pos _ _ := zero_lt_one
  hN_lim x_star _ := by
    let F := nhdsWithin ((0 : ℝ), x_star) (Set.Ioo 0 2 ×ˢ Set.univ)
    have hτ0 : Tendsto (fun p : ℝ × Vec3 => p.1) F (𝓝 0) :=
      (continuous_fst.tendsto (0, x_star)).mono_left nhdsWithin_le_nhds
    have hfst_gt : Tendsto (fun p : ℝ × Vec3 => p.1) F (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hτ0, eventually_nhdsWithin_of_forall fun _ hp => hp.1.1⟩
    have hu : Tendsto (fun p : ℝ × Vec3 => p.1 * Real.log p.1) F (𝓝 0) :=
      tendsto_mul_log_nhdsGT_zero.comp hfst_gt
    have hθ : Tendsto (fun p : ℝ × Vec3 => p.2 1) F (𝓝 (x_star 1)) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_snd).tendsto
        (0, x_star)).mono_left nhdsWithin_le_nhds
    have hA0 : Tendsto (fun p : ℝ × Vec3 => gowdyARem p.1 (p.2 1)) F (𝓝 0) := by
      have hrew : (fun p : ℝ × Vec3 => gowdyARem p.1 (p.2 1)) = fun p : ℝ × Vec3 =>
          (1 / 4 : ℝ) * (p.1 * (p.1 * Real.log p.1)) - (1 / 4 : ℝ) * p.1 ^ 2 +
            ((1 / 16 : ℝ) * (p.2 1) ^ 2) *
              (2 * (p.1 * Real.log p.1) ^ 2 - p.1 * (p.1 * Real.log p.1)) +
            (1 / 64 : ℝ) * (p.1 ^ 2 * (p.1 * Real.log p.1) ^ 2) -
            (3 / 128 : ℝ) * (p.1 ^ 3 * (p.1 * Real.log p.1)) + (5 / 512 : ℝ) * p.1 ^ 4 := by
        ext p; rw [gowdyARem_eq_mul_log]; ring
      rw [hrew]
      have ht := ((((((hτ0.mul hu).const_mul (1 / 4 : ℝ)).sub
        ((hτ0.pow 2).const_mul (1 / 4 : ℝ))).add
        (((hθ.pow 2).const_mul (1 / 16 : ℝ)).mul
          (((hu.pow 2).const_mul (2 : ℝ)).sub (hτ0.mul hu)))).add
        (((hτ0.pow 2).mul (hu.pow 2)).const_mul (1 / 64 : ℝ))).sub
        (((hτ0.pow 3).mul hu).const_mul (3 / 128 : ℝ))).add
        ((hτ0.pow 4).const_mul (5 / 512 : ℝ))
      simpa using ht
    have hexp := (Real.continuous_exp.tendsto 0).comp hA0
    rw [Real.exp_zero] at hexp
    exact hexp
  hA_lim x_star _ i j := by
    let F := nhdsWithin ((0 : ℝ), x_star) (Set.Ioo 0 2 ×ˢ Set.univ)
    have hτ0 : Tendsto (fun p : ℝ × Vec3 => p.1) F (𝓝 0) :=
      (continuous_fst.tendsto (0, x_star)).mono_left nhdsWithin_le_nhds
    have hfst_gt : Tendsto (fun p : ℝ × Vec3 => p.1) F (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hτ0, eventually_nhdsWithin_of_forall fun _ hp => hp.1.1⟩
    have hu : Tendsto (fun p : ℝ × Vec3 => p.1 * Real.log p.1) F (𝓝 0) :=
      tendsto_mul_log_nhdsGT_zero.comp hfst_gt
    have hθ : Tendsto (fun p : ℝ × Vec3 => p.2 1) F (𝓝 (x_star 1)) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_snd).tendsto
        (0, x_star)).mono_left nhdsWithin_le_nhds
    have hpsi0 : Tendsto (fun p : ℝ × Vec3 => gowdyPsiRem p.1) F (𝓝 0) := by
      have hrew : (fun p : ℝ × Vec3 => gowdyPsiRem p.1) = fun p : ℝ × Vec3 =>
          (1 / 8 : ℝ) * (p.1 * (p.1 * Real.log p.1)) - (1 / 8 : ℝ) * p.1 ^ 2 := by
        ext p; rw [gowdyPsiRem_eq_mul_log]; ring
      rw [hrew]
      simpa using ((hτ0.mul hu).const_mul (1 / 8 : ℝ)).sub ((hτ0.pow 2).const_mul (1 / 8 : ℝ))
    have hA0 : Tendsto (fun p : ℝ × Vec3 => gowdyARem p.1 (p.2 1)) F (𝓝 0) := by
      have hrew : (fun p : ℝ × Vec3 => gowdyARem p.1 (p.2 1)) = fun p : ℝ × Vec3 =>
          (1 / 4 : ℝ) * (p.1 * (p.1 * Real.log p.1)) - (1 / 4 : ℝ) * p.1 ^ 2 +
            ((1 / 16 : ℝ) * (p.2 1) ^ 2) *
              (2 * (p.1 * Real.log p.1) ^ 2 - p.1 * (p.1 * Real.log p.1)) +
            (1 / 64 : ℝ) * (p.1 ^ 2 * (p.1 * Real.log p.1) ^ 2) -
            (3 / 128 : ℝ) * (p.1 ^ 3 * (p.1 * Real.log p.1)) + (5 / 512 : ℝ) * p.1 ^ 4 := by
        ext p; rw [gowdyARem_eq_mul_log]; ring
      rw [hrew]
      have ht := ((((((hτ0.mul hu).const_mul (1 / 4 : ℝ)).sub
        ((hτ0.pow 2).const_mul (1 / 4 : ℝ))).add
        (((hθ.pow 2).const_mul (1 / 16 : ℝ)).mul
          (((hu.pow 2).const_mul (2 : ℝ)).sub (hτ0.mul hu)))).add
        (((hτ0.pow 2).mul (hu.pow 2)).const_mul (1 / 64 : ℝ))).sub
        (((hτ0.pow 3).mul hu).const_mul (3 / 128 : ℝ))).add
        ((hτ0.pow 4).const_mul (5 / 512 : ℝ))
      simpa using ht
    have hneg2 : Tendsto (fun p : ℝ × Vec3 => -2 * gowdyPsiRem p.1) F (𝓝 0) := by
      simpa using hpsi0.const_mul (-2 : ℝ)
    have hpos2_A : Tendsto (fun p : ℝ × Vec3 => 2 * gowdyARem p.1 (p.2 1)) F (𝓝 0) := by
      simpa using hA0.const_mul (2 : ℝ)
    have hpos2_psi : Tendsto (fun p : ℝ × Vec3 => 2 * gowdyPsiRem p.1) F (𝓝 0) := by
      simpa using hpsi0.const_mul (2 : ℝ)
    have hexp_neg2 := (Real.continuous_exp.tendsto 0).comp hneg2
    have hexp_pos2_A := (Real.continuous_exp.tendsto 0).comp hpos2_A
    have hexp_pos2_psi := (Real.continuous_exp.tendsto 0).comp hpos2_psi
    rw [Real.exp_zero] at hexp_neg2 hexp_pos2_A hexp_pos2_psi
    fin_cases i <;> fin_cases j <;>
      dsimp [gowdyASp, gowdyA0]
    · exact hexp_neg2
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact hexp_pos2_A
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact hexp_pos2_psi
  hA₀_symm _ _ i j := by
    fin_cases i <;> fin_cases j <;> rfl
  hA₀_posDef _ _ := by
    refine ⟨1, zero_lt_one, fun ξ => ?_⟩
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, gowdyA0, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]
    linarith
  hA₀_block _ _ i j hne := by
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    simp [gowdyA0, hij]
  hboundary_collar seq x_lim p hseq h0 hsp hx :=
    global_chart_hboundary_collar gowdyDiagData.chart rfl (fun _ hy => hy.1.1)
      seq x_lim p hseq h0 hsp hx

private lemma rpow_le_two_rpow_mul_inv_add_one {τ e B : ℝ}
    (h0 : 0 < τ) (h2 : τ < 2) (hlo : -3 / 2 ≤ e) (hhi : e ≤ B) (hB : 0 ≤ B) :
    Real.rpow τ e ≤ Real.rpow 2 B * (Real.rpow τ (-3 / 2 : ℝ) + 1) := by
  change τ ^ e ≤ (2 : ℝ) ^ B * (τ ^ (-3 / 2 : ℝ) + 1)
  have h2B : 1 ≤ (2 : ℝ) ^ B := Real.one_le_rpow (by norm_num) hB
  have hr_nn : 0 ≤ τ ^ (-3 / 2 : ℝ) := Real.rpow_nonneg h0.le _
  by_cases h1 : τ ≤ 1
  · have hle : τ ^ e ≤ τ ^ (-3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 h1 hlo
    calc τ ^ e ≤ 1 * (τ ^ (-3 / 2 : ℝ) + 1) := by linarith
      _ ≤ (2 : ℝ) ^ B * (τ ^ (-3 / 2 : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h2B (by linarith)
  · have h1' : 1 ≤ τ := le_of_not_ge h1
    have hle1 : τ ^ e ≤ τ ^ B := Real.rpow_le_rpow_of_exponent_le h1' hhi
    have hle2 : τ ^ B ≤ (2 : ℝ) ^ B := Real.rpow_le_rpow h0.le h2.le hB
    calc τ ^ e ≤ (2 : ℝ) ^ B * 1 := by linarith
      _ ≤ (2 : ℝ) ^ B * (τ ^ (-3 / 2 : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)

private lemma gowdy_slab_term_le {R τ a q A psi M_val : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 2)
    (he_lo : -3 / 2 ≤ 2 * q - a)
    (he_hi : 2 * q - a ≤ 4 + 2 * R ^ 2 + 2 * R ^ 4)
    (hA_le : A ≤ 3 + R ^ 2)
    (hpsi_lo : -2 ≤ psi)
    (hMR_sq : Real.exp (8 + 2 * R ^ 2) *
      (Real.rpow 2 (4 + 2 * R ^ 2 + 2 * R ^ 4) * (Real.rpow τ (-3 / 2 : ℝ) + 1)) ≤ M_val ^ 2) :
    (Real.rpow τ q * Real.exp A) ^ 2 ≤ M_val ^ 2 * (Real.rpow τ a * Real.exp psi) := by
  let B : ℝ := 4 + 2 * R ^ 2 + 2 * R ^ 4
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  let e : ℝ := 2 * q - a
  have hrp_q : (Real.rpow τ q) ^ 2 = Real.rpow τ e * Real.rpow τ a := by
    rw [sq, rpow_add_pos hτ.1, rpow_add_pos hτ.1]
    congr 1; dsimp [e]; ring
  have hrp_le : Real.rpow τ e ≤ Real.rpow 2 B * (Real.rpow τ (-3 / 2 : ℝ) + 1) :=
    rpow_le_two_rpow_mul_inv_add_one hτ.1 hτ.2 he_lo he_hi hB_nn
  have hexp_N : (Real.exp A) ^ 2 ≤ Real.exp (8 + 2 * R ^ 2) * Real.exp (-2 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hexp_psi : Real.exp (-2 : ℝ) ≤ Real.exp psi := Real.exp_le_exp.mpr hpsi_lo
  have hnn_b : 0 ≤ Real.rpow 2 B * (Real.rpow τ (-3 / 2 : ℝ) + 1) := by
    have h1 : 0 ≤ Real.rpow 2 B := Real.rpow_nonneg two_pos.le B
    have hr : 0 ≤ Real.rpow τ (-3 / 2 : ℝ) := Real.rpow_nonneg hτ.1.le _
    exact mul_nonneg h1 (by linarith)
  calc (Real.rpow τ q * Real.exp A) ^ 2
      = (Real.rpow τ q) ^ 2 * (Real.exp A) ^ 2 := mul_pow _ _ 2
    _ = (Real.rpow τ e * (Real.exp A) ^ 2) * Real.rpow τ a := by rw [hrp_q]; ring
    _ ≤ ((Real.rpow 2 B * (Real.rpow τ (-3 / 2 : ℝ) + 1)) *
          (Real.exp (8 + 2 * R ^ 2) * Real.exp (-2 : ℝ))) * Real.rpow τ a := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hτ.1.le a)
        exact mul_le_mul hrp_le hexp_N (sq_nonneg _) hnn_b
    _ = (Real.exp (8 + 2 * R ^ 2) *
          (Real.rpow 2 B * (Real.rpow τ (-3 / 2 : ℝ) + 1))) *
          (Real.rpow τ a * Real.exp (-2 : ℝ)) := by ring
    _ ≤ M_val ^ 2 * (Real.rpow τ a * Real.exp psi) := by
        refine mul_le_mul hMR_sq ?_ (mul_nonneg (Real.rpow_nonneg hτ.1.le a) (Real.exp_pos _).le)
          (sq_nonneg M_val)
        exact mul_le_mul_of_nonneg_left hexp_psi (Real.rpow_nonneg hτ.1.le a)

lemma isGlobalAsymptoticallyKasner_gowdyKasnerCollar :
    IsGlobalAsymptoticallyKasnerSpacetime4 gowdyKasnerCollar where
  hsource_univ := rfl
  hU_univ := rfl
  hexists_speed_env := by
    have hint_one : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 2) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 2)).mp
        intervalIntegrable_const
    refine ⟨1, fun _ => (1 : ℝ), continuousOn_const, hint_one, fun _ _ => zero_le_one, ?_, ?_⟩
    · intro τ hτ x ξ
      have hτ_pos : 0 < τ := hτ.1
      simp only [Fin.sum_univ_three]
      dsimp only [gowdyKasnerCollar, gowdyAlpha, gowdyLapse, gowdyASp, Fin.isValue]
      simp only [Fin.reduceEq, and_self, false_and, and_false, ↓reduceIte, mul_zero,
        zero_mul, add_zero, zero_add, one_pow, one_mul]
      have h11 : (ξ 1 * (Real.rpow τ (gowdyQ (x 1)) * Real.exp (gowdyARem τ (x 1)))) ^ 2 =
          Real.rpow τ (gowdyQ (x 1) + gowdyQ (x 1)) *
            Real.exp (2 * gowdyARem τ (x 1)) * ξ 1 * ξ 1 := by
        have hrp : (Real.rpow τ (gowdyQ (x 1))) ^ 2 =
            Real.rpow τ (gowdyQ (x 1) + gowdyQ (x 1)) := by
          rw [sq, rpow_add_pos hτ_pos]
        have hex : (Real.exp (gowdyARem τ (x 1))) ^ 2 = Real.exp (2 * gowdyARem τ (x 1)) := by
          rw [← Real.exp_nat_mul]; norm_num
        calc (ξ 1 * (Real.rpow τ (gowdyQ (x 1)) * Real.exp (gowdyARem τ (x 1)))) ^ 2
            = (Real.rpow τ (gowdyQ (x 1))) ^ 2 * (Real.exp (gowdyARem τ (x 1))) ^ 2 *
                ξ 1 * ξ 1 := by ring
          _ = Real.rpow τ (gowdyQ (x 1) + gowdyQ (x 1)) *
                Real.exp (2 * gowdyARem τ (x 1)) * ξ 1 * ξ 1 := by rw [hrp, hex]
      have h00_nn : 0 ≤ Real.rpow τ ((-1 / 2 - (x 1) ^ 2 / 4) + (-1 / 2 - (x 1) ^ 2 / 4)) *
          Real.exp (-2 * gowdyPsiRem τ) * ξ 0 * ξ 0 := by
        have h1 : 0 ≤ Real.rpow τ ((-1 / 2 - (x 1) ^ 2 / 4) + (-1 / 2 - (x 1) ^ 2 / 4)) :=
          Real.rpow_nonneg hτ_pos.le _
        have h2 : 0 ≤ Real.exp (-2 * gowdyPsiRem τ) := (Real.exp_pos _).le
        have h3 : 0 ≤ ξ 0 * ξ 0 := mul_self_nonneg (ξ 0)
        nlinarith [mul_nonneg h1 h2]
      have h22_nn : 0 ≤ Real.rpow τ ((3 / 2 + (x 1) ^ 2 / 4) + (3 / 2 + (x 1) ^ 2 / 4)) *
          Real.exp (2 * gowdyPsiRem τ) * ξ 2 * ξ 2 := by
        have h1 : 0 ≤ Real.rpow τ ((3 / 2 + (x 1) ^ 2 / 4) + (3 / 2 + (x 1) ^ 2 / 4)) :=
          Real.rpow_nonneg hτ_pos.le _
        have h2 : 0 ≤ Real.exp (2 * gowdyPsiRem τ) := (Real.exp_pos _).le
        have h3 : 0 ≤ ξ 2 * ξ 2 := mul_self_nonneg (ξ 2)
        nlinarith [mul_nonneg h1 h2]
      linarith
    · intro R hR
      let B : ℝ := 4 + 2 * R ^ 2 + 2 * R ^ 4
      have hB_nn : 0 ≤ B := by dsimp [B]; positivity
      let K_R : ℝ := Real.exp (4 + R ^ 2) * Real.rpow 2 (B / 2)
      have hKR_pos : 0 < K_R := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos two_pos _)
      let M_R : ℝ → ℝ := fun τ => K_R * (Real.rpow τ (-3 / 4 : ℝ) + 1)
      have hcont_MR : ContinuousOn M_R (Set.Ioo 0 2) := by
        refine continuousOn_const.mul ((ContinuousOn.rpow_const continuousOn_id ?_).add
          continuousOn_const)
        intro τ hτ; exact Or.inl hτ.1.ne'
      have hint_rpow : IntegrableOn (fun τ : ℝ => Real.rpow τ (-3 / 4 : ℝ)) (Set.Ioo 0 2) volume :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff two_pos).mpr (by norm_num)
      have hint_MR : IntegrableOn M_R (Set.Ioo 0 2) volume :=
        (hint_rpow.add hint_one).const_mul K_R
      refine ⟨M_R, hcont_MR, hint_MR, fun τ hτ => ?_, fun τ hτ x ξ hxR => ?_⟩
      · have hr_nn : 0 ≤ Real.rpow τ (-3 / 4 : ℝ) := Real.rpow_nonneg hτ.1.le _
        exact mul_nonneg hKR_pos.le (by linarith)
      · have hτ_pos : 0 < τ := hτ.1
        have hθ_sq : (x 1) ^ 2 ≤ R ^ 2 := by
          change |x 1| ≤ R at hxR
          rw [← sq_abs]
          nlinarith [abs_nonneg (x 1)]
        have hθ_4 : (x 1) ^ 4 ≤ R ^ 4 := by
          have h1 : ((x 1) ^ 2) ^ 2 ≤ (R ^ 2) ^ 2 := by nlinarith [sq_nonneg (x 1)]
          linarith [show ((x 1) ^ 2) ^ 2 = (x 1) ^ 4 by ring,
            show (R ^ 2) ^ 2 = R ^ 4 by ring]
        have hA_le : gowdyARem τ (x 1) ≤ 3 + R ^ 2 := by
          have h := (le_abs_self _).trans (abs_gowdyARem_le hτ.1 hτ.2 (x 1))
          linarith
        have hpsi_abs : |gowdyPsiRem τ| ≤ 1 := abs_gowdyPsiRem_le_one hτ.1 hτ.2
        have hpsi_lo1 : -2 ≤ -2 * gowdyPsiRem τ := by linarith [(abs_le.mp hpsi_abs).2]
        have hpsi_lo2 : -2 ≤ 2 * gowdyPsiRem τ := by linarith [(abs_le.mp hpsi_abs).1]
        have hKR_sq : K_R ^ 2 = Real.exp (8 + 2 * R ^ 2) * Real.rpow 2 B := by
          have h2sq : (Real.rpow 2 (B / 2)) ^ 2 = Real.rpow 2 B := by
            rw [sq, rpow_add_pos two_pos]; congr 1; ring
          have hexp_sq : (Real.exp (4 + R ^ 2)) ^ 2 = Real.exp (8 + 2 * R ^ 2) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          calc K_R ^ 2 = (Real.exp (4 + R ^ 2)) ^ 2 * (Real.rpow 2 (B / 2)) ^ 2 := mul_pow _ _ 2
            _ = Real.exp (8 + 2 * R ^ 2) * Real.rpow 2 B := by rw [hexp_sq, h2sq]
        have hMR_sq_ge : Real.exp (8 + 2 * R ^ 2) *
            (Real.rpow 2 B * (Real.rpow τ (-3 / 2 : ℝ) + 1)) ≤ (M_R τ) ^ 2 := by
          have hr_sq : (Real.rpow τ (-3 / 4 : ℝ)) ^ 2 = Real.rpow τ (-3 / 2 : ℝ) := by
            rw [sq, rpow_add_pos hτ_pos]; norm_num
          have hr_nn : 0 ≤ Real.rpow τ (-3 / 4 : ℝ) := Real.rpow_nonneg hτ_pos.le _
          have h1 : Real.rpow τ (-3 / 2 : ℝ) + 1 ≤ (Real.rpow τ (-3 / 4 : ℝ) + 1) ^ 2 := by
            rw [← hr_sq]; nlinarith
          calc Real.exp (8 + 2 * R ^ 2) * (Real.rpow 2 B * (Real.rpow τ (-3 / 2 : ℝ) + 1))
              = K_R ^ 2 * (Real.rpow τ (-3 / 2 : ℝ) + 1) := by rw [hKR_sq]; ring
            _ ≤ K_R ^ 2 * (Real.rpow τ (-3 / 4 : ℝ) + 1) ^ 2 :=
                mul_le_mul_of_nonneg_left h1 (sq_nonneg K_R)
            _ = (M_R τ) ^ 2 := by dsimp [M_R]; ring
        have hMR_ge1 : 1 ≤ (M_R τ) ^ 2 := by
          have h1 : 1 ≤ Real.exp (8 + 2 * R ^ 2) := Real.one_le_exp (by positivity)
          have h2 : 1 ≤ Real.rpow 2 B := Real.one_le_rpow (by norm_num) hB_nn
          have hr32_nn : 0 ≤ Real.rpow τ (-3 / 2 : ℝ) := Real.rpow_nonneg hτ_pos.le _
          have h3 : 1 ≤ Real.rpow τ (-3 / 2 : ℝ) + 1 := by linarith
          have h23 : 1 ≤ Real.rpow 2 B * (Real.rpow τ (-3 / 2 : ℝ) + 1) := by nlinarith
          exact (by nlinarith : (1 : ℝ) ≤ Real.exp (8 + 2 * R ^ 2) *
            (Real.rpow 2 B * (Real.rpow τ (-3 / 2 : ℝ) + 1))).trans hMR_sq_ge
        let W : ℝ := (Real.rpow τ (gowdyQ (x 1)) * Real.exp (gowdyARem τ (x 1))) ^ 2
        have h0_w : W ≤ (M_R τ) ^ 2 *
            (Real.rpow τ (gowdyAlpha 0 x + gowdyAlpha 0 x) * Real.exp (-2 * gowdyPsiRem τ)) :=
          gowdy_slab_term_le hτ
            (by dsimp [gowdyQ, gowdyAlpha]; nlinarith [sq_nonneg (x 1), sq_nonneg ((x 1) ^ 2)])
            (by dsimp [gowdyQ, gowdyAlpha]; nlinarith [sq_nonneg (x 1), sq_nonneg ((x 1) ^ 2)])
            hA_le hpsi_lo1 hMR_sq_ge
        have h2_w : W ≤ (M_R τ) ^ 2 *
            (Real.rpow τ (gowdyAlpha 2 x + gowdyAlpha 2 x) * Real.exp (2 * gowdyPsiRem τ)) :=
          gowdy_slab_term_le hτ
            (by dsimp [gowdyQ, gowdyAlpha]; nlinarith [sq_nonneg (x 1), sq_nonneg ((x 1) ^ 2)])
            (by dsimp [gowdyQ, gowdyAlpha]; nlinarith [sq_nonneg (x 1), sq_nonneg ((x 1) ^ 2)])
            hA_le hpsi_lo2 hMR_sq_ge
        have hterm0 : W * (ξ 0) ^ 2 ≤
            (M_R τ) ^ 2 * (Real.rpow τ (gowdyAlpha 0 x + gowdyAlpha 0 x) *
              Real.exp (-2 * gowdyPsiRem τ) * (ξ 0) ^ 2) := by
          rw [← mul_assoc ((M_R τ) ^ 2)]
          exact mul_le_mul_of_nonneg_right h0_w (sq_nonneg (ξ 0))
        have hterm1 : W * (ξ 1) ^ 2 ≤
            (M_R τ) ^ 2 * (Real.rpow τ (gowdyAlpha 1 x + gowdyAlpha 1 x) *
              Real.exp (2 * gowdyARem τ (x 1)) * (ξ 1) ^ 2) := by
          have hrp_sq : (Real.rpow τ (gowdyQ (x 1))) ^ 2 =
              Real.rpow τ (gowdyAlpha 1 x + gowdyAlpha 1 x) := by
            rw [sq, rpow_add_pos hτ_pos]; rfl
          have hexp2 : (Real.exp (gowdyARem τ (x 1))) ^ 2 = Real.exp (2 * gowdyARem τ (x 1)) := by
            rw [← Real.exp_nat_mul]; norm_num
          have hEq : W = Real.rpow τ (gowdyAlpha 1 x + gowdyAlpha 1 x) *
              Real.exp (2 * gowdyARem τ (x 1)) := by
            calc W = (Real.rpow τ (gowdyQ (x 1))) ^ 2 * (Real.exp (gowdyARem τ (x 1))) ^ 2 :=
                  mul_pow _ _ 2
              _ = Real.rpow τ (gowdyAlpha 1 x + gowdyAlpha 1 x) *
                    Real.exp (2 * gowdyARem τ (x 1)) := by rw [hrp_sq, hexp2]
          rw [hEq]
          have hnn : 0 ≤ Real.rpow τ (gowdyAlpha 1 x + gowdyAlpha 1 x) *
              Real.exp (2 * gowdyARem τ (x 1)) * (ξ 1) ^ 2 :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg hτ_pos.le _) (Real.exp_pos _).le)
              (sq_nonneg _)
          nlinarith
        have hterm2 : W * (ξ 2) ^ 2 ≤
            (M_R τ) ^ 2 * (Real.rpow τ (gowdyAlpha 2 x + gowdyAlpha 2 x) *
              Real.exp (2 * gowdyPsiRem τ) * (ξ 2) ^ 2) := by
          rw [← mul_assoc ((M_R τ) ^ 2)]
          exact mul_le_mul_of_nonneg_right h2_w (sq_nonneg (ξ 2))
        have hlhs : (‖ξ‖ * (Real.rpow τ (gowdyKasnerCollar.q_exp x) *
            gowdyKasnerCollar.N_lapse τ x)) ^ 2 =
            W * (ξ 0) ^ 2 + W * (ξ 1) ^ 2 + W * (ξ 2) ^ 2 := by
          rw [mul_pow, PiLp.norm_sq_eq_of_L2]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          dsimp [W, gowdyKasnerCollar, gowdyLapse]
          ring
        have hrhs : (M_R τ) ^ 2 *
            (∑ i : Fin 3, ∑ j : Fin 3,
              Real.rpow τ (gowdyKasnerCollar.α_exp i x + gowdyKasnerCollar.α_exp j x) *
                gowdyKasnerCollar.A_sp τ x i j * ξ i * ξ j) =
            (M_R τ) ^ 2 * (Real.rpow τ (gowdyAlpha 0 x + gowdyAlpha 0 x) *
              Real.exp (-2 * gowdyPsiRem τ) * (ξ 0) ^ 2) +
            (M_R τ) ^ 2 * (Real.rpow τ (gowdyAlpha 1 x + gowdyAlpha 1 x) *
              Real.exp (2 * gowdyARem τ (x 1)) * (ξ 1) ^ 2) +
            (M_R τ) ^ 2 * (Real.rpow τ (gowdyAlpha 2 x + gowdyAlpha 2 x) *
              Real.exp (2 * gowdyPsiRem τ) * (ξ 2) ^ 2) := by
          simp only [Fin.sum_univ_three]
          dsimp only [gowdyKasnerCollar, gowdyASp, Fin.isValue]
          simp only [Fin.reduceEq, and_self, false_and, and_false, ↓reduceIte,
            mul_zero, zero_mul, add_zero, zero_add]
          ring
        rw [hlhs, hrhs]
        linarith

/-- **Part 4(a) of the Headline Theorem (`exists_inhomogeneous_kasner_vacuum_witness`):**
Connected, non-compact smooth 4D pure Einstein vacuum spacetime `(Vec4, gowdyDiagData.metric)`
carrying a global inhomogeneous `AsymptoticallyKasnerCollar4` with spatially varying normalized
vacuum Kasner exponents `p_i(x)`, non-special Lorentz holonomy (`HasNonspecialHolonomyAt4`), and
global future `C⁰`-inextendibility. -/
theorem exists_inhomogeneous_kasner_vacuum_witness :
    ∃ (M : Type) (ts : TopologicalSpace M),
      letI : TopologicalSpace M := ts
      ∃ (_ : T2Space M) (_ : ConnectedSpace M) (_ : NoncompactSpace M)
        (cs : ChartedSpace Vec4 M),
        letI : ChartedSpace Vec4 M := cs
        ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
          (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
          (C : AsymptoticallyKasnerCollar4 g T) (p₀ : M),
          g.IsVacuum ∧
          IsGlobalAsymptoticallyKasnerSpacetime4 C ∧
          HasNonspecialHolonomyAt4 g p₀ ∧
          (∀ x : Vec3, 0 < 1 + C.q_exp x) ∧
          (let p_norm : Fin 3 → Vec3 → ℝ := fun i x => C.α_exp i x / (1 + C.q_exp x)
           (∀ x : Vec3,
             ∑ i : Fin 3, p_norm i x = 1 ∧
             ∑ i : Fin 3, (p_norm i x) ^ 2 = 1 ∧
             p_norm 0 x < 0 ∧ 0 < p_norm 1 x ∧ p_norm 1 x < 1 ∧
             0 < p_norm 2 x ∧ p_norm 2 x < 1) ∧
           (∃ x y : Vec3, p_norm 0 x ≠ p_norm 0 y)) ∧
          ¬ IsFutureC0Extendible4 g T := by
  have hkasner :
      let p_norm : Fin 3 → Vec3 → ℝ := fun i x =>
        gowdyKasnerCollar.α_exp i x / (1 + gowdyKasnerCollar.q_exp x)
      (∀ x : Vec3,
        ∑ i : Fin 3, p_norm i x = 1 ∧
        ∑ i : Fin 3, (p_norm i x) ^ 2 = 1 ∧
        p_norm 0 x < 0 ∧ 0 < p_norm 1 x ∧ p_norm 1 x < 1 ∧
        0 < p_norm 2 x ∧ p_norm 2 x < 1) ∧
      (∃ x y : Vec3, p_norm 0 x ≠ p_norm 0 y) := by
    dsimp only
    refine ⟨fun x => ?_, ?_⟩
    · have hD : 0 < 1 + gowdyQ (x 1) := one_add_gowdyQ_pos (x 1)
      have hD_ne : 1 + gowdyQ (x 1) ≠ 0 := hD.ne'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Fin.sum_univ_three]
        dsimp [gowdyKasnerCollar, gowdyAlpha]
        have hnum : (-1 / 2 - (x 1) ^ 2 / 4) + gowdyQ (x 1) + (3 / 2 + (x 1) ^ 2 / 4) =
            1 + gowdyQ (x 1) := by ring
        field_simp [hD_ne]; linarith
      · simp only [Fin.sum_univ_three]
        dsimp [gowdyKasnerCollar, gowdyAlpha]
        field_simp [hD_ne]
        dsimp [gowdyQ]; ring
      · dsimp [gowdyKasnerCollar, gowdyAlpha]
        exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg (x 1)]) hD
      · dsimp [gowdyKasnerCollar, gowdyAlpha]
        exact div_pos (gowdyQ_pos (x 1)) hD
      · dsimp [gowdyKasnerCollar, gowdyAlpha]
        exact (div_lt_one hD).mpr (by linarith)
      · dsimp [gowdyKasnerCollar, gowdyAlpha]
        exact div_pos (by positivity) hD
      · dsimp [gowdyKasnerCollar, gowdyAlpha]
        exact (div_lt_one hD).mpr (by
          dsimp [gowdyQ]; nlinarith [sq_nonneg (x 1), sq_nonneg ((x 1) ^ 2)])
    · let x₁ : Vec3 := 0
      let x₂ : Vec3 := WithLp.toLp 2 ![0, 2, 0]
      refine ⟨x₁, x₂, ?_⟩
      have hx₁ : x₁ 1 = 0 := rfl
      have hx₂ : x₂ 1 = 2 := rfl
      dsimp [gowdyKasnerCollar, gowdyAlpha, gowdyQ]
      rw [hx₁, hx₂]
      norm_num
  have hno_ext : ¬ IsFutureC0Extendible4 gowdyDiagData.metric gowdyDiagData.timeOrient :=
    not_isFutureC0Extendible4_of_globalAsymptoticallyKasner
      gowdyDiagData.metric gowdyDiagData.timeOrient gowdyKasnerCollar
      isGlobalAsymptoticallyKasner_gowdyKasnerCollar
  exact ⟨Vec4, inferInstance, inferInstance, inferInstance, noncompactSpace_vec4,
    inferInstance, inferInstance, gowdyDiagData.metric, gowdyDiagData.timeOrient,
    gowdyKasnerCollar, gowdyDiagData.chart.symm gowdyHolonomyTargetPt,
    gowdyDiagData_isVacuum, isGlobalAsymptoticallyKasner_gowdyKasnerCollar,
    gowdyDiagData_hasNonspecialHolonomy, fun x => one_add_gowdyQ_pos (x 1),
    hkasner, hno_ext⟩

end TruthMines.Results.AsymptoticallyKasnerInextendibility
