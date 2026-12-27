module

public import TruthMines.Results.CompactPastVacuumCauchyHorizon.CompactPastAttachment
public import TruthMines.Core.Geometry.Lorentzian.FlatModelConnection
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.SecondForm
public import TruthMines.Core.Geometry.Lorentzian.CauchySplitting.TimelikeField
public import TruthMines.VacuumTrappedSurfaces.InitialDataChart
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Flat-Misner Causal-Cone Embedding and Bifurcating Smooth Taub–Misner Vacuum Horizon Collars

Proves the complete four-dimensional Lorentzian spacetime half of
`Claim.unconditional_af_pure_vacuum_compact_past_cauchy_horizon` directly on any smooth connected
Hausdorff second-countable 3-manifold `S` carrying a global continuous circle projection
`π_S1 : S → Circle` and a solid-torus atlas chart `c_tor` on which the initial data coincide with
the flat-Misner slice `(dx² + dy² + 25 dθ², +25 dθ²)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

open Set Filter Topology Bundle Finset
open scoped Manifold ContDiff Real BigOperators Classical
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.CompactPastVacuumCauchyHorizon

local notation "I₃" => 𝓘(ℝ, Vec3)
local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ### 1. Constant Null-Minkowski Model Metric on `Vec4` and Vanishing Intrinsic Ricci Tensor -/

/-- Constant null-Minkowski bilinear form `η_null(u, v) = -(u₀ v₁ + u₁ v₀)/2 + u₂ v₂ + u₃ v₃`
on `Vec4 = ℝ⁴`. -/
def nullMinkowskiBilin4 : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ :=
  -(1 / 2 : ℝ) • ((EuclideanSpace.proj (0 : Fin 4)).smulRight (EuclideanSpace.proj (1 : Fin 4)) +
      (EuclideanSpace.proj (1 : Fin 4)).smulRight (EuclideanSpace.proj (0 : Fin 4))) +
    (EuclideanSpace.proj (2 : Fin 4)).smulRight (EuclideanSpace.proj (2 : Fin 4)) +
    (EuclideanSpace.proj (3 : Fin 4)).smulRight (EuclideanSpace.proj (3 : Fin 4))

lemma nullMinkowskiBilin4_apply (u v : Vec4) :
    nullMinkowskiBilin4 u v =
      -(1 / 2 : ℝ) * (u 0 * v 1 + u 1 * v 0) + u 2 * v 2 + u 3 * v 3 := by
  simp [nullMinkowskiBilin4, EuclideanSpace.proj]
  ring

/-- Smoothness of a bilinear tangent section on `Vec4` whose underlying bilinear-form map
`B : Vec4 → (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)` is `C^∞`. -/
lemma bilinearSection_smooth_of_contDiff4
    (B : Vec4 → (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ))
    (hB : ContDiff ℝ ∞ B) :
    ContMDiff I₄ (ModelWithCorners.prod I₄ 𝓘(ℝ, Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)) ∞
      (fun x : Vec4 => TotalSpace.mk' (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)
        (E := fun y : Vec4 => TangentSpace I₄ y →L[ℝ] TangentSpace I₄ y →L[ℝ] ℝ) x (B x)) :=
  AtlasChart.bilinearSection_smooth_of_fields (fun x : Vec4 => (B x :
      TangentSpace I₄ x →L[ℝ] TangentSpace I₄ x →L[ℝ] ℝ))
    fun c hc x hx u v => by
      have hfu : ContMDiffAt I₄ I₄ ∞ (fun q : Vec4 => (AtlasChart.field c u q : Vec4)) x :=
        ((contMDiff_snd_tangentBundle_modelSpace (n := ∞) Vec4 I₄).contMDiffAt).comp x
          (AtlasChart.field_smooth c hc u hx)
      have hfv : ContMDiffAt I₄ I₄ ∞ (fun q : Vec4 => (AtlasChart.field c v q : Vec4)) x :=
        ((contMDiff_snd_tangentBundle_modelSpace (n := ∞) Vec4 I₄).contMDiffAt).comp x
          (AtlasChart.field_smooth c hc v hx)
      have hBx : ContMDiffAt I₄ 𝓘(ℝ, Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) ∞ B x :=
        hB.contMDiff.contMDiffAt
      exact (hBx.clm_apply hfu).clm_apply hfv

/-- Smoothness of a bilinear tangent section on an open submanifold `O : Opens Vec4` whose
underlying bilinear-form map `B : Vec4 → (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)` is `C^∞` on `O`. -/
lemma bilinearSection_smooth_of_contDiffOn_opens4
    (O : TopologicalSpace.Opens Vec4) [Nonempty O]
    (B : Vec4 → (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ))
    (hB : ContDiffOn ℝ ∞ B (O : Set Vec4)) :
    ContMDiff I₄ (ModelWithCorners.prod I₄ 𝓘(ℝ, Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)) ∞
      (fun p : O => TotalSpace.mk' (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)
        (E := fun y : O => TangentSpace I₄ y →L[ℝ] TangentSpace I₄ y →L[ℝ] ℝ) p (B p.1)) :=
  AtlasChart.bilinearSection_smooth_of_fields (fun p : O => (B p.1 :
      TangentSpace I₄ p →L[ℝ] TangentSpace I₄ p →L[ℝ] ℝ))
    fun c hc p hp u v => by
      have hsub : ContMDiff I₄ I₄ ∞ (Subtype.val : O → Vec4) := contMDiff_subtype_val
      have hvec (w : Vec4) : ContMDiffAt I₄ I₄ ∞
          (fun q : O => (AtlasChart.field c w q : Vec4)) p := by
        have ht := ((contMDiff_snd_tangentBundle_modelSpace (n := ∞) Vec4 I₄).comp
          (hsub.contMDiff_tangentMap (by simp))).contMDiffAt.comp p
          (AtlasChart.field_smooth c hc w hp)
        refine ht.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
        change (AtlasChart.field c w q : Vec4) =
          (mfderiv I₄ I₄ (Subtype.val : O → Vec4) q (AtlasChart.field c w q) : Vec4)
        exact (opens_mfderiv_subtypeVal O q (AtlasChart.field c w q)).symm
      have hBp : ContMDiffAt I₄ 𝓘(ℝ, Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) ∞ (fun q : O => B q.1) p :=
        ((hB.contMDiffOn.contMDiffAt (O.isOpen.mem_nhds p.2)).comp p hsub.contMDiffAt)
      exact (hBp.clm_apply (hvec u)).clm_apply (hvec v)

/-- Constant null-Minkowski `LorentzianMetric` on `Vec4`. -/
def nullMinkowskiMetric4 : LorentzianMetric I₄ Vec4 where
  form := fun _ => nullMinkowskiBilin4
  smooth_form := bilinearSection_smooth_of_contDiff4 (fun _ => nullMinkowskiBilin4) contDiff_const
  symmetric := by
    intro _ (u : Vec4) (v : Vec4)
    change nullMinkowskiBilin4 u v = nullMinkowskiBilin4 v u
    simp only [nullMinkowskiBilin4_apply]; ring
  nondegenerate := by
    intro _ (u : Vec4) (v : Vec4) huv
    have hdiff : ∀ w : Vec4, nullMinkowskiBilin4 (u - v) w = 0 := fun w => by
      have := congrArg (fun L : Vec4 →L[ℝ] ℝ => L w) huv
      change nullMinkowskiBilin4 u w = nullMinkowskiBilin4 v w at this
      rw [map_sub, sub_apply, sub_eq_zero]
      exact this
    have h0 : u 0 = v 0 := by
      have := hdiff (basisVec4 1)
      rw [nullMinkowskiBilin4_apply] at this
      simp [basisVec4] at this
      linarith
    have h1 : u 1 = v 1 := by
      have := hdiff (basisVec4 0)
      rw [nullMinkowskiBilin4_apply] at this
      simp [basisVec4] at this
      linarith
    have h2 : u 2 = v 2 := by
      have := hdiff (basisVec4 2)
      rw [nullMinkowskiBilin4_apply] at this
      simp [basisVec4] at this
      linarith
    have h3 : u 3 = v 3 := by
      have := hdiff (basisVec4 3)
      rw [nullMinkowskiBilin4_apply] at this
      simp [basisVec4] at this
      linarith
    exact PiLp.ext fun i => by fin_cases i <;> assumption
  index_one := by
    intro _
    let t : Vec4 := basisVec4 0 + basisVec4 1
    refine ⟨t, ?_, ?_⟩
    · change nullMinkowskiBilin4 t t = -1
      rw [nullMinkowskiBilin4_apply]
      simp [t, basisVec4]
      norm_num
    · intro (u : Vec4) horth hne
      change nullMinkowskiBilin4 t u = 0 at horth
      change 0 < nullMinkowskiBilin4 u u
      have hu1 : u 1 = -u 0 := by
        rw [nullMinkowskiBilin4_apply] at horth
        simp [t, basisVec4] at horth
        linarith
      have hquad : nullMinkowskiBilin4 u u = (u 0) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by
        rw [nullMinkowskiBilin4_apply, hu1]; ring
      rw [hquad]
      by_contra hle
      push Not at hle
      have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 2), sq_nonneg (u 3)]
      have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 2), sq_nonneg (u 3)]
      have h3 : u 3 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 2), sq_nonneg (u 3)]
      exact hne (PiLp.ext fun i => by fin_cases i <;> simp [h0, hu1, h2, h3])

/-- `nullMinkowskiMetric4` solves the 4D Einstein vacuum equations (`Ric = 0`) everywhere on `Vec4`. -/
theorem nullMinkowskiMetric4_isVacuum : nullMinkowskiMetric4.IsVacuum := by
  refine ⟨AtlasConnection.chosenFlat (E := Vec4) (M := Vec4),
    AtlasConnection.chosenFlat_model_compatible_constant nullMinkowskiMetric4.toPseudoRiemannianMetric
      (fun _ _ => rfl),
    AtlasConnection.chosenFlat_torsion,
    AtlasConnection.chosenFlat_model_contMDiffOn,
    AtlasConnection.chosenFlat_model_ricci_zero⟩

/-! ### 2. Topological `Circle` Winding Obstruction via Discrete `Complex.arg` Telescoping -/

private lemma circle_ratio_re_pos_and_abs_arg_lt {u v : Circle}
    (hdist : ‖(u : ℂ) - (v : ℂ)‖ < (1 / 2 : ℝ)) :
    0 < ((u * v⁻¹ : Circle) : ℂ).re ∧
      |Complex.arg ((u * v⁻¹ : Circle) : ℂ)| < Real.pi / 2 := by
  have hv_norm : ‖(v : ℂ)‖ = 1 := Circle.norm_coe v
  have hv_ne : (v : ℂ) ≠ 0 := fun h => by rw [h, norm_zero] at hv_norm; norm_num at hv_norm
  have hprod : ((u * v⁻¹ : Circle) : ℂ) - 1 = ((u : ℂ) - (v : ℂ)) * (v : ℂ)⁻¹ := by
    change (u : ℂ) * (v : ℂ)⁻¹ - 1 = _
    rw [sub_mul, mul_inv_cancel₀ hv_ne]
  have hnorm_sub : ‖((u * v⁻¹ : Circle) : ℂ) - 1‖ < (1 / 2 : ℝ) := by
    rw [hprod, norm_mul, norm_inv, hv_norm, inv_one, mul_one]
    exact hdist
  have hre_sub : |(((u * v⁻¹ : Circle) : ℂ) - 1).re| ≤ ‖((u * v⁻¹ : Circle) : ℂ) - 1‖ :=
    Complex.abs_re_le_norm _
  have hre_pos : 0 < ((u * v⁻¹ : Circle) : ℂ).re := by
    have h1 := (abs_le.mp hre_sub).1
    simp only [Complex.sub_re, Complex.one_re] at h1
    linarith
  exact ⟨hre_pos, Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)⟩

private lemma arg_exp_of_mem_Ioc {θ : ℝ} (hgt : -Real.pi < θ) (hle : θ ≤ Real.pi) :
    Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  rw [Complex.arg_exp_mul_I]
  exact (toIocMod_eq_iff Real.two_pi_pos).mpr ⟨⟨by linarith, by linarith⟩, 0, by ring⟩

private lemma arg_mul_eq_add_of_abs_lt_pi {z₁ z₂ : Circle}
    (h1 : |Complex.arg (z₁ : ℂ)| < Real.pi / 2)
    (h2 : |Complex.arg (z₂ : ℂ)| < Real.pi / 2) :
    Complex.arg ((z₁ * z₂ : Circle) : ℂ) = Complex.arg (z₁ : ℂ) + Complex.arg (z₂ : ℂ) := by
  have hexp1 : Complex.exp ((Complex.arg (z₁ : ℂ) : ℂ) * Complex.I) = (z₁ : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (z₁ : ℂ)
    rw [Circle.norm_coe z₁, Complex.ofReal_one, one_mul] at h
    exact h
  have hexp2 : Complex.exp ((Complex.arg (z₂ : ℂ) : ℂ) * Complex.I) = (z₂ : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (z₂ : ℂ)
    rw [Circle.norm_coe z₂, Complex.ofReal_one, one_mul] at h
    exact h
  have hprod : ((z₁ * z₂ : Circle) : ℂ) =
      Complex.exp (((Complex.arg (z₁ : ℂ) + Complex.arg (z₂ : ℂ) : ℝ) : ℂ) * Complex.I) := by
    change (z₁ : ℂ) * (z₂ : ℂ) = _
    conv_lhs => rw [← hexp1, ← hexp2]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hprod]
  exact arg_exp_of_mem_Ioc
    (by linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).1])
    (by linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).2])

/-- **No-Retraction / Winding Obstruction on `Circle`**:
No continuous homotopy `H : ℝ × ℝ → Circle` on `[0, 1] × [0, 2π]` satisfying
`H(τ, 2π) = H(τ, 0)` for all `τ ∈ [0, 1]` and `H(0, θ) = Circle.exp θ` for all `θ ∈ [0, 2π]`
can map `H(1, [0, 2π])` into a hemisphere `{z : Circle | ‖(z : ℂ) - (z₀ : ℂ)‖ < 1 / 2}`. -/
theorem not_circle_homotopic_exp_to_arc
    (H : ℝ × ℝ → Circle)
    (hcont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)))
    (hper : ∀ τ ∈ Icc (0 : ℝ) 1, H (τ, 2 * Real.pi) = H (τ, 0))
    (hzero : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), H (0, θ) = Circle.exp θ)
    (z₀ : Circle)
    (hone : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖(H (1, θ) : ℂ) - (z₀ : ℂ)‖ < (1 / 2 : ℝ)) :
    False := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn (fun p => (H p : ℂ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    hK.uniformContinuousOn_of_continuous (continuous_subtype_val.comp_continuousOn hcont)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (1 / 4 : ℝ) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 5 ((2 * Real.pi) / δ))
  let N : ℕ := N₀ + 5
  have hN_pos : 0 < N := by omega
  have hN_ge5 : 5 ≤ N := by omega
  have hN_step : (2 * Real.pi) / (N : ℝ) < δ := by
    have hgt : (2 * Real.pi) / δ < (N : ℝ) := by
      have : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : N₀ < N)
      exact lt_trans (lt_of_le_of_lt (le_max_right _ _) hN₀) this
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < N)).mpr
      ((div_lt_iff₀ hδ_pos).mp hgt |>.trans_eq (mul_comm _ _))
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / δ)
  let M : ℕ := M₀ + 1
  have hM_pos : 0 < M := by omega
  have hM_step : (1 : ℝ) / (M : ℝ) < δ := by
    have hgt : 1 / δ < (M : ℝ) := by
      have : (M₀ : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : M₀ < M)
      exact lt_trans hM₀ this
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < M)).mpr
      ((div_lt_iff₀ hδ_pos).mp hgt |>.trans_eq (mul_comm _ _))
  let τ : ℕ → ℝ := fun k => (k : ℝ) / (M : ℝ)
  let θ : ℕ → ℝ := fun j => (2 * Real.pi) * (j : ℝ) / (N : ℝ)
  have hτ_mem : ∀ k ≤ M, τ k ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < M)).mpr (by exact_mod_cast hk)⟩
  have hθ_mem : ∀ j ≤ N, θ j ∈ Icc (0 : ℝ) (2 * Real.pi) := fun j hj => by
    refine ⟨by positivity, ?_⟩
    have hjN : (j : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < N)).mpr (by exact_mod_cast hj)
    calc (2 * Real.pi) * (j : ℝ) / (N : ℝ)
        = (2 * Real.pi) * ((j : ℝ) / (N : ℝ)) := by ring
      _ ≤ (2 * Real.pi) * 1 := mul_le_mul_of_nonneg_left hjN Real.two_pi_pos.le
      _ = 2 * Real.pi := mul_one _
  have hθ_end : θ N = 2 * Real.pi := by
    dsimp only [θ]
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    field_simp
  have hθ_zero : θ 0 = 0 := by simp [θ]
  have hstep_θ : ∀ k ≤ M, ∀ j < N,
      ‖(H (τ k, θ (j + 1)) : ℂ) - (H (τ k, θ j) : ℂ)‖ < (1 / 2 : ℝ) := by
    intro k hk j hj
    have hd : dist (τ k, θ (j + 1)) (τ k, θ j) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      have hdiff : θ (j + 1) - θ j = (2 * Real.pi) / (N : ℝ) := by
        dsimp only [θ]; push_cast; ring
      rw [hdiff, abs_of_pos (div_pos Real.two_pi_pos (by positivity))]
      exact max_lt hδ_pos hN_step
    have hu := hδ (τ k, θ (j + 1)) ⟨hτ_mem k hk, hθ_mem (j + 1) (by omega)⟩
      (τ k, θ j) ⟨hτ_mem k hk, hθ_mem j (by omega)⟩ hd
    rw [Complex.dist_eq] at hu
    linarith
  have hstep_τ : ∀ k < M, ∀ j ≤ N,
      ‖(H (τ (k + 1), θ j) : ℂ) - (H (τ k, θ j) : ℂ)‖ < (1 / 2 : ℝ) := by
    intro k hk j hj
    have hd : dist (τ (k + 1), θ j) (τ k, θ j) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      have hdiff : τ (k + 1) - τ k = 1 / (M : ℝ) := by
        dsimp only [τ]; push_cast; ring
      rw [hdiff, abs_of_pos (div_pos one_pos (by positivity))]
      exact max_lt hM_step hδ_pos
    have hu := hδ (τ (k + 1), θ j) ⟨hτ_mem (k + 1) (by omega), hθ_mem j hj⟩
      (τ k, θ j) ⟨hτ_mem k (by omega), hθ_mem j hj⟩ hd
    rw [Complex.dist_eq] at hu
    linarith
  let W : ℕ → ℝ := fun k =>
    ∑ j ∈ Finset.range N,
      Complex.arg (((H (τ k, θ (j + 1)) * (H (τ k, θ j))⁻¹ : Circle) : ℂ))
  have hW_step : ∀ k < M, W (k + 1) = W k := by
    intro k hk
    dsimp only [W]
    let v : ℕ → ℝ := fun j =>
      Complex.arg (((H (τ (k + 1), θ j) * (H (τ k, θ j))⁻¹ : Circle) : ℂ))
    have hv_per : v N = v 0 := by
      dsimp only [v]
      rw [hθ_end, hθ_zero, hper (τ (k + 1)) (hτ_mem (k + 1) (by omega)),
        hper (τ k) (hτ_mem k (by omega))]
    have hsq : ∀ j ∈ Finset.range N,
        Complex.arg (((H (τ (k + 1), θ (j + 1)) * (H (τ (k + 1), θ j))⁻¹ : Circle) : ℂ)) -
        Complex.arg (((H (τ k, θ (j + 1)) * (H (τ k, θ j))⁻¹ : Circle) : ℂ)) =
        v (j + 1) - v j := by
      intro j hj
      have hj_lt : j < N := Finset.mem_range.mp hj
      let a := H (τ k, θ j)
      let b := H (τ k, θ (j + 1))
      let c := H (τ (k + 1), θ j)
      let d := H (τ (k + 1), θ (j + 1))
      have hab := (circle_ratio_re_pos_and_abs_arg_lt (hstep_θ k (by omega) j hj_lt)).2
      have hcd := (circle_ratio_re_pos_and_abs_arg_lt (hstep_θ (k + 1) (by omega) j hj_lt)).2
      have hca := (circle_ratio_re_pos_and_abs_arg_lt (hstep_τ k hk j (by omega))).2
      have hdb := (circle_ratio_re_pos_and_abs_arg_lt (hstep_τ k hk (j + 1) (by omega))).2
      have hid1 : (d * c⁻¹ : Circle) * (c * a⁻¹ : Circle) =
          (d * b⁻¹ : Circle) * (b * a⁻¹ : Circle) := by group
      have harg_eq := congrArg (fun z : Circle => Complex.arg (z : ℂ)) hid1
      rw [arg_mul_eq_add_of_abs_lt_pi hcd hca, arg_mul_eq_add_of_abs_lt_pi hdb hab] at harg_eq
      dsimp only [a, b, c, d, v] at harg_eq ⊢
      linarith
    have hdiff_sum :
        (∑ j ∈ Finset.range N,
          Complex.arg (((H (τ (k + 1), θ (j + 1)) * (H (τ (k + 1), θ j))⁻¹ : Circle) : ℂ))) -
        (∑ j ∈ Finset.range N,
          Complex.arg (((H (τ k, θ (j + 1)) * (H (τ k, θ j))⁻¹ : Circle) : ℂ))) =
        ∑ j ∈ Finset.range N, (v (j + 1) - v j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl hsq
    rw [Finset.sum_range_sub v N, hv_per, sub_self] at hdiff_sum
    linarith
  have hWM_eq_W0 : W M = W 0 := by
    have hind : ∀ k ≤ M, W k = W 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [hW_step k (by omega), ih (by omega)]
    exact hind M le_rfl
  have hW0 : W 0 = 2 * Real.pi := by
    dsimp only [W]
    have hτ0 : τ 0 = 0 := by simp [τ]
    have hterm : ∀ j ∈ Finset.range N,
        Complex.arg (((H (τ 0, θ (j + 1)) * (H (τ 0, θ j))⁻¹ : Circle) : ℂ)) =
        (2 * Real.pi) / (N : ℝ) := by
      intro j hj
      have hj_lt : j < N := Finset.mem_range.mp hj
      rw [hτ0, hzero (θ (j + 1)) (hθ_mem (j + 1) (by omega)),
        hzero (θ j) (hθ_mem j (by omega))]
      have hexp_mul : ((Circle.exp (θ (j + 1)) * (Circle.exp (θ j))⁻¹ : Circle) : ℂ) =
          Complex.exp ((((2 * Real.pi) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
        have hdiff : θ (j + 1) - θ j = (2 * Real.pi) / (N : ℝ) := by
          dsimp only [θ]; push_cast; ring
        have hce : (Circle.exp (θ (j + 1)) * (Circle.exp (θ j))⁻¹ : Circle) =
            Circle.exp (θ (j + 1) - θ j) := by
          rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg]
        rw [hce, hdiff, Circle.coe_exp]
      rw [hexp_mul]
      have hpos : -Real.pi < (2 * Real.pi) / (N : ℝ) := by
        linarith [div_pos Real.two_pi_pos (by positivity : (0 : ℝ) < N), Real.pi_pos]
      have hle_pi : (2 * Real.pi) / (N : ℝ) ≤ Real.pi := by
        have h5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge5
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < N)]
        nlinarith [Real.pi_pos]
      exact arg_exp_of_mem_Ioc hpos hle_pi
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    field_simp
  have hWM : W M = 0 := by
    dsimp only [W]
    have hτM : τ M = 1 := by
      dsimp only [τ]
      exact div_self (by positivity : (M : ℝ) ≠ 0)
    let φ : ℕ → ℝ := fun j =>
      Complex.arg (((H (1, θ j) * z₀⁻¹ : Circle) : ℂ))
    have hφ_per : φ N = φ 0 := by
      dsimp only [φ]
      rw [hθ_end, hθ_zero, hper 1 ⟨zero_le_one, le_rfl⟩]
    have hterm : ∀ j ∈ Finset.range N,
        Complex.arg (((H (τ M, θ (j + 1)) * (H (τ M, θ j))⁻¹ : Circle) : ℂ)) =
        φ (j + 1) - φ j := by
      intro j hj
      have hj_lt : j < N := Finset.mem_range.mp hj
      rw [hτM]
      let u1 := H (1, θ (j + 1))
      let u0 := H (1, θ j)
      have hb1 := (circle_ratio_re_pos_and_abs_arg_lt (hone (θ (j + 1)) (hθ_mem (j + 1) (by omega)))).2
      have hb0_raw := (circle_ratio_re_pos_and_abs_arg_lt (hone (θ j) (hθ_mem j (by omega)))).2
      have hb0_inv : |Complex.arg (((z₀ * u0⁻¹ : Circle) : ℂ))| < Real.pi / 2 := by
        have hdist_symm : ‖(z₀ : ℂ) - (u0 : ℂ)‖ < (1 / 2 : ℝ) := by
          rw [norm_sub_rev]; exact hone (θ j) (hθ_mem j (by omega))
        exact (circle_ratio_re_pos_and_abs_arg_lt hdist_symm).2
      have hid : (u1 * z₀⁻¹ : Circle) * (z₀ * u0⁻¹ : Circle) = (u1 * u0⁻¹ : Circle) := by group
      have hinv_arg : Complex.arg (((z₀ * u0⁻¹ : Circle) : ℂ)) =
          -Complex.arg (((u0 * z₀⁻¹ : Circle) : ℂ)) := by
        have hprod1 : (u0 * z₀⁻¹ : Circle) * (z₀ * u0⁻¹ : Circle) = 1 := by group
        have h0_sum := (arg_mul_eq_add_of_abs_lt_pi hb0_raw hb0_inv).symm.trans
          (congrArg (fun z : Circle => Complex.arg (z : ℂ)) hprod1)
        simp only [OneMemClass.coe_one, Complex.arg_one] at h0_sum
        linarith
      rw [← hid, arg_mul_eq_add_of_abs_lt_pi hb1 hb0_inv, hinv_arg]
      dsimp only [φ, u1, u0]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub φ N, hφ_per, sub_self]
  linarith [hWM_eq_W0, hW0, hWM, Real.two_pi_pos]


/-! ### 3. Local Polar Diffeomorphism, Solid-Torus Misner Slice, and Smooth Vacuum Metrics -/

/-- Standard unit basis vector `e_i ∈ ℝ³`. -/
def basisVec3' (i : Fin 3) : Vec3 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Build `w ∈ Vec3` from `(w₀, w₁, w₂)`. -/
def mkVec3 (a b c : ℝ) : Vec3 :=
  a • basisVec3' 0 + b • basisVec3' 1 + c • basisVec3' 2

@[simp] lemma mkVec3_zero (a b c : ℝ) : mkVec3 a b c 0 = a := by simp [mkVec3, basisVec3']
@[simp] lemma mkVec3_one (a b c : ℝ) : mkVec3 a b c 1 = b := by simp [mkVec3, basisVec3']
@[simp] lemma mkVec3_two (a b c : ℝ) : mkVec3 a b c 2 = c := by simp [mkVec3, basisVec3']

lemma contDiff_mkVec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun x => mkVec3 (f x) (g x) (h x)) :=
  ((hf.smul contDiff_const).add (hg.smul contDiff_const)).add (hh.smul contDiff_const)

lemma contDiffOn_mkVec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {f g h : E → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) (hh : ContDiffOn ℝ ∞ h s) :
    ContDiffOn ℝ ∞ (fun x => mkVec3 (f x) (g x) (h x)) s :=
  ((hf.smul contDiffOn_const).add (hg.smul contDiffOn_const)).add (hh.smul contDiffOn_const)

/-- Build `Y ∈ Vec4` from `(y₀, y₁, y₂, y₃)`. -/
def mkVec4 (a b c d : ℝ) : Vec4 :=
  a • basisVec4 0 + b • basisVec4 1 + c • basisVec4 2 + d • basisVec4 3

@[simp] lemma mkVec4_zero (a b c d : ℝ) : mkVec4 a b c d 0 = a := by simp [mkVec4, basisVec4]
@[simp] lemma mkVec4_one (a b c d : ℝ) : mkVec4 a b c d 1 = b := by simp [mkVec4, basisVec4]
@[simp] lemma mkVec4_two (a b c d : ℝ) : mkVec4 a b c d 2 = c := by simp [mkVec4, basisVec4]
@[simp] lemma mkVec4_three (a b c d : ℝ) : mkVec4 a b c d 3 = d := by simp [mkVec4, basisVec4]

lemma contDiff_mkVec4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ f₃ : E → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) (h₃ : ContDiff ℝ ∞ f₃) :
    ContDiff ℝ ∞ (fun x => mkVec4 (f₀ x) (f₁ x) (f₂ x) (f₃ x)) :=
  (((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add
    (h₂.smul contDiff_const)).add (h₃.smul contDiff_const)

lemma contDiffOn_mkVec4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {f₀ f₁ f₂ f₃ : E → ℝ}
    (h₀ : ContDiffOn ℝ ∞ f₀ s) (h₁ : ContDiffOn ℝ ∞ f₁ s)
    (h₂ : ContDiffOn ℝ ∞ f₂ s) (h₃ : ContDiffOn ℝ ∞ f₃ s) :
    ContDiffOn ℝ ∞ (fun x => mkVec4 (f₀ x) (f₁ x) (f₂ x) (f₃ x)) s :=
  (((h₀.smul contDiffOn_const).add (h₁.smul contDiffOn_const)).add
    (h₂.smul contDiffOn_const)).add (h₃.smul contDiffOn_const)

lemma hasFDerivAt_mkVec4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ f₃ : E → ℝ} {L₀ L₁ L₂ L₃ : E →L[ℝ] ℝ} {x : E}
    (h₀ : HasFDerivAt f₀ L₀ x) (h₁ : HasFDerivAt f₁ L₁ x)
    (h₂ : HasFDerivAt f₂ L₂ x) (h₃ : HasFDerivAt f₃ L₃ x) :
    HasFDerivAt (fun z => mkVec4 (f₀ z) (f₁ z) (f₂ z) (f₃ z))
      (L₀.smulRight (basisVec4 0) + L₁.smulRight (basisVec4 1) +
       L₂.smulRight (basisVec4 2) + L₃.smulRight (basisVec4 3)) x := by
  unfold mkVec4
  exact (((h₀.smul_const (basisVec4 0)).add (h₁.smul_const (basisVec4 1))).add
    (h₂.smul_const (basisVec4 2))).add (h₃.smul_const (basisVec4 3))

/-- Continuous linear time projection `Y ↦ Y 0` on `Vec4`. -/
def timeProj4 : Vec4 →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 4)

/-- Continuous linear spatial projection `Y ↦ (Y 1, Y 2, Y 3) ∈ Vec3` on `Vec4`. -/
def spaceProj4 : Vec4 →L[ℝ] Vec3 :=
  (EuclideanSpace.proj (1 : Fin 4)).smulRight (basisVec3' 0) +
  (EuclideanSpace.proj (2 : Fin 4)).smulRight (basisVec3' 1) +
  (EuclideanSpace.proj (3 : Fin 4)).smulRight (basisVec3' 2)

@[simp] lemma spaceProj4_zero (Y : Vec4) : spaceProj4 Y 0 = Y 1 := by
  simp [spaceProj4, EuclideanSpace.proj, basisVec3']
@[simp] lemma spaceProj4_one (Y : Vec4) : spaceProj4 Y 1 = Y 2 := by
  simp [spaceProj4, EuclideanSpace.proj, basisVec3']
@[simp] lemma spaceProj4_two (Y : Vec4) : spaceProj4 Y 2 = Y 3 := by
  simp [spaceProj4, EuclideanSpace.proj, basisVec3']

/-- Continuous linear embedding `(t, w) ↦ (t, w₀, w₁, w₂) ∈ Vec4`. -/
def mkTimeSpace4 (t : ℝ) (w : Vec3) : Vec4 :=
  mkVec4 t (w 0) (w 1) (w 2)

@[simp] lemma timeProj4_mkTimeSpace4 (t : ℝ) (w : Vec3) :
    timeProj4 (mkTimeSpace4 t w) = t := by
  simp [timeProj4, mkTimeSpace4, EuclideanSpace.proj]

@[simp] lemma spaceProj4_mkTimeSpace4 (t : ℝ) (w : Vec3) :
    spaceProj4 (mkTimeSpace4 t w) = w := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [mkTimeSpace4]

@[simp] lemma mkTimeSpace4_eta (Y : Vec4) :
    mkTimeSpace4 (Y 0) (spaceProj4 Y) = Y := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [mkTimeSpace4]

/-- Major-circle squared radius `w₀² + w₁²` on `Vec3`. -/
def torusRhoSq3 (w : Vec3) : ℝ :=
  (w 0) ^ 2 + (w 1) ^ 2

/-- Major-circle radius `√(w₀² + w₁²)` on `Vec3`. -/
def torusRho3 (w : Vec3) : ℝ :=
  Real.sqrt (torusRhoSq3 w)

/-- Minor radial coordinate `x = √(w₀² + w₁²) - 10` on `Vec3`. -/
def torusX3 (w : Vec3) : ℝ :=
  torusRho3 w - 10

/-- Minor vertical coordinate `y = w₂` on `Vec3`. -/
def torusY3 (w : Vec3) : ℝ :=
  w 2

/-- Smooth regularized minor squared radius `1/16 + (ρ - 10)² + w₂² ≥ 1/16` on `Vec3`. -/
def torusRSmSq3 (w : Vec3) : ℝ :=
  (1 / 16 : ℝ) + (torusX3 w) ^ 2 + (torusY3 w) ^ 2

/-- Smooth regularized minor radius `√(1/16 + (ρ - 10)² + w₂²) ≥ 1/4` on `Vec3`. -/
def torusRSm3 (w : Vec3) : ℝ :=
  Real.sqrt (torusRSmSq3 w)

lemma one_fourth_le_torusRSm3 (w : Vec3) : (1 / 4 : ℝ) ≤ torusRSm3 w := by
  have h1 : (1 / 4 : ℝ) ^ 2 ≤ torusRSmSq3 w := by
    unfold torusRSmSq3
    nlinarith [sq_nonneg (torusX3 w), sq_nonneg (torusY3 w)]
  calc (1 / 4 : ℝ) = Real.sqrt ((1 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt (torusRSmSq3 w) := Real.sqrt_le_sqrt h1

/-- Open solid-torus footprint `U₁_chart = {w ∈ ℝ³ | torusRSm3 w < 3/2}` around the major circle
of radius `10` in the `(w₀, w₁)`-plane. -/
def torusBaseSet3 : Set Vec3 :=
  {w : Vec3 | torusRSm3 w < (3 / 2 : ℝ)}

lemma torusRho3_gt_of_rSm_lt {w : Vec3} (hw : torusRSm3 w < (3 / 2 : ℝ)) :
    (17 / 2 : ℝ) < torusRho3 w ∧ torusRho3 w < (23 / 2 : ℝ) := by
  have hsq : torusRSmSq3 w < (9 / 4 : ℝ) := by
    have hnn : 0 ≤ torusRSmSq3 w := by
      unfold torusRSmSq3; positivity
    calc torusRSmSq3 w = (Real.sqrt (torusRSmSq3 w)) ^ 2 := (Real.sq_sqrt hnn).symm
      _ < (3 / 2 : ℝ) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (torusRSmSq3 w)]) hw
      _ = 9 / 4 := by norm_num
  have hx_sq : (torusX3 w) ^ 2 < (9 / 4 : ℝ) := by
    unfold torusRSmSq3 at hsq
    nlinarith [sq_nonneg (torusY3 w)]
  have hx_abs : |torusX3 w| < (3 / 2 : ℝ) := by
    have : |torusX3 w| ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [sq_abs]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
  unfold torusX3 at hx_abs
  exact ⟨by linarith [(abs_lt.mp hx_abs).1], by linarith [(abs_lt.mp hx_abs).2]⟩

lemma torusRhoSq3_pos_of_mem_base {w : Vec3} (hw : w ∈ torusBaseSet3) :
    (72 : ℝ) < torusRhoSq3 w := by
  have hr := (torusRho3_gt_of_rSm_lt hw).1
  have hnn : 0 ≤ torusRhoSq3 w := by unfold torusRhoSq3; positivity
  have hsq : (17 / 2 : ℝ) ^ 2 < (torusRho3 w) ^ 2 :=
    sq_lt_sq' (by linarith) hr
  unfold torusRho3 at hsq
  rw [Real.sq_sqrt hnn] at hsq
  linarith

lemma continuous_torusRSm3 : Continuous torusRSm3 := by
  have hrho : Continuous torusRho3 :=
    Real.continuous_sqrt.comp
      (((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 2).add
       ((EuclideanSpace.proj (1 : Fin 3)).continuous.pow 2))
  exact Real.continuous_sqrt.comp
    ((continuous_const.add ((hrho.sub continuous_const).pow 2)).add
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.pow 2))

lemma isOpen_torusBaseSet3 : IsOpen torusBaseSet3 :=
  isOpen_lt continuous_torusRSm3 continuous_const

/-- Center ring point `(10, 0, 0) ∈ torusBaseSet3`. -/
def torusCenterPt3 : Vec3 := mkVec3 10 0 0

lemma torusCenterPt3_mem_base : torusCenterPt3 ∈ torusBaseSet3 := by
  change torusRSm3 torusCenterPt3 < (3 / 2 : ℝ)
  have hrho : torusRho3 torusCenterPt3 = 10 := by
    unfold torusRho3 torusRhoSq3 torusCenterPt3
    have : (mkVec3 10 0 0 0) ^ 2 + (mkVec3 10 0 0 1) ^ 2 = (10 : ℝ) ^ 2 := by simp
    rw [this, Real.sqrt_sq (by norm_num)]
  have hsq : torusRSmSq3 torusCenterPt3 ≤ 1 := by
    unfold torusRSmSq3 torusX3 torusY3
    rw [hrho]
    simp [torusCenterPt3]
    norm_num
  calc torusRSm3 torusCenterPt3 = Real.sqrt (torusRSmSq3 torusCenterPt3) := rfl
    _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
    _ < 3 / 2 := by rw [Real.sqrt_one]; norm_num

lemma isConnected_torusBaseSet3 : IsConnected torusBaseSet3 := by
  let D : Set (ℝ × (ℝ × ℝ)) :=
    Icc (0 : ℝ) (2 * Real.pi) ×ˢ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < (35 / 16 : ℝ)}
  have hconv_disc : Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < (35 / 16 : ℝ)} := by
    intro p hp q hq a b ha hb hab
    change (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2 < 35 / 16
    have hdiff : a * (p.1 ^ 2 + p.2 ^ 2) + b * (q.1 ^ 2 + q.2 ^ 2) -
        ((a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2) =
        a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq; ring
    have hnn : 0 ≤ a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by positivity
    have hlt : a * (p.1 ^ 2 + p.2 ^ 2) + b * (q.1 ^ 2 + q.2 ^ 2) < (a + b) * (35 / 16 : ℝ) := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simp; exact hq
      · have h1 : a * (p.1 ^ 2 + p.2 ^ 2) < a * (35 / 16 : ℝ) :=
          mul_lt_mul_of_pos_left hp ha_pos
        have h2 : b * (q.1 ^ 2 + q.2 ^ 2) ≤ b * (35 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_left (le_of_lt hq) hb
        linarith
    rw [hab, one_mul] at hlt
    linarith
  have hD_conn : IsConnected D :=
    (isConnected_Icc Real.two_pi_pos.le).prod
      (hconv_disc.isConnected ⟨(0, 0), by simp⟩)
  let F : ℝ × (ℝ × ℝ) → Vec3 := fun u =>
    mkVec3 ((10 + u.2.1) * Real.cos u.1) ((10 + u.2.1) * Real.sin u.1) u.2.2
  have hF_cont : Continuous F := by
    unfold F
    exact (((((continuous_const.add (continuous_fst.comp continuous_snd)).mul
        (Real.continuous_cos.comp continuous_fst)).smul continuous_const).add
      (((continuous_const.add (continuous_fst.comp continuous_snd)).mul
        (Real.continuous_sin.comp continuous_fst)).smul continuous_const)).add
      ((continuous_snd.comp continuous_snd).smul continuous_const))
  have hF_eq : F '' D = torusBaseSet3 := by
    ext w
    constructor
    · rintro ⟨⟨θ, x, y⟩, ⟨_, hxy⟩, rfl⟩
      change torusRSm3 (mkVec3 ((10 + x) * Real.cos θ) ((10 + x) * Real.sin θ) y) < (3 / 2 : ℝ)
      change x ^ 2 + y ^ 2 < 35 / 16 at hxy
      have hx_gt : -10 < x := by nlinarith [sq_nonneg y]
      have h10x : 0 < 10 + x := by linarith
      have hrho_sq : torusRhoSq3 (mkVec3 ((10 + x) * Real.cos θ) ((10 + x) * Real.sin θ) y) =
          (10 + x) ^ 2 := by
        unfold torusRhoSq3
        simp
        calc ((10 + x) * Real.cos θ) ^ 2 + ((10 + x) * Real.sin θ) ^ 2
            = (10 + x) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = (10 + x) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hrho : torusRho3 (mkVec3 ((10 + x) * Real.cos θ) ((10 + x) * Real.sin θ) y) = 10 + x := by
        unfold torusRho3
        rw [hrho_sq, Real.sqrt_sq h10x.le]
      unfold torusRSm3 torusRSmSq3 torusX3 torusY3
      rw [hrho]
      simp only [mkVec3_two, add_sub_cancel_left]
      have hsum : (1 / 16 : ℝ) + x ^ 2 + y ^ 2 < (3 / 2 : ℝ) ^ 2 := by nlinarith
      calc Real.sqrt ((1 / 16 : ℝ) + x ^ 2 + y ^ 2)
          < Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsum
        _ = 3 / 2 := Real.sqrt_sq (by norm_num)
    · intro hw
      have hrho_pos : 0 < torusRho3 w := lt_trans (by norm_num) (torusRho3_gt_of_rSm_lt hw).1
      have hsq : torusRSmSq3 w < (9 / 4 : ℝ) := by
        have hnn : 0 ≤ torusRSmSq3 w := by unfold torusRSmSq3; positivity
        calc torusRSmSq3 w = (torusRSm3 w) ^ 2 := (Real.sq_sqrt hnn).symm
          _ < (3 / 2 : ℝ) ^ 2 := sq_lt_sq' (by linarith [one_fourth_le_torusRSm3 w]) hw
          _ = 9 / 4 := by norm_num
      let x := torusX3 w
      let y := torusY3 w
      have hxy : x ^ 2 + y ^ 2 < (35 / 16 : ℝ) := by
        unfold torusRSmSq3 at hsq; linarith
      let zc : ℂ := ⟨w 0, w 1⟩
      have hzc_norm : ‖zc‖ = torusRho3 w := by
        rw [Complex.norm_def, Complex.normSq_mk]
        unfold torusRho3 torusRhoSq3
        congr 1; ring
      let α := Complex.arg zc
      let θ : ℝ := if α < 0 then α + 2 * Real.pi else α
      have hθ_mem : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        have h1 : -Real.pi < α := Complex.neg_pi_lt_arg zc
        have h2 : α ≤ Real.pi := Complex.arg_le_pi zc
        dsimp only [θ]
        split_ifs with hlt
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith [Real.pi_pos]⟩
      have hcos : Real.cos θ = Real.cos α := by
        dsimp only [θ]; split_ifs
        · exact Real.cos_add_two_pi α
        · rfl
      have hsin : Real.sin θ = Real.sin α := by
        dsimp only [θ]; split_ifs
        · exact Real.sin_add_two_pi α
        · rfl
      have hw0 : (10 + x) * Real.cos θ = w 0 := by
        have h10x : 10 + x = ‖zc‖ := by rw [hzc_norm]; unfold x torusX3; ring
        rw [h10x, hcos, Complex.norm_mul_cos_arg]
      have hw1 : (10 + x) * Real.sin θ = w 1 := by
        have h10x : 10 + x = ‖zc‖ := by rw [hzc_norm]; unfold x torusX3; ring
        rw [h10x, hsin, Complex.norm_mul_sin_arg]
      refine ⟨(θ, (x, y)), ⟨hθ_mem, hxy⟩, ?_⟩
      refine PiLp.ext fun i => ?_
      fin_cases i
      · simp [F, hw0]
      · simp [F, hw1]
      · simp [F, y, torusY3]
  rw [← hF_eq]
  exact hD_conn.image F hF_cont.continuousOn

/-- Canonical circle projection `w ↦ (w₀ + i w₁) / √(w₀² + w₁²) ∈ Circle` on `{w₀² + w₁² > 0}`. -/
def torusCircleProj3 (w : Vec3) : Circle :=
  if h : 0 < torusRhoSq3 w then
    ⟨⟨w 0 / torusRho3 w, w 1 / torusRho3 w⟩, by
      change (⟨w 0 / torusRho3 w, w 1 / torusRho3 w⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk]
      have hrho_pos : 0 < torusRho3 w := Real.sqrt_pos.mpr h
      have hsq : (torusRho3 w) ^ 2 = torusRhoSq3 w := Real.sq_sqrt h.le
      have hsum : w 0 / torusRho3 w * (w 0 / torusRho3 w) +
          w 1 / torusRho3 w * (w 1 / torusRho3 w) = 1 := by
        have hne : torusRho3 w ≠ 0 := ne_of_gt hrho_pos
        calc w 0 / torusRho3 w * (w 0 / torusRho3 w) + w 1 / torusRho3 w * (w 1 / torusRho3 w)
            = ((w 0) ^ 2 + (w 1) ^ 2) / (torusRho3 w) ^ 2 := by field_simp
          _ = torusRhoSq3 w / torusRhoSq3 w := by rw [hsq]; rfl
          _ = 1 := div_self (ne_of_gt h)
      rw [hsum, Real.sqrt_one]⟩
  else 1

lemma continuousOn_torusCircleProj3 :
    ContinuousOn torusCircleProj3 {w : Vec3 | 0 < torusRhoSq3 w} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk ?_ _
  have hrho : Continuous (fun w : {w : Vec3 | 0 < torusRhoSq3 w} => torusRho3 w.1) :=
    Real.continuous_sqrt.comp
      ((((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val).pow 2).add
       (((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val).pow 2))
  have hne : ∀ w : {w : Vec3 | 0 < torusRhoSq3 w}, torusRho3 w.1 ≠ 0 :=
    fun w => ne_of_gt (Real.sqrt_pos.mpr w.2)
  have hc0 : Continuous (fun w : {w : Vec3 | 0 < torusRhoSq3 w} => w.1 0 / torusRho3 w.1) :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val).div hrho hne
  have hc1 : Continuous (fun w : {w : Vec3 | 0 < torusRhoSq3 w} => w.1 1 / torusRho3 w.1) :=
    ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val).div hrho hne
  have hmk : Continuous (fun w : {w : Vec3 | 0 < torusRhoSq3 w} =>
      (⟨w.1 0 / torusRho3 w.1, w.1 1 / torusRho3 w.1⟩ : ℂ)) := by
    have : (fun w : {w : Vec3 | 0 < torusRhoSq3 w} =>
        (⟨w.1 0 / torusRho3 w.1, w.1 1 / torusRho3 w.1⟩ : ℂ)) =
        fun w => ((w.1 0 / torusRho3 w.1 : ℝ) : ℂ) + ((w.1 1 / torusRho3 w.1 : ℝ) : ℂ) * Complex.I := by
      funext w
      apply Complex.ext <;> simp
    rw [this]
    exact (Complex.continuous_ofReal.comp hc0).add
      ((Complex.continuous_ofReal.comp hc1).mul continuous_const)
  refine hmk.congr fun w => ?_
  change (⟨w.1 0 / torusRho3 w.1, w.1 1 / torusRho3 w.1⟩ : ℂ) = (torusCircleProj3 w.1 : ℂ)
  unfold torusCircleProj3
  have hw2 : 0 < torusRhoSq3 w.1 := w.2
  split_ifs
  rfl

lemma torusCircleProj3_ring (θ : ℝ) :
    torusCircleProj3 (mkVec3 (10 * Real.cos θ) (10 * Real.sin θ) 0) = Circle.exp θ := by
  let w := mkVec3 (10 * Real.cos θ) (10 * Real.sin θ) 0
  have hsq : torusRhoSq3 w = 100 := by
    unfold torusRhoSq3
    dsimp only [w]
    simp
    calc (10 * Real.cos θ) ^ 2 + (10 * Real.sin θ) ^ 2
        = 100 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = 100 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hpos : 0 < torusRhoSq3 w := by rw [hsq]; norm_num
  have hrho : torusRho3 w = 10 := by
    unfold torusRho3
    rw [hsq, show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ext
  change (torusCircleProj3 w : ℂ) = (Circle.exp θ : ℂ)
  unfold torusCircleProj3
  split_ifs
  change (⟨w 0 / torusRho3 w, w 1 / torusRho3 w⟩ : ℂ) = (Circle.exp θ : ℂ)
  rw [hrho, Circle.coe_exp, Complex.exp_mul_I]
  apply Complex.ext <;>
    simp [w, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]

/-- 3D differential 1-forms `(dx, dy, dz)` (`z = 5 θ`) on the solid torus in `Vec3`. -/
def dX3 (w : Vec3) : Vec3 →L[ℝ] ℝ :=
  (w 0 / torusRho3 w) • EuclideanSpace.proj (0 : Fin 3) +
  (w 1 / torusRho3 w) • EuclideanSpace.proj (1 : Fin 3)

def dY3 : Vec3 →L[ℝ] ℝ :=
  EuclideanSpace.proj (2 : Fin 3)

def dZ3 (w : Vec3) : Vec3 →L[ℝ] ℝ :=
  (-5 * w 1 / torusRhoSq3 w) • EuclideanSpace.proj (0 : Fin 3) +
  (5 * w 0 / torusRhoSq3 w) • EuclideanSpace.proj (1 : Fin 3)

/-- Flat-Misner 3D Riemannian metric `dx² + dy² + dz²` (`dz = 5 dθ`) on the solid torus in `Vec3`. -/
def misner3MetricBilin (w : Vec3) : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ :=
  (dX3 w).smulRight (dX3 w) + dY3.smulRight dY3 + (dZ3 w).smulRight (dZ3 w)

/-- Flat-Misner 3D second fundamental form `+dz²` (`+25 dθ²`) on the solid torus in `Vec3`. -/
def misner3SecondBilin (w : Vec3) : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ :=
  (dZ3 w).smulRight (dZ3 w)

/-! ### 3b. 4D Flat-Misner Causal Cone, Local Null-Minkowski Isometry Charts, and `IsVacuum` -/

lemma contDiffAt_sqrt_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (hx : 0 < f x) :
    ContDiffAt ℝ ∞ (fun z => Real.sqrt (f z)) x := by
  have hsm : ContDiffAt ℝ ∞ (fun z => Real.exp ((1 / 2 : ℝ) * Real.log (f z))) x :=
    (contDiffAt_const.mul (hf.log (ne_of_gt hx))).exp
  refine hsm.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hx)] with z hz
  have hexp_sq : (Real.exp ((1 / 2 : ℝ) * Real.log (f z))) ^ 2 = f z := by
    rw [sq, ← Real.exp_add]
    have : (1 / 2 : ℝ) * Real.log (f z) + (1 / 2 : ℝ) * Real.log (f z) = Real.log (f z) := by ring
    rw [this, Real.exp_log hz]
  exact ((Real.sqrt_sq (Real.exp_pos _).le).symm.trans (congrArg Real.sqrt hexp_sq)).symm

lemma vec3_norm_sq (u : Vec3) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_three]

lemma dX3_apply (w u : Vec3) :
    dX3 w u = (w 0 * u 0 + w 1 * u 1) / torusRho3 w := by
  simp [dX3, EuclideanSpace.proj]
  ring

lemma dY3_apply (u : Vec3) : dY3 u = u 2 := by
  simp [dY3, EuclideanSpace.proj]

lemma dZ3_apply (w u : Vec3) :
    dZ3 w u = 5 * (-w 1 * u 0 + w 0 * u 1) / torusRhoSq3 w := by
  simp [dZ3, EuclideanSpace.proj]
  ring

lemma dX3_sq_add_dY3_sq_add_scaled_dZ3_sq {w : Vec3} (hw : 0 < torusRhoSq3 w) (u : Vec3) :
    (dX3 w u) ^ 2 + (dY3 u) ^ 2 + (torusRhoSq3 w / 25) * (dZ3 w u) ^ 2 =
      (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
  rw [dX3_apply, dY3_apply, dZ3_apply]
  have hrho_pos : 0 < torusRho3 w := Real.sqrt_pos.mpr hw
  have hrho_ne : torusRho3 w ≠ 0 := ne_of_gt hrho_pos
  have hsq_ne : torusRhoSq3 w ≠ 0 := ne_of_gt hw
  have hsq : (torusRho3 w) ^ 2 = torusRhoSq3 w := Real.sq_sqrt hw.le
  have h1 : ((w 0 * u 0 + w 1 * u 1) / torusRho3 w) ^ 2 =
      (w 0 * u 0 + w 1 * u 1) ^ 2 / torusRhoSq3 w := by
    rw [div_pow, hsq]
  have h2 : (torusRhoSq3 w / 25) * (5 * (-w 1 * u 0 + w 0 * u 1) / torusRhoSq3 w) ^ 2 =
      (-w 1 * u 0 + w 0 * u 1) ^ 2 / torusRhoSq3 w := by
    field_simp
    ring
  rw [h1, h2]
  have hnum : (w 0 * u 0 + w 1 * u 1) ^ 2 + (-w 1 * u 0 + w 0 * u 1) ^ 2 =
      torusRhoSq3 w * ((u 0) ^ 2 + (u 1) ^ 2) := by
    unfold torusRhoSq3; ring
  calc (w 0 * u 0 + w 1 * u 1) ^ 2 / torusRhoSq3 w + (u 2) ^ 2 +
        (-w 1 * u 0 + w 0 * u 1) ^ 2 / torusRhoSq3 w
      = ((w 0 * u 0 + w 1 * u 1) ^ 2 + (-w 1 * u 0 + w 0 * u 1) ^ 2) / torusRhoSq3 w + (u 2) ^ 2 := by
        ring
    _ = (torusRhoSq3 w * ((u 0) ^ 2 + (u 1) ^ 2)) / torusRhoSq3 w + (u 2) ^ 2 := by rw [hnum]
    _ = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by field_simp

lemma hasFDerivAt_torusRhoSq3 (w : Vec3) :
    HasFDerivAt torusRhoSq3
      ((2 * w 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
       (2 * w 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) w := by
  unfold torusRhoSq3
  have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := w)).pow 2
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := w)).pow 2
  refine (h0.add h1).congr_fderiv ?_
  ext u
  simp [EuclideanSpace.proj]

lemma hasFDerivAt_torusRho3 {w : Vec3} (hw : 0 < torusRhoSq3 w) :
    HasFDerivAt torusRho3 (dX3 w) w := by
  unfold torusRho3
  have h := (Real.hasDerivAt_sqrt (ne_of_gt hw)).comp_hasFDerivAt w (hasFDerivAt_torusRhoSq3 w)
  refine h.congr_fderiv ?_
  ext u
  have hrho_ne : Real.sqrt (torusRhoSq3 w) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hw)
  change (1 / (2 * Real.sqrt (torusRhoSq3 w))) * (2 * w 0 * u 0 + 2 * w 1 * u 1) = dX3 w u
  rw [dX3_apply]
  unfold torusRho3
  field_simp

lemma hasFDerivAt_torusX3 {w : Vec3} (hw : 0 < torusRhoSq3 w) :
    HasFDerivAt torusX3 (dX3 w) w := by
  change HasFDerivAt (fun z => torusRho3 z - 10) (dX3 w) w
  exact ((hasFDerivAt_torusRho3 hw).sub (hasFDerivAt_const (10 : ℝ) w)).congr_fderiv (sub_zero _)

lemma hasFDerivAt_torusY3 (w : Vec3) :
    HasFDerivAt torusY3 dY3 w :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt

lemma hasFDerivAt_torusRSm3 {w : Vec3} (hw : 0 < torusRhoSq3 w) :
    HasFDerivAt torusRSm3
      ((torusX3 w / torusRSm3 w) • dX3 w + (torusY3 w / torusRSm3 w) • dY3) w := by
  have hsq_pos : 0 < torusRSmSq3 w := by
    unfold torusRSmSq3; positivity
  have hsq : HasFDerivAt torusRSmSq3
      ((2 * torusX3 w) • dX3 w + (2 * torusY3 w) • dY3) w := by
    unfold torusRSmSq3
    have hx := (hasFDerivAt_torusX3 hw).pow 2
    have hy := (hasFDerivAt_torusY3 w).pow 2
    refine (((hasFDerivAt_const (1 / 16 : ℝ) w).add hx).add hy).congr_fderiv ?_
    ext u
    simp
  unfold torusRSm3
  have h := (Real.hasDerivAt_sqrt (ne_of_gt hsq_pos)).comp_hasFDerivAt w hsq
  refine h.congr_fderiv ?_
  ext u
  have hr_ne : Real.sqrt (torusRSmSq3 w) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsq_pos)
  change (1 / (2 * Real.sqrt (torusRSmSq3 w))) *
      (2 * torusX3 w * dX3 w u + 2 * torusY3 w * dY3 u) =
    (torusX3 w / torusRSm3 w) * dX3 w u + (torusY3 w / torusRSm3 w) * dY3 u
  unfold torusRSm3
  field_simp

/-- Open 4D flat-Misner causal cone over `torusBaseSet3` centered on the Cauchy slice `Y 0 = -1`,
truncated at the future horizon `Y 0 = 0`:
`misnerConeSet4 = {Y ∈ ℝ⁴ | Y 0 < 0 ∧ torusRSm3(w) ± (Y 0 + 1) < 3/2}`. -/
def misnerConeSet4 : Set Vec4 :=
  {Y : Vec4 | Y 0 < 0 ∧
    torusRSm3 (spaceProj4 Y) + (Y 0 + 1) < (3 / 2 : ℝ) ∧
    torusRSm3 (spaceProj4 Y) - (Y 0 + 1) < (3 / 2 : ℝ)}

lemma isOpen_misnerConeSet4 : IsOpen misnerConeSet4 := by
  have ht : Continuous (fun Y : Vec4 => Y 0) := (EuclideanSpace.proj (0 : Fin 4)).continuous
  have hr : Continuous (fun Y : Vec4 => torusRSm3 (spaceProj4 Y)) :=
    continuous_torusRSm3.comp spaceProj4.continuous
  exact (isOpen_lt ht continuous_const).inter
    ((isOpen_lt (hr.add (ht.add continuous_const)) continuous_const).inter
     (isOpen_lt (hr.sub (ht.add continuous_const)) continuous_const))

/-- `misnerConeSet4` packaged as `TopologicalSpace.Opens Vec4`. -/
def misnerConeOpens4 : TopologicalSpace.Opens Vec4 :=
  ⟨misnerConeSet4, isOpen_misnerConeSet4⟩

/-- Basepoint `(-1, 10, 0, 0) ∈ misnerConeSet4`. -/
def misnerConeCenterPt4 : Vec4 :=
  mkTimeSpace4 (-1) torusCenterPt3

lemma misnerConeCenterPt4_mem : misnerConeCenterPt4 ∈ misnerConeSet4 := by
  have hbase : torusRSm3 torusCenterPt3 < (3 / 2 : ℝ) := torusCenterPt3_mem_base
  have h0 : misnerConeCenterPt4 0 = -1 := by simp [misnerConeCenterPt4, mkTimeSpace4]
  have hs : spaceProj4 misnerConeCenterPt4 = torusCenterPt3 :=
    spaceProj4_mkTimeSpace4 (-1) torusCenterPt3
  exact ⟨by linarith, by rw [hs, h0]; linarith, by rw [hs, h0]; linarith⟩

instance : Nonempty misnerConeOpens4 :=
  ⟨⟨misnerConeCenterPt4, misnerConeCenterPt4_mem⟩⟩

lemma misnerConeSet4_space_mem_base {Y : Vec4} (hY : Y ∈ misnerConeSet4) :
    spaceProj4 Y ∈ torusBaseSet3 := by
  change torusRSm3 (spaceProj4 Y) < (3 / 2 : ℝ)
  linarith [hY.2.1, hY.2.2]

lemma misnerConeSet4_rhoSq_gt {Y : Vec4} (hY : Y ∈ misnerConeSet4) :
    (72 : ℝ) < torusRhoSq3 (spaceProj4 Y) :=
  torusRhoSq3_pos_of_mem_base (misnerConeSet4_space_mem_base hY)

lemma mkTimeSpace4_neg_one_mem_cone {w : Vec3} (hw : w ∈ torusBaseSet3) :
    mkTimeSpace4 (-1) w ∈ misnerConeSet4 := by
  change (mkTimeSpace4 (-1) w) 0 < 0 ∧ _ ∧ _
  have h0 : (mkTimeSpace4 (-1) w) 0 = -1 := by simp [mkTimeSpace4]
  rw [h0, spaceProj4_mkTimeSpace4]
  change (-1 : ℝ) < 0 ∧ torusRSm3 w + (-1 + 1) < 3 / 2 ∧ torusRSm3 w - (-1 + 1) < 3 / 2
  exact ⟨by norm_num, by linarith [show torusRSm3 w < 3 / 2 from hw],
    by linarith [show torusRSm3 w < 3 / 2 from hw]⟩

instance misnerConeOpens4_connectedSpace : ConnectedSpace misnerConeOpens4 := by
  let S₀ : Set Vec4 := mkTimeSpace4 (-1) '' torusBaseSet3
  have hcont_mk : Continuous (mkTimeSpace4 (-1)) :=
    (contDiff_mkVec4 contDiff_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).continuous
  have hS₀_conn : IsConnected S₀ :=
    isConnected_torusBaseSet3.image _ hcont_mk.continuousOn
  have hS₀_sub : S₀ ⊆ misnerConeSet4 := by
    rintro _ ⟨w, hw, rfl⟩
    exact mkTimeSpace4_neg_one_mem_cone hw
  let seg (Y : Vec4) (τ : ℝ) : Vec4 :=
    mkTimeSpace4 ((1 - τ) * (-1) + τ * Y 0) (spaceProj4 Y)
  have hseg_cont (Y : Vec4) : Continuous (seg Y) :=
    (contDiff_mkVec4
      (((contDiff_const.sub contDiff_id).mul contDiff_const).add
        (contDiff_id.mul contDiff_const))
      contDiff_const contDiff_const contDiff_const).continuous
  have hseg_mem (Y : Vec4) (hY : Y ∈ misnerConeSet4) :
      ∀ τ ∈ Icc (0 : ℝ) 1, seg Y τ ∈ misnerConeSet4 := by
    intro τ ⟨hτ0, hτ1⟩
    obtain ⟨hY0, hY1, hY2⟩ := hY
    have ht : (seg Y τ) 0 = (1 - τ) * (-1) + τ * Y 0 := by simp [seg, mkTimeSpace4]
    have hw : spaceProj4 (seg Y τ) = spaceProj4 Y := spaceProj4_mkTimeSpace4 _ _
    have hbase : torusRSm3 (spaceProj4 Y) < (3 / 2 : ℝ) := by linarith
    have hlin : (1 - τ) * (-1) + τ * Y 0 + 1 = τ * (Y 0 + 1) := by ring
    exact ⟨by rw [ht]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hτ0 hY0.le],
      by rw [hw, ht, hlin]; nlinarith,
      by rw [hw, ht, hlin]; nlinarith⟩
  have hconn_set : IsConnected misnerConeSet4 := by
    refine ⟨⟨misnerConeCenterPt4, misnerConeCenterPt4_mem⟩, ?_⟩
    intro U V oU oV hsub ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
    have hp₀_mem : misnerConeCenterPt4 ∈ S₀ :=
      ⟨torusCenterPt3, torusCenterPt3_mem_base, rfl⟩
    have hbranch (Y : Vec4) (hY : Y ∈ misnerConeSet4) :
        IsPreconnected (S₀ ∪ seg Y '' Icc (0 : ℝ) 1) ∧
          S₀ ∪ seg Y '' Icc (0 : ℝ) 1 ⊆ misnerConeSet4 ∧
          Y ∈ S₀ ∪ seg Y '' Icc (0 : ℝ) 1 := by
      have hseg_c : IsConnected (seg Y '' Icc (0 : ℝ) 1) :=
        (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).image (seg Y) (hseg_cont Y).continuousOn
      have hinter : (S₀ ∩ seg Y '' Icc (0 : ℝ) 1).Nonempty :=
        ⟨mkTimeSpace4 (-1) (spaceProj4 Y),
          ⟨spaceProj4 Y, misnerConeSet4_space_mem_base hY, rfl⟩,
          ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [seg]⟩⟩
      refine ⟨hS₀_conn.2.union' hinter hseg_c.2,
        union_subset hS₀_sub (by rintro _ ⟨τ, hτ, rfl⟩; exact hseg_mem Y hY τ hτ),
        Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [seg]⟩⟩
    rcases hsub misnerConeCenterPt4_mem with hpU | hpV
    · obtain ⟨hpc, hsubY, hy_in⟩ := hbranch y hy
      obtain ⟨z, hz_in, hzUV⟩ := hpc U V oU oV (hsubY.trans hsub)
        ⟨misnerConeCenterPt4, Or.inl hp₀_mem, hpU⟩ ⟨y, hy_in, hyV⟩
      exact ⟨z, hsubY hz_in, hzUV⟩
    · obtain ⟨hpc, hsubX, hx_in⟩ := hbranch x hx
      obtain ⟨z, hz_in, hzUV⟩ := hpc U V oU oV (hsubX.trans hsub)
        ⟨x, hx_in, hxU⟩ ⟨misnerConeCenterPt4, Or.inl hp₀_mem, hpV⟩
      exact ⟨z, hsubX hz_in, hzUV⟩
  exact isConnected_iff_connectedSpace.mp hconn_set

/-- 4D 1-forms `(dt, dx, dy, dz)` on `Vec4`. -/
def dT4 : Vec4 →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 4)

def dX4 (Y : Vec4) : Vec4 →L[ℝ] ℝ :=
  (dX3 (spaceProj4 Y)).comp spaceProj4

def dY4 : Vec4 →L[ℝ] ℝ :=
  dY3.comp spaceProj4

def dZ4 (Y : Vec4) : Vec4 →L[ℝ] ℝ :=
  (dZ3 (spaceProj4 Y)).comp spaceProj4

/-- 4D flat-Misner bilinear form `-dt² + dx² + dy² + t² dz²` (`dz = 5 dθ`) on `Vec4`. -/
def misnerConeBilin4 (Y : Vec4) : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ :=
  -dT4.smulRight dT4 +
    (dX4 Y).smulRight (dX4 Y) +
    dY4.smulRight dY4 +
    ((Y 0) ^ 2) • ((dZ4 Y).smulRight (dZ4 Y))

lemma misnerConeBilin4_apply (Y u v : Vec4) :
    misnerConeBilin4 Y u v =
      -(u 0) * (v 0) +
      dX3 (spaceProj4 Y) (spaceProj4 u) * dX3 (spaceProj4 Y) (spaceProj4 v) +
      dY3 (spaceProj4 u) * dY3 (spaceProj4 v) +
      (Y 0) ^ 2 * (dZ3 (spaceProj4 Y) (spaceProj4 u) * dZ3 (spaceProj4 Y) (spaceProj4 v)) := by
  simp [misnerConeBilin4, dT4, dX4, dY4, dZ4, EuclideanSpace.proj]

lemma contDiffOn_misnerConeBilin4 :
    ContDiffOn ℝ ∞ misnerConeBilin4 misnerConeSet4 := by
  intro Y hY
  have hrho_sq_pos : 0 < torusRhoSq3 (spaceProj4 Y) :=
    lt_trans (by norm_num) (misnerConeSet4_rhoSq_gt hY)
  have hrho_pos : 0 < torusRho3 (spaceProj4 Y) := Real.sqrt_pos.mpr hrho_sq_pos
  have hw0 : ContDiffAt ℝ ∞ (fun Z : Vec4 => (spaceProj4 Z) 0) Y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp spaceProj4).contDiff.contDiffAt
  have hw1 : ContDiffAt ℝ ∞ (fun Z : Vec4 => (spaceProj4 Z) 1) Y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp spaceProj4).contDiff.contDiffAt
  have hrhoSq_sm : ContDiffAt ℝ ∞ (fun Z : Vec4 => torusRhoSq3 (spaceProj4 Z)) Y :=
    (hw0.pow 2).add (hw1.pow 2)
  have hrho_sm : ContDiffAt ℝ ∞ (fun Z : Vec4 => torusRho3 (spaceProj4 Z)) Y :=
    contDiffAt_sqrt_of_pos hrhoSq_sm hrho_sq_pos
  have hdX : ContDiffAt ℝ ∞ dX4 Y := by
    unfold dX4 dX3
    have hc0 : ContDiffAt ℝ ∞
        (fun Z : Vec4 => ((spaceProj4 Z) 0 / torusRho3 (spaceProj4 Z)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp spaceProj4)) Y :=
      (hw0.div hrho_sm (ne_of_gt hrho_pos)).smul contDiffAt_const
    have hc1 : ContDiffAt ℝ ∞
        (fun Z : Vec4 => ((spaceProj4 Z) 1 / torusRho3 (spaceProj4 Z)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp spaceProj4)) Y :=
      (hw1.div hrho_sm (ne_of_gt hrho_pos)).smul contDiffAt_const
    exact (hc0.add hc1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z => by
      ext u; simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp])
  have hdZ : ContDiffAt ℝ ∞ dZ4 Y := by
    unfold dZ4 dZ3
    have hc0 : ContDiffAt ℝ ∞
        (fun Z : Vec4 => (-5 * (spaceProj4 Z) 1 / torusRhoSq3 (spaceProj4 Z)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp spaceProj4)) Y :=
      (((contDiffAt_const.mul hw1).div hrhoSq_sm (ne_of_gt hrho_sq_pos))).smul contDiffAt_const
    have hc1 : ContDiffAt ℝ ∞
        (fun Z : Vec4 => (5 * (spaceProj4 Z) 0 / torusRhoSq3 (spaceProj4 Z)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp spaceProj4)) Y :=
      (((contDiffAt_const.mul hw0).div hrhoSq_sm (ne_of_gt hrho_sq_pos))).smul contDiffAt_const
    exact (hc0.add hc1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z => by
      ext u; simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp])
  let smulR : (Vec4 →L[ℝ] ℝ) × (Vec4 →L[ℝ] ℝ) → (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) :=
    fun p => p.1.smulRight p.2
  have hbilin : IsBoundedBilinearMap ℝ smulR :=
    (ContinuousLinearMap.smulRightL ℝ Vec4 (Vec4 →L[ℝ] ℝ)).isBoundedBilinearMap
  have hsmulR {f g : Vec4 → Vec4 →L[ℝ] ℝ}
      (hf : ContDiffAt ℝ ∞ f Y) (hg : ContDiffAt ℝ ∞ g Y) :
      ContDiffAt ℝ ∞ (fun Z => (f Z).smulRight (g Z)) Y :=
    hbilin.contDiff.contDiffAt.comp Y (hf.prodMk hg)
  have ht : ContDiffAt ℝ ∞ (fun Z : Vec4 => (Z 0) ^ 2) Y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt).pow 2
  unfold misnerConeBilin4
  exact (((contDiffAt_const.add (hsmulR hdX hdX)).add contDiffAt_const).add
    (ht.smul (hsmulR hdZ hdZ))).contDiffWithinAt

/-- Smooth 4D flat-Misner `LorentzianMetric` on `misnerConeOpens4`. -/
def misnerConeMetric4 : LorentzianMetric I₄ misnerConeOpens4 where
  form := fun p => misnerConeBilin4 p.1
  smooth_form := bilinearSection_smooth_of_contDiffOn_opens4
    misnerConeOpens4 misnerConeBilin4 contDiffOn_misnerConeBilin4
  symmetric := by
    intro p (u : Vec4) (v : Vec4)
    change misnerConeBilin4 p.1 u v = misnerConeBilin4 p.1 v u
    simp only [misnerConeBilin4_apply]
    ring
  nondegenerate := by
    intro p (u : Vec4) (v : Vec4) huv
    have hdiff : ∀ z : Vec4, misnerConeBilin4 p.1 (u - v) z = 0 := fun z => by
      have := congrArg (fun L : Vec4 →L[ℝ] ℝ => L z) huv
      change misnerConeBilin4 p.1 u z = misnerConeBilin4 p.1 v z at this
      rw [map_sub, sub_apply, sub_eq_zero]
      exact this
    have h0 : (u - v) 0 = 0 := by
      have h := hdiff (basisVec4 0)
      rw [misnerConeBilin4_apply] at h
      have hsp0 : spaceProj4 (basisVec4 0) = 0 := by
        refine PiLp.ext fun i => ?_; fin_cases i <;> simp [basisVec4]
      rw [hsp0] at h
      simp [basisVec4] at h ⊢
      linarith
    have hsp_zero : spaceProj4 (u - v) = 0 := by
      have h := hdiff (u - v)
      rw [misnerConeBilin4_apply, h0] at h
      have ht_pos : 0 < (p.1 0) ^ 2 := sq_pos_of_neg p.2.1
      have hrho_pos : 0 < torusRhoSq3 (spaceProj4 p.1) :=
        lt_trans (by norm_num) (misnerConeSet4_rhoSq_gt p.2)
      let uw := spaceProj4 (u - v)
      have hx0 : dX3 (spaceProj4 p.1) uw = 0 := by
        nlinarith [sq_nonneg (dX3 (spaceProj4 p.1) uw), sq_nonneg (dY3 uw),
          mul_nonneg ht_pos.le (sq_nonneg (dZ3 (spaceProj4 p.1) uw))]
      have hy0 : dY3 uw = 0 := by
        nlinarith [sq_nonneg (dX3 (spaceProj4 p.1) uw), sq_nonneg (dY3 uw),
          mul_nonneg ht_pos.le (sq_nonneg (dZ3 (spaceProj4 p.1) uw))]
      have hz0 : dZ3 (spaceProj4 p.1) uw = 0 := by
        have htz : (p.1 0) ^ 2 * (dZ3 (spaceProj4 p.1) uw) ^ 2 = 0 := by
          nlinarith [sq_nonneg (dX3 (spaceProj4 p.1) uw), sq_nonneg (dY3 uw),
            mul_nonneg ht_pos.le (sq_nonneg (dZ3 (spaceProj4 p.1) uw))]
        rcases mul_eq_zero.mp htz with ht0 | hz2
        · linarith
        · exact sq_eq_zero_iff.mp hz2
      have hnorm0 : ‖uw‖ ^ 2 = 0 := by
        rw [vec3_norm_sq, ← dX3_sq_add_dY3_sq_add_scaled_dZ3_sq hrho_pos uw, hx0, hy0, hz0]
        ring
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    have hsub0 : u - v = 0 := by
      refine PiLp.ext fun i => ?_
      fin_cases i
      · exact h0
      · have := congrArg (fun w : Vec3 => w 0) hsp_zero; simpa using this
      · have := congrArg (fun w : Vec3 => w 1) hsp_zero; simpa using this
      · have := congrArg (fun w : Vec3 => w 2) hsp_zero; simpa using this
    exact sub_eq_zero.mp hsub0
  index_one := by
    intro p
    refine ⟨basisVec4 0, ?_, ?_⟩
    · change misnerConeBilin4 p.1 (basisVec4 0) (basisVec4 0) = -1
      rw [misnerConeBilin4_apply]
      have hsp0 : spaceProj4 (basisVec4 0) = 0 := by
        refine PiLp.ext fun i => ?_; fin_cases i <;> simp [basisVec4]
      rw [hsp0]; simp [basisVec4]
    · intro (u : Vec4) horth hne
      change misnerConeBilin4 p.1 (basisVec4 0) u = 0 at horth
      change 0 < misnerConeBilin4 p.1 u u
      have hu0 : u 0 = 0 := by
        rw [misnerConeBilin4_apply] at horth
        have hsp0 : spaceProj4 (basisVec4 0) = 0 := by
          refine PiLp.ext fun i => ?_; fin_cases i <;> simp [basisVec4]
        rw [hsp0] at horth; simp [basisVec4] at horth
        exact horth
      rw [misnerConeBilin4_apply, hu0]
      have ht_pos : 0 < (p.1 0) ^ 2 := sq_pos_of_neg p.2.1
      have hrho_pos : 0 < torusRhoSq3 (spaceProj4 p.1) :=
        lt_trans (by norm_num) (misnerConeSet4_rhoSq_gt p.2)
      by_contra hle
      push Not at hle
      have hx0 : dX3 (spaceProj4 p.1) (spaceProj4 u) = 0 := by
        nlinarith [sq_nonneg (dX3 (spaceProj4 p.1) (spaceProj4 u)),
          sq_nonneg (dY3 (spaceProj4 u)),
          mul_nonneg ht_pos.le (sq_nonneg (dZ3 (spaceProj4 p.1) (spaceProj4 u)))]
      have hy0 : dY3 (spaceProj4 u) = 0 := by
        nlinarith [sq_nonneg (dX3 (spaceProj4 p.1) (spaceProj4 u)),
          sq_nonneg (dY3 (spaceProj4 u)),
          mul_nonneg ht_pos.le (sq_nonneg (dZ3 (spaceProj4 p.1) (spaceProj4 u)))]
      have hz0 : dZ3 (spaceProj4 p.1) (spaceProj4 u) = 0 := by
        have htz : (p.1 0) ^ 2 * (dZ3 (spaceProj4 p.1) (spaceProj4 u)) ^ 2 = 0 := by
          nlinarith [sq_nonneg (dX3 (spaceProj4 p.1) (spaceProj4 u)),
            sq_nonneg (dY3 (spaceProj4 u)),
            mul_nonneg ht_pos.le (sq_nonneg (dZ3 (spaceProj4 p.1) (spaceProj4 u)))]
        rcases mul_eq_zero.mp htz with ht0 | hz2
        · linarith
        · exact sq_eq_zero_iff.mp hz2
      have hnorm0 : ‖spaceProj4 u‖ ^ 2 = 0 := by
        rw [vec3_norm_sq, ← dX3_sq_add_dY3_sq_add_scaled_dZ3_sq hrho_pos (spaceProj4 u),
          hx0, hy0, hz0]
        ring
      have hspu : spaceProj4 u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      apply hne
      refine PiLp.ext fun i => ?_
      fin_cases i
      · exact hu0
      · have := congrArg (fun w : Vec3 => w 0) hspu; simpa using this
      · have := congrArg (fun w : Vec3 => w 1) hspu; simpa using this
      · have := congrArg (fun w : Vec3 => w 2) hspu; simpa using this

/-- Helper: any constant vector `v₀ ∈ Vec4` defines a smooth vector field on any `O : Opens Vec4`. -/
lemma contMDiff_const_field_opens4 (O : TopologicalSpace.Opens Vec4) [Nonempty O] (v₀ : Vec4) :
    ContMDiff I₄ (𝓘(ℝ, Vec4)).tangent ∞
      (fun q : O => TotalSpace.mk' Vec4 (E := TangentSpace I₄) q v₀) := by
  intro p
  let e_O := opensSubtypePartialHomeomorph O
  have hp_tgt : p.1 ∈ e_O.target := by
    rw [opensSubtypePartialHomeomorph_target]; exact p.2
  have hsym : ContMDiffAt I₄ I₄ ∞ e_O.symm p.1 :=
    (opensSubtypePartialHomeomorph_symm_contMDiffOn O).contMDiffAt (e_O.open_target.mem_nhds hp_tgt)
  have hconst : ContMDiff I₄ (𝓘(ℝ, Vec4)).tangent ∞
      (fun y : Vec4 => TotalSpace.mk' Vec4 (E := TangentSpace I₄) y v₀) := fun _ =>
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have htm := (hsym.contMDiffAt_tangentMap (by simp)).comp p
    ((hconst p.1).comp p (contMDiff_subtype_val (n := ∞)).contMDiffAt)
  refine htm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  exact (totalSpace_tangent4_eq (opensSubtypePartialHomeomorph_symm_eq O q.2)
    (opens_mfderiv_subtypeSymm O q.2 v₀)).symm

/-- Future-directed `TimeOrientation` `∂_t = basisVec4 0` on `misnerConeMetric4`. -/
def misnerConeOrient4 : TimeOrientation misnerConeMetric4 where
  field := fun _ => basisVec4 0
  continuous := (contMDiff_const_field_opens4 misnerConeOpens4 (basisVec4 0)).continuous
  timelike := fun p => by
    change misnerConeBilin4 p.1 (basisVec4 0) (basisVec4 0) < 0
    rw [misnerConeBilin4_apply]
    have hsp0 : spaceProj4 (basisVec4 0) = 0 := by
      refine PiLp.ext fun i => ?_; fin_cases i <;> simp [basisVec4]
    rw [hsp0]; simp [basisVec4]

/-- Rotated planar coordinates `(ξ, η)` and smooth angle `φ = arctan(η / ξ)` on `{ξ > 0}`. -/
def rotXi (c₀ s₀ : ℝ) (w : Vec3) : ℝ :=
  c₀ * w 0 + s₀ * w 1

def rotEta (c₀ s₀ : ℝ) (w : Vec3) : ℝ :=
  -s₀ * w 0 + c₀ * w 1

def rotPhi (c₀ s₀ : ℝ) (w : Vec3) : ℝ :=
  Real.arctan (rotEta c₀ s₀ w / rotXi c₀ s₀ w)

lemma rotXi_sq_add_rotEta_sq {c₀ s₀ : ℝ} (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) (w : Vec3) :
    (rotXi c₀ s₀ w) ^ 2 + (rotEta c₀ s₀ w) ^ 2 = torusRhoSq3 w := by
  calc (rotXi c₀ s₀ w) ^ 2 + (rotEta c₀ s₀ w) ^ 2
      = (c₀ ^ 2 + s₀ ^ 2) * ((w 0) ^ 2 + (w 1) ^ 2) := by unfold rotXi rotEta; ring
    _ = torusRhoSq3 w := by rw [hcs, one_mul]; rfl

lemma hasFDerivAt_rotPhi {c₀ s₀ : ℝ} (hcs : c₀ ^ 2 + s₀ ^ 2 = 1)
    {w : Vec3} (hxi : 0 < rotXi c₀ s₀ w) :
    HasFDerivAt (rotPhi c₀ s₀) ((1 / 5 : ℝ) • dZ3 w) w := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := w)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := w)
  have hd_xi : HasFDerivAt (rotXi c₀ s₀)
      (c₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
       s₀ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) w := by
    unfold rotXi
    exact ((h0.const_mul c₀).add (h1.const_mul s₀)).congr_fderiv (by ext u; simp)
  have hd_eta : HasFDerivAt (rotEta c₀ s₀)
      ((-s₀) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
       c₀ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) w := by
    unfold rotEta
    exact ((h0.const_mul (-s₀)).add (h1.const_mul c₀)).congr_fderiv (by ext u; simp)
  have hd_inv := (hasDerivAt_inv (ne_of_gt hxi)).comp_hasFDerivAt w hd_xi
  have hmul := hd_eta.mul hd_inv
  have hatan0 := (Real.hasDerivAt_arctan (rotEta c₀ s₀ w * (rotXi c₀ s₀ w)⁻¹)).comp_hasFDerivAt w hmul
  have hfn_eq : (Real.arctan ∘ (rotEta c₀ s₀ * ((fun y : ℝ => y⁻¹) ∘ rotXi c₀ s₀))) =
      rotPhi c₀ s₀ := by
    funext z; simp [rotPhi, div_eq_mul_inv]
  rw [hfn_eq] at hatan0
  refine hatan0.congr_fderiv ?_
  ext u
  have hxi_ne : rotXi c₀ s₀ w ≠ 0 := ne_of_gt hxi
  have hrho_pos : 0 < torusRhoSq3 w := by
    rw [← rotXi_sq_add_rotEta_sq hcs w]; positivity
  have hrho_ne : torusRhoSq3 w ≠ 0 := ne_of_gt hrho_pos
  have hden_ne : 1 + (rotEta c₀ s₀ w * (rotXi c₀ s₀ w)⁻¹) ^ 2 ≠ 0 := by positivity
  change (1 / (1 + (rotEta c₀ s₀ w * (rotXi c₀ s₀ w)⁻¹) ^ 2)) *
      (rotEta c₀ s₀ w * (-(rotXi c₀ s₀ w ^ 2)⁻¹ * (c₀ * u 0 + s₀ * u 1)) +
       (rotXi c₀ s₀ w)⁻¹ * (-s₀ * u 0 + c₀ * u 1)) =
    (1 / 5 : ℝ) * dZ3 w u
  rw [show rotEta c₀ s₀ w * (-(rotXi c₀ s₀ w ^ 2)⁻¹ * (c₀ * u 0 + s₀ * u 1)) +
      (rotXi c₀ s₀ w)⁻¹ * (-s₀ * u 0 + c₀ * u 1) =
    (-s₀ * u 0 + c₀ * u 1) * (rotXi c₀ s₀ w)⁻¹ +
      rotEta c₀ s₀ w * (-(rotXi c₀ s₀ w ^ 2)⁻¹ * (c₀ * u 0 + s₀ * u 1)) by ring]
  rw [← div_eq_mul_inv]
  have hquot_alg : (-s₀ * u 0 + c₀ * u 1) * (rotXi c₀ s₀ w)⁻¹ +
      rotEta c₀ s₀ w * (-(rotXi c₀ s₀ w ^ 2)⁻¹ * (c₀ * u 0 + s₀ * u 1)) =
      ((-s₀ * u 0 + c₀ * u 1) * rotXi c₀ s₀ w -
        rotEta c₀ s₀ w * (c₀ * u 0 + s₀ * u 1)) / (rotXi c₀ s₀ w) ^ 2 := by
    field_simp
    ring
  rw [hquot_alg, dZ3_apply, ← rotXi_sq_add_rotEta_sq hcs w]
  have hnum : (-s₀ * u 0 + c₀ * u 1) * rotXi c₀ s₀ w -
      rotEta c₀ s₀ w * (c₀ * u 0 + s₀ * u 1) = -w 1 * u 0 + w 0 * u 1 := by
    calc (-s₀ * u 0 + c₀ * u 1) * rotXi c₀ s₀ w - rotEta c₀ s₀ w * (c₀ * u 0 + s₀ * u 1)
        = (c₀ ^ 2 + s₀ ^ 2) * (-w 1 * u 0 + w 0 * u 1) := by unfold rotXi rotEta; ring
      _ = -w 1 * u 0 + w 0 * u 1 := by rw [hcs, one_mul]
  rw [hnum]
  field_simp

/-- Local null-Minkowski coordinate map `(t, w) ↦ ((-t)e^{5φ}, (-t)e^{-5φ}, x, y)` on `Vec4`. -/
def coneNullFwd (c₀ s₀ : ℝ) (Y : Vec4) : Vec4 :=
  let t := Y 0
  let w := spaceProj4 Y
  let z := 5 * rotPhi c₀ s₀ w
  mkVec4 ((-t) * Real.exp z) ((-t) * Real.exp (-z)) (torusX3 w) (torusY3 w)

/-- Explicit inverse `(u, v, x, y) ↦ (-√(uv), c₀ ξ - s₀ η, s₀ ξ + c₀ η, y)` on `Vec4`. -/
def coneNullInv (c₀ s₀ : ℝ) (Z : Vec4) : Vec4 :=
  let t := -Real.sqrt (Z 0 * Z 1)
  let φ := (1 / 10 : ℝ) * Real.log (Z 0 / Z 1)
  let ρ := 10 + Z 2
  let ξ := ρ * Real.cos φ
  let η := ρ * Real.sin φ
  mkVec4 t (c₀ * ξ - s₀ * η) (s₀ * ξ + c₀ * η) (Z 3)

def coneNullSrc (c₀ s₀ : ℝ) : Set Vec4 :=
  {Y : Vec4 | Y ∈ misnerConeSet4 ∧ 0 < rotXi c₀ s₀ (spaceProj4 Y)}

lemma isOpen_coneNullSrc (c₀ s₀ : ℝ) : IsOpen (coneNullSrc c₀ s₀) := by
  have hcont : Continuous (fun Y : Vec4 => rotXi c₀ s₀ (spaceProj4 Y)) :=
    ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp spaceProj4.continuous)).add
     (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp spaceProj4.continuous)))
  exact isOpen_misnerConeSet4.inter (isOpen_lt continuous_const hcont)

lemma contDiffOn_coneNullFwd (c₀ s₀ : ℝ) :
    ContDiffOn ℝ ∞ (coneNullFwd c₀ s₀) (coneNullSrc c₀ s₀) := by
  intro Y hY
  have hrho_sq_pos : 0 < torusRhoSq3 (spaceProj4 Y) :=
    lt_trans (by norm_num) (misnerConeSet4_rhoSq_gt hY.1)
  have ht : ContDiffAt ℝ ∞ (fun W : Vec4 => W 0) Y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt
  have hw0 : ContDiffAt ℝ ∞ (fun W : Vec4 => (spaceProj4 W) 0) Y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp spaceProj4).contDiff.contDiffAt
  have hw1 : ContDiffAt ℝ ∞ (fun W : Vec4 => (spaceProj4 W) 1) Y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp spaceProj4).contDiff.contDiffAt
  have hw2 : ContDiffAt ℝ ∞ (fun W : Vec4 => (spaceProj4 W) 2) Y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp spaceProj4).contDiff.contDiffAt
  have hxi : ContDiffAt ℝ ∞ (fun W : Vec4 => rotXi c₀ s₀ (spaceProj4 W)) Y :=
    (contDiffAt_const.mul hw0).add (contDiffAt_const.mul hw1)
  have heta : ContDiffAt ℝ ∞ (fun W : Vec4 => rotEta c₀ s₀ (spaceProj4 W)) Y :=
    (contDiffAt_const.mul hw0).add (contDiffAt_const.mul hw1)
  have hphi : ContDiffAt ℝ ∞ (fun W : Vec4 => rotPhi c₀ s₀ (spaceProj4 W)) Y :=
    ContDiffAt.arctan (n := (⊤ : ℕ∞)) (heta.div hxi (ne_of_gt hY.2))
  have hz : ContDiffAt ℝ ∞ (fun W : Vec4 => 5 * rotPhi c₀ s₀ (spaceProj4 W)) Y :=
    contDiffAt_const.mul hphi
  have hrho : ContDiffAt ℝ ∞ (fun W : Vec4 => torusRho3 (spaceProj4 W)) Y :=
    contDiffAt_sqrt_of_pos ((hw0.pow 2).add (hw1.pow 2)) hrho_sq_pos
  have hu : ContDiffAt ℝ ∞ (fun W : Vec4 => (-W 0) * Real.exp (5 * rotPhi c₀ s₀ (spaceProj4 W))) Y :=
    ht.neg.mul hz.exp
  have hv : ContDiffAt ℝ ∞ (fun W : Vec4 => (-W 0) * Real.exp (-(5 * rotPhi c₀ s₀ (spaceProj4 W)))) Y :=
    ht.neg.mul hz.neg.exp
  have hx : ContDiffAt ℝ ∞ (fun W : Vec4 => torusX3 (spaceProj4 W)) Y :=
    hrho.sub contDiffAt_const
  unfold coneNullFwd
  exact ((((hu.smul contDiffAt_const).add (hv.smul contDiffAt_const)).add
    (hx.smul contDiffAt_const)).add (hw2.smul contDiffAt_const)).contDiffWithinAt

lemma contDiffOn_coneNullInv_pos (c₀ s₀ : ℝ) :
    ContDiffOn ℝ ∞ (coneNullInv c₀ s₀) {Z : Vec4 | 0 < Z 0 ∧ 0 < Z 1} := by
  intro Z ⟨h0, h1⟩
  have hz0 : ContDiffAt ℝ ∞ (fun W : Vec4 => W 0) Z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt
  have hz1 : ContDiffAt ℝ ∞ (fun W : Vec4 => W 1) Z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt
  have hz2 : ContDiffAt ℝ ∞ (fun W : Vec4 => W 2) Z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffAt
  have hz3 : ContDiffAt ℝ ∞ (fun W : Vec4 => W 3) Z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt
  have ht : ContDiffAt ℝ ∞ (fun W : Vec4 => -Real.sqrt (W 0 * W 1)) Z :=
    (contDiffAt_sqrt_of_pos (hz0.mul hz1) (mul_pos h0 h1)).neg
  have hphi : ContDiffAt ℝ ∞ (fun W : Vec4 => (1 / 10 : ℝ) * Real.log (W 0 / W 1)) Z :=
    contDiffAt_const.mul ((hz0.div hz1 (ne_of_gt h1)).log (ne_of_gt (div_pos h0 h1)))
  have hrho : ContDiffAt ℝ ∞ (fun W : Vec4 => 10 + W 2) Z :=
    contDiffAt_const.add hz2
  have hxi : ContDiffAt ℝ ∞
      (fun W : Vec4 => (10 + W 2) * Real.cos ((1 / 10 : ℝ) * Real.log (W 0 / W 1))) Z :=
    hrho.mul hphi.cos
  have heta : ContDiffAt ℝ ∞
      (fun W : Vec4 => (10 + W 2) * Real.sin ((1 / 10 : ℝ) * Real.log (W 0 / W 1))) Z :=
    hrho.mul hphi.sin
  have hw0 : ContDiffAt ℝ ∞
      (fun W : Vec4 =>
        c₀ * ((10 + W 2) * Real.cos ((1 / 10 : ℝ) * Real.log (W 0 / W 1))) -
        s₀ * ((10 + W 2) * Real.sin ((1 / 10 : ℝ) * Real.log (W 0 / W 1)))) Z :=
    ((contDiffAt_const (c := c₀)).mul hxi).sub ((contDiffAt_const (c := s₀)).mul heta)
  have hw1 : ContDiffAt ℝ ∞
      (fun W : Vec4 =>
        s₀ * ((10 + W 2) * Real.cos ((1 / 10 : ℝ) * Real.log (W 0 / W 1))) +
        c₀ * ((10 + W 2) * Real.sin ((1 / 10 : ℝ) * Real.log (W 0 / W 1)))) Z :=
    ((contDiffAt_const (c := s₀)).mul hxi).add ((contDiffAt_const (c := c₀)).mul heta)
  unfold coneNullInv
  exact ((((ht.smul contDiffAt_const).add (hw0.smul contDiffAt_const)).add
    (hw1.smul contDiffAt_const)).add (hz3.smul contDiffAt_const)).contDiffWithinAt

def coneNullTgt (c₀ s₀ : ℝ) : Set Vec4 :=
  {Z : Vec4 | 0 < Z 0 ∧ 0 < Z 1 ∧
    |(1 / 10 : ℝ) * Real.log (Z 0 / Z 1)| < Real.pi / 2 ∧
    -10 < Z 2 ∧
    coneNullInv c₀ s₀ Z ∈ coneNullSrc c₀ s₀}

lemma isOpen_coneNullTgt (c₀ s₀ : ℝ) : IsOpen (coneNullTgt c₀ s₀) := by
  let P : Set Vec4 := {Z : Vec4 | 0 < Z 0 ∧ 0 < Z 1 ∧
    |(1 / 10 : ℝ) * Real.log (Z 0 / Z 1)| < Real.pi / 2 ∧ -10 < Z 2}
  have hz0 : Continuous (fun Z : Vec4 => Z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
  have hz1 : Continuous (fun Z : Vec4 => Z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
  have hz2 : Continuous (fun Z : Vec4 => Z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
  have hpos : IsOpen {Z : Vec4 | 0 < Z 0 ∧ 0 < Z 1} :=
    (isOpen_lt continuous_const hz0).inter (isOpen_lt continuous_const hz1)
  have hlog_cont : ContinuousOn (fun Z : Vec4 => |(1 / 10 : ℝ) * Real.log (Z 0 / Z 1)|)
      {Z : Vec4 | 0 < Z 0 ∧ 0 < Z 1} := by
    intro Z ⟨h0, h1⟩
    exact (((continuousAt_const.mul ((hz0.continuousAt.div hz1.continuousAt (ne_of_gt h1)).log
      (ne_of_gt (div_pos h0 h1)))).abs)).continuousWithinAt
  have hP_open : IsOpen P := by
    have h1 : IsOpen ({Z : Vec4 | 0 < Z 0 ∧ 0 < Z 1} ∩
        {Z : Vec4 | |(1 / 10 : ℝ) * Real.log (Z 0 / Z 1)| < Real.pi / 2}) :=
      hlog_cont.isOpen_inter_preimage hpos (isOpen_Iio (a := Real.pi / 2))
    have heq : P = ({Z : Vec4 | 0 < Z 0 ∧ 0 < Z 1} ∩
        {Z : Vec4 | |(1 / 10 : ℝ) * Real.log (Z 0 / Z 1)| < Real.pi / 2}) ∩
        {Z : Vec4 | -10 < Z 2} := by
      ext Z
      change (0 < Z 0 ∧ 0 < Z 1 ∧ |(1 / 10 : ℝ) * Real.log (Z 0 / Z 1)| < Real.pi / 2 ∧ -10 < Z 2) ↔
        ((0 < Z 0 ∧ 0 < Z 1) ∧ |(1 / 10 : ℝ) * Real.log (Z 0 / Z 1)| < Real.pi / 2) ∧ -10 < Z 2
      tauto
    rw [heq]
    exact h1.inter (isOpen_lt continuous_const hz2)
  have hinv_cont : ContinuousOn (coneNullInv c₀ s₀) P :=
    (contDiffOn_coneNullInv_pos c₀ s₀).continuousOn.mono fun _ h => ⟨h.1, h.2.1⟩
  have heq_tgt : coneNullTgt c₀ s₀ = P ∩ (coneNullInv c₀ s₀) ⁻¹' (coneNullSrc c₀ s₀) := by
    ext Z
    change (0 < Z 0 ∧ 0 < Z 1 ∧ |(1 / 10 : ℝ) * Real.log (Z 0 / Z 1)| < Real.pi / 2 ∧
        -10 < Z 2 ∧ coneNullInv c₀ s₀ Z ∈ coneNullSrc c₀ s₀) ↔
      (0 < Z 0 ∧ 0 < Z 1 ∧ |(1 / 10 : ℝ) * Real.log (Z 0 / Z 1)| < Real.pi / 2 ∧ -10 < Z 2) ∧
        coneNullInv c₀ s₀ Z ∈ coneNullSrc c₀ s₀
    tauto
  rw [heq_tgt]
  exact hinv_cont.isOpen_inter_preimage hP_open (isOpen_coneNullSrc c₀ s₀)

lemma coneNullInv_comp_fwd {c₀ s₀ : ℝ} (hcs : c₀ ^ 2 + s₀ ^ 2 = 1)
    {Y : Vec4} (hY : Y ∈ coneNullSrc c₀ s₀) :
    coneNullInv c₀ s₀ (coneNullFwd c₀ s₀ Y) = Y := by
  let t := Y 0
  let w := spaceProj4 Y
  let φ := rotPhi c₀ s₀ w
  let z := 5 * φ
  have ht_neg : t < 0 := hY.1.1
  have hnt_pos : 0 < -t := neg_pos.mpr ht_neg
  have hxi_pos : 0 < rotXi c₀ s₀ w := hY.2
  have hrho_sq_pos : 0 < torusRhoSq3 w := by
    rw [← rotXi_sq_add_rotEta_sq hcs w]; positivity
  have hrho_pos : 0 < torusRho3 w := Real.sqrt_pos.mpr hrho_sq_pos
  have hF0 : (coneNullFwd c₀ s₀ Y) 0 = (-t) * Real.exp z := by simp [coneNullFwd, t, w, z, φ]
  have hF1 : (coneNullFwd c₀ s₀ Y) 1 = (-t) * Real.exp (-z) := by simp [coneNullFwd, t, w, z, φ]
  have hF2 : (coneNullFwd c₀ s₀ Y) 2 = torusX3 w := by simp [coneNullFwd, w]
  have hF3 : (coneNullFwd c₀ s₀ Y) 3 = torusY3 w := by simp [coneNullFwd, w]
  have hprod : (coneNullFwd c₀ s₀ Y) 0 * (coneNullFwd c₀ s₀ Y) 1 = (-t) ^ 2 := by
    rw [hF0, hF1]
    calc ((-t) * Real.exp z) * ((-t) * Real.exp (-z))
        = (-t) ^ 2 * (Real.exp z * Real.exp (-z)) := by ring
      _ = (-t) ^ 2 * Real.exp (z + (-z)) := by rw [← Real.exp_add]
      _ = (-t) ^ 2 := by simp
  have ht_rec : -Real.sqrt ((coneNullFwd c₀ s₀ Y) 0 * (coneNullFwd c₀ s₀ Y) 1) = t := by
    rw [hprod, Real.sqrt_sq hnt_pos.le, neg_neg]
  have hquot : (coneNullFwd c₀ s₀ Y) 0 / (coneNullFwd c₀ s₀ Y) 1 = Real.exp (10 * φ) := by
    rw [hF0, hF1]
    have hne : -t ≠ 0 := ne_of_gt hnt_pos
    calc ((-t) * Real.exp z) / ((-t) * Real.exp (-z))
        = Real.exp z / Real.exp (-z) := mul_div_mul_left _ _ hne
      _ = Real.exp (z - (-z)) := (Real.exp_sub z (-z)).symm
      _ = Real.exp (10 * φ) := by dsimp only [z]; ring_nf
  have hphi_rec : (1 / 10 : ℝ) * Real.log ((coneNullFwd c₀ s₀ Y) 0 / (coneNullFwd c₀ s₀ Y) 1) = φ := by
    rw [hquot, Real.log_exp]; ring
  have hrho_rec : 10 + (coneNullFwd c₀ s₀ Y) 2 = torusRho3 w := by
    rw [hF2]; unfold torusX3; ring
  have hrad_eq : Real.sqrt (1 + (rotEta c₀ s₀ w / rotXi c₀ s₀ w) ^ 2) =
      torusRho3 w / rotXi c₀ s₀ w := by
    have hxi_ne : rotXi c₀ s₀ w ≠ 0 := ne_of_gt hxi_pos
    have h1 : 1 + (rotEta c₀ s₀ w / rotXi c₀ s₀ w) ^ 2 =
        torusRhoSq3 w / (rotXi c₀ s₀ w) ^ 2 := by
      rw [← rotXi_sq_add_rotEta_sq hcs w]; field_simp
    rw [h1, Real.sqrt_div hrho_sq_pos.le, Real.sqrt_sq hxi_pos.le]
    rfl
  have hxi_rec : torusRho3 w * Real.cos φ = rotXi c₀ s₀ w := by
    dsimp only [φ, rotPhi]
    rw [Real.cos_arctan, hrad_eq]
    have hxi_ne : rotXi c₀ s₀ w ≠ 0 := ne_of_gt hxi_pos
    have hrho_ne : torusRho3 w ≠ 0 := ne_of_gt hrho_pos
    field_simp
  have heta_rec : torusRho3 w * Real.sin φ = rotEta c₀ s₀ w := by
    dsimp only [φ, rotPhi]
    rw [Real.sin_arctan, hrad_eq]
    have hxi_ne : rotXi c₀ s₀ w ≠ 0 := ne_of_gt hxi_pos
    have hrho_ne : torusRho3 w ≠ 0 := ne_of_gt hrho_pos
    field_simp
  have hw0_rec : c₀ * rotXi c₀ s₀ w - s₀ * rotEta c₀ s₀ w = w 0 := by
    calc c₀ * rotXi c₀ s₀ w - s₀ * rotEta c₀ s₀ w
        = (c₀ ^ 2 + s₀ ^ 2) * w 0 := by unfold rotXi rotEta; ring
      _ = w 0 := by rw [hcs, one_mul]
  have hw1_rec : s₀ * rotXi c₀ s₀ w + c₀ * rotEta c₀ s₀ w = w 1 := by
    calc s₀ * rotXi c₀ s₀ w + c₀ * rotEta c₀ s₀ w
        = (c₀ ^ 2 + s₀ ^ 2) * w 1 := by unfold rotXi rotEta; ring
      _ = w 1 := by rw [hcs, one_mul]
  unfold coneNullInv
  dsimp only
  rw [ht_rec, hphi_rec, hrho_rec, hxi_rec, heta_rec, hw0_rec, hw1_rec, hF3]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [t, w, torusY3]

lemma coneNullFwd_comp_inv {c₀ s₀ : ℝ} (hcs : c₀ ^ 2 + s₀ ^ 2 = 1)
    {Z : Vec4} (hZ : Z ∈ coneNullTgt c₀ s₀) :
    coneNullFwd c₀ s₀ (coneNullInv c₀ s₀ Z) = Z := by
  obtain ⟨h0, h1, hphi_abs, h2, _⟩ := hZ
  let φ := (1 / 10 : ℝ) * Real.log (Z 0 / Z 1)
  let ρ := 10 + Z 2
  let ξ := ρ * Real.cos φ
  let η := ρ * Real.sin φ
  let Y := coneNullInv c₀ s₀ Z
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hphi_lt : -(Real.pi / 2) < φ ∧ φ < Real.pi / 2 := abs_lt.mp hphi_abs
  have hY0 : Y 0 = -Real.sqrt (Z 0 * Z 1) := by simp [Y, coneNullInv]
  have hYw : spaceProj4 Y = mkVec3 (c₀ * ξ - s₀ * η) (s₀ * ξ + c₀ * η) (Z 3) := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [Y, coneNullInv, φ, ρ, ξ, η]
  have hrot_xi : rotXi c₀ s₀ (spaceProj4 Y) = ξ := by
    rw [hYw]; unfold rotXi; simp only [mkVec3_zero, mkVec3_one]
    calc c₀ * (c₀ * ξ - s₀ * η) + s₀ * (s₀ * ξ + c₀ * η)
        = (c₀ ^ 2 + s₀ ^ 2) * ξ := by ring
      _ = ξ := by rw [hcs, one_mul]
  have hrot_eta : rotEta c₀ s₀ (spaceProj4 Y) = η := by
    rw [hYw]; unfold rotEta; simp only [mkVec3_zero, mkVec3_one]
    calc -s₀ * (c₀ * ξ - s₀ * η) + c₀ * (s₀ * ξ + c₀ * η)
        = (c₀ ^ 2 + s₀ ^ 2) * η := by ring
      _ = η := by rw [hcs, one_mul]
  have hrho_Y : torusRho3 (spaceProj4 Y) = ρ := by
    unfold torusRho3
    rw [← rotXi_sq_add_rotEta_sq hcs (spaceProj4 Y), hrot_xi, hrot_eta]
    have : ξ ^ 2 + η ^ 2 = ρ ^ 2 := by
      dsimp only [ξ, η]
      calc (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2
          = ρ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [this, Real.sqrt_sq hρ_pos.le]
  have hphi_Y : rotPhi c₀ s₀ (spaceProj4 Y) = φ := by
    unfold rotPhi
    rw [hrot_eta, hrot_xi]
    have htan : η / ξ = Real.tan φ := by
      dsimp only [ξ, η]
      rw [mul_div_mul_left _ _ (ne_of_gt hρ_pos), Real.tan_eq_sin_div_cos]
    rw [htan, Real.arctan_tan hphi_lt.1 hphi_lt.2]
  have hsqrt_prod : Real.sqrt (Z 0 * Z 1) =
      Real.exp ((1 / 2 : ℝ) * (Real.log (Z 0) + Real.log (Z 1))) := by
    have hprod_exp : Z 0 * Z 1 =
        (Real.exp ((1 / 2 : ℝ) * (Real.log (Z 0) + Real.log (Z 1)))) ^ 2 := by
      rw [sq, ← Real.exp_add]
      have : (1 / 2 : ℝ) * (Real.log (Z 0) + Real.log (Z 1)) +
          (1 / 2 : ℝ) * (Real.log (Z 0) + Real.log (Z 1)) =
          Real.log (Z 0) + Real.log (Z 1) := by ring
      rw [this, Real.exp_add, Real.exp_log h0, Real.exp_log h1]
    rw [hprod_exp, Real.sqrt_sq (Real.exp_pos _).le]
  have h5phi : 5 * φ = (1 / 2 : ℝ) * (Real.log (Z 0) - Real.log (Z 1)) := by
    dsimp only [φ]
    rw [Real.log_div (ne_of_gt h0) (ne_of_gt h1)]
    ring
  have hu_eq : (-Y 0) * Real.exp (5 * rotPhi c₀ s₀ (spaceProj4 Y)) = Z 0 := by
    rw [hY0, neg_neg, hphi_Y, hsqrt_prod, h5phi, ← Real.exp_add]
    have : (1 / 2 : ℝ) * (Real.log (Z 0) + Real.log (Z 1)) +
        (1 / 2 : ℝ) * (Real.log (Z 0) - Real.log (Z 1)) = Real.log (Z 0) := by ring
    rw [this, Real.exp_log h0]
  have hv_eq : (-Y 0) * Real.exp (-(5 * rotPhi c₀ s₀ (spaceProj4 Y))) = Z 1 := by
    rw [hY0, neg_neg, hphi_Y, hsqrt_prod, h5phi, ← Real.exp_add]
    have : (1 / 2 : ℝ) * (Real.log (Z 0) + Real.log (Z 1)) +
        -((1 / 2 : ℝ) * (Real.log (Z 0) - Real.log (Z 1))) = Real.log (Z 1) := by ring
    rw [this, Real.exp_log h1]
  have hx_eq : torusX3 (spaceProj4 Y) = Z 2 := by
    unfold torusX3; rw [hrho_Y]; dsimp only [ρ]; ring
  have hy_eq : torusY3 (spaceProj4 Y) = Z 3 := by
    unfold torusY3; rw [hYw]; simp
  unfold coneNullFwd
  change mkVec4 ((-Y 0) * Real.exp (5 * rotPhi c₀ s₀ (spaceProj4 Y)))
      ((-Y 0) * Real.exp (-(5 * rotPhi c₀ s₀ (spaceProj4 Y))))
      (torusX3 (spaceProj4 Y)) (torusY3 (spaceProj4 Y)) = Z
  rw [hu_eq, hv_eq, hx_eq, hy_eq]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp

/-- Raw `OpenPartialHomeomorph Vec4 Vec4` carrying `coneNullSrc c₀ s₀` isometrically onto
`coneNullTgt c₀ s₀`. -/
def coneNullRawChart (c₀ s₀ : ℝ) (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) :
    OpenPartialHomeomorph Vec4 Vec4 where
  toFun := coneNullFwd c₀ s₀
  invFun := coneNullInv c₀ s₀
  source := coneNullSrc c₀ s₀
  target := coneNullTgt c₀ s₀
  map_source' := fun Y hY => by
    let t := Y 0
    let w := spaceProj4 Y
    let φ := rotPhi c₀ s₀ w
    let z := 5 * φ
    have hnt_pos : 0 < -t := neg_pos.mpr hY.1.1
    have hF0 : (coneNullFwd c₀ s₀ Y) 0 = (-t) * Real.exp z := by simp [coneNullFwd, t, w, z, φ]
    have hF1 : (coneNullFwd c₀ s₀ Y) 1 = (-t) * Real.exp (-z) := by simp [coneNullFwd, t, w, z, φ]
    have hF2 : (coneNullFwd c₀ s₀ Y) 2 = torusX3 w := by simp [coneNullFwd, w]
    have hquot : (coneNullFwd c₀ s₀ Y) 0 / (coneNullFwd c₀ s₀ Y) 1 = Real.exp (10 * φ) := by
      rw [hF0, hF1, mul_div_mul_left _ _ (ne_of_gt hnt_pos), ← Real.exp_sub]
      dsimp only [z]; ring_nf
    have hphi_eq : (1 / 10 : ℝ) * Real.log ((coneNullFwd c₀ s₀ Y) 0 / (coneNullFwd c₀ s₀ Y) 1) = φ := by
      rw [hquot, Real.log_exp]; ring
    have hphi_bd : |φ| < Real.pi / 2 := abs_lt.mpr
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have hx_gt : -10 < torusX3 w := by
      have hr := (torusRho3_gt_of_rSm_lt (misnerConeSet4_space_mem_base hY.1)).1
      unfold torusX3; linarith
    exact ⟨by rw [hF0]; positivity, by rw [hF1]; positivity,
      by rwa [hphi_eq], by rwa [hF2],
      by rw [coneNullInv_comp_fwd hcs hY]; exact hY⟩
  map_target' := fun _ hZ => hZ.2.2.2.2
  left_inv' := fun _ hY => coneNullInv_comp_fwd hcs hY
  right_inv' := fun _ hZ => coneNullFwd_comp_inv hcs hZ
  open_source := isOpen_coneNullSrc c₀ s₀
  open_target := isOpen_coneNullTgt c₀ s₀
  continuousOn_toFun := (contDiffOn_coneNullFwd c₀ s₀).continuousOn
  continuousOn_invFun :=
    (contDiffOn_coneNullInv_pos c₀ s₀).continuousOn.mono fun _ h => ⟨h.1, h.2.1⟩

lemma hasFDerivAt_coneNullFwd {c₀ s₀ : ℝ} (hcs : c₀ ^ 2 + s₀ ^ 2 = 1)
    {Y : Vec4} (hY : Y ∈ coneNullSrc c₀ s₀) :
    let t := Y 0
    let z := 5 * rotPhi c₀ s₀ (spaceProj4 Y)
    let Lu : Vec4 →L[ℝ] ℝ := (-Real.exp z) • dT4 + ((-t) * Real.exp z) • dZ4 Y
    let Lv : Vec4 →L[ℝ] ℝ := (-Real.exp (-z)) • dT4 + (t * Real.exp (-z)) • dZ4 Y
    HasFDerivAt (coneNullFwd c₀ s₀)
      (Lu.smulRight (basisVec4 0) + Lv.smulRight (basisVec4 1) +
       (dX4 Y).smulRight (basisVec4 2) + dY4.smulRight (basisVec4 3)) Y := by
  intro t z Lu Lv
  have hrho_sq_pos : 0 < torusRhoSq3 (spaceProj4 Y) :=
    lt_trans (by norm_num) (misnerConeSet4_rhoSq_gt hY.1)
  have hd_t : HasFDerivAt (fun W : Vec4 => -W 0) (-dT4) Y :=
    (dT4.hasFDerivAt (x := Y)).neg
  have hd_z : HasFDerivAt (fun W : Vec4 => 5 * rotPhi c₀ s₀ (spaceProj4 W)) (dZ4 Y) Y := by
    have h1 := ((hasFDerivAt_rotPhi hcs hY.2).comp Y (spaceProj4.hasFDerivAt)).const_mul 5
    refine h1.congr_fderiv ?_
    ext a; simp [dZ4]
  have hd_u : HasFDerivAt
      (fun W : Vec4 => (-W 0) * Real.exp (5 * rotPhi c₀ s₀ (spaceProj4 W))) Lu Y := by
    have hexp := (Real.hasDerivAt_exp z).comp_hasFDerivAt Y hd_z
    refine (hd_t.mul hexp).congr_fderiv ?_
    ext a; simp [Lu, t, z]; ring
  have hd_v : HasFDerivAt
      (fun W : Vec4 => (-W 0) * Real.exp (-(5 * rotPhi c₀ s₀ (spaceProj4 W)))) Lv Y := by
    have hexp := (Real.hasDerivAt_exp (-z)).comp_hasFDerivAt Y hd_z.neg
    refine (hd_t.mul hexp).congr_fderiv ?_
    ext a; simp [Lv, t, z]; ring
  have hd_x : HasFDerivAt (fun W : Vec4 => torusX3 (spaceProj4 W)) (dX4 Y) Y :=
    (hasFDerivAt_torusX3 hrho_sq_pos).comp Y spaceProj4.hasFDerivAt
  have hd_y : HasFDerivAt (fun W : Vec4 => torusY3 (spaceProj4 W)) dY4 Y :=
    (hasFDerivAt_torusY3 (spaceProj4 Y)).comp Y spaceProj4.hasFDerivAt
  exact hasFDerivAt_mkVec4 hd_u hd_v hd_x hd_y

/-- Local null-Minkowski isometry chart `OpenPartialHomeomorph misnerConeOpens4 Vec4` attached to
any unit direction `(c₀, s₀)`. -/
def coneNullChart (c₀ s₀ : ℝ) (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) :
    OpenPartialHomeomorph misnerConeOpens4 Vec4 :=
  (opensSubtypePartialHomeomorph misnerConeOpens4).trans (coneNullRawChart c₀ s₀ hcs)

lemma coneNullChart_isLocalIsometry {c₀ s₀ : ℝ} (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) :
    misnerConeMetric4.IsLocalIsometry nullMinkowskiMetric4 (coneNullChart c₀ s₀ hcs) := by
  let e_O := opensSubtypePartialHomeomorph misnerConeOpens4
  let e_raw := coneNullRawChart c₀ s₀ hcs
  let e := coneNullChart c₀ s₀ hcs
  have he_src : ∀ q : misnerConeOpens4, q ∈ e.source ↔ q.1 ∈ coneNullSrc c₀ s₀ := fun q => by
    change (q ∈ e_O.source ∧ e_O q ∈ e_raw.source) ↔ _
    rw [opensSubtypePartialHomeomorph_source, opensSubtypePartialHomeomorph_apply]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ q, h⟩⟩
  have he_apply : ∀ q : misnerConeOpens4, e q = coneNullFwd c₀ s₀ q.1 := fun q => by
    change e_raw (e_O q) = _
    rw [opensSubtypePartialHomeomorph_apply]; rfl
  have hsm_fwd : ContMDiffOn I₄ I₄ ∞ e e.source := by
    intro q hq
    have hq_raw : q.1 ∈ coneNullSrc c₀ s₀ := (he_src q).mp hq
    have hc_raw : ContMDiffAt I₄ I₄ ∞ (coneNullFwd c₀ s₀) q.1 :=
      ((contDiffOn_coneNullFwd c₀ s₀).contDiffAt
        ((isOpen_coneNullSrc c₀ s₀).mem_nhds hq_raw)).contMDiffAt
    have hcomp := hc_raw.comp q (contMDiff_subtype_val (n := ∞)).contMDiffAt
    exact (hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => (he_apply r).symm)).contMDiffWithinAt
  have hsm_inv : ContMDiffOn I₄ I₄ ∞ e.symm e.target := by
    intro Z hZ
    have hZ_tgt : Z ∈ coneNullTgt c₀ s₀ := hZ.1
    have hc_inv : ContMDiffAt I₄ I₄ ∞ (coneNullInv c₀ s₀) Z :=
      (((contDiffOn_coneNullInv_pos c₀ s₀).mono fun _ h => ⟨h.1, h.2.1⟩).contDiffAt
        ((isOpen_coneNullTgt c₀ s₀).mem_nhds hZ_tgt)).contMDiffAt
    have hinv_mem : coneNullInv c₀ s₀ Z ∈ e_O.target := by
      rw [opensSubtypePartialHomeomorph_target]; exact hZ_tgt.2.2.2.2.1
    have hc_symm : ContMDiffAt I₄ I₄ ∞ e_O.symm (coneNullInv c₀ s₀ Z) :=
      (opensSubtypePartialHomeomorph_symm_contMDiffOn misnerConeOpens4).contMDiffAt
        (e_O.open_target.mem_nhds hinv_mem)
    exact (hc_symm.comp Z hc_inv).contMDiffWithinAt
  refine ⟨hsm_fwd, hsm_inv, fun q hq (u : Vec4) (v : Vec4) => ?_⟩
  have hq_raw : q.1 ∈ coneNullSrc c₀ s₀ := (he_src q).mp hq
  have hfd := hasFDerivAt_coneNullFwd hcs hq_raw
  have hmf (a : Vec4) : mfderiv I₄ I₄ e q a = fderiv ℝ (coneNullFwd c₀ s₀) q.1 a := by
    have hfn : (e : misnerConeOpens4 → Vec4) = (coneNullFwd c₀ s₀) ∘ Subtype.val :=
      funext he_apply
    have hmd_raw : MDifferentiableAt I₄ I₄ (coneNullFwd c₀ s₀) q.1 :=
      mdifferentiableAt_iff_differentiableAt.mpr hfd.differentiableAt
    have hmd_sub : MDifferentiableAt I₄ I₄ (Subtype.val : misnerConeOpens4 → Vec4) q :=
      (contMDiff_subtype_val (n := ∞) q).mdifferentiableAt (by simp)
    rw [hfn, mfderiv_comp_apply q hmd_raw hmd_sub a,
      opens_mfderiv_subtypeVal misnerConeOpens4 q a, mfderiv_eq_fderiv]
    rfl
  change nullMinkowskiBilin4 (mfderiv I₄ I₄ e q u) (mfderiv I₄ I₄ e q v) =
    misnerConeBilin4 q.1 u v
  rw [hmf u, hmf v, hfd.fderiv]
  let t := q.1 0
  let z := 5 * rotPhi c₀ s₀ (spaceProj4 q.1)
  have hexp_cancel : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let L := ((-Real.exp z) • dT4 + ((-t) * Real.exp z) • dZ4 q.1).smulRight (basisVec4 0) +
    ((-Real.exp (-z)) • dT4 + (t * Real.exp (-z)) • dZ4 q.1).smulRight (basisVec4 1) +
    (dX4 q.1).smulRight (basisVec4 2) + dY4.smulRight (basisVec4 3)
  have hL0 (a : Vec4) : (L a) 0 = -Real.exp z * a 0 + (-t * Real.exp z) * dZ3 (spaceProj4 q.1) (spaceProj4 a) := by
    simp [L, dT4, dZ4, basisVec4, EuclideanSpace.proj]
  have hL1 (a : Vec4) : (L a) 1 = -Real.exp (-z) * a 0 + (t * Real.exp (-z)) * dZ3 (spaceProj4 q.1) (spaceProj4 a) := by
    simp [L, dT4, dZ4, basisVec4, EuclideanSpace.proj]
  have hL2 (a : Vec4) : (L a) 2 = dX3 (spaceProj4 q.1) (spaceProj4 a) := by
    simp [L, dX4, basisVec4]
  have hL3 (a : Vec4) : (L a) 3 = dY3 (spaceProj4 a) := by
    simp [L, dY4, basisVec4]
  change nullMinkowskiBilin4 (L u) (L v) = misnerConeBilin4 q.1 u v
  rw [nullMinkowskiBilin4_apply, misnerConeBilin4_apply,
    hL0 u, hL0 v, hL1 u, hL1 v, hL2 u, hL2 v, hL3 u, hL3 v]
  calc -(1 / 2 : ℝ) *
        (((-Real.exp z * u 0 + (-t * Real.exp z) * dZ3 (spaceProj4 q.1) (spaceProj4 u)) *
          (-Real.exp (-z) * v 0 + (t * Real.exp (-z)) * dZ3 (spaceProj4 q.1) (spaceProj4 v))) +
         ((-Real.exp (-z) * u 0 + (t * Real.exp (-z)) * dZ3 (spaceProj4 q.1) (spaceProj4 u)) *
          (-Real.exp z * v 0 + (-t * Real.exp z) * dZ3 (spaceProj4 q.1) (spaceProj4 v)))) +
        dX3 (spaceProj4 q.1) (spaceProj4 u) * dX3 (spaceProj4 q.1) (spaceProj4 v) +
        dY3 (spaceProj4 u) * dY3 (spaceProj4 v)
      = (Real.exp z * Real.exp (-z)) *
          (-(u 0) * (v 0) + t ^ 2 * (dZ3 (spaceProj4 q.1) (spaceProj4 u) *
            dZ3 (spaceProj4 q.1) (spaceProj4 v))) +
        dX3 (spaceProj4 q.1) (spaceProj4 u) * dX3 (spaceProj4 q.1) (spaceProj4 v) +
        dY3 (spaceProj4 u) * dY3 (spaceProj4 v) := by
        dsimp only [t, z]; ring
    _ = -(u 0) * (v 0) +
        dX3 (spaceProj4 q.1) (spaceProj4 u) * dX3 (spaceProj4 q.1) (spaceProj4 v) +
        dY3 (spaceProj4 u) * dY3 (spaceProj4 v) +
        (q.1 0) ^ 2 * (dZ3 (spaceProj4 q.1) (spaceProj4 u) *
          dZ3 (spaceProj4 q.1) (spaceProj4 v)) := by
        rw [hexp_cancel, one_mul]; dsimp only [t]; ring

/-- `misnerConeMetric4` solves the 4D Einstein vacuum equations (`Ric = 0`) everywhere on
`misnerConeOpens4`. -/
theorem misnerConeMetric4_isVacuum : misnerConeMetric4.IsVacuum := by
  apply MGHD.isVacuum_of_open_cover
  intro p
  let w := spaceProj4 p.1
  have hrho_sq_pos : 0 < torusRhoSq3 w :=
    lt_trans (by norm_num) (misnerConeSet4_rhoSq_gt p.2)
  have hrho_pos : 0 < torusRho3 w := Real.sqrt_pos.mpr hrho_sq_pos
  have hrho_ne : torusRho3 w ≠ 0 := ne_of_gt hrho_pos
  let c₀ := w 0 / torusRho3 w
  let s₀ := w 1 / torusRho3 w
  have hcs : c₀ ^ 2 + s₀ ^ 2 = 1 := by
    dsimp only [c₀, s₀]
    have hsq : (torusRho3 w) ^ 2 = torusRhoSq3 w := Real.sq_sqrt hrho_sq_pos.le
    calc (w 0 / torusRho3 w) ^ 2 + (w 1 / torusRho3 w) ^ 2
        = ((w 0) ^ 2 + (w 1) ^ 2) / (torusRho3 w) ^ 2 := by field_simp
      _ = torusRhoSq3 w / torusRhoSq3 w := by rw [hsq]; rfl
      _ = 1 := div_self (ne_of_gt hrho_sq_pos)
  have hxi_p : 0 < rotXi c₀ s₀ w := by
    unfold rotXi
    dsimp only [c₀, s₀]
    have hsq : (torusRho3 w) ^ 2 = torusRhoSq3 w := Real.sq_sqrt hrho_sq_pos.le
    have h1 : (w 0 / torusRho3 w) * w 0 + (w 1 / torusRho3 w) * w 1 = torusRho3 w := by
      calc (w 0 / torusRho3 w) * w 0 + (w 1 / torusRho3 w) * w 1
          = torusRhoSq3 w / torusRho3 w := by unfold torusRhoSq3; field_simp
        _ = (torusRho3 w) ^ 2 / torusRho3 w := by rw [hsq]
        _ = torusRho3 w := by field_simp
    rw [h1]; exact hrho_pos
  refine ⟨Vec4, inferInstance, inferInstance, inferInstance,
    nullMinkowskiMetric4, coneNullChart c₀ s₀ hcs, ?_,
    coneNullChart_isLocalIsometry hcs, nullMinkowskiMetric4_isVacuum⟩
  show p ∈ (opensSubtypePartialHomeomorph misnerConeOpens4).source ∧
    opensSubtypePartialHomeomorph misnerConeOpens4 p ∈ coneNullSrc c₀ s₀
  exact ⟨by rw [opensSubtypePartialHomeomorph_source]; exact mem_univ p,
    by rw [opensSubtypePartialHomeomorph_apply]; exact ⟨p.2, hxi_p⟩⟩


/-! ### 3c. Global Hyperbolicity and Cauchy-Slice Development on `misnerConeOpens4` -/

lemma vec4_norm_sq (u : Vec4) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_four]

lemma vec4_norm_le_add_time_space (u : Vec4) :
    ‖u‖ ≤ |u 0| + ‖spaceProj4 u‖ := by
  have hnn : 0 ≤ |u 0| + ‖spaceProj4 u‖ := by positivity
  have hsq : ‖u‖ ^ 2 ≤ (|u 0| + ‖spaceProj4 u‖) ^ 2 := by
    have hs : ‖spaceProj4 u‖ ^ 2 = (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by
      rw [vec3_norm_sq]; simp
    have h0 : |u 0| ^ 2 = (u 0) ^ 2 := sq_abs (u 0)
    have hprod : 0 ≤ 2 * |u 0| * ‖spaceProj4 u‖ := by positivity
    calc ‖u‖ ^ 2 = (u 0) ^ 2 + ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) := by
          rw [vec4_norm_sq]; ring
      _ = |u 0| ^ 2 + ‖spaceProj4 u‖ ^ 2 := by rw [h0, hs]
      _ ≤ (|u 0| + ‖spaceProj4 u‖) ^ 2 := by nlinarith
  exact le_of_sq_le_sq hsq hnn

lemma vec4_norm_sub_le (u v : Vec4) :
    ‖u - v‖ ≤ |u 0 - v 0| + ‖spaceProj4 u - spaceProj4 v‖ := by
  have h := vec4_norm_le_add_time_space (u - v)
  have h0 : (u - v) 0 = u 0 - v 0 := rfl
  rw [h0, map_sub] at h
  exact h

/-- Cone boundary functions `f_+(Y) = torusRSm3(w) - (t + 1)` and
`f_-(Y) = torusRSm3(w) + (t + 1)` on `Vec4`. -/
def coneBoundaryUpper4 (Y : Vec4) : ℝ :=
  torusRSm3 (spaceProj4 Y) - (Y 0 + 1)

def coneBoundaryLower4 (Y : Vec4) : ℝ :=
  torusRSm3 (spaceProj4 Y) + (Y 0 + 1)

lemma misnerConeSet4_norm_lt_20 {Y : Vec4} (hY : Y ∈ misnerConeSet4) :
    ‖Y‖ < 20 := by
  have hbase : spaceProj4 Y ∈ torusBaseSet3 := misnerConeSet4_space_mem_base hY
  have hrho_bd := (torusRho3_gt_of_rSm_lt hbase).2
  have hrho_nn : 0 ≤ torusRhoSq3 (spaceProj4 Y) := by unfold torusRhoSq3; positivity
  have hrho_0 : 0 ≤ torusRho3 (spaceProj4 Y) := Real.sqrt_nonneg _
  have hrho_sq : torusRhoSq3 (spaceProj4 Y) < (23 / 2 : ℝ) ^ 2 := by
    calc torusRhoSq3 (spaceProj4 Y) = (torusRho3 (spaceProj4 Y)) ^ 2 :=
          (Real.sq_sqrt hrho_nn).symm
      _ < (23 / 2 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hrho_bd
  have hy_sq : ((spaceProj4 Y) 2) ^ 2 < (9 / 4 : ℝ) := by
    have hr_nn : 0 ≤ torusRSmSq3 (spaceProj4 Y) := by unfold torusRSmSq3; positivity
    have hr_sq : torusRSmSq3 (spaceProj4 Y) < (3 / 2 : ℝ) ^ 2 := by
      calc torusRSmSq3 (spaceProj4 Y) = (torusRSm3 (spaceProj4 Y)) ^ 2 :=
            (Real.sq_sqrt hr_nn).symm
        _ < (3 / 2 : ℝ) ^ 2 := sq_lt_sq' (by linarith [one_fourth_le_torusRSm3 (spaceProj4 Y)]) hbase
    unfold torusRSmSq3 torusY3 at hr_sq
    nlinarith [sq_nonneg (torusX3 (spaceProj4 Y))]
  have ht_gt : -(9 / 4 : ℝ) < Y 0 := by
    linarith [hY.2.2, one_fourth_le_torusRSm3 (spaceProj4 Y)]
  have ht_sq : (Y 0) ^ 2 < (9 / 4 : ℝ) ^ 2 :=
    sq_lt_sq' ht_gt (lt_trans hY.1 (by norm_num))
  have hnorm_sq : ‖Y‖ ^ 2 < (20 : ℝ) ^ 2 := by
    rw [vec4_norm_sq]
    unfold torusRhoSq3 at hrho_sq
    simp at hrho_sq hy_sq
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hnorm_sq

/-- Pointwise causal-cone speed bounds on `misnerConeOpens4`: every future-causal tangent vector
`v` has `0 < v 0`, `|d(torusRSm3)(v_w)| < v 0`, and away from `t = 0` (`p.1 0 ≤ -ε`),
`‖spaceProj4 v‖ ≤ √(1 + 6 / ε²) * v 0`. -/
lemma misnerCone_futureCausal_estimates (p : misnerConeOpens4) (v : Vec4)
    (hvv : misnerConeBilin4 p.1 v v ≤ 0)
    (htv : misnerConeBilin4 p.1 (basisVec4 0) v ≤ 0)
    (hne : v ≠ 0) :
    0 < v 0 ∧
    |((torusX3 (spaceProj4 p.1) / torusRSm3 (spaceProj4 p.1)) *
        dX3 (spaceProj4 p.1) (spaceProj4 v) +
      (torusY3 (spaceProj4 p.1) / torusRSm3 (spaceProj4 p.1)) *
        dY3 (spaceProj4 v))| < v 0 ∧
    (∀ {ε : ℝ}, 0 < ε → p.1 0 ≤ -ε →
      ‖spaceProj4 v‖ ≤ Real.sqrt (1 + 6 / ε ^ 2) * v 0) := by
  have hv0_nn : 0 ≤ v 0 := by
    rw [misnerConeBilin4_apply] at htv
    have hsp0 : spaceProj4 (basisVec4 0) = 0 := by
      refine PiLp.ext fun i => ?_; fin_cases i <;> simp [basisVec4]
    rw [hsp0] at htv; simp [basisVec4] at htv
    exact htv
  have ht_pos : 0 < (p.1 0) ^ 2 := sq_pos_of_neg p.2.1
  have hrho_sq_pos : 0 < torusRhoSq3 (spaceProj4 p.1) :=
    lt_trans (by norm_num) (misnerConeSet4_rhoSq_gt p.2)
  rw [misnerConeBilin4_apply] at hvv
  let w := spaceProj4 p.1
  let vw := spaceProj4 v
  have hv0_pos : 0 < v 0 := by
    rcases eq_or_lt_of_le hv0_nn with h0 | hpos
    · exfalso
      rw [← h0] at hvv
      have hx0 : dX3 w vw = 0 := by
        nlinarith [sq_nonneg (dX3 w vw), sq_nonneg (dY3 vw),
          mul_nonneg ht_pos.le (sq_nonneg (dZ3 w vw))]
      have hy0 : dY3 vw = 0 := by
        nlinarith [sq_nonneg (dX3 w vw), sq_nonneg (dY3 vw),
          mul_nonneg ht_pos.le (sq_nonneg (dZ3 w vw))]
      have hz0 : dZ3 w vw = 0 := by
        have htz : (p.1 0) ^ 2 * (dZ3 w vw) ^ 2 = 0 := by
          nlinarith [sq_nonneg (dX3 w vw), sq_nonneg (dY3 vw),
            mul_nonneg ht_pos.le (sq_nonneg (dZ3 w vw))]
        rcases mul_eq_zero.mp htz with ht0 | hz2
        · linarith
        · exact sq_eq_zero_iff.mp hz2
      have hnorm0 : ‖vw‖ ^ 2 = 0 := by
        rw [vec3_norm_sq, ← dX3_sq_add_dY3_sq_add_scaled_dZ3_sq hrho_sq_pos vw, hx0, hy0, hz0]
        ring
      have hvw0 : vw = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      apply hne
      refine PiLp.ext fun i => ?_
      fin_cases i
      · exact h0.symm
      · have := congrArg (fun z : Vec3 => z 0) hvw0; simpa [vw] using this
      · have := congrArg (fun z : Vec3 => z 1) hvw0; simpa [vw] using this
      · have := congrArg (fun z : Vec3 => z 2) hvw0; simpa [vw] using this
    · exact hpos
  have hxy_le : (dX3 w vw) ^ 2 + (dY3 vw) ^ 2 ≤ (v 0) ^ 2 := by
    nlinarith [mul_nonneg ht_pos.le (sq_nonneg (dZ3 w vw))]
  have hdr_lt : |((torusX3 w / torusRSm3 w) * dX3 w vw +
      (torusY3 w / torusRSm3 w) * dY3 vw)| < v 0 := by
    have hR_pos : 0 < torusRSm3 w := lt_of_lt_of_le (by norm_num) (one_fourth_le_torusRSm3 w)
    have hR_sq : (torusRSm3 w) ^ 2 = torusRSmSq3 w :=
      Real.sq_sqrt (by unfold torusRSmSq3; positivity)
    have hcs_ineq : (torusX3 w * dX3 w vw + torusY3 w * dY3 vw) ^ 2 ≤
        ((torusX3 w) ^ 2 + (torusY3 w) ^ 2) * ((dX3 w vw) ^ 2 + (dY3 vw) ^ 2) := by
      nlinarith [sq_nonneg (torusX3 w * dY3 vw - torusY3 w * dX3 w vw)]
    have hnum_lt : (torusX3 w * dX3 w vw + torusY3 w * dY3 vw) ^ 2 <
        (torusRSm3 w) ^ 2 * (v 0) ^ 2 := by
      have h1 : ((torusX3 w) ^ 2 + (torusY3 w) ^ 2) * ((dX3 w vw) ^ 2 + (dY3 vw) ^ 2) ≤
          ((torusX3 w) ^ 2 + (torusY3 w) ^ 2) * (v 0) ^ 2 :=
        mul_le_mul_of_nonneg_left hxy_le (by positivity)
      have h2 : ((torusX3 w) ^ 2 + (torusY3 w) ^ 2) * (v 0) ^ 2 <
          torusRSmSq3 w * (v 0) ^ 2 := by
        unfold torusRSmSq3
        have hv2_pos : 0 < (v 0) ^ 2 := sq_pos_of_pos hv0_pos
        nlinarith
      rw [hR_sq]
      exact lt_of_le_of_lt hcs_ineq (lt_of_le_of_lt h1 h2)
    have hquot_sq : |((torusX3 w / torusRSm3 w) * dX3 w vw +
        (torusY3 w / torusRSm3 w) * dY3 vw)| ^ 2 < (v 0) ^ 2 := by
      rw [sq_abs]
      have hR_ne : torusRSm3 w ≠ 0 := ne_of_gt hR_pos
      have hrew : ((torusX3 w / torusRSm3 w) * dX3 w vw +
          (torusY3 w / torusRSm3 w) * dY3 vw) ^ 2 =
          (torusX3 w * dX3 w vw + torusY3 w * dY3 vw) ^ 2 / (torusRSm3 w) ^ 2 := by
        field_simp
      rw [hrew, div_lt_iff₀ (sq_pos_of_pos hR_pos)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hv0_pos.le hquot_sq
  refine ⟨hv0_pos, hdr_lt, fun {ε} hε hp_le => ?_⟩
  have hrho_bd := (torusRho3_gt_of_rSm_lt (misnerConeSet4_space_mem_base p.2)).2
  have hrho_sq_lt : torusRhoSq3 w < 150 := by
    have hnn : 0 ≤ torusRhoSq3 w := by unfold torusRhoSq3; positivity
    have hrho0 : 0 ≤ torusRho3 w := Real.sqrt_nonneg _
    have : torusRhoSq3 w = (torusRho3 w) ^ 2 := (Real.sq_sqrt hnn).symm
    rw [this]
    have h1 : (torusRho3 w) ^ 2 < (23 / 2 : ℝ) ^ 2 :=
      sq_lt_sq' (by linarith) hrho_bd
    linarith
  have hratio_le : torusRhoSq3 w / 25 ≤ 6 := by linarith
  have ht_ge_eps : ε ^ 2 ≤ (p.1 0) ^ 2 := by
    have : ε ≤ -p.1 0 := by linarith
    calc ε ^ 2 ≤ (-p.1 0) ^ 2 := sq_le_sq' (by linarith) this
      _ = (p.1 0) ^ 2 := neg_sq _
  have hdz_le : (torusRhoSq3 w / 25) * (dZ3 w vw) ^ 2 ≤
      (6 / ε ^ 2) * ((p.1 0) ^ 2 * (dZ3 w vw) ^ 2) := by
    have h1 : (torusRhoSq3 w / 25) * (dZ3 w vw) ^ 2 ≤ 6 * (dZ3 w vw) ^ 2 :=
      mul_le_mul_of_nonneg_right hratio_le (sq_nonneg _)
    have h2 : 6 * (dZ3 w vw) ^ 2 ≤ (6 / ε ^ 2) * ((p.1 0) ^ 2 * (dZ3 w vw) ^ 2) := by
      have heps2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      rw [div_mul_eq_mul_div, le_div_iff₀ heps2]
      nlinarith [sq_nonneg (dZ3 w vw)]
    exact le_trans h1 h2
  have hnorm_sq : ‖vw‖ ^ 2 ≤ (Real.sqrt (1 + 6 / ε ^ 2) * v 0) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), vec3_norm_sq,
      ← dX3_sq_add_dY3_sq_add_scaled_dZ3_sq hrho_sq_pos vw]
    have hpos_f : 0 ≤ 6 / ε ^ 2 := by positivity
    have hfull : (dX3 w vw) ^ 2 + (dY3 vw) ^ 2 + (p.1 0) ^ 2 * (dZ3 w vw) ^ 2 ≤ (v 0) ^ 2 := by
      dsimp only [w, vw]; linarith
    nlinarith [sq_nonneg (dX3 w vw), sq_nonneg (dY3 vw)]
  exact le_of_sq_le_sq hnorm_sq (by positivity)

lemma hasDerivAt_subtypeVal_curve_opens4 {O : TopologicalSpace.Opens Vec4} [Nonempty O]
    {γ : ℝ → O} {s : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ s) :
    HasDerivAt (fun u => (γ u).1) (curveVelocity (I := I₄) γ s : Vec4) s := by
  have hsub : ContMDiff I₄ I₄ ∞ (Subtype.val : O → Vec4) := contMDiff_subtype_val
  have hcomp_sm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ ((Subtype.val : O → Vec4) ∘ γ) s :=
    (hsub (γ s)).comp s hγ
  have hdiff : DifferentiableAt ℝ ((Subtype.val : O → Vec4) ∘ γ) s :=
    hcomp_sm.contDiffAt.differentiableAt (by simp)
  have hmf : mfderiv 𝓘(ℝ, ℝ) I₄ ((Subtype.val : O → Vec4) ∘ γ) s (1 : ℝ) =
      (curveVelocity (I := I₄) γ s : Vec4) := by
    unfold curveVelocity
    rw [mfderiv_comp_apply s ((hsub (γ s)).mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)) (1 : ℝ),
      opens_mfderiv_subtypeVal O (γ s)]
  have hfd : fderiv ℝ ((Subtype.val : O → Vec4) ∘ γ) s (1 : ℝ) =
      (curveVelocity (I := I₄) γ s : Vec4) := by
    rw [← hmf, mfderiv_eq_fderiv]; rfl
  have hd := hdiff.hasFDerivAt.hasDerivAt
  rw [hfd] at hd
  exact hd

lemma misnerCone_piece_monotonicity {p q : misnerConeOpens4}
    (c : SmoothCurvePiece I₄ p q) (hc : c.IsFutureCausal misnerConeOrient4) :
    p.1 0 < q.1 0 ∧
    coneBoundaryUpper4 q.1 < coneBoundaryUpper4 p.1 ∧
    coneBoundaryLower4 p.1 < coneBoundaryLower4 q.1 ∧
    (∀ {ε : ℝ}, 0 < ε → q.1 0 ≤ -ε →
      ‖spaceProj4 q.1 - spaceProj4 p.1‖ ≤
        Real.sqrt (1 + 6 / ε ^ 2) * (q.1 0 - p.1 0)) := by
  let γ4 : ℝ → Vec4 := fun s => (c.curve s).1
  let t_fn : ℝ → ℝ := fun s => (γ4 s) 0
  let w_fn : ℝ → Vec3 := fun s => spaceProj4 (γ4 s)
  let vel4 : ℝ → Vec4 := fun s => (curveVelocity (I := I₄) c.curve s : Vec4)
  have hderiv_γ4 (s : ℝ) (hs : s ∈ Icc c.start c.finish) :
      HasDerivAt γ4 (vel4 s) s :=
    hasDerivAt_subtypeVal_curve_opens4 (c.smooth s hs)
  have hderiv_t (s : ℝ) (hs : s ∈ Icc c.start c.finish) :
      HasDerivAt t_fn ((vel4 s) 0) s :=
    (dT4.hasFDerivAt (x := γ4 s)).comp_hasDerivAt s (hderiv_γ4 s hs)
  have hderiv_w (s : ℝ) (hs : s ∈ Icc c.start c.finish) :
      HasDerivAt w_fn (spaceProj4 (vel4 s)) s :=
    (spaceProj4.hasFDerivAt (x := γ4 s)).comp_hasDerivAt s (hderiv_γ4 s hs)
  have hest (s : ℝ) (hs : s ∈ Icc c.start c.finish) :=
    misnerCone_futureCausal_estimates (c.curve s) (vel4 s)
      (hc s hs).1.1 (hc s hs).1.2 (hc s hs).2
  have hmono_t : StrictMonoOn t_fn (Icc c.start c.finish) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hderiv_t s hs).continuousAt.continuousWithinAt)
      (fun s hs => by
        have h := interior_subset hs
        rw [(hderiv_t s h).deriv]
        exact (hest s h).1)
  have hderiv_r (s : ℝ) (hs : s ∈ Icc c.start c.finish) :
      HasDerivAt (fun u => torusRSm3 (w_fn u))
        ((torusX3 (w_fn s) / torusRSm3 (w_fn s)) *
            dX3 (w_fn s) (spaceProj4 (vel4 s)) +
         (torusY3 (w_fn s) / torusRSm3 (w_fn s)) *
            dY3 (spaceProj4 (vel4 s))) s := by
    have hrho_pos : 0 < torusRhoSq3 (w_fn s) :=
      lt_trans (by norm_num) (misnerConeSet4_rhoSq_gt (c.curve s).2)
    have h1 : HasDerivAt (fun u => torusRSm3 (w_fn u)) _ s :=
      (hasFDerivAt_torusRSm3 hrho_pos).comp_hasDerivAt s (hderiv_w s hs)
    exact h1.congr_deriv (by simp)
  have hanti_up : StrictAntiOn (coneBoundaryUpper4 ∘ γ4) (Icc c.start c.finish) := by
    have hd_up (s : ℝ) (hs : s ∈ Icc c.start c.finish) :
        HasDerivAt (coneBoundaryUpper4 ∘ γ4)
          (((torusX3 (w_fn s) / torusRSm3 (w_fn s)) *
              dX3 (w_fn s) (spaceProj4 (vel4 s)) +
            (torusY3 (w_fn s) / torusRSm3 (w_fn s)) *
              dY3 (spaceProj4 (vel4 s))) -
           (vel4 s) 0) s :=
      (hderiv_r s hs).sub ((hderiv_t s hs).add_const (1 : ℝ))
    exact strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s hs => (hd_up s hs).continuousAt.continuousWithinAt)
      (fun s hs => by
        have h := interior_subset hs
        rw [(hd_up s h).deriv]
        linarith [(abs_lt.mp (hest s h).2.1).2])
  have hmono_low : StrictMonoOn (coneBoundaryLower4 ∘ γ4) (Icc c.start c.finish) := by
    have hd_low (s : ℝ) (hs : s ∈ Icc c.start c.finish) :
        HasDerivAt (coneBoundaryLower4 ∘ γ4)
          (((torusX3 (w_fn s) / torusRSm3 (w_fn s)) *
              dX3 (w_fn s) (spaceProj4 (vel4 s)) +
            (torusY3 (w_fn s) / torusRSm3 (w_fn s)) *
              dY3 (spaceProj4 (vel4 s))) +
           (vel4 s) 0) s :=
      (hderiv_r s hs).add ((hderiv_t s hs).add_const (1 : ℝ))
    exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hd_low s hs).continuousAt.continuousWithinAt)
      (fun s hs => by
        have h := interior_subset hs
        rw [(hd_low s h).deriv]
        linarith [(abs_lt.mp (hest s h).2.1).1])
  have hstart_mem : c.start ∈ Icc c.start c.finish := ⟨le_rfl, c.ordered.le⟩
  have hfin_mem : c.finish ∈ Icc c.start c.finish := ⟨c.ordered.le, le_rfl⟩
  have ht_lt : p.1 0 < q.1 0 := by
    have h := hmono_t hstart_mem hfin_mem c.ordered
    simpa only [t_fn, γ4, c.start_eq, c.finish_eq] using h
  have hup_lt : coneBoundaryUpper4 q.1 < coneBoundaryUpper4 p.1 := by
    have h := hanti_up hstart_mem hfin_mem c.ordered
    simpa only [Function.comp_apply, γ4, c.start_eq, c.finish_eq] using h
  have hlow_lt : coneBoundaryLower4 p.1 < coneBoundaryLower4 q.1 := by
    have h := hmono_low hstart_mem hfin_mem c.ordered
    simpa only [Function.comp_apply, γ4, c.start_eq, c.finish_eq] using h
  refine ⟨ht_lt, hup_lt, hlow_lt, fun {ε} hε hq_le => ?_⟩
  have hint := (CausalDiamond.integrate_coordinate_cone (Icc c.start c.finish) (convex_Icc _ _)
    t_fn w_fn
    (fun s => (vel4 s) 0)
    (fun s => spaceProj4 (vel4 s))
    (Real.sqrt (1 + 6 / ε ^ 2))
    hderiv_t hderiv_w
    (fun s hs => (hest s hs).1)
    (fun s hs => by
      have hs_le : (c.curve s).1 0 ≤ -ε := by
        rcases eq_or_lt_of_le hs.2 with hseq | hslt
        · rw [hseq, c.finish_eq]; exact hq_le
        · have h := hmono_t hs hfin_mem hslt
          simp only [t_fn, γ4, c.finish_eq] at h
          linarith
      exact (hest s hs).2.2 hε hs_le)).2 c.start hstart_mem c.finish hfin_mem c.ordered.le
  simpa only [w_fn, t_fn, γ4, c.start_eq, c.finish_eq] using hint

lemma misnerCone_chronological_time_lt {p q : misnerConeOpens4}
    (h : misnerConeOrient4.Chronological p q) : p.1 0 < q.1 0 := by
  induction h with
  | single r =>
    obtain ⟨c, hc⟩ := r
    exact (misnerCone_piece_monotonicity c hc.isFutureCausal).1
  | tail _ r ih =>
    obtain ⟨c, hc⟩ := r
    exact lt_trans ih (misnerCone_piece_monotonicity c hc.isFutureCausal).1

lemma misnerCone_causal_bounds {p q : misnerConeOpens4}
    (h : misnerConeOrient4.Causal p q) :
    p.1 0 ≤ q.1 0 ∧
    coneBoundaryUpper4 q.1 ≤ coneBoundaryUpper4 p.1 ∧
    coneBoundaryLower4 p.1 ≤ coneBoundaryLower4 q.1 ∧
    (∀ {ε : ℝ}, 0 < ε → q.1 0 ≤ -ε →
      ‖spaceProj4 q.1 - spaceProj4 p.1‖ ≤
        Real.sqrt (1 + 6 / ε ^ 2) * (q.1 0 - p.1 0)) := by
  induction h with
  | refl =>
    refine ⟨le_rfl, le_rfl, le_rfl, fun _ _ => by simp⟩
  | @tail b d _ r ih =>
    obtain ⟨c, hc⟩ := r
    obtain ⟨ht1, hup1, hlow1, hlip1⟩ := ih
    obtain ⟨ht2, hup2, hlow2, hlip2⟩ := misnerCone_piece_monotonicity c hc
    refine ⟨le_trans ht1 ht2.le, le_trans hup2.le hup1, le_trans hlow1 hlow2.le,
      fun {ε} hε hd_le => ?_⟩
    have hb_le : b.1 0 ≤ -ε := by linarith
    have h1 := hlip1 hε hb_le
    have h2 := hlip2 hε hd_le
    calc ‖spaceProj4 d.1 - spaceProj4 p.1‖
        ≤ ‖spaceProj4 d.1 - spaceProj4 b.1‖ + ‖spaceProj4 b.1 - spaceProj4 p.1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Real.sqrt (1 + 6 / ε ^ 2) * (d.1 0 - b.1 0) +
          Real.sqrt (1 + 6 / ε ^ 2) * (b.1 0 - p.1 0) := add_le_add h2 h1
      _ = Real.sqrt (1 + 6 / ε ^ 2) * (d.1 0 - p.1 0) := by ring

/-- Every slice `{p ∈ misnerConeOpens4 | p.1 0 = -1}` (or subset thereof) is achronal. -/
theorem misnerConeOrient4_achronal :
    CauchySplitting.Achronal misnerConeOrient4 {p : misnerConeOpens4 | p.1 0 = -1} := by
  intro p hp q hq hch
  have hlt := misnerCone_chronological_time_lt hch
  change p.1 0 = -1 at hp
  change q.1 0 = -1 at hq
  linarith

/-- Strong causality of `(misnerConeOpens4, misnerConeMetric4, misnerConeOrient4)`. -/
theorem misnerConeOrient4_stronglyCausal : misnerConeOrient4.StronglyCausal := by
  intro x U oU hxU
  have hopen_img : IsOpen ((Subtype.val : misnerConeOpens4 → Vec4) '' U) :=
    misnerConeOpens4.isOpen.isOpenEmbedding_subtypeVal.isOpenMap U oU
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_img x.1 ⟨x, hxU, rfl⟩
  let ε : ℝ := (-x.1 0) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith [x.2.1]
  let M : ℝ := Real.sqrt (1 + 6 / ε ^ 2)
  have hM_ge1 : 1 ≤ M := by
    dsimp only [M]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + 6 / ε ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  let δ : ℝ := min (min (ε / 2) (r / 4)) (r / (8 * M))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos hε_pos) (div_pos hr_pos (by norm_num)))
      (div_pos hr_pos (mul_pos (by norm_num) hM_pos))
  let V : Set misnerConeOpens4 :=
    {p : misnerConeOpens4 | |p.1 0 - x.1 0| < δ ∧ ‖spaceProj4 p.1 - spaceProj4 x.1‖ < r / 4}
  have oV : IsOpen V := by
    have ht : Continuous (fun p : misnerConeOpens4 => |p.1 0 - x.1 0|) :=
      (((dT4.continuous.comp continuous_subtype_val).sub continuous_const).abs)
    have hw : Continuous (fun p : misnerConeOpens4 => ‖spaceProj4 p.1 - spaceProj4 x.1‖) :=
      (((spaceProj4.continuous.comp continuous_subtype_val).sub continuous_const).norm)
    exact (isOpen_lt ht continuous_const).inter (isOpen_lt hw continuous_const)
  have hxV : x ∈ V := ⟨by simp [hδ_pos], by simp [div_pos hr_pos (by norm_num : (0 : ℝ) < 4)]⟩
  have hball_sub : ∀ p : misnerConeOpens4, p.1 ∈ Metric.ball x.1 r → p ∈ U := by
    intro p hp
    obtain ⟨y, hyU, hyx⟩ := hr_sub hp
    rwa [Subtype.ext hyx.symm]
  have hVU : V ⊆ U := fun p hp => by
    apply hball_sub p
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : |p.1 0 - x.1 0| < r / 4 :=
      lt_of_lt_of_le hp.1 ((min_le_left _ _).trans (min_le_right _ _))
    calc ‖p.1 - x.1‖ ≤ |p.1 0 - x.1 0| + ‖spaceProj4 p.1 - spaceProj4 x.1‖ :=
          vec4_norm_sub_le p.1 x.1
      _ < r / 4 + r / 4 := add_lt_add h1 hp.2
      _ < r := by linarith
  refine ⟨V, oV, hxV, hVU, fun {p q} hp hq P z hz => ?_⟩
  have hdiam := P.image_subset_causalDiamond hz
  have hpz := misnerCone_causal_bounds hdiam.1
  have hzq := misnerCone_causal_bounds hdiam.2
  have hzt_abs : |z.1 0 - x.1 0| < δ :=
    abs_lt.mpr ⟨by linarith [(abs_lt.mp hp.1).1, hpz.1], by linarith [(abs_lt.mp hq.1).2, hzq.1]⟩
  have hz_le_eps : z.1 0 ≤ -ε := by
    have h1 : |z.1 0 - x.1 0| < ε / 2 :=
      lt_of_lt_of_le hzt_abs ((min_le_left _ _).trans (min_le_left _ _))
    have h2 := (abs_lt.mp h1).2
    dsimp only [ε] at h2 ⊢
    linarith [x.2.1]
  have hlip := hpz.2.2.2 hε_pos hz_le_eps
  have h2δ : z.1 0 - p.1 0 < 2 * δ := by
    linarith [(abs_lt.mp hzt_abs).2, (abs_lt.mp hp.1).1]
  have hw_step : ‖spaceProj4 z.1 - spaceProj4 p.1‖ < r / 4 := by
    have hδM : δ ≤ r / (8 * M) := min_le_right _ _
    have hMδ : M * (2 * δ) ≤ r / 4 := by
      have : 2 * (M * δ) ≤ 2 * (M * (r / (8 * M))) := by nlinarith
      have hne : M ≠ 0 := ne_of_gt hM_pos
      have hsimp : 2 * (M * (r / (8 * M))) = r / 4 := by field_simp; ring
      linarith
    calc ‖spaceProj4 z.1 - spaceProj4 p.1‖
        ≤ M * (z.1 0 - p.1 0) := hlip
      _ < M * (2 * δ) := mul_lt_mul_of_pos_left h2δ hM_pos
      _ ≤ r / 4 := hMδ
  apply hball_sub z
  rw [Metric.mem_ball, dist_eq_norm]
  have hzt_r4 : |z.1 0 - x.1 0| < r / 4 :=
    lt_of_lt_of_le hzt_abs ((min_le_left _ _).trans (min_le_right _ _))
  calc ‖z.1 - x.1‖
      ≤ |z.1 0 - x.1 0| + ‖spaceProj4 z.1 - spaceProj4 x.1‖ := vec4_norm_sub_le z.1 x.1
    _ ≤ |z.1 0 - x.1 0| +
        (‖spaceProj4 z.1 - spaceProj4 p.1‖ + ‖spaceProj4 p.1 - spaceProj4 x.1‖) :=
        add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ < r / 4 + (r / 4 + r / 4) := add_lt_add hzt_r4 (add_lt_add hw_step hp.2)
    _ < r := by linarith

/-- Compactness of causal diamonds on `misnerConeOpens4`. -/
theorem misnerConeOrient4_compactDiamonds (p q : misnerConeOpens4) :
    IsCompact (misnerConeOrient4.causalDiamond p q) := by
  let B₀ : Set Vec4 :=
    Metric.closedBall (0 : Vec4) 20 ∩
      {Y : Vec4 | p.1 0 ≤ Y 0 ∧ Y 0 ≤ q.1 0 ∧
        coneBoundaryUpper4 Y ≤ coneBoundaryUpper4 p.1 ∧
        coneBoundaryLower4 Y ≤ coneBoundaryLower4 q.1}
  have hcont_up : Continuous coneBoundaryUpper4 :=
    (continuous_torusRSm3.comp spaceProj4.continuous).sub
      (dT4.continuous.add continuous_const)
  have hcont_low : Continuous coneBoundaryLower4 :=
    (continuous_torusRSm3.comp spaceProj4.continuous).add
      (dT4.continuous.add continuous_const)
  have hB₀_cpt : IsCompact B₀ :=
    (isCompact_closedBall (0 : Vec4) 20).inter_right
      ((isClosed_le continuous_const dT4.continuous).inter
        ((isClosed_le dT4.continuous continuous_const).inter
          ((isClosed_le hcont_up continuous_const).inter
            (isClosed_le hcont_low continuous_const))))
  have hB₀_sub : B₀ ⊆ misnerConeSet4 := fun Y ⟨_, _, hYq, hup, hlow⟩ =>
    ⟨lt_of_le_of_lt hYq q.2.1,
     lt_of_le_of_lt hlow q.2.2.1,
     lt_of_le_of_lt hup p.2.2.2⟩
  let B : Set misnerConeOpens4 := Subtype.val ⁻¹' B₀
  have hB_cpt : IsCompact B := by
    have himg : (Subtype.val : misnerConeOpens4 → Vec4) '' B = B₀ :=
      image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hB₀_sub)
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (himg.symm ▸ hB₀_cpt)
  have hdiam_sub : misnerConeOrient4.causalDiamond p q ⊆ B := fun r ⟨hpr, hrq⟩ => by
    have b1 := misnerCone_causal_bounds hpr
    have b2 := misnerCone_causal_bounds hrq
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (misnerConeSet4_norm_lt_20 r.2).le,
      b1.1, b2.1, b1.2.1, b2.2.2.1⟩
  obtain ⟨D, hmet, htor, hreg, _⟩ := misnerConeMetric4_isVacuum
  obtain ⟨V, hV_cpt, hV_real, hV_dom⟩ :=
    GeodesicExponential.exists_compact_weight_graph
      misnerConeOrient4_stronglyCausal hreg hmet htor hB_cpt
  let R : Set (misnerConeOpens4 × misnerConeOpens4) :=
    (fun e : misnerConeOpens4 × misnerConeOpens4 × ℝ => (e.1, e.2.1)) '' V
  have hR_cl : IsClosed R :=
    (hV_cpt.image (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).isClosed
  have hdiam_eq : misnerConeOrient4.causalDiamond p q =
      {r : misnerConeOpens4 | (p, r) ∈ R ∧ (r, q) ∈ R} := by
    ext r; constructor
    · intro hr
      obtain ⟨P⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
        ((TimeOrientation.causalWithin_univ_iff misnerConeOrient4).2 hr.1)
      obtain ⟨Q⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
        ((TimeOrientation.causalWithin_univ_iff misnerConeOrient4).2 hr.2)
      have hP_sub : P.image ⊆ B := fun z hz =>
        hdiam_sub ⟨(P.image_subset_causalDiamond hz).1,
          (P.image_subset_causalDiamond hz).2.trans hr.2⟩
      have hQ_sub : Q.image ⊆ B := fun z hz =>
        hdiam_sub ⟨hr.1.trans (Q.image_subset_causalDiamond hz).1,
          (Q.image_subset_causalDiamond hz).2⟩
      obtain ⟨w₁, hw₁, _⟩ := hV_dom P hP_sub
      obtain ⟨w₂, hw₂, _⟩ := hV_dom Q hQ_sub
      exact ⟨⟨(p, r, w₁), hw₁, rfl⟩, ⟨(r, q, w₂), hw₂, rfl⟩⟩
    · rintro ⟨⟨⟨a₁, b₁, w₁⟩, hw₁, h1⟩, ⟨⟨a₂, b₂, w₂⟩, hw₂, h2⟩⟩
      have h1' : a₁ = p ∧ b₁ = r := Prod.mk.inj h1
      have h2' : a₂ = r ∧ b₂ = q := Prod.mk.inj h2
      obtain ⟨P, _, _⟩ := hV_real _ hw₁
      obtain ⟨Q, _, _⟩ := hV_real _ hw₂
      exact ⟨h1'.1 ▸ h1'.2 ▸ P.ambient_causal, h2'.1 ▸ h2'.2 ▸ Q.ambient_causal⟩
  have hdiam_cl : IsClosed (misnerConeOrient4.causalDiamond p q) := by
    rw [hdiam_eq]
    exact (hR_cl.preimage (continuous_const.prodMk continuous_id)).inter
      (hR_cl.preimage (continuous_id.prodMk continuous_const))
  exact hB_cpt.of_isClosed_subset hdiam_cl hdiam_sub

/-- Cauchy-hypersurface property of `{p ∈ misnerConeOpens4 | p.1 0 = -1}` in `misnerConeOpens4`. -/
theorem misnerConeOrient4_isCauchyOn :
    misnerConeOrient4.IsCauchyOn {p : misnerConeOpens4 | p.1 0 = -1} Set.univ := by
  refine ⟨subset_univ _, fun J hJ_ne hJ_open hJ_ord γ hγ _ hfree => ?_⟩
  let _ : Nonempty J := hJ_ne.to_subtype
  let t_fn : ℝ → ℝ := fun u => (γ u).1 0
  have hcausal_of_le {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ J) (hu₂ : u₂ ∈ J) (hle : u₁ ≤ u₂) :
      misnerConeOrient4.Causal (γ u₁) (γ u₂) := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Relation.ReflTransGen.refl
    · let cp : SmoothCurvePiece I₄ (γ u₁) (γ u₂) :=
        ⟨u₁, u₂, hlt, γ, rfl, rfl,
          fun z hz => hγ.1.contMDiffAt (hJ_open.mem_nhds (hJ_ord.out hu₁ hu₂ hz))⟩
      exact (TimeOrientation.TimelikePiece.chronological
        ⟨cp, fun z hz => (cp.smooth z hz).contMDiffWithinAt,
          fun z hz => (hγ.mono fun w hw => hJ_ord.out hu₁ hu₂ hw).2 z hz⟩).causal
  have hstrict_t {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ J) (hu₂ : u₂ ∈ J) (hlt : u₁ < u₂) :
      t_fn u₁ < t_fn u₂ := by
    let cp : SmoothCurvePiece I₄ (γ u₁) (γ u₂) :=
      ⟨u₁, u₂, hlt, γ, rfl, rfl,
        fun z hz => hγ.1.contMDiffAt (hJ_open.mem_nhds (hJ_ord.out hu₁ hu₂ hz))⟩
    have hcp := (hγ.mono fun w hw => hJ_ord.out hu₁ hu₂ hw)
    have hft : cp.IsFutureTimelike misnerConeOrient4 :=
      ⟨fun z hz => (cp.smooth z hz).contMDiffWithinAt, hcp.2⟩
    exact (misnerCone_piece_monotonicity cp hft.isFutureCausal).1
  have hcont_t : ContinuousOn t_fn J :=
    (dT4.continuous.comp continuous_subtype_val).comp_continuousOn hγ.1.continuousOn
  have hex : ∃ r ∈ J, t_fn r = -1 := by
    by_contra hno
    push Not at hno
    obtain ⟨u₀, hu₀⟩ := hJ_ne
    have hcont_up : Continuous coneBoundaryUpper4 :=
      (continuous_torusRSm3.comp spaceProj4.continuous).sub
        (dT4.continuous.add continuous_const)
    have hcont_low : Continuous coneBoundaryLower4 :=
      (continuous_torusRSm3.comp spaceProj4.continuous).add
        (dT4.continuous.add continuous_const)
    rcases lt_or_gt_of_ne (hno u₀ hu₀) with hneg | hpos
    · -- Case `t_fn u₀ < -1`: then `t_fn u < -1` for all `u ∈ J`, and `γ` converges at `atTop`.
      have hall_neg : ∀ u ∈ J, t_fn u < -1 := by
        intro u hu
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · exact hno u hu heq.symm
        · rcases le_total u₀ u with hle | hle
          · have hsub : Icc u₀ u ⊆ J := fun z hz => hJ_ord.out hu₀ hu hz
            have hivt := intermediate_value_Icc hle (hcont_t.mono hsub) ⟨hneg.le, hgt.le⟩
            obtain ⟨r, hr, htr⟩ := hivt
            exact hno r (hsub hr) htr
          · linarith [hstrict_t hu hu₀ (lt_of_le_of_ne hle fun h => by subst h; linarith)]
      let fJ : J → ℝ := fun u => t_fn u.1
      have hmono_fJ : Monotone fJ := fun a b hab =>
        (misnerCone_causal_bounds (hcausal_of_le a.2 b.2 hab)).1
      have hbdd_fJ : BddAbove (Set.range fJ) := ⟨-1, by rintro _ ⟨u, rfl⟩; exact (hall_neg u.1 u.2).le⟩
      have ht_lim : Tendsto fJ atTop (𝓝 (⨆ u : J, fJ u)) :=
        tendsto_atTop_ciSup hmono_fJ hbdd_fJ
      let M : ℝ := Real.sqrt (1 + 6 / (1 : ℝ) ^ 2)
      have hM_pos : 0 < M := by dsimp only [M]; positivity
      have hcauchy_vec : Cauchy (Filter.map (fun u : J => (γ u.1).1) atTop) := by
        rw [Metric.cauchy_iff]
        refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
        have hδ_pos : 0 < ε / (2 * (1 + M)) := div_pos hε (by positivity)
        have hev_t := (Metric.tendsto_nhds.mp ht_lim (ε / (2 * (1 + M))) hδ_pos)
        refine ⟨(fun u : J => (γ u.1).1) '' {u : J | dist (fJ u) (⨆ v : J, fJ v) < ε / (2 * (1 + M))},
          Filter.image_mem_map hev_t, ?_⟩
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        have hdt : |fJ a - fJ b| < ε / (1 + M) := by
          have htri := dist_triangle_right (fJ a) (fJ b) (⨆ v : J, fJ v)
          rw [Real.dist_eq] at htri
          change dist (fJ a) (⨆ v : J, fJ v) < ε / (2 * (1 + M)) at ha
          change dist (fJ b) (⨆ v : J, fJ v) < ε / (2 * (1 + M)) at hb
          have hsum : ε / (2 * (1 + M)) + ε / (2 * (1 + M)) = ε / (1 + M) := by
            have h1M : (1 + M : ℝ) ≠ 0 := by positivity
            field_simp; ring
          linarith
        have hdw : ‖spaceProj4 (γ a.1).1 - spaceProj4 (γ b.1).1‖ ≤ M * |fJ a - fJ b| := by
          rcases le_total a b with hab | hba
          · have h1 := (misnerCone_causal_bounds (hcausal_of_le a.2 b.2 hab)).2.2.2
              zero_lt_one (by simpa using (hall_neg b.1 b.2).le)
            have hnn : 0 ≤ fJ b - fJ a := sub_nonneg.mpr (hmono_fJ hab)
            rw [abs_sub_comm, abs_of_nonneg hnn, norm_sub_rev]
            exact h1
          · have h1 := (misnerCone_causal_bounds (hcausal_of_le b.2 a.2 hba)).2.2.2
              zero_lt_one (by simpa using (hall_neg a.1 a.2).le)
            have hnn : 0 ≤ fJ a - fJ b := sub_nonneg.mpr (hmono_fJ hba)
            rw [abs_of_nonneg hnn]
            exact h1
        rw [dist_eq_norm]
        calc ‖(γ a.1).1 - (γ b.1).1‖
            ≤ |fJ a - fJ b| + ‖spaceProj4 (γ a.1).1 - spaceProj4 (γ b.1).1‖ :=
              vec4_norm_sub_le (γ a.1).1 (γ b.1).1
          _ ≤ (1 + M) * |fJ a - fJ b| := by linarith
          _ < (1 + M) * (ε / (1 + M)) := mul_lt_mul_of_pos_left hdt (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      obtain ⟨Y_lim, hY_tendsto⟩ := CompleteSpace.complete hcauchy_vec
      have ht_Y : Y_lim 0 ≤ -1 :=
        le_of_tendsto ((dT4.continuous.tendsto Y_lim).comp hY_tendsto)
          (Filter.Eventually.of_forall fun u => (hall_neg u.1 u.2).le)
      have hup_Y : coneBoundaryUpper4 Y_lim ≤ coneBoundaryUpper4 (γ u₀).1 :=
        le_of_tendsto ((hcont_up.tendsto Y_lim).comp hY_tendsto)
          (Filter.eventually_atTop.mpr ⟨⟨u₀, hu₀⟩, fun u hu =>
            (misnerCone_causal_bounds (hcausal_of_le hu₀ u.2 hu)).2.1⟩)
      have hlow_Y : coneBoundaryLower4 Y_lim ≤ coneBoundaryUpper4 Y_lim := by
        unfold coneBoundaryLower4 coneBoundaryUpper4
        linarith
      have hY_mem : Y_lim ∈ misnerConeSet4 :=
        ⟨by linarith,
         lt_of_le_of_lt (le_trans hlow_Y hup_Y) (γ u₀).2.2.2,
         lt_of_le_of_lt hup_Y (γ u₀).2.2.2⟩
      have hconv : Tendsto (fun u : J => γ u.1) atTop (𝓝 ⟨Y_lim, hY_mem⟩) :=
        Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hY_tendsto
      exact (hfree ⟨Y_lim, hY_mem⟩ (mem_univ _)).2 hconv
    · -- Case `-1 < t_fn u₀`: then `-1 < t_fn u` for all `u ∈ J`, and `γ` converges at `atBot`.
      have hall_pos : ∀ u ∈ J, -1 < t_fn u := by
        intro u hu
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact hno u hu heq
        · rcases le_total u u₀ with hle' | hle'
          · have hsub : Icc u u₀ ⊆ J := fun z hz => hJ_ord.out hu hu₀ hz
            have hivt := intermediate_value_Icc hle' (hcont_t.mono hsub) ⟨hlt.le, hpos.le⟩
            obtain ⟨r, hr, htr⟩ := hivt
            exact hno r (hsub hr) htr
          · linarith [hstrict_t hu₀ hu (lt_of_le_of_ne hle' fun h => by subst h; linarith)]
      let fJ : J → ℝ := fun u => t_fn u.1
      have hmono_fJ : Monotone fJ := fun a b hab =>
        (misnerCone_causal_bounds (hcausal_of_le a.2 b.2 hab)).1
      have hbdd_fJ : BddBelow (Set.range fJ) := ⟨-1, by rintro _ ⟨u, rfl⟩; exact (hall_pos u.1 u.2).le⟩
      have ht_lim : Tendsto fJ atBot (𝓝 (⨅ u : J, fJ u)) :=
        tendsto_atBot_ciInf hmono_fJ hbdd_fJ
      let ε₀ : ℝ := -(γ u₀).1 0
      have hε₀_pos : 0 < ε₀ := neg_pos.mpr (γ u₀).2.1
      let M : ℝ := Real.sqrt (1 + 6 / ε₀ ^ 2)
      have hM_pos : 0 < M := by dsimp only [M]; positivity
      have hcauchy_vec : Cauchy (Filter.map (fun u : J => (γ u.1).1) atBot) := by
        rw [Metric.cauchy_iff]
        refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
        have hδ_pos : 0 < ε / (2 * (1 + M)) := div_pos hε (by positivity)
        have hev_t := (Metric.tendsto_nhds.mp ht_lim (ε / (2 * (1 + M))) hδ_pos)
        have hev_le : {u : J | u ≤ ⟨u₀, hu₀⟩} ∈ (atBot : Filter J) :=
          Filter.eventually_atBot.mpr ⟨⟨u₀, hu₀⟩, fun _ h => h⟩
        refine ⟨(fun u : J => (γ u.1).1) ''
            ({u : J | dist (fJ u) (⨅ v : J, fJ v) < ε / (2 * (1 + M))} ∩ {u : J | u ≤ ⟨u₀, hu₀⟩}),
          Filter.image_mem_map (Filter.inter_mem hev_t hev_le), ?_⟩
        rintro _ ⟨a, ⟨ha, ha0⟩, rfl⟩ _ ⟨b, ⟨hb, hb0⟩, rfl⟩
        have hdt : |fJ a - fJ b| < ε / (1 + M) := by
          have htri := dist_triangle_right (fJ a) (fJ b) (⨅ v : J, fJ v)
          rw [Real.dist_eq] at htri
          change dist (fJ a) (⨅ v : J, fJ v) < ε / (2 * (1 + M)) at ha
          change dist (fJ b) (⨅ v : J, fJ v) < ε / (2 * (1 + M)) at hb
          have hsum : ε / (2 * (1 + M)) + ε / (2 * (1 + M)) = ε / (1 + M) := by
            have h1M : (1 + M : ℝ) ≠ 0 := by positivity
            field_simp; ring
          linarith
        have hdw : ‖spaceProj4 (γ a.1).1 - spaceProj4 (γ b.1).1‖ ≤ M * |fJ a - fJ b| := by
          rcases le_total a b with hab | hba
          · have hbt : (γ b.1).1 0 ≤ -ε₀ := by
              have := (misnerCone_causal_bounds (hcausal_of_le b.2 hu₀ hb0)).1
              dsimp only [ε₀]; linarith
            have h1 := (misnerCone_causal_bounds (hcausal_of_le a.2 b.2 hab)).2.2.2 hε₀_pos hbt
            have hnn : 0 ≤ fJ b - fJ a := sub_nonneg.mpr (hmono_fJ hab)
            rw [abs_sub_comm, abs_of_nonneg hnn, norm_sub_rev]
            exact h1
          · have hat : (γ a.1).1 0 ≤ -ε₀ := by
              have := (misnerCone_causal_bounds (hcausal_of_le a.2 hu₀ ha0)).1
              dsimp only [ε₀]; linarith
            have h1 := (misnerCone_causal_bounds (hcausal_of_le b.2 a.2 hba)).2.2.2 hε₀_pos hat
            have hnn : 0 ≤ fJ a - fJ b := sub_nonneg.mpr (hmono_fJ hba)
            rw [abs_of_nonneg hnn]
            exact h1
        rw [dist_eq_norm]
        calc ‖(γ a.1).1 - (γ b.1).1‖
            ≤ |fJ a - fJ b| + ‖spaceProj4 (γ a.1).1 - spaceProj4 (γ b.1).1‖ :=
              vec4_norm_sub_le (γ a.1).1 (γ b.1).1
          _ ≤ (1 + M) * |fJ a - fJ b| := by linarith
          _ < (1 + M) * (ε / (1 + M)) := mul_lt_mul_of_pos_left hdt (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      obtain ⟨Y_lim, hY_tendsto⟩ := CompleteSpace.complete hcauchy_vec
      have ht_Y_le : Y_lim 0 ≤ (γ u₀).1 0 :=
        le_of_tendsto ((dT4.continuous.tendsto Y_lim).comp hY_tendsto)
          (Filter.eventually_atBot.mpr ⟨⟨u₀, hu₀⟩, fun u hu =>
            (misnerCone_causal_bounds (hcausal_of_le u.2 hu₀ hu)).1⟩)
      have ht_Y_ge : -1 ≤ Y_lim 0 :=
        ge_of_tendsto ((dT4.continuous.tendsto Y_lim).comp hY_tendsto)
          (Filter.Eventually.of_forall fun u => (hall_pos u.1 u.2).le)
      have hlow_Y : coneBoundaryLower4 Y_lim ≤ coneBoundaryLower4 (γ u₀).1 :=
        le_of_tendsto ((hcont_low.tendsto Y_lim).comp hY_tendsto)
          (Filter.eventually_atBot.mpr ⟨⟨u₀, hu₀⟩, fun u hu =>
            (misnerCone_causal_bounds (hcausal_of_le u.2 hu₀ hu)).2.2.1⟩)
      have hup_Y : coneBoundaryUpper4 Y_lim ≤ coneBoundaryLower4 Y_lim := by
        unfold coneBoundaryUpper4 coneBoundaryLower4
        linarith
      have hY_mem : Y_lim ∈ misnerConeSet4 :=
        ⟨lt_of_le_of_lt ht_Y_le (γ u₀).2.1,
         lt_of_le_of_lt hlow_Y (γ u₀).2.2.1,
         lt_of_le_of_lt (le_trans hup_Y hlow_Y) (γ u₀).2.2.1⟩
      have hconv : Tendsto (fun u : J => γ u.1) atBot (𝓝 ⟨Y_lim, hY_mem⟩) :=
        Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hY_tendsto
      exact (hfree ⟨Y_lim, hY_mem⟩ (mem_univ _)).1 hconv
  obtain ⟨r, hrJ, htr⟩ := hex
  refine ⟨r, ⟨hrJ, htr⟩, ?_⟩
  rintro r' ⟨hr'J, htr'⟩
  change t_fn r' = -1 at htr'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hstrict_t hr'J hrJ hlt]
  · linarith [hstrict_t hrJ hr'J hgt]

/-! ### 3c-2. Cauchy-Slice Marking on `torusOpens3` and Isometric Embedding into Arbitrary MGHDs -/

/-- Continuous linear spatial inclusion `w ↦ (0, w₀, w₁, w₂) ∈ Vec4`. -/
def spaceEmbedCLM4 : Vec3 →L[ℝ] Vec4 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (basisVec4 1) +
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (basisVec4 2) +
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (basisVec4 3)

lemma spaceEmbedCLM4_eq_mkTimeSpace4_zero (w : Vec3) :
    spaceEmbedCLM4 w = mkTimeSpace4 0 w := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [spaceEmbedCLM4, mkTimeSpace4, mkVec4, basisVec4, EuclideanSpace.proj]

@[simp] lemma spaceEmbedCLM4_zero_coord (w : Vec3) : (spaceEmbedCLM4 w) 0 = 0 := by
  rw [spaceEmbedCLM4_eq_mkTimeSpace4_zero]; simp [mkTimeSpace4, mkVec4, basisVec4]

@[simp] lemma spaceProj4_spaceEmbedCLM4 (w : Vec3) : spaceProj4 (spaceEmbedCLM4 w) = w := by
  rw [spaceEmbedCLM4_eq_mkTimeSpace4_zero, spaceProj4_mkTimeSpace4]

lemma mkTimeSpace4_eq_smul_add_spaceEmbed (t : ℝ) (w : Vec3) :
    mkTimeSpace4 t w = t • basisVec4 0 + spaceEmbedCLM4 w := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [spaceEmbedCLM4, mkTimeSpace4, mkVec4, basisVec4, EuclideanSpace.proj]

@[simp] lemma mkTimeSpace4_zero_coord (t : ℝ) (w : Vec3) : (mkTimeSpace4 t w) 0 = t := by
  simp [mkTimeSpace4, mkVec4, basisVec4]

/-- Continuous linear equivalence `Vec3 × ℝ ≃L[ℝ] Vec4` sending `(w, t)` to `mkTimeSpace4 t w`. -/
def spaceTimeEquiv4 : (Vec3 × ℝ) ≃L[ℝ] Vec4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => p.2 • basisVec4 0 + spaceEmbedCLM4 p.1
      invFun := fun Y => (spaceProj4 Y, Y 0)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]
        abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
          map_smul, smul_add, mul_smul]
      left_inv := fun ⟨w, t⟩ => by
        dsimp only
        rw [← mkTimeSpace4_eq_smul_add_spaceEmbed, spaceProj4_mkTimeSpace4,
          mkTimeSpace4_zero_coord]
      right_inv := fun Y => by
        dsimp only
        rw [← mkTimeSpace4_eq_smul_add_spaceEmbed, mkTimeSpace4_eta] }

/-- Open solid-torus submanifold `U_tor = c_tor.source` in `S`. -/
def torusOpens3 {S : Type} [TopologicalSpace S] (c_tor : OpenPartialHomeomorph S Vec3) :
    TopologicalSpace.Opens S :=
  ⟨c_tor.source, c_tor.open_source⟩

lemma torusOpens3_nonempty {S : Type} [TopologicalSpace S]
    (c_tor : OpenPartialHomeomorph S Vec3) (hc_tgt : c_tor.target = torusBaseSet3) :
    Nonempty (torusOpens3 c_tor) :=
  ⟨⟨c_tor.symm torusCenterPt3, c_tor.map_target (hc_tgt.symm ▸ torusCenterPt3_mem_base)⟩⟩

lemma torusOpens3_connectedSpace {S : Type} [TopologicalSpace S]
    (c_tor : OpenPartialHomeomorph S Vec3) (hc_tgt : c_tor.target = torusBaseSet3) :
    ConnectedSpace (torusOpens3 c_tor) := by
  have himg : c_tor.symm '' torusBaseSet3 = (torusOpens3 c_tor : Set S) := by
    rw [← hc_tgt]
    ext s
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact c_tor.map_target hw
    · intro hs
      exact ⟨c_tor s, c_tor.map_source hs, c_tor.left_inv hs⟩
  have hconn : IsConnected (torusOpens3 c_tor : Set S) := by
    rw [← himg]
    exact isConnected_torusBaseSet3.image c_tor.symm
      (hc_tgt ▸ c_tor.continuousOn_symm)
  exact isConnected_iff_connectedSpace.mp hconn

/-- Global coordinate chart `torusOpens3 c_tor → Vec3` defined via `opensSubtypePartialHomeomorph`. -/
def torusChartOnOpens3 {S : Type} [TopologicalSpace S]
    (c_tor : OpenPartialHomeomorph S Vec3) (hc_tgt : c_tor.target = torusBaseSet3) :
    OpenPartialHomeomorph (torusOpens3 c_tor) Vec3 :=
  letI : Nonempty (torusOpens3 c_tor) := torusOpens3_nonempty c_tor hc_tgt
  (opensSubtypePartialHomeomorph (torusOpens3 c_tor)).trans c_tor

lemma torusChartOnOpens3_apply {S : Type} [TopologicalSpace S]
    (c_tor : OpenPartialHomeomorph S Vec3) (hc_tgt : c_tor.target = torusBaseSet3)
    (u : torusOpens3 c_tor) :
    torusChartOnOpens3 c_tor hc_tgt u = c_tor u.1 := rfl

lemma torusChartOnOpens3_source {S : Type} [TopologicalSpace S]
    (c_tor : OpenPartialHomeomorph S Vec3) (hc_tgt : c_tor.target = torusBaseSet3) :
    (torusChartOnOpens3 c_tor hc_tgt).source = Set.univ := by
  let _ : Nonempty (torusOpens3 c_tor) := torusOpens3_nonempty c_tor hc_tgt
  ext u
  change (u ∈ (opensSubtypePartialHomeomorph (torusOpens3 c_tor)).source ∧ u.1 ∈ c_tor.source) ↔
    u ∈ Set.univ
  rw [opensSubtypePartialHomeomorph_source]
  exact ⟨fun _ => Set.mem_univ u, fun h => ⟨h, u.2⟩⟩

lemma torusChartOnOpens3_target {S : Type} [TopologicalSpace S]
    (c_tor : OpenPartialHomeomorph S Vec3) (hc_tgt : c_tor.target = torusBaseSet3) :
    (torusChartOnOpens3 c_tor hc_tgt).target = torusBaseSet3 := by
  let _ : Nonempty (torusOpens3 c_tor) := torusOpens3_nonempty c_tor hc_tgt
  ext w
  change (w ∈ c_tor.target ∧
      c_tor.symm w ∈ (opensSubtypePartialHomeomorph (torusOpens3 c_tor)).target) ↔
    w ∈ torusBaseSet3
  rw [opensSubtypePartialHomeomorph_target, hc_tgt]
  exact ⟨fun h => h.1, fun hw => ⟨hw, c_tor.map_target (hc_tgt.symm ▸ hw)⟩⟩

lemma torusChartOnOpens3_symm_val {S : Type} [TopologicalSpace S]
    (c_tor : OpenPartialHomeomorph S Vec3) (hc_tgt : c_tor.target = torusBaseSet3)
    {w : Vec3} (hw : w ∈ torusBaseSet3) :
    ((torusChartOnOpens3 c_tor hc_tgt).symm w).1 = c_tor.symm w := by
  let _ : Nonempty (torusOpens3 c_tor) := torusOpens3_nonempty c_tor hc_tgt
  have hw_in : c_tor.symm w ∈ (torusOpens3 c_tor : Set S) :=
    c_tor.map_target (hc_tgt.symm ▸ hw)
  exact opensSubtypePartialHomeomorph_symm_val (torusOpens3 c_tor) hw_in

lemma torusChartOnOpens3_mem_maximalAtlas
    {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c_tor : OpenPartialHomeomorph S Vec3)
    (hc_atlas : c_tor ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (hc_tgt : c_tor.target = torusBaseSet3) :
    torusChartOnOpens3 c_tor hc_tgt ∈ IsManifold.maximalAtlas I₃ ∞ (torusOpens3 c_tor) := by
  let _ : Nonempty (torusOpens3 c_tor) := torusOpens3_nonempty c_tor hc_tgt
  let e_U := opensSubtypePartialHomeomorph (torusOpens3 c_tor)
  have he_tgt : e_U.target = (torusOpens3 c_tor : Set S) :=
    opensSubtypePartialHomeomorph_target (torusOpens3 c_tor)
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro u _
    exact ((contMDiffAt_of_mem_maximalAtlas hc_atlas u.2).comp u
      (contMDiff_subtype_val (n := ∞)).contMDiffAt).contMDiffWithinAt
  · intro w hw
    have hw_base : w ∈ torusBaseSet3 := by rwa [torusChartOnOpens3_target] at hw
    have hw_t : w ∈ c_tor.target := hc_tgt.symm ▸ hw_base
    have hval_in : c_tor.symm w ∈ e_U.target := by
      rw [he_tgt]; exact c_tor.map_target hw_t
    exact (((opensSubtypePartialHomeomorph_symm_contMDiffOn (torusOpens3 c_tor)).contMDiffAt
      (e_U.open_target.mem_nhds hval_in)).comp w
      (contMDiffAt_symm_of_mem_maximalAtlas hc_atlas hw_t)).contMDiffWithinAt

/-- Embedding `u ↦ (-1, c_tor u)` of `torusOpens3 c_tor` as the `t = -1` slice of
`misnerConeOpens4`. -/
def misnerConeMap4 {S : Type} [TopologicalSpace S]
    (c_tor : OpenPartialHomeomorph S Vec3) (hc_tgt : c_tor.target = torusBaseSet3)
    (u : torusOpens3 c_tor) : misnerConeOpens4 :=
  ⟨mkTimeSpace4 (-1) (c_tor u.1), mkTimeSpace4_neg_one_mem_cone (hc_tgt ▸ c_tor.map_source u.2)⟩

lemma range_misnerConeMap4 {S : Type} [TopologicalSpace S]
    (c_tor : OpenPartialHomeomorph S Vec3) (hc_tgt : c_tor.target = torusBaseSet3) :
    Set.range (misnerConeMap4 c_tor hc_tgt) = {p : misnerConeOpens4 | p.1 0 = -1} := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact mkTimeSpace4_zero_coord (-1) (c_tor u.1)
  · intro hp
    change p.1 0 = -1 at hp
    have hw : spaceProj4 p.1 ∈ torusBaseSet3 := misnerConeSet4_space_mem_base p.2
    have hw_t : spaceProj4 p.1 ∈ c_tor.target := hc_tgt.symm ▸ hw
    refine ⟨⟨c_tor.symm (spaceProj4 p.1), c_tor.map_target hw_t⟩, ?_⟩
    ext1
    change mkTimeSpace4 (-1) (c_tor (c_tor.symm (spaceProj4 p.1))) = p.1
    rw [c_tor.right_inv hw_t, ← hp, mkTimeSpace4_eta]

lemma contMDiff_misnerConeMap4
    {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c_tor : OpenPartialHomeomorph S Vec3)
    (hc_atlas : c_tor ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (hc_tgt : c_tor.target = torusBaseSet3) :
    ContMDiff I₃ I₄ ∞ (misnerConeMap4 c_tor hc_tgt) := by
  intro u
  let e_O := opensSubtypePartialHomeomorph misnerConeOpens4
  have he_tgt : e_O.target = (misnerConeOpens4 : Set Vec4) :=
    opensSubtypePartialHomeomorph_target misnerConeOpens4
  have hslice_cd : ContDiff ℝ ∞ (fun w : Vec3 => mkTimeSpace4 (-1) w) := by
    have hfn : (fun w : Vec3 => mkTimeSpace4 (-1) w) =
        fun w => (-1 : ℝ) • basisVec4 0 + spaceEmbedCLM4 w :=
      funext (mkTimeSpace4_eq_smul_add_spaceEmbed (-1))
    rw [hfn]
    exact contDiff_const.add spaceEmbedCLM4.contDiff
  have htor_sm : ContMDiffAt I₃ I₃ ∞ (fun q : torusOpens3 c_tor => c_tor q.1) u :=
    (contMDiffAt_of_mem_maximalAtlas hc_atlas u.2).comp u
      (contMDiff_subtype_val (n := ∞)).contMDiffAt
  have hvec_sm : ContMDiffAt I₃ I₄ ∞
      (fun q : torusOpens3 c_tor => mkTimeSpace4 (-1) (c_tor q.1)) u :=
    hslice_cd.contMDiff.contMDiffAt.comp u htor_sm
  have hmem : mkTimeSpace4 (-1) (c_tor u.1) ∈ e_O.target := by
    rw [he_tgt]
    exact mkTimeSpace4_neg_one_mem_cone (hc_tgt ▸ c_tor.map_source u.2)
  have hsymm_sm : ContMDiffAt I₄ I₄ ∞ e_O.symm (mkTimeSpace4 (-1) (c_tor u.1)) :=
    (opensSubtypePartialHomeomorph_symm_contMDiffOn misnerConeOpens4).contMDiffAt
      (e_O.open_target.mem_nhds hmem)
  refine (hsymm_sm.comp u hvec_sm).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  exact (opensSubtypePartialHomeomorph_symm_eq misnerConeOpens4
    (mkTimeSpace4_neg_one_mem_cone (hc_tgt ▸ c_tor.map_source q.2))).symm

lemma mfderiv_misnerConeMap4
    {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c_tor : OpenPartialHomeomorph S Vec3)
    (hc_atlas : c_tor ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (hc_tgt : c_tor.target = torusBaseSet3)
    (u : torusOpens3 c_tor) (v : TangentSpace I₃ u) :
    (mfderiv I₃ I₄ (misnerConeMap4 c_tor hc_tgt) u v : Vec4) =
      spaceEmbedCLM4 (mfderiv I₃ I₃ c_tor u.1 v) := by
  let _ : Nonempty (torusOpens3 c_tor) := torusOpens3_nonempty c_tor hc_tgt
  have hsm_map := contMDiff_misnerConeMap4 c_tor hc_atlas hc_tgt
  have hmd_val : MDifferentiableAt I₄ I₄ (Subtype.val : misnerConeOpens4 → Vec4)
      (misnerConeMap4 c_tor hc_tgt u) :=
    (contMDiff_subtype_val (n := ∞) (misnerConeMap4 c_tor hc_tgt u)).mdifferentiableAt (by simp)
  have hmd_map : MDifferentiableAt I₃ I₄ (misnerConeMap4 c_tor hc_tgt) u :=
    (hsm_map u).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply u hmd_val hmd_map v
  rw [opens_mfderiv_subtypeVal misnerConeOpens4 (misnerConeMap4 c_tor hc_tgt u)] at h1
  let slice : Vec3 → Vec4 := fun w => (-1 : ℝ) • basisVec4 0 + spaceEmbedCLM4 w
  have hcomp_eq : ((Subtype.val : misnerConeOpens4 → Vec4) ∘ misnerConeMap4 c_tor hc_tgt) =
      slice ∘ c_tor ∘ (Subtype.val : torusOpens3 c_tor → S) := by
    funext q
    change mkTimeSpace4 (-1) (c_tor q.1) = slice (c_tor q.1)
    exact mkTimeSpace4_eq_smul_add_spaceEmbed (-1) (c_tor q.1)
  have hslice_fd : ∀ w : Vec3, HasFDerivAt slice spaceEmbedCLM4 w := fun w =>
    ((hasFDerivAt_const ((-1 : ℝ) • basisVec4 0) w).add
      spaceEmbedCLM4.hasFDerivAt).congr_fderiv (zero_add _)
  have hmd_slice : MDifferentiableAt I₃ I₄ slice (c_tor u.1) :=
    (hslice_fd (c_tor u.1)).differentiableAt.mdifferentiableAt
  have hmd_ctor : MDifferentiableAt I₃ I₃ c_tor u.1 :=
    (contMDiffAt_of_mem_maximalAtlas hc_atlas u.2).mdifferentiableAt (by simp)
  have hmd_subU : MDifferentiableAt I₃ I₃ (Subtype.val : torusOpens3 c_tor → S) u :=
    (contMDiff_subtype_val (n := ∞) u).mdifferentiableAt (by simp)
  have h2 : (mfderiv I₃ I₄ ((Subtype.val : misnerConeOpens4 → Vec4) ∘
      misnerConeMap4 c_tor hc_tgt) u v : Vec4) =
      spaceEmbedCLM4 (mfderiv I₃ I₃ c_tor u.1 v) := by
    rw [hcomp_eq,
      mfderiv_comp_apply u hmd_slice (hmd_ctor.comp u hmd_subU) v,
      mfderiv_comp_apply u hmd_ctor hmd_subU v]
    have hsub : mfderiv I₃ I₃ (Subtype.val : torusOpens3 c_tor → S) u v = v :=
      opens_mfderiv_subtypeVal (torusOpens3 c_tor) u v
    rw [hsub, mfderiv_eq_fderiv]
    change fderiv ℝ slice (c_tor u.1) (mfderiv I₃ I₃ c_tor u.1 v) = _
    rw [(hslice_fd (c_tor u.1)).fderiv]
  exact h1.symm.trans h2

lemma isSmoothEmbedding_misnerConeMap4
    {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c_tor : OpenPartialHomeomorph S Vec3)
    (hc_atlas : c_tor ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (hc_tgt : c_tor.target = torusBaseSet3) :
    Manifold.IsSmoothEmbedding I₃ I₄ ∞ (misnerConeMap4 c_tor hc_tgt) := by
  let _ : Nonempty (torusOpens3 c_tor) := torusOpens3_nonempty c_tor hc_tgt
  let f := misnerConeMap4 c_tor hc_tgt
  have hf_sm := contMDiff_misnerConeMap4 c_tor hc_atlas hc_tgt
  let dom_U := torusChartOnOpens3 c_tor hc_tgt
  have hdom_atlas := torusChartOnOpens3_mem_maximalAtlas c_tor hc_atlas hc_tgt
  let g_inv : misnerConeOpens4 → torusOpens3 c_tor := fun p =>
    dom_U.symm (spaceProj4 p.1)
  have hg_left : Function.LeftInverse g_inv f := fun u => by
    have hw : spaceProj4 (f u).1 = dom_U u := by
      rw [torusChartOnOpens3_apply]
      exact spaceProj4_mkTimeSpace4 (-1) (c_tor u.1)
    dsimp only [g_inv]
    rw [hw]
    exact dom_U.left_inv (by rw [torusChartOnOpens3_source]; exact Set.mem_univ u)
  have hg_cont : Continuous g_inv :=
    dom_U.continuousOn_symm.comp_continuous
      (spaceProj4.continuous.comp continuous_subtype_val) fun p => by
        rw [torusChartOnOpens3_target]; exact misnerConeSet4_space_mem_base p.2
  have hemb : Topology.IsEmbedding f :=
    hg_left.isEmbedding hg_cont hf_sm.continuous
  refine ⟨?_, hemb⟩
  let shiftPlus : Homeomorph Vec4 Vec4 := Homeomorph.addRight (basisVec4 0)
  let cod_O : OpenPartialHomeomorph misnerConeOpens4 Vec4 :=
    (opensSubtypePartialHomeomorph misnerConeOpens4).trans shiftPlus.toOpenPartialHomeomorph
  have hcod_atlas : cod_O ∈ IsManifold.maximalAtlas I₄ ∞ misnerConeOpens4 := by
    let e_O := opensSubtypePartialHomeomorph misnerConeOpens4
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · intro p _
      have hadd : ContDiff ℝ ∞ (fun Y : Vec4 => Y + basisVec4 0) :=
        contDiff_id.add contDiff_const
      exact (hadd.contMDiff.contMDiffAt.comp p
        (contMDiff_subtype_val (n := ∞)).contMDiffAt).contMDiffWithinAt
    · intro Z hZ
      have hZ1 : Z - basisVec4 0 ∈ e_O.target := hZ.2
      have hsub : ContDiff ℝ ∞ (fun W : Vec4 => W - basisVec4 0) :=
        contDiff_id.sub contDiff_const
      have hc1 : ContMDiffAt I₄ I₄ ∞ e_O.symm (Z - basisVec4 0) :=
        (opensSubtypePartialHomeomorph_symm_contMDiffOn misnerConeOpens4).contMDiffAt
          (e_O.open_target.mem_nhds hZ1)
      exact (hc1.comp Z hsub.contMDiff.contMDiffAt).contMDiffWithinAt
  have hi : Manifold.IsImmersionOfComplement ℝ I₃ I₄ ∞ f := by
    intro u
    have hu_dom : u ∈ dom_U.source := by rw [torusChartOnOpens3_source]; exact Set.mem_univ u
    have hfu_cod : f u ∈ cod_O.source := ⟨Set.mem_univ _, Set.mem_univ _⟩
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
      (hf_sm u).continuousAt spaceTimeEquiv4 dom_U cod_O
      hu_dom hfu_cod hdom_atlas hcod_atlas ?_
    intro w hw
    have hw_dom : w ∈ dom_U.target := by simpa using hw
    have hw_base : w ∈ torusBaseSet3 := by rwa [torusChartOnOpens3_target] at hw_dom
    have hw_t : w ∈ c_tor.target := hc_tgt.symm ▸ hw_base
    change cod_O (f (dom_U.symm w)) = spaceTimeEquiv4 (w, 0)
    change mkTimeSpace4 (-1) (c_tor ((dom_U.symm w).1)) + basisVec4 0 =
      (0 : ℝ) • basisVec4 0 + spaceEmbedCLM4 w
    rw [torusChartOnOpens3_symm_val c_tor hc_tgt hw_base, c_tor.right_inv hw_t,
      mkTimeSpace4_eq_smul_add_spaceEmbed]
    abel_nf
    simp
  exact hi.isImmersion

/-- Spacelike Cauchy marking of `torusOpens3 c_tor` as `{t = -1} ⊆ misnerConeOpens4`. -/
def misnerConeMarking4
    {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c_tor : OpenPartialHomeomorph S Vec3)
    (hc_atlas : c_tor ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (hc_tgt : c_tor.target = torusBaseSet3) :
    SpacelikeMarking misnerConeMetric4 Vec3 (torusOpens3 c_tor) where
  map := misnerConeMap4 c_tor hc_tgt
  embedded := isSmoothEmbedding_misnerConeMap4 c_tor hc_atlas hc_tgt
  normal := fun _ => basisVec4 0
  smoothNormal :=
    (contMDiff_const_field_opens4 misnerConeOpens4 (basisVec4 0)).comp
      (contMDiff_misnerConeMap4 c_tor hc_atlas hc_tgt)
  unit := fun u => by
    change misnerConeBilin4 (mkTimeSpace4 (-1) (c_tor u.1)) (basisVec4 0) (basisVec4 0) = -1
    rw [misnerConeBilin4_apply]
    have hsp : spaceProj4 (basisVec4 0) = 0 := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [basisVec4]
    rw [hsp, map_zero, map_zero, map_zero]
    simp [basisVec4]
  orth := fun u v => by
    change misnerConeBilin4 (mkTimeSpace4 (-1) (c_tor u.1)) (basisVec4 0)
      (mfderiv I₃ I₄ (misnerConeMap4 c_tor hc_tgt) u v : Vec4) = 0
    rw [mfderiv_misnerConeMap4 c_tor hc_atlas hc_tgt u v, misnerConeBilin4_apply]
    have hsp : spaceProj4 (basisVec4 0) = 0 := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [basisVec4]
    rw [hsp, map_zero, map_zero, map_zero, spaceEmbedCLM4_zero_coord]
    ring
  spacelike := fun u v hv => by
    change 0 < misnerConeBilin4 (mkTimeSpace4 (-1) (c_tor u.1))
      (mfderiv I₃ I₄ (misnerConeMap4 c_tor hc_tgt) u v : Vec4)
      (mfderiv I₃ I₄ (misnerConeMap4 c_tor hc_tgt) u v : Vec4)
    rw [mfderiv_misnerConeMap4 c_tor hc_atlas hc_tgt u v, misnerConeBilin4_apply,
      spaceEmbedCLM4_zero_coord, spaceProj4_spaceEmbedCLM4,
      spaceProj4_mkTimeSpace4, mkTimeSpace4_zero_coord]
    let w : Vec3 := c_tor u.1
    let dw : Vec3 := (mfderiv I₃ I₃ c_tor u.1 v : Vec3)
    have hw_base : w ∈ torusBaseSet3 := hc_tgt ▸ c_tor.map_source u.2
    have hrho_pos : 0 < torusRhoSq3 w :=
      lt_trans (by norm_num) (torusRhoSq3_pos_of_mem_base hw_base)
    have hdw_ne : dw ≠ 0 := by
      intro h0
      apply hv
      exact (AtlasConnection.mvfderiv_chart_isInvertible c_tor hc_atlas u.2).injective
        (h0.trans (map_zero _).symm)
    have hnorm_pos : 0 < ‖dw‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdw_ne)
    rw [vec3_norm_sq] at hnorm_pos
    have horth := dX3_sq_add_dY3_sq_add_scaled_dZ3_sq hrho_pos dw
    by_contra hle
    have hle' := not_lt.mp hle
    have h0_sum : (dX3 w dw) ^ 2 + (dY3 dw) ^ 2 + (dZ3 w dw) ^ 2 ≤ 0 := by
      nlinarith [hle']
    have hdx0 : (dX3 w dw) ^ 2 = 0 := by
      nlinarith [sq_nonneg (dX3 w dw), sq_nonneg (dY3 dw), sq_nonneg (dZ3 w dw)]
    have hdy0 : (dY3 dw) ^ 2 = 0 := by
      nlinarith [sq_nonneg (dX3 w dw), sq_nonneg (dY3 dw), sq_nonneg (dZ3 w dw)]
    have hdz0 : (dZ3 w dw) ^ 2 = 0 := by
      nlinarith [sq_nonneg (dX3 w dw), sq_nonneg (dY3 dw), sq_nonneg (dZ3 w dw)]
    rw [hdx0, hdy0, hdz0] at horth
    linarith

lemma misnerConeMarking4_firstForm
    {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [Nonempty S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c_tor : OpenPartialHomeomorph S Vec3)
    (hc_atlas : c_tor ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (hc_tgt : c_tor.target = torusBaseSet3)
    (D : VacuumInitialData Vec3 S)
    (hD_met : ∀ s ∈ c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
      D.metric.form s v₁ v₂ =
        misner3MetricBilin (c_tor s) (mfderiv I₃ I₃ c_tor s v₁) (mfderiv I₃ I₃ c_tor s v₂)) :
    letI : Nonempty (torusOpens3 c_tor) := torusOpens3_nonempty c_tor hc_tgt
    ∀ (u : torusOpens3 c_tor) (v₁ v₂ : TangentSpace I₃ u),
      misnerConeMetric4.sliceFlat I₃ (misnerConeMarking4 c_tor hc_atlas hc_tgt).map u v₁ v₂ =
        (restrictVacuumInitialData3 D (torusOpens3 c_tor)).metric.form u v₁ v₂ := by
  let _ : Nonempty (torusOpens3 c_tor) := torusOpens3_nonempty c_tor hc_tgt
  intro u v₁ v₂
  have hm1 := mfderiv_misnerConeMap4 c_tor hc_atlas hc_tgt u v₁
  have hm2 := mfderiv_misnerConeMap4 c_tor hc_atlas hc_tgt u v₂
  change misnerConeBilin4 (mkTimeSpace4 (-1) (c_tor u.1))
    (mfderiv I₃ I₄ (misnerConeMap4 c_tor hc_tgt) u v₁ : Vec4)
    (mfderiv I₃ I₄ (misnerConeMap4 c_tor hc_tgt) u v₂ : Vec4) = D.metric.form u.1 v₁ v₂
  rw [hm1, hm2, misnerConeBilin4_apply, hD_met u.1 u.2 v₁ v₂]
  simp only [spaceEmbedCLM4_zero_coord, spaceProj4_spaceEmbedCLM4,
    spaceProj4_mkTimeSpace4, mkTimeSpace4_zero_coord,
    misner3MetricBilin, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  ring

/-- Zero-Christoffel computation of `HasSecondForm` on `{t = -1} ⊆ misnerConeOpens4` by pulling back
the affine connection `AtlasConnection.chosenFlat` along the centered local null-Minkowski isometry
`coneNullChart (w₀ 0 / ρ₀) (w₀ 1 / ρ₀)`, where the paired tangential field reduces to
`Real.sinh (5 * rotPhi c₀ s₀ w) * α(w)` and vanishes at `w = w₀`. -/
lemma misnerConeMarking4_hasSecondForm
    {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [Nonempty S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c_tor : OpenPartialHomeomorph S Vec3)
    (hc_atlas : c_tor ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (hc_tgt : c_tor.target = torusBaseSet3)
    (D : VacuumInitialData Vec3 S)
    (hD_sec : ∀ s ∈ c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
      D.second s v₁ v₂ =
        misner3SecondBilin (c_tor s) (mfderiv I₃ I₃ c_tor s v₁) (mfderiv I₃ I₃ c_tor s v₂)) :
    letI : Nonempty (torusOpens3 c_tor) := torusOpens3_nonempty c_tor hc_tgt
    (misnerConeMarking4 c_tor hc_atlas hc_tgt).HasSecondForm
      (restrictVacuumInitialData3 D (torusOpens3 c_tor)).second := by
  let _ : Nonempty (torusOpens3 c_tor) := torusOpens3_nonempty c_tor hc_tgt
  let U_tor := torusOpens3 c_tor
  let m := misnerConeMarking4 c_tor hc_atlas hc_tgt
  let dom_U := torusChartOnOpens3 c_tor hc_tgt
  have hdom_atlas := torusChartOnOpens3_mem_maximalAtlas c_tor hc_atlas hc_tgt
  intro D_conn hCompat hTor u₀ v W Y hW hY hyEq
  let w₀ : Vec3 := c_tor u₀.1
  have hw₀_base : w₀ ∈ torusBaseSet3 := hc_tgt ▸ c_tor.map_source u₀.2
  have hrhoSq₀ : (72 : ℝ) < torusRhoSq3 w₀ := torusRhoSq3_pos_of_mem_base hw₀_base
  have hrhoSq₀_pos : 0 < torusRhoSq3 w₀ := lt_trans (by norm_num) hrhoSq₀
  let ρ₀ : ℝ := torusRho3 w₀
  have hρ₀_pos : 0 < ρ₀ := Real.sqrt_pos.mpr hrhoSq₀_pos
  have hρ₀_ne : ρ₀ ≠ 0 := ne_of_gt hρ₀_pos
  have hρ₀_sq : ρ₀ ^ 2 = torusRhoSq3 w₀ := Real.sq_sqrt hrhoSq₀_pos.le
  let c₀ : ℝ := w₀ 0 / ρ₀
  let s₀ : ℝ := w₀ 1 / ρ₀
  have hcs : c₀ ^ 2 + s₀ ^ 2 = 1 := by
    dsimp only [c₀, s₀]
    rw [div_pow, div_pow, ← add_div, show w₀ 0 ^ 2 + w₀ 1 ^ 2 = torusRhoSq3 w₀ from rfl,
      hρ₀_sq, div_self (ne_of_gt hrhoSq₀_pos)]
  have hxi₀ : 0 < rotXi c₀ s₀ w₀ := by
    have : rotXi c₀ s₀ w₀ = ρ₀ := by
      dsimp only [rotXi, c₀, s₀]
      have h1 : w₀ 0 / ρ₀ * w₀ 0 + w₀ 1 / ρ₀ * w₀ 1 = (w₀ 0 ^ 2 + w₀ 1 ^ 2) / ρ₀ := by ring
      rw [h1, show w₀ 0 ^ 2 + w₀ 1 ^ 2 = torusRhoSq3 w₀ from rfl, ← hρ₀_sq]
      field_simp
    rw [this]; exact hρ₀_pos
  have hphi₀ : rotPhi c₀ s₀ w₀ = 0 := by
    have heta₀ : rotEta c₀ s₀ w₀ = 0 := by
      dsimp only [rotEta, c₀, s₀]; ring
    simp [rotPhi, heta₀]
  let e := coneNullChart c₀ s₀ hcs
  have iso := coneNullChart_isLocalIsometry hcs
  have hp₀_raw : (m.map u₀).1 ∈ coneNullSrc c₀ s₀ := by
    refine ⟨(m.map u₀).2, ?_⟩
    change 0 < rotXi c₀ s₀ (spaceProj4 (mkTimeSpace4 (-1) w₀))
    rw [spaceProj4_mkTimeSpace4]; exact hxi₀
  have hp₀ : m.map u₀ ∈ e.source := ⟨Set.mem_univ _, hp₀_raw⟩
  let D₀ := AtlasConnection.chosenFlat (E := Vec4) (M := Vec4)
  have hCompat₀ : nullMinkowskiMetric4.toPseudoRiemannianMetric.Compatible D₀ :=
    AtlasConnection.chosenFlat_model_compatible_constant _ (fun _ _ => rfl)
  have hTor₀ : D₀.torsion = 0 := AtlasConnection.chosenFlat_torsion
  have hY_md : MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
      (fun q => TotalSpace.mk' Vec4 (E := TangentSpace I₄) q (Y q)) (m.map u₀) :=
    hY.mdifferentiableAt (by simp)
  have hpres := MGHD.localIsometry_preserves_connection iso D_conn D₀
    hCompat hTor hCompat₀ hTor₀ hp₀ Y hY_md (mfderiv I₃ I₄ m.map u₀ v)
  have hiso_pt := iso.2.2 (m.map u₀) hp₀ (m.normal u₀)
    (D_conn Y (m.map u₀) (mfderiv I₃ I₄ m.map u₀ v))
  rw [← hiso_pt, hpres, AtlasConnection.chosenFlat_model_eq_fderiv]
  have hmf_e : ∀ q : misnerConeOpens4, q.1 ∈ coneNullSrc c₀ s₀ → ∀ a : Vec4,
      (mfderiv I₄ I₄ e q a : Vec4) = fderiv ℝ (coneNullFwd c₀ s₀) q.1 a := fun q hq a => by
    have hfn : (e : misnerConeOpens4 → Vec4) = coneNullFwd c₀ s₀ ∘ Subtype.val := rfl
    have hmd_fwd : MDifferentiableAt I₄ I₄ (coneNullFwd c₀ s₀) q.1 :=
      mdifferentiableAt_iff_differentiableAt.mpr
        (hasFDerivAt_coneNullFwd hcs hq).differentiableAt
    have hmd_sub : MDifferentiableAt I₄ I₄ (Subtype.val : misnerConeOpens4 → Vec4) q :=
      (contMDiff_subtype_val (n := ∞) q).mdifferentiableAt (by simp)
    rw [hfn, mfderiv_comp_apply q hmd_fwd hmd_sub a,
      opens_mfderiv_subtypeVal misnerConeOpens4 q a, mfderiv_eq_fderiv]
    rfl
  have hnorm_push : (mfderiv I₄ I₄ e (m.map u₀) (m.normal u₀) : Vec4) = mkVec4 (-1) (-1) 0 0 := by
    change (mfderiv I₄ I₄ e (m.map u₀) (basisVec4 0) : Vec4) = _
    rw [hmf_e (m.map u₀) hp₀_raw (basisVec4 0), (hasFDerivAt_coneNullFwd hcs hp₀_raw).fderiv]
    have hsp0 : spaceProj4 (basisVec4 0) = 0 := by
      refine PiLp.ext fun i => ?_; fin_cases i <;> simp [basisVec4]
    have hz0 : 5 * rotPhi c₀ s₀ (spaceProj4 (m.map u₀).1) = 0 := by
      change 5 * rotPhi c₀ s₀ (spaceProj4 (mkTimeSpace4 (-1) w₀)) = 0
      rw [spaceProj4_mkTimeSpace4, hphi₀, mul_zero]
    have ht0 : (m.map u₀).1 0 = -1 := mkTimeSpace4_zero_coord (-1) w₀
    have hdT0 : dT4 (basisVec4 0) = 1 := by simp [dT4, basisVec4, EuclideanSpace.proj]
    have hdZ0 : dZ4 (m.map u₀).1 (basisVec4 0) = 0 := by simp [dZ4, hsp0]
    have hdX0 : dX4 (m.map u₀).1 (basisVec4 0) = 0 := by simp [dX4, hsp0]
    have hdY0 : dY4 (basisVec4 0) = 0 := by simp [dY4, dY3, hsp0]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      hz0, ht0, hdT0, hdZ0, hdX0, hdY0, Real.exp_zero, neg_zero]
    simp [mkVec4]
  let ℓ₀ : Vec4 →L[ℝ] ℝ := nullMinkowskiBilin4 (mkVec4 (-1) (-1) 0 0)
  let Z_push : Vec4 → Vec4 := fun z => (MGHD.pushField e Y z : Vec4)
  let dv : Vec3 := mfderiv I₃ I₃ c_tor u₀.1 v
  let slice : Vec3 → Vec4 := fun w => (-1 : ℝ) • basisVec4 0 + spaceEmbedCLM4 w
  let γ : Vec3 → Vec4 := fun w => coneNullFwd c₀ s₀ (slice w)
  have hslice_eq : ∀ w : Vec3, slice w = mkTimeSpace4 (-1) w := fun w =>
    (mkTimeSpace4_eq_smul_add_spaceEmbed (-1) w).symm
  have hγ_w₀ : γ w₀ = e (m.map u₀) := by
    change coneNullFwd c₀ s₀ (slice w₀) = coneNullFwd c₀ s₀ (mkTimeSpace4 (-1) w₀)
    rw [hslice_eq]
  have hslice_fd : ∀ w : Vec3, HasFDerivAt slice spaceEmbedCLM4 w := fun w =>
    ((hasFDerivAt_const ((-1 : ℝ) • basisVec4 0) w).add
      spaceEmbedCLM4.hasFDerivAt).congr_fderiv (zero_add _)
  have hγ_fd₀ : HasFDerivAt γ
      ((fderiv ℝ (coneNullFwd c₀ s₀) (m.map u₀).1).comp spaceEmbedCLM4) w₀ := by
    have h1 : HasFDerivAt (coneNullFwd c₀ s₀)
        (fderiv ℝ (coneNullFwd c₀ s₀) (m.map u₀).1) (slice w₀) := by
      rw [hslice_eq w₀]
      exact (hasFDerivAt_coneNullFwd hcs hp₀_raw).fderiv ▸ (hasFDerivAt_coneNullFwd hcs hp₀_raw)
    exact h1.comp w₀ (hslice_fd w₀)
  have hγ_dir : (mfderiv I₄ I₄ e (m.map u₀) (mfderiv I₃ I₄ m.map u₀ v) : Vec4) =
      fderiv ℝ γ w₀ dv := by
    rw [hγ_fd₀.fderiv, ContinuousLinearMap.comp_apply]
    have h1 := hmf_e (m.map u₀) hp₀_raw (mfderiv I₃ I₄ m.map u₀ v : Vec4)
    have h2 : (mfderiv I₃ I₄ m.map u₀ v : Vec4) = spaceEmbedCLM4 dv :=
      mfderiv_misnerConeMap4 c_tor hc_atlas hc_tgt u₀ v
    exact h1.trans (congrArg (fderiv ℝ (coneNullFwd c₀ s₀) (m.map u₀).1) h2)
  change nullMinkowskiBilin4 (mfderiv I₄ I₄ e (m.map u₀) (m.normal u₀) : Vec4)
    (fderiv ℝ Z_push (e (m.map u₀))
      (mfderiv I₄ I₄ e (m.map u₀) (mfderiv I₃ I₄ m.map u₀ v) : Vec4)) =
    D.second u₀.1 v (W u₀)
  rw [hnorm_push, hγ_dir, ← hγ_w₀]
  change ℓ₀ (fderiv ℝ Z_push (γ w₀) (fderiv ℝ γ w₀ dv)) = D.second u₀.1 v (W u₀)
  have hpush_diff : DifferentiableAt ℝ Z_push (γ w₀) := by
    rw [hγ_w₀]
    have hmd := MGHD.pushField_mdiffAt iso hp₀ hY_md
    rw [mdifferentiableAt_section] at hmd
    simpa only [trivializationAt_model_space_apply,
      mdifferentiableAt_iff_differentiableAt] using hmd
  have hchain : ℓ₀ (fderiv ℝ Z_push (γ w₀) (fderiv ℝ γ w₀ dv)) =
      fderiv ℝ ((⇑ℓ₀ ∘ Z_push) ∘ γ) w₀ dv := by
    have hcomp_fd := (ℓ₀.hasFDerivAt.comp (γ w₀) hpush_diff.hasFDerivAt).comp w₀ hγ_fd₀
    rw [hcomp_fd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ← hγ_fd₀.fderiv]
  rw [hchain]
  let W_vec : Vec3 → Vec3 := fun w =>
    mfderiv I₃ I₃ dom_U (dom_U.symm w) (W (dom_U.symm w))
  let α_fn : Vec3 → ℝ := fun w => dZ3 w (W_vec w)
  let g_fn : Vec3 → ℝ := fun w => Real.sinh (5 * rotPhi c₀ s₀ w)
  have hmf_dom : ∀ u : U_tor, ∀ a : TangentSpace I₃ u,
      (mfderiv I₃ I₃ dom_U u a : Vec3) = mfderiv I₃ I₃ c_tor u.1 a := fun u a => by
    have hfn : (dom_U : U_tor → Vec3) = c_tor ∘ (Subtype.val : U_tor → S) := rfl
    have hmd_c : MDifferentiableAt I₃ I₃ c_tor u.1 :=
      (contMDiffAt_of_mem_maximalAtlas hc_atlas u.2).mdifferentiableAt (by simp)
    have hmd_s : MDifferentiableAt I₃ I₃ (Subtype.val : U_tor → S) u :=
      (contMDiff_subtype_val (n := ∞) u).mdifferentiableAt (by simp)
    rw [hfn, mfderiv_comp_apply u hmd_c hmd_s a, opens_mfderiv_subtypeVal U_tor u a]
  have hu₀_dom : u₀ ∈ dom_U.source := by rw [torusChartOnOpens3_source]; exact Set.mem_univ u₀
  have hw₀_dom : w₀ ∈ dom_U.target := by rw [torusChartOnOpens3_target]; exact hw₀_base
  have hdom_u₀ : dom_U.symm w₀ = u₀ := by
    have h1 : dom_U u₀ = w₀ := rfl
    rw [← h1]; exact dom_U.left_inv hu₀_dom
  have hW_vec_diff : DifferentiableAt ℝ W_vec w₀ := by
    have htm : ContMDiffAt (𝓘(ℝ, Vec3)).tangent (𝓘(ℝ, Vec3)).tangent ∞
        (tangentMap I₃ I₃ (dom_U : U_tor → Vec3))
        (TotalSpace.mk' Vec3 (E := TangentSpace I₃) u₀ (W u₀)) :=
      (contMDiffAt_of_mem_maximalAtlas hdom_atlas hu₀_dom).contMDiffAt_tangentMap (by simp)
    have hsymm_sm : ContMDiffAt I₃ I₃ ∞ dom_U.symm w₀ :=
      contMDiffAt_symm_of_mem_maximalAtlas hdom_atlas hw₀_dom
    have hW_comp : ContMDiffAt I₃ (𝓘(ℝ, Vec3)).tangent ∞
        (fun w : Vec3 => TotalSpace.mk' Vec3 (E := TangentSpace I₃) (dom_U.symm w)
          (W (dom_U.symm w))) w₀ :=
      (hdom_u₀.symm ▸ hW).comp w₀ hsymm_sm
    have hsnd : ContMDiffAt (𝓘(ℝ, Vec3)).tangent I₃ ∞
        (fun p : TangentBundle I₃ Vec3 => p.2)
        (tangentMap I₃ I₃ (dom_U : U_tor → Vec3)
          (TotalSpace.mk' Vec3 (E := TangentSpace I₃) (dom_U.symm w₀) (W (dom_U.symm w₀)))) :=
      (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Vec3 I₃).contMDiffAt
    have htot : ContMDiffAt I₃ I₃ ∞ W_vec w₀ :=
      hsnd.comp w₀ ((hdom_u₀.symm ▸ htm).comp w₀ hW_comp)
    exact (htot.contDiffAt).differentiableAt (by simp)
  have hdZ3_diff : DifferentiableAt ℝ dZ3 w₀ := by
    have hcd : ContDiffAt ℝ ∞ dZ3 w₀ := by
      unfold dZ3
      have hrho_cd : ContDiff ℝ ∞ torusRhoSq3 := by
        unfold torusRhoSq3
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)
      have hc1 : ContDiffAt ℝ ∞ (fun w : Vec3 => -5 * w 1 / torusRhoSq3 w) w₀ :=
        ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).contDiffAt).div
          hrho_cd.contDiffAt (ne_of_gt hrhoSq₀_pos)
      have hc2 : ContDiffAt ℝ ∞ (fun w : Vec3 => 5 * w 0 / torusRhoSq3 w) w₀ :=
        ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).contDiffAt).div
          hrho_cd.contDiffAt (ne_of_gt hrhoSq₀_pos)
      exact (hc1.smul contDiffAt_const).add (hc2.smul contDiffAt_const)
    exact hcd.differentiableAt (by simp)
  have hα_diff : DifferentiableAt ℝ α_fn w₀ :=
    hdZ3_diff.clm_apply hW_vec_diff
  have hg_fd : HasFDerivAt g_fn (dZ3 w₀) w₀ := by
    have h5phi : HasFDerivAt (fun w => 5 * rotPhi c₀ s₀ w) (dZ3 w₀) w₀ := by
      refine ((hasFDerivAt_rotPhi hcs hxi₀).const_mul 5).congr_fderiv ?_
      ext a; simp
    have hexp_pos := (Real.hasDerivAt_exp (5 * rotPhi c₀ s₀ w₀)).comp_hasFDerivAt w₀ h5phi
    have hexp_neg := (Real.hasDerivAt_exp (-(5 * rotPhi c₀ s₀ w₀))).comp_hasFDerivAt w₀ h5phi.neg
    have hsinh := (hexp_pos.sub hexp_neg).const_mul (1 / 2 : ℝ)
    have hfn_sinh :
        (fun y : Vec3 => (1 / 2 : ℝ) *
          (((Real.exp ∘ fun w => 5 * rotPhi c₀ s₀ w) -
            (Real.exp ∘ (-fun w => 5 * rotPhi c₀ s₀ w))) y)) = g_fn := by
      funext w
      change (1 / 2 : ℝ) * (Real.exp (5 * rotPhi c₀ s₀ w) -
        Real.exp (-(5 * rotPhi c₀ s₀ w))) = Real.sinh (5 * rotPhi c₀ s₀ w)
      rw [Real.sinh_eq]
      ring
    rw [hfn_sinh] at hsinh
    refine hsinh.congr_fderiv ?_
    ext a
    simp [hphi₀]
    ring
  have hg₀ : g_fn w₀ = 0 := by simp [g_fn, hphi₀]
  have hprod_fd : HasFDerivAt (fun w => g_fn w * α_fn w) ((α_fn w₀) • dZ3 w₀) w₀ := by
    refine (hg_fd.mul hα_diff.hasFDerivAt).congr_fderiv ?_
    ext a
    simp [hg₀]
  have hev_eq : ((⇑ℓ₀ ∘ Z_push) ∘ γ) =ᶠ[𝓝 w₀]
      (fun w => g_fn w * α_fn w) := by
    have hcont_symm : ContinuousAt dom_U.symm w₀ :=
      dom_U.continuousOn_symm.continuousAt (dom_U.open_target.mem_nhds hw₀_dom)
    have hpull_y : ∀ᶠ w in 𝓝 w₀,
        Y (m.map (dom_U.symm w)) = mfderiv I₃ I₄ m.map (dom_U.symm w) (W (dom_U.symm w)) :=
      hcont_symm.eventually (hdom_u₀.symm ▸ hyEq)
    have hopen_xi : IsOpen {w : Vec3 | 0 < rotXi c₀ s₀ w} :=
      isOpen_lt continuous_const
        ((continuous_const.mul (EuclideanSpace.proj (0 : Fin 3)).continuous).add
         (continuous_const.mul (EuclideanSpace.proj (1 : Fin 3)).continuous))
    filter_upwards [isOpen_torusBaseSet3.mem_nhds hw₀_base, hopen_xi.mem_nhds hxi₀, hpull_y]
      with w hw_b hw_xi hYw
    change ℓ₀ (Z_push (γ w)) = g_fn w * α_fn w
    let q : U_tor := dom_U.symm w
    have hcw : c_tor q.1 = w := by
      rw [torusChartOnOpens3_symm_val c_tor hc_tgt hw_b]
      exact c_tor.right_inv (hc_tgt.symm ▸ hw_b)
    have hmq_val : (m.map q).1 = slice w := by
      change mkTimeSpace4 (-1) (c_tor q.1) = slice w
      rw [hcw, hslice_eq]
    have hq_raw : (m.map q).1 ∈ coneNullSrc c₀ s₀ := by
      refine ⟨(m.map q).2, ?_⟩
      change 0 < rotXi c₀ s₀ (spaceProj4 (mkTimeSpace4 (-1) (c_tor q.1)))
      rw [hcw, spaceProj4_mkTimeSpace4]; exact hw_xi
    have hq_src : m.map q ∈ e.source := ⟨Set.mem_univ _, hq_raw⟩
    have heq_γ : γ w = e (m.map q) := by
      change coneNullFwd c₀ s₀ (slice w) = coneNullFwd c₀ s₀ (m.map q).1
      rw [hmq_val]
    have hpush_q : Z_push (γ w) =
        fderiv ℝ (coneNullFwd c₀ s₀) (m.map q).1 (spaceEmbedCLM4 (W_vec w)) := by
      dsimp only [Z_push]
      rw [heq_γ, MGHD.pushField_apply_source Y hq_src, hYw]
      have h1 := hmf_e (m.map q) hq_raw (mfderiv I₃ I₄ m.map q (W q) : Vec4)
      have h2 : (mfderiv I₃ I₄ m.map q (W q) : Vec4) =
          spaceEmbedCLM4 (mfderiv I₃ I₃ c_tor q.1 (W q)) :=
        mfderiv_misnerConeMap4 c_tor hc_atlas hc_tgt q (W q)
      have h3 : (mfderiv I₃ I₃ c_tor q.1 (W q) : Vec3) = W_vec w :=
        (hmf_dom q (W q)).symm
      rw [h1, h2, h3]
    rw [hpush_q, (hasFDerivAt_coneNullFwd hcs hq_raw).fderiv]
    have ht_q : (m.map q).1 0 = -1 := by
      change (mkTimeSpace4 (-1) (c_tor q.1)) 0 = -1; exact mkTimeSpace4_zero_coord (-1) _
    have hsp_q : spaceProj4 (m.map q).1 = w := by
      change spaceProj4 (mkTimeSpace4 (-1) (c_tor q.1)) = w
      rw [hcw, spaceProj4_mkTimeSpace4]
    have hdT_w : dT4 (spaceEmbedCLM4 (W_vec w)) = 0 := by
      change (spaceEmbedCLM4 (W_vec w)) 0 = 0
      exact spaceEmbedCLM4_zero_coord _
    have hdZ_w : dZ4 (m.map q).1 (spaceEmbedCLM4 (W_vec w)) = α_fn w := by
      simp [dZ4, hsp_q, α_fn]
    dsimp only [ℓ₀]
    rw [nullMinkowskiBilin4_apply]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ht_q, hsp_q, hdT_w, hdZ_w, mkVec4, basisVec4]
    simp [g_fn, Real.sinh_eq]
    ring
  rw [hev_eq.fderiv_eq, hprod_fd.fderiv]
  have hα₀ : α_fn w₀ = dZ3 w₀ (mfderiv I₃ I₃ c_tor u₀.1 (W u₀)) := by
    dsimp only [α_fn, W_vec]
    rw [hdom_u₀, hmf_dom u₀ (W u₀)]
  rw [smul_apply, smul_eq_mul, hα₀, hD_sec u₀.1 u₀.2 v (W u₀)]
  simp only [misner3SecondBilin, ContinuousLinearMap.smulRight_apply]
  change dZ3 w₀ (mfderiv I₃ I₃ c_tor u₀.1 (W u₀)) * dZ3 w₀ dv =
    dZ3 w₀ dv * dZ3 w₀ (mfderiv I₃ I₃ c_tor u₀.1 (W u₀))
  exact mul_comm _ _

/-- Globally hyperbolic vacuum development structure on `misnerConeOpens4` over the open solid-torus
region `torusOpens3 c_tor ⊆ S`. -/
def misnerConeGHDevelopment4
    {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [Nonempty S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c_tor : OpenPartialHomeomorph S Vec3)
    (hc_atlas : c_tor ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (hc_tgt : c_tor.target = torusBaseSet3)
    (D : VacuumInitialData Vec3 S)
    (hD_met : ∀ s ∈ c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
      D.metric.form s v₁ v₂ =
        misner3MetricBilin (c_tor s) (mfderiv I₃ I₃ c_tor s v₁) (mfderiv I₃ I₃ c_tor s v₂))
    (hD_sec : ∀ s ∈ c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
      D.second s v₁ v₂ =
        misner3SecondBilin (c_tor s) (mfderiv I₃ I₃ c_tor s v₁) (mfderiv I₃ I₃ c_tor s v₂)) :
    letI : Nonempty (torusOpens3 c_tor) := torusOpens3_nonempty c_tor hc_tgt
    MGHD.GHDevelopment.{0, 0, 0, 0} (restrictVacuumInitialData3 D (torusOpens3 c_tor)) Vec4 :=
  letI : Nonempty (torusOpens3 c_tor) := torusOpens3_nonempty c_tor hc_tgt
  { M := misnerConeOpens4
    metric := misnerConeMetric4
    vacuum := misnerConeMetric4_isVacuum
    orient := misnerConeOrient4
    marking := misnerConeMarking4 c_tor hc_atlas hc_tgt
    future_normal := fun u => by
      have hu := (misnerConeMarking4 c_tor hc_atlas hc_tgt).unit u
      change misnerConeMetric4.form ((misnerConeMarking4 c_tor hc_atlas hc_tgt).map u)
        ((misnerConeMarking4 c_tor hc_atlas hc_tgt).normal u)
        ((misnerConeMarking4 c_tor hc_atlas hc_tgt).normal u) < 0
      rw [hu]; norm_num
    first_form := misnerConeMarking4_firstForm c_tor hc_atlas hc_tgt D hD_met
    second_form := misnerConeMarking4_hasSecondForm c_tor hc_atlas hc_tgt D hD_sec
    achronal := by
      have hmap : (misnerConeMarking4 c_tor hc_atlas hc_tgt).map = misnerConeMap4 c_tor hc_tgt :=
        rfl
      rw [hmap, range_misnerConeMap4 c_tor hc_tgt]
      exact misnerConeOrient4_achronal
    cauchy := by
      have hmap : (misnerConeMarking4 c_tor hc_atlas hc_tgt).map = misnerConeMap4 c_tor hc_tgt :=
        rfl
      rw [hmap, range_misnerConeMap4 c_tor hc_tgt]
      exact misnerConeOrient4_isCauchyOn
    stronglyCausal := misnerConeOrient4_stronglyCausal
    compactDiamonds := misnerConeOrient4_compactDiamonds }

/-- **Isometric Cauchy-Fixing Open Embedding of `misnerConeOpens4` into Any MGHD**:
Whenever `D : VacuumInitialData Vec3 S` agrees with the flat-Misner initial data on `c_tor.source`,
`misnerConeOpens4` embeds as a smooth time-oriented isometric open subset inside
`domainOfDependence4 T m c_tor.source` of **every** maximal globally hyperbolic vacuum development
`(M, g, T, m)` of `D`. -/
theorem exists_misnerCone_embedding_in_mghd4
    {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [Nonempty S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c_tor : OpenPartialHomeomorph S Vec3)
    (hc_atlas : c_tor ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (hc_tgt : c_tor.target = torusBaseSet3)
    (D : VacuumInitialData Vec3 S)
    (hD_met : ∀ s ∈ c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
      D.metric.form s v₁ v₂ =
        misner3MetricBilin (c_tor s) (mfderiv I₃ I₃ c_tor s v₁) (mfderiv I₃ I₃ c_tor s v₂))
    (hD_sec : ∀ s ∈ c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
      D.second s v₁ v₂ =
        misner3SecondBilin (c_tor s) (mfderiv I₃ I₃ c_tor s v₁) (mfderiv I₃ I₃ c_tor s v₂))
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {m : SpacelikeMarking g Vec3 S}
    (hmax : IsMaximalGloballyHyperbolicVacuumDevelopment4 D g T m) :
    ∃ (ι : misnerConeOpens4 → M) (h_oe : Topology.IsOpenEmbedding ι),
      misnerConeMetric4.IsLocalIsometry g (h_oe.toOpenPartialHomeomorph ι) ∧
      misnerConeOrient4.Preserves T (h_oe.toOpenPartialHomeomorph ι) ∧
      (∀ u : torusOpens3 c_tor, ι (misnerConeMap4 c_tor hc_tgt u) = m.map u.1) ∧
      Set.range ι ⊆ domainOfDependence4 T m c_tor.source := by
  let _ : Nonempty (torusOpens3 c_tor) := torusOpens3_nonempty c_tor hc_tgt
  have hU_conn : ConnectedSpace (torusOpens3 c_tor) := torusOpens3_connectedSpace c_tor hc_tgt
  let G_dev : MGHD.GHDevelopment.{0, 0, 0, 0} D Vec4 := toGHDevelopment4 hmax.toDevelopment
  obtain ⟨D_max, hmax_D⟩ :=
    TruthMines.VacuumTrappedSurfaces.MaximalVacuumDevelopment.choquet_bruhat_geroch_mghd_exists D
  obtain ⟨ψ, hψ⟩ := isCauchyFixingIsometry_of_maximal4 hmax_D hmax
  obtain ⟨ψ_inv, hψ_inv, _, _⟩ := hψ.symm
  have hG_max : MGHD.IsMaximalDevelopment.{0, 0, 0, 0, 0} G_dev := by
    intro D' ϕ hϕ
    have hsurj : Function.Surjective (ϕ ∘ ψ_inv) := hmax_D D' (ϕ ∘ ψ_inv) (hψ_inv.1.comp hϕ)
    intro y
    obtain ⟨z, hz⟩ := hsurj y
    exact ⟨ψ_inv z, hz⟩
  have hdom_max : MGHD.IsMaximalDevelopment.{0, 0, 0, 0, 0}
      (domainOfDependenceGHDevelopment4 G_dev (torusOpens3 c_tor) hU_conn) :=
    isMaximalDevelopment_domainOfDependence4 G_dev hG_max (torusOpens3 c_tor) hU_conn
  let D_cone := misnerConeGHDevelopment4 c_tor hc_atlas hc_tgt D hD_met hD_sec
  obtain ⟨ι₀, hι₀, _⟩ :=
    TruthMines.VacuumTrappedSurfaces.MaximalVacuumDevelopment.choquet_bruhat_geroch_mghd_extends
      hdom_max D_cone
  let Ω := domainOfDependenceOpens4 G_dev (torusOpens3 c_tor)
  let ι : misnerConeOpens4 → M := fun p => (ι₀ p).1
  have h_oe : Topology.IsOpenEmbedding ι :=
    Ω.isOpen.isOpenEmbedding_subtypeVal.comp hι₀.openEmbedding
  refine ⟨ι, h_oe, ?_, ?_, ?_, ?_⟩
  · let e₀ := hι₀.openEmbedding.toOpenPartialHomeomorph ι₀
    let e_Ω := opensSubtypePartialHomeomorph Ω
    let e_ι := h_oe.toOpenPartialHomeomorph ι
    have he₀_src : e₀.source = Set.univ :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
    have he₀_coe : (e₀ : misnerConeOpens4 → Ω) = ι₀ :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _
    have heι_src : e_ι.source = Set.univ :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
    have heι_tgt : e_ι.target = Set.range ι :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
    have heι_coe : (e_ι : misnerConeOpens4 → M) = ι :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _
    have hsm_ι₀ : ContMDiff I₄ I₄ ∞ ι₀ := fun p => by
      have := hι₀.isometry.1.contMDiffAt (e₀.open_source.mem_nhds (he₀_src ▸ Set.mem_univ p))
      rwa [he₀_coe] at this
    have hsm_ι : ContMDiff I₄ I₄ ∞ ι := (contMDiff_subtype_val (n := ∞)).comp hsm_ι₀
    refine ⟨?_, ?_, ?_⟩
    · rw [heι_coe]; exact hsm_ι.contMDiffOn
    · intro q hq
      rw [heι_tgt] at hq
      obtain ⟨p, rfl⟩ := hq
      have hq_Ω : ι p ∈ e_Ω.target := by
        rw [opensSubtypePartialHomeomorph_target]; exact (ι₀ p).2
      have hq_e₀ : ι₀ p ∈ e₀.target := by
        rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact Set.mem_range_self p
      have hc1 : ContMDiffAt I₄ I₄ ∞ e_Ω.symm (ι p) :=
        (opensSubtypePartialHomeomorph_symm_contMDiffOn Ω).contMDiffAt
          (e_Ω.open_target.mem_nhds hq_Ω)
      have hc2 : ContMDiffAt I₄ I₄ ∞ e₀.symm (ι₀ p) :=
        hι₀.isometry.2.1.contMDiffAt (e₀.open_target.mem_nhds hq_e₀)
      have hsym_eq : e_Ω.symm (ι p) = ι₀ p := by
        ext; exact opensSubtypePartialHomeomorph_symm_val Ω (ι₀ p).2
      have hcomp := (hsym_eq ▸ hc2).comp (ι p) hc1
      refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [e_ι.open_target.mem_nhds (by rw [heι_tgt]; exact Set.mem_range_self p)]
        with r hr
      have hr_rng : r ∈ Set.range ι := by rwa [heι_tgt] at hr
      obtain ⟨p', rfl⟩ := hr_rng
      apply h_oe.injective
      have h1 : ι (e_ι.symm (ι p')) = ι p' := by
        rw [← heι_coe]; exact e_ι.right_inv hr
      have hsym_p' : e_Ω.symm (ι p') = ι₀ p' := by
        ext; exact opensSubtypePartialHomeomorph_symm_val Ω (ι₀ p').2
      have h2 : ι (e₀.symm (e_Ω.symm (ι p'))) = ι p' := by
        rw [hsym_p']
        change (ι₀ (e₀.symm (ι₀ p'))).1 = (ι₀ p').1
        congr 1
        rw [← he₀_coe]
        exact e₀.right_inv (by
          rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact Set.mem_range_self p')
      exact h1.trans h2.symm
    · intro p _ u v
      rw [heι_coe]
      have hmd_val : MDifferentiableAt I₄ I₄ (Subtype.val : Ω → M) (ι₀ p) :=
        (contMDiff_subtype_val (n := ∞) (ι₀ p)).mdifferentiableAt (by simp)
      have hmd_ι₀ : MDifferentiableAt I₄ I₄ ι₀ p :=
        ((he₀_coe ▸ hι₀.isometry.1.contMDiffAt
          (e₀.open_source.mem_nhds (he₀_src ▸ Set.mem_univ p)))).mdifferentiableAt (by simp)
      change g.form (ι p) (mfderiv I₄ I₄ ((Subtype.val : Ω → M) ∘ ι₀) p u)
        (mfderiv I₄ I₄ ((Subtype.val : Ω → M) ∘ ι₀) p v) = misnerConeMetric4.form p u v
      rw [mfderiv_comp_apply p hmd_val hmd_ι₀ u, mfderiv_comp_apply p hmd_val hmd_ι₀ v,
        opens_mfderiv_subtypeVal Ω (ι₀ p), opens_mfderiv_subtypeVal Ω (ι₀ p)]
      have h0 := hι₀.isometry.2.2 p (he₀_src ▸ Set.mem_univ p) u v
      rw [he₀_coe] at h0
      exact h0
  · let e₀ := hι₀.openEmbedding.toOpenPartialHomeomorph ι₀
    let e_ι := h_oe.toOpenPartialHomeomorph ι
    have he₀_src : e₀.source = Set.univ :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
    have he₀_coe : (e₀ : misnerConeOpens4 → Ω) = ι₀ :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _
    have heι_coe : (e_ι : misnerConeOpens4 → M) = ι :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _
    intro p _
    rw [heι_coe]
    have hmd_val : MDifferentiableAt I₄ I₄ (Subtype.val : Ω → M) (ι₀ p) :=
      (contMDiff_subtype_val (n := ∞) (ι₀ p)).mdifferentiableAt (by simp)
    have hmd_ι₀ : MDifferentiableAt I₄ I₄ ι₀ p :=
      ((he₀_coe ▸ hι₀.isometry.1.contMDiffAt
        (e₀.open_source.mem_nhds (he₀_src ▸ Set.mem_univ p)))).mdifferentiableAt (by simp)
    change g.form (ι p) (T.field (ι p))
      (mfderiv I₄ I₄ ((Subtype.val : Ω → M) ∘ ι₀) p (misnerConeOrient4.field p)) < 0
    rw [mfderiv_comp_apply p hmd_val hmd_ι₀, opens_mfderiv_subtypeVal Ω (ι₀ p)]
    have h0 := hι₀.preserves_orient p (he₀_src ▸ Set.mem_univ p)
    rw [he₀_coe] at h0
    exact h0
  · intro u
    exact congrArg Subtype.val (hι₀.fixes_marking u)
  · rintro _ ⟨p, rfl⟩
    exact (ι₀ p).2

/-! ### 4a. Taub–Misner Vacuum Horizon Collar, Time Orientation, and Closed Timelike Curve -/

/-- Any `C^∞` vector map `F : Vec4 → Vec4` on an open submanifold `O : Opens Vec4` defines a smooth
tangent vector field on `O`. -/
lemma contMDiff_field_of_contDiffOn_opens4
    (O : TopologicalSpace.Opens Vec4) [Nonempty O]
    (F : Vec4 → Vec4) (hF : ContDiffOn ℝ ∞ F (O : Set Vec4)) :
    ContMDiff I₄ (𝓘(ℝ, Vec4)).tangent ∞
      (fun q : O => TotalSpace.mk' Vec4 (E := TangentSpace I₄) q (F q.1)) := by
  intro p
  let e_O := opensSubtypePartialHomeomorph O
  have hp_tgt : p.1 ∈ e_O.target := by
    rw [opensSubtypePartialHomeomorph_target]; exact p.2
  have hsym : ContMDiffAt I₄ I₄ ∞ e_O.symm p.1 :=
    (opensSubtypePartialHomeomorph_symm_contMDiffOn O).contMDiffAt (e_O.open_target.mem_nhds hp_tgt)
  have hsec : ContMDiffAt I₄ (𝓘(ℝ, Vec4)).tangent ∞
      (fun y : Vec4 => TotalSpace.mk' Vec4 (E := TangentSpace I₄) y (F y)) p.1 :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr (hF.contDiffAt (O.isOpen.mem_nhds p.2))
  have htm := (hsym.contMDiffAt_tangentMap (by simp)).comp p
    (hsec.comp p (contMDiff_subtype_val (n := ∞)).contMDiffAt)
  refine htm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  exact (totalSpace_tangent4_eq (opensSubtypePartialHomeomorph_symm_eq O q.2)
    (opens_mfderiv_subtypeSymm O q.2 (F q.1))).symm

/-- For any `(a, b) ∈ ℝ²` and base angle `θ₀ ∈ ℝ`, there exists an angle
`θ ∈ [θ₀, θ₀ + 2π]` with `√(a² + b²) cos θ = a` and `√(a² + b²) sin θ = b`. -/
lemma exists_polar_angle_in_window (a b θ₀ : ℝ) :
    ∃ θ ∈ Icc θ₀ (θ₀ + 2 * Real.pi),
      Real.sqrt (a ^ 2 + b ^ 2) * Real.cos θ = a ∧
      Real.sqrt (a ^ 2 + b ^ 2) * Real.sin θ = b := by
  let zc : ℂ := ⟨a, b⟩
  have hzc_norm : ‖zc‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1; ring
  let α : ℝ := Complex.arg zc
  let k : ℤ := ⌊(α - θ₀) / (2 * Real.pi)⌋
  let θ : ℝ := α + (-k : ℤ) * (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hk_le : (k : ℝ) * (2 * Real.pi) ≤ α - θ₀ :=
    (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hk_lt : α - θ₀ < ((k : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  refine ⟨θ, ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [θ]; push_cast; linarith
  · dsimp only [θ]; push_cast; linarith
  · dsimp only [θ]
    rw [← hzc_norm, Real.cos_add_int_mul_two_pi α (-k)]
    exact Complex.norm_mul_cos_arg zc
  · dsimp only [θ]
    rw [← hzc_norm, Real.sin_add_int_mul_two_pi α (-k)]
    exact Complex.norm_mul_sin_arg zc

/-- Projection `(X₀, X₁, X₂, X₃) ↦ (X₀, X₁, 0) ∈ Vec3` of the Taub–Misner `(X₀, X₁)`-annulus. -/
def tmPlaneProj3 : Vec4 →L[ℝ] Vec3 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (basisVec3' 0) +
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (basisVec3' 1)

@[simp] lemma tmPlaneProj3_zero (X : Vec4) : tmPlaneProj3 X 0 = X 0 := by
  simp [tmPlaneProj3, basisVec3', EuclideanSpace.proj]
@[simp] lemma tmPlaneProj3_one (X : Vec4) : tmPlaneProj3 X 1 = X 1 := by
  simp [tmPlaneProj3, basisVec3', EuclideanSpace.proj]
@[simp] lemma tmPlaneProj3_two (X : Vec4) : tmPlaneProj3 X 2 = 0 := by
  simp [tmPlaneProj3, basisVec3', EuclideanSpace.proj]

/-- Annular squared radius `X₀² + X₁²` on `Vec4`. -/
def tmRhoSq4 (X : Vec4) : ℝ :=
  torusRhoSq3 (tmPlaneProj3 X)

lemma tmRhoSq4_eq (X : Vec4) : tmRhoSq4 X = (X 0) ^ 2 + (X 1) ^ 2 := by
  simp [tmRhoSq4, torusRhoSq3]

/-- Annular radius `R = √(X₀² + X₁²)` on `Vec4`. -/
def tmRho4 (X : Vec4) : ℝ :=
  torusRho3 (tmPlaneProj3 X)

/-- Horizon-transverse coordinate `V = √(X₀² + X₁²) - 10 ∈ (-1, 1)` on the Taub–Misner collar. -/
def tmV4 (X : Vec4) : ℝ :=
  tmRho4 X - 10

/-- Open Taub–Misner collar `taubMisnerSet4 = {X ∈ ℝ⁴ | 81 < X₀² + X₁² < 121 ∧ X₂² + X₃² < 1/16}`
spanning `V ∈ (-1, 1)` across the smooth Cauchy horizon `V = 0`. -/
def taubMisnerSet4 : Set Vec4 :=
  {X : Vec4 | (81 : ℝ) < tmRhoSq4 X ∧ tmRhoSq4 X < 121 ∧
    (X 2) ^ 2 + (X 3) ^ 2 < (1 / 16 : ℝ)}

lemma isOpen_taubMisnerSet4 : IsOpen taubMisnerSet4 := by
  have hr : Continuous tmRhoSq4 := by
    have hfn : tmRhoSq4 = fun X : Vec4 => (X 0) ^ 2 + (X 1) ^ 2 := funext tmRhoSq4_eq
    rw [hfn]
    exact (((EuclideanSpace.proj (0 : Fin 4)).continuous.pow 2).add
      ((EuclideanSpace.proj (1 : Fin 4)).continuous.pow 2))
  have h23 : Continuous (fun X : Vec4 => (X 2) ^ 2 + (X 3) ^ 2) :=
    (((EuclideanSpace.proj (2 : Fin 4)).continuous.pow 2).add
      ((EuclideanSpace.proj (3 : Fin 4)).continuous.pow 2))
  exact (isOpen_lt continuous_const hr).inter
    ((isOpen_lt hr continuous_const).inter (isOpen_lt h23 continuous_const))

/-- `taubMisnerSet4` packaged as `TopologicalSpace.Opens Vec4`. -/
def taubMisnerOpens4 : TopologicalSpace.Opens Vec4 :=
  ⟨taubMisnerSet4, isOpen_taubMisnerSet4⟩

/-- Reference horizon point `(10, 0, 0, 0) ∈ taubMisnerSet4` (`V = 0`). -/
def taubMisnerHorizonPt4 : Vec4 :=
  mkVec4 10 0 0 0

lemma taubMisnerHorizonPt4_mem : taubMisnerHorizonPt4 ∈ taubMisnerSet4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [taubMisnerHorizonPt4, tmRhoSq4_eq] <;> norm_num

instance : Nonempty taubMisnerOpens4 :=
  ⟨⟨taubMisnerHorizonPt4, taubMisnerHorizonPt4_mem⟩⟩

lemma tmRho4_bounds_of_mem {X : Vec4} (hX : X ∈ taubMisnerSet4) :
    (9 : ℝ) < tmRho4 X ∧ tmRho4 X < 11 := by
  have hnn : 0 ≤ tmRhoSq4 X := le_trans (by norm_num) hX.1.le
  constructor
  · calc (9 : ℝ) = Real.sqrt 81 := by rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < Real.sqrt (tmRhoSq4 X) := Real.sqrt_lt_sqrt (by norm_num) hX.1
  · calc Real.sqrt (tmRhoSq4 X) < Real.sqrt 121 := Real.sqrt_lt_sqrt hnn hX.2.1
      _ = 11 := by rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma tmV4_bounds_of_mem {X : Vec4} (hX : X ∈ taubMisnerSet4) :
    (-1 : ℝ) < tmV4 X ∧ tmV4 X < 1 := by
  have hb := tmRho4_bounds_of_mem hX
  unfold tmV4
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

instance taubMisnerOpens4_connectedSpace : ConnectedSpace taubMisnerOpens4 := by
  let D : Set (ℝ × ℝ × (ℝ × ℝ)) :=
    Ioo (9 : ℝ) 11 ×ˢ Icc (0 : ℝ) (2 * Real.pi) ×ˢ
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < (1 / 16 : ℝ)}
  have hconv_disc : Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < (1 / 16 : ℝ)} := by
    intro p hp q hq a b ha hb hab
    change (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2 < 1 / 16
    have hdiff : a * (p.1 ^ 2 + p.2 ^ 2) + b * (q.1 ^ 2 + q.2 ^ 2) -
        ((a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2) =
        a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq; ring
    have hnn : 0 ≤ a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by positivity
    have hlt : a * (p.1 ^ 2 + p.2 ^ 2) + b * (q.1 ^ 2 + q.2 ^ 2) < (a + b) * (1 / 16 : ℝ) := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hq
      · have h1 : a * (p.1 ^ 2 + p.2 ^ 2) < a * (1 / 16 : ℝ) :=
          mul_lt_mul_of_pos_left hp ha_pos
        have h2 : b * (q.1 ^ 2 + q.2 ^ 2) ≤ b * (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_left (le_of_lt hq) hb
        linarith
    rw [hab, one_mul] at hlt
    linarith
  have hD_conn : IsConnected D :=
    (isConnected_Ioo (by norm_num)).prod
      ((isConnected_Icc Real.two_pi_pos.le).prod
        (hconv_disc.isConnected ⟨(0, 0), by simp⟩))
  let F : ℝ × ℝ × (ℝ × ℝ) → Vec4 := fun u =>
    mkVec4 (u.1 * Real.cos u.2.1) (u.1 * Real.sin u.2.1) u.2.2.1 u.2.2.2
  have hF_cont : Continuous F := by
    unfold F mkVec4
    have h0 : Continuous (fun u : ℝ × ℝ × (ℝ × ℝ) => u.1 * Real.cos u.2.1) :=
      continuous_fst.mul (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))
    have h1 : Continuous (fun u : ℝ × ℝ × (ℝ × ℝ) => u.1 * Real.sin u.2.1) :=
      continuous_fst.mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))
    have h2 : Continuous (fun u : ℝ × ℝ × (ℝ × ℝ) => u.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have h3 : Continuous (fun u : ℝ × ℝ × (ℝ × ℝ) => u.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    exact (((h0.smul continuous_const).add (h1.smul continuous_const)).add
      (h2.smul continuous_const)).add (h3.smul continuous_const)
  have hF_eq : F '' D = taubMisnerSet4 := by
    ext X
    constructor
    · rintro ⟨⟨R, θ, x, y⟩, ⟨hR, _, hxy⟩, rfl⟩
      have hrho : tmRhoSq4 (mkVec4 (R * Real.cos θ) (R * Real.sin θ) x y) = R ^ 2 := by
        rw [tmRhoSq4_eq]; simp
        calc (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2
            = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hR1 : 9 < R := hR.1
      have hR2 : R < 11 := hR.2
      refine ⟨?_, ?_, ?_⟩
      · rw [hrho]; nlinarith
      · rw [hrho]; nlinarith
      · simpa [F] using hxy
    · intro hX
      have hR_bd := tmRho4_bounds_of_mem hX
      obtain ⟨θ, hθ, hcos, hsin⟩ := exists_polar_angle_in_window (X 0) (X 1) 0
      rw [zero_add] at hθ
      have hR_eq : Real.sqrt ((X 0) ^ 2 + (X 1) ^ 2) = tmRho4 X := by
        unfold tmRho4 torusRho3; rw [← tmRhoSq4_eq]; rfl
      rw [hR_eq] at hcos hsin
      refine ⟨(tmRho4 X, θ, (X 2, X 3)), ⟨hR_bd, hθ, hX.2.2⟩, ?_⟩
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [F, hcos, hsin]
  have hconn : IsConnected (taubMisnerOpens4 : Set Vec4) := by
    change IsConnected taubMisnerSet4
    rw [← hF_eq]
    exact hD_conn.image F hF_cont.continuousOn
  exact isConnected_iff_connectedSpace.mp hconn

/-- Coframe 1-forms `dV`, `dψ = 5 dθ`, `dX₂`, `dX₃` on the Taub–Misner collar. -/
def tmDV4 (X : Vec4) : Vec4 →L[ℝ] ℝ :=
  (dX3 (tmPlaneProj3 X)).comp tmPlaneProj3

def tmDPsi4 (X : Vec4) : Vec4 →L[ℝ] ℝ :=
  (dZ3 (tmPlaneProj3 X)).comp tmPlaneProj3

def tmDX2 : Vec4 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)

def tmDX3 : Vec4 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)

lemma tmDV4_apply (X u : Vec4) :
    tmDV4 X u = (X 0 * u 0 + X 1 * u 1) / tmRho4 X := by
  simp [tmDV4, dX3_apply, tmRho4]

lemma tmDPsi4_apply (X u : Vec4) :
    tmDPsi4 X u = 5 * (-X 1 * u 0 + X 0 * u 1) / tmRhoSq4 X := by
  simp [tmDPsi4, dZ3_apply, tmRhoSq4]

lemma tmDV4_sq_add_scaled_tmDPsi4_sq {X : Vec4} (hX : 0 < tmRhoSq4 X) (u : Vec4) :
    (tmDV4 X u) ^ 2 + (tmRhoSq4 X / 25) * (tmDPsi4 X u) ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  have h := dX3_sq_add_dY3_sq_add_scaled_dZ3_sq hX (tmPlaneProj3 u)
  have hy0 : dY3 (tmPlaneProj3 u) = 0 := by simp [dY3_apply]
  simp only [tmDV4, tmDPsi4, ContinuousLinearMap.comp_apply, tmRhoSq4] at *
  rw [hy0] at h
  simp at h
  linarith

/-- Dual frame vector fields `∂_V` and `∂_ψ` on `{tmRhoSq4 X > 0}`. -/
def tmVecV4 (X : Vec4) : Vec4 :=
  mkVec4 (X 0 / tmRho4 X) (X 1 / tmRho4 X) 0 0

def tmVecPsi4 (X : Vec4) : Vec4 :=
  mkVec4 (-X 1 / 5) (X 0 / 5) 0 0

lemma tmDV4_tmVecV4 {X : Vec4} (hX : 0 < tmRhoSq4 X) : tmDV4 X (tmVecV4 X) = 1 := by
  have hrho_pos : 0 < tmRho4 X := Real.sqrt_pos.mpr hX
  have hrho_sq : (tmRho4 X) ^ 2 = tmRhoSq4 X := Real.sq_sqrt hX.le
  rw [tmDV4_apply]
  simp only [tmVecV4, mkVec4_zero, mkVec4_one]
  have h1 : X 0 * (X 0 / tmRho4 X) + X 1 * (X 1 / tmRho4 X) = tmRhoSq4 X / tmRho4 X := by
    rw [tmRhoSq4_eq]; ring
  rw [h1, ← hrho_sq]
  have hne : tmRho4 X ≠ 0 := ne_of_gt hrho_pos
  field_simp

lemma tmDPsi4_tmVecV4 (X : Vec4) : tmDPsi4 X (tmVecV4 X) = 0 := by
  rw [tmDPsi4_apply]; simp only [tmVecV4, mkVec4_zero, mkVec4_one]; ring

lemma tmDV4_tmVecPsi4 (X : Vec4) : tmDV4 X (tmVecPsi4 X) = 0 := by
  rw [tmDV4_apply]; simp only [tmVecPsi4, mkVec4_zero, mkVec4_one]; ring

lemma tmDPsi4_tmVecPsi4 {X : Vec4} (hX : 0 < tmRhoSq4 X) : tmDPsi4 X (tmVecPsi4 X) = 1 := by
  rw [tmDPsi4_apply]; simp only [tmVecPsi4, mkVec4_zero, mkVec4_one]
  have h1 : 5 * (-X 1 * (-X 1 / 5) + X 0 * (X 0 / 5)) = tmRhoSq4 X := by
    rw [tmRhoSq4_eq]; ring
  rw [h1, div_self (ne_of_gt hX)]

/-- Taub–Misner bilinear form `-(1/2)(dV ⊗ dψ + dψ ⊗ dV) - V dψ ⊗ dψ + dX₂² + dX₃²` on `Vec4`. -/
def taubMisnerBilin4 (X : Vec4) : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ :=
  -(1 / 2 : ℝ) • ((tmDV4 X).smulRight (tmDPsi4 X) + (tmDPsi4 X).smulRight (tmDV4 X)) -
    (tmV4 X) • ((tmDPsi4 X).smulRight (tmDPsi4 X)) +
    tmDX2.smulRight tmDX2 + tmDX3.smulRight tmDX3

lemma taubMisnerBilin4_apply (X u v : Vec4) :
    taubMisnerBilin4 X u v =
      -(1 / 2 : ℝ) * (tmDV4 X u * tmDPsi4 X v + tmDPsi4 X u * tmDV4 X v) -
      tmV4 X * (tmDPsi4 X u * tmDPsi4 X v) + u 2 * v 2 + u 3 * v 3 := by
  simp [taubMisnerBilin4, tmDX2, tmDX3, EuclideanSpace.proj]
  ring

lemma contDiffOn_taubMisnerBilin4 :
    ContDiffOn ℝ ∞ taubMisnerBilin4 taubMisnerSet4 := by
  intro X hX
  have hrhoSq_pos : 0 < tmRhoSq4 X := lt_trans (by norm_num) hX.1
  have hrho_pos : 0 < tmRho4 X := Real.sqrt_pos.mpr hrhoSq_pos
  have hrhoSq_cd : ContDiff ℝ ∞ tmRhoSq4 := by
    have hfn : tmRhoSq4 = fun Z : Vec4 => (Z 0) ^ 2 + (Z 1) ^ 2 := funext tmRhoSq4_eq
    rw [hfn]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2))
  have hrho_cd : ContDiffAt ℝ ∞ tmRho4 X :=
    contDiffAt_sqrt_of_pos hrhoSq_cd.contDiffAt hrhoSq_pos
  have hV_cd : ContDiffAt ℝ ∞ tmV4 X := hrho_cd.sub contDiffAt_const
  have hdV_cd : ContDiffAt ℝ ∞ tmDV4 X := by
    have hfn : tmDV4 = fun Z : Vec4 =>
        (Z 0 / tmRho4 Z) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) +
        (Z 1 / tmRho4 Z) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) := by
      funext Z; ext u; simp [tmDV4_apply, EuclideanSpace.proj]; ring
    rw [hfn]
    have hc0 : ContDiffAt ℝ ∞ (fun Z : Vec4 => Z 0 / tmRho4 Z) X :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt).div hrho_cd (ne_of_gt hrho_pos)
    have hc1 : ContDiffAt ℝ ∞ (fun Z : Vec4 => Z 1 / tmRho4 Z) X :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt).div hrho_cd (ne_of_gt hrho_pos)
    exact (hc0.smul contDiffAt_const).add (hc1.smul contDiffAt_const)
  have hdPsi_cd : ContDiffAt ℝ ∞ tmDPsi4 X := by
    have hfn : tmDPsi4 = fun Z : Vec4 =>
        (-5 * Z 1 / tmRhoSq4 Z) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) +
        (5 * Z 0 / tmRhoSq4 Z) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) := by
      funext Z; ext u; simp [tmDPsi4_apply, EuclideanSpace.proj]; ring
    rw [hfn]
    have hc0 : ContDiffAt ℝ ∞ (fun Z : Vec4 => -5 * Z 1 / tmRhoSq4 Z) X :=
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).contDiffAt).div
        hrhoSq_cd.contDiffAt (ne_of_gt hrhoSq_pos)
    have hc1 : ContDiffAt ℝ ∞ (fun Z : Vec4 => 5 * Z 0 / tmRhoSq4 Z) X :=
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).contDiffAt).div
        hrhoSq_cd.contDiffAt (ne_of_gt hrhoSq_pos)
    exact (hc0.smul contDiffAt_const).add (hc1.smul contDiffAt_const)
  let smulR : (Vec4 →L[ℝ] ℝ) × (Vec4 →L[ℝ] ℝ) → (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) :=
    fun p => p.1.smulRight p.2
  have hbilin_map : IsBoundedBilinearMap ℝ smulR :=
    (ContinuousLinearMap.smulRightL ℝ Vec4 (Vec4 →L[ℝ] ℝ)).isBoundedBilinearMap
  have hbilin (A B : Vec4 → Vec4 →L[ℝ] ℝ)
      (hA : ContDiffAt ℝ ∞ A X) (hB : ContDiffAt ℝ ∞ B X) :
      ContDiffAt ℝ ∞ (fun Z : Vec4 => (A Z).smulRight (B Z)) X :=
    hbilin_map.contDiff.contDiffAt.comp X (hA.prodMk hB)
  unfold taubMisnerBilin4
  exact (((((hbilin tmDV4 tmDPsi4 hdV_cd hdPsi_cd).add
      (hbilin tmDPsi4 tmDV4 hdPsi_cd hdV_cd)).const_smul (-(1 / 2 : ℝ))).sub
    (hV_cd.smul (hbilin tmDPsi4 tmDPsi4 hdPsi_cd hdPsi_cd))).add
    contDiffAt_const |>.add contDiffAt_const).contDiffWithinAt

/-- Smooth index-one Lorentzian metric on `taubMisnerOpens4`. -/
def taubMisnerMetric4 : LorentzianMetric I₄ taubMisnerOpens4 where
  form p := taubMisnerBilin4 p.1
  smooth_form := bilinearSection_smooth_of_contDiffOn_opens4
    taubMisnerOpens4 taubMisnerBilin4 contDiffOn_taubMisnerBilin4
  symmetric p u v := by
    change taubMisnerBilin4 p.1 u v = taubMisnerBilin4 p.1 v u
    rw [taubMisnerBilin4_apply, taubMisnerBilin4_apply]
    ring
  nondegenerate := by
    intro p (u₁ : Vec4) (u₂ : Vec4) h
    have hdiff : ∀ z : Vec4, taubMisnerBilin4 p.1 (u₁ - u₂) z = 0 := fun z => by
      have := congrArg (fun L : Vec4 →L[ℝ] ℝ => L z) h
      change taubMisnerBilin4 p.1 u₁ z = taubMisnerBilin4 p.1 u₂ z at this
      rw [map_sub, sub_apply, sub_eq_zero]
      exact this
    let w : Vec4 := u₁ - u₂
    have hrhoSq_pos : 0 < tmRhoSq4 p.1 := lt_trans (by norm_num) p.2.1
    have h1 : taubMisnerBilin4 p.1 w (tmVecV4 p.1) = 0 := hdiff (tmVecV4 p.1)
    have h2 : taubMisnerBilin4 p.1 w (tmVecPsi4 p.1) = 0 := hdiff (tmVecPsi4 p.1)
    have h3 : taubMisnerBilin4 p.1 w (basisVec4 2) = 0 := hdiff (basisVec4 2)
    have h4 : taubMisnerBilin4 p.1 w (basisVec4 3) = 0 := hdiff (basisVec4 3)
    rw [taubMisnerBilin4_apply, tmDV4_tmVecV4 hrhoSq_pos, tmDPsi4_tmVecV4] at h1
    simp only [tmVecV4, mkVec4_two, mkVec4_three] at h1
    have hdPsi0 : tmDPsi4 p.1 w = 0 := by linarith
    rw [taubMisnerBilin4_apply, tmDV4_tmVecPsi4, tmDPsi4_tmVecPsi4 hrhoSq_pos, hdPsi0] at h2
    simp only [tmVecPsi4, mkVec4_two, mkVec4_three] at h2
    have hdV0 : tmDV4 p.1 w = 0 := by linarith
    rw [taubMisnerBilin4_apply] at h3 h4
    have hb2_0 : tmDV4 p.1 (basisVec4 2) = 0 := by simp [tmDV4_apply, basisVec4]
    have hb2_1 : tmDPsi4 p.1 (basisVec4 2) = 0 := by simp [tmDPsi4_apply, basisVec4]
    have hb3_0 : tmDV4 p.1 (basisVec4 3) = 0 := by simp [tmDV4_apply, basisVec4]
    have hb3_1 : tmDPsi4 p.1 (basisVec4 3) = 0 := by simp [tmDPsi4_apply, basisVec4]
    rw [hb2_0, hb2_1] at h3
    rw [hb3_0, hb3_1] at h4
    have hb22 : (basisVec4 2) 2 = 1 := by simp [basisVec4]
    have hb23 : (basisVec4 2) 3 = 0 := by simp [basisVec4]
    have hb32 : (basisVec4 3) 2 = 0 := by simp [basisVec4]
    have hb33 : (basisVec4 3) 3 = 1 := by simp [basisVec4]
    rw [hb22, hb23] at h3
    rw [hb32, hb33] at h4
    have hw2 : w 2 = 0 := by linarith
    have hw3 : w 3 = 0 := by linarith
    have horth := tmDV4_sq_add_scaled_tmDPsi4_sq hrhoSq_pos w
    rw [hdV0, hdPsi0] at horth
    have hsum_w : (w 0) ^ 2 + (w 1) ^ 2 = 0 := by linarith
    have hw0 : w 0 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w 1)]) (sq_nonneg (w 0)))
    have hw1 : w 1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w 0)]) (sq_nonneg (w 1)))
    have hw_zero : w = 0 := by
      refine PiLp.ext fun i => ?_
      fin_cases i
      · exact hw0
      · exact hw1
      · exact hw2
      · exact hw3
    exact sub_eq_zero.mp hw_zero
  index_one p := by
    have hrhoSq_pos : 0 < tmRhoSq4 p.1 := lt_trans (by norm_num) p.2.1
    let T₀ : Vec4 := (1 - tmV4 p.1) • tmVecV4 p.1 + tmVecPsi4 p.1
    have hdV_T : tmDV4 p.1 T₀ = 1 - tmV4 p.1 := by
      simp [T₀, tmDV4_tmVecV4 hrhoSq_pos, tmDV4_tmVecPsi4]
    have hdPsi_T : tmDPsi4 p.1 T₀ = 1 := by
      simp [T₀, tmDPsi4_tmVecV4, tmDPsi4_tmVecPsi4 hrhoSq_pos]
    have hT2 : T₀ 2 = 0 := by simp [T₀, tmVecV4, tmVecPsi4]
    have hT3 : T₀ 3 = 0 := by simp [T₀, tmVecV4, tmVecPsi4]
    refine ⟨T₀, ?_, fun (u : Vec4) htu hu_ne => ?_⟩
    · change taubMisnerBilin4 p.1 T₀ T₀ = -1
      rw [taubMisnerBilin4_apply, hdV_T, hdPsi_T, hT2, hT3]
      ring
    · change taubMisnerBilin4 p.1 T₀ u = 0 at htu
      rw [taubMisnerBilin4_apply, hdV_T, hdPsi_T, hT2, hT3] at htu
      have hα : tmDV4 p.1 u = -(1 + tmV4 p.1) * tmDPsi4 p.1 u := by linarith
      change 0 < taubMisnerBilin4 p.1 u u
      rw [taubMisnerBilin4_apply, hα]
      have hquad : -(1 / 2 : ℝ) * (-(1 + tmV4 p.1) * tmDPsi4 p.1 u * tmDPsi4 p.1 u +
            tmDPsi4 p.1 u * (-(1 + tmV4 p.1) * tmDPsi4 p.1 u)) -
          tmV4 p.1 * (tmDPsi4 p.1 u * tmDPsi4 p.1 u) + u 2 * u 2 + u 3 * u 3 =
          (tmDPsi4 p.1 u) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by ring
      rw [hquad]
      by_contra hle
      have h0 : (tmDPsi4 p.1 u) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 ≤ 0 := not_lt.mp hle
      have hnn_b := sq_nonneg (tmDPsi4 p.1 u)
      have hnn_2 := sq_nonneg (u 2)
      have hnn_3 := sq_nonneg (u 3)
      have hb0 : tmDPsi4 p.1 u = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith) hnn_b)
      have hu2 : u 2 = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith) hnn_2)
      have hu3 : u 3 = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith) hnn_3)
      have ha0 : tmDV4 p.1 u = 0 := by rw [hα, hb0, mul_zero]
      have horth := tmDV4_sq_add_scaled_tmDPsi4_sq hrhoSq_pos u
      rw [ha0, hb0] at horth
      have hsum_u : (u 0) ^ 2 + (u 1) ^ 2 = 0 := by linarith
      have hu0 : u 0 = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (u 1)]) (sq_nonneg (u 0)))
      have hu1 : u 1 = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (u 0)]) (sq_nonneg (u 1)))
      apply hu_ne
      refine PiLp.ext fun i => ?_
      fin_cases i
      · exact hu0
      · exact hu1
      · exact hu2
      · exact hu3

/-- Local null-Minkowski coordinate map `(X₀, X₁, X₂, X₃) ↦ (e^{-5φ}, -V e^{5φ}, X₂, X₃)`
defined smoothly across all `V ∈ (-1, 1)` on the Taub–Misner collar. -/
def tmNullFwd (c₀ s₀ : ℝ) (X : Vec4) : Vec4 :=
  let z := 5 * rotPhi c₀ s₀ (tmPlaneProj3 X)
  mkVec4 (Real.exp (-z)) (-(tmV4 X) * Real.exp z) (X 2) (X 3)

def tmNullInv (c₀ s₀ : ℝ) (Z : Vec4) : Vec4 :=
  let φ := -(1 / 5 : ℝ) * Real.log (Z 0)
  let R := 10 - (Z 0) * (Z 1)
  mkVec4 (R * (c₀ * Real.cos φ - s₀ * Real.sin φ))
    (R * (s₀ * Real.cos φ + c₀ * Real.sin φ)) (Z 2) (Z 3)

def tmNullSrc (c₀ s₀ : ℝ) : Set Vec4 :=
  {X : Vec4 | X ∈ taubMisnerSet4 ∧ 0 < rotXi c₀ s₀ (tmPlaneProj3 X)}

lemma isOpen_tmNullSrc (c₀ s₀ : ℝ) : IsOpen (tmNullSrc c₀ s₀) := by
  have hxi : Continuous (fun X : Vec4 => rotXi c₀ s₀ (tmPlaneProj3 X)) :=
    ((continuous_const.mul (EuclideanSpace.proj (0 : Fin 3)).continuous).add
     (continuous_const.mul (EuclideanSpace.proj (1 : Fin 3)).continuous)).comp tmPlaneProj3.continuous
  exact isOpen_taubMisnerSet4.inter (isOpen_lt continuous_const hxi)

def tmNullTgt (c₀ s₀ : ℝ) : Set Vec4 :=
  {Z : Vec4 | 0 < Z 0 ∧
    |-(1 / 5 : ℝ) * Real.log (Z 0)| < Real.pi / 2 ∧
    0 < 10 - Z 0 * Z 1 ∧
    tmNullInv c₀ s₀ Z ∈ taubMisnerSet4}

lemma contDiffOn_tmNullInv_pos (c₀ s₀ : ℝ) :
    ContDiffOn ℝ ∞ (tmNullInv c₀ s₀) {Z : Vec4 | 0 < Z 0} := by
  intro Z hZ
  have h0_pos : 0 < Z 0 := hZ
  have hφ : ContDiffAt ℝ ∞ (fun W : Vec4 => -(1 / 5 : ℝ) * Real.log (W 0)) Z :=
    contDiffAt_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt).log (ne_of_gt h0_pos))
  have hR : ContDiff ℝ ∞ (fun W : Vec4 => 10 - W 0 * W 1) :=
    contDiff_const.sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.mul
       (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)
  have hcos : ContDiffAt ℝ ∞ (fun W : Vec4 => Real.cos (-(1 / 5 : ℝ) * Real.log (W 0))) Z :=
    Real.contDiff_cos.contDiffAt.comp Z hφ
  have hsin : ContDiffAt ℝ ∞ (fun W : Vec4 => Real.sin (-(1 / 5 : ℝ) * Real.log (W 0))) Z :=
    Real.contDiff_sin.contDiffAt.comp Z hφ
  have hf0 : ContDiffAt ℝ ∞
      (fun W : Vec4 => (10 - W 0 * W 1) *
        (c₀ * Real.cos (-(1 / 5 : ℝ) * Real.log (W 0)) -
         s₀ * Real.sin (-(1 / 5 : ℝ) * Real.log (W 0)))) Z :=
    hR.contDiffAt.mul ((contDiffAt_const.mul hcos).sub (contDiffAt_const.mul hsin))
  have hf1 : ContDiffAt ℝ ∞
      (fun W : Vec4 => (10 - W 0 * W 1) *
        (s₀ * Real.cos (-(1 / 5 : ℝ) * Real.log (W 0)) +
         c₀ * Real.sin (-(1 / 5 : ℝ) * Real.log (W 0)))) Z :=
    hR.contDiffAt.mul ((contDiffAt_const.mul hcos).add (contDiffAt_const.mul hsin))
  unfold tmNullInv mkVec4
  exact (((hf0.smul contDiffAt_const).add (hf1.smul contDiffAt_const)).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffAt).smul contDiffAt_const) |>.add
    (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt).smul contDiffAt_const)).contDiffWithinAt

lemma isOpen_tmNullTgt (c₀ s₀ : ℝ) : IsOpen (tmNullTgt c₀ s₀) := by
  let U₀ : Set Vec4 := {Z : Vec4 | 0 < Z 0}
  have oU₀ : IsOpen U₀ := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 4)).continuous
  have hcont_phi : ContinuousOn (fun Z : Vec4 => |-(1 / 5 : ℝ) * Real.log (Z 0)|) U₀ :=
    (continuousOn_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousOn).log
        fun _ hZ => ne_of_gt hZ)).abs
  have hcont_inv : ContinuousOn (tmNullInv c₀ s₀) U₀ :=
    (contDiffOn_tmNullInv_pos c₀ s₀).continuousOn
  have o1 : IsOpen (U₀ ∩ {Z : Vec4 | |-(1 / 5 : ℝ) * Real.log (Z 0)| < Real.pi / 2}) :=
    hcont_phi.isOpen_inter_preimage oU₀ (isOpen_lt continuous_id continuous_const)
  have oR : IsOpen {Z : Vec4 | 0 < 10 - Z 0 * Z 1} :=
    isOpen_lt continuous_const
      (continuous_const.sub
        ((EuclideanSpace.proj (0 : Fin 4)).continuous.mul
         (EuclideanSpace.proj (1 : Fin 4)).continuous))
  have o2 : IsOpen (U₀ ∩ tmNullInv c₀ s₀ ⁻¹' taubMisnerSet4) :=
    hcont_inv.isOpen_inter_preimage oU₀ isOpen_taubMisnerSet4
  have heq : tmNullTgt c₀ s₀ =
      (U₀ ∩ {Z : Vec4 | |-(1 / 5 : ℝ) * Real.log (Z 0)| < Real.pi / 2}) ∩
      ({Z : Vec4 | 0 < 10 - Z 0 * Z 1} ∩ (U₀ ∩ tmNullInv c₀ s₀ ⁻¹' taubMisnerSet4)) := by
    ext Z
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h1, h4⟩,
      fun ⟨⟨h1, h2⟩, h3, _, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  rw [heq]; exact o1.inter (oR.inter o2)

lemma hasFDerivAt_tmNullFwd {c₀ s₀ : ℝ} (hcs : c₀ ^ 2 + s₀ ^ 2 = 1)
    {X : Vec4} (hX : X ∈ tmNullSrc c₀ s₀) :
    let z := 5 * rotPhi c₀ s₀ (tmPlaneProj3 X)
    let Lu : Vec4 →L[ℝ] ℝ := (-Real.exp (-z)) • tmDPsi4 X
    let Lv : Vec4 →L[ℝ] ℝ := (-Real.exp z) • tmDV4 X + (-(tmV4 X) * Real.exp z) • tmDPsi4 X
    HasFDerivAt (tmNullFwd c₀ s₀)
      (Lu.smulRight (basisVec4 0) + Lv.smulRight (basisVec4 1) +
       tmDX2.smulRight (basisVec4 2) + tmDX3.smulRight (basisVec4 3)) X := by
  intro z Lu Lv
  have hrhoSq_pos : 0 < torusRhoSq3 (tmPlaneProj3 X) :=
    lt_trans (by norm_num) hX.1.1
  have hd_V : HasFDerivAt tmV4 (tmDV4 X) X :=
    ((hasFDerivAt_torusRho3 hrhoSq_pos).comp X tmPlaneProj3.hasFDerivAt).sub_const 10
  have hd_z : HasFDerivAt (fun W : Vec4 => 5 * rotPhi c₀ s₀ (tmPlaneProj3 W)) (tmDPsi4 X) X := by
    refine (((hasFDerivAt_rotPhi hcs hX.2).comp X tmPlaneProj3.hasFDerivAt).const_mul 5).congr_fderiv ?_
    ext a; simp [tmDPsi4]
  have hd_u : HasFDerivAt
      (fun W : Vec4 => Real.exp (-(5 * rotPhi c₀ s₀ (tmPlaneProj3 W)))) Lu X := by
    refine ((Real.hasDerivAt_exp (-z)).comp_hasFDerivAt X hd_z.neg).congr_fderiv ?_
    ext a; simp [Lu, z]
  have hd_v : HasFDerivAt
      (fun W : Vec4 => -(tmV4 W) * Real.exp (5 * rotPhi c₀ s₀ (tmPlaneProj3 W))) Lv X := by
    have hexp := (Real.hasDerivAt_exp z).comp_hasFDerivAt X hd_z
    refine (hd_V.neg.mul hexp).congr_fderiv ?_
    ext a; simp [Lv, z]; ring
  exact hasFDerivAt_mkVec4 hd_u hd_v tmDX2.hasFDerivAt tmDX3.hasFDerivAt

lemma contDiffOn_tmNullFwd (c₀ s₀ : ℝ) :
    ContDiffOn ℝ ∞ (tmNullFwd c₀ s₀) (tmNullSrc c₀ s₀) := by
  intro X hX
  have hrhoSq_pos : 0 < tmRhoSq4 X := lt_trans (by norm_num) hX.1.1
  have hxi_pos : 0 < rotXi c₀ s₀ (tmPlaneProj3 X) := hX.2
  have hrhoSq_cd : ContDiff ℝ ∞ tmRhoSq4 := by
    have hfn : tmRhoSq4 = fun Z : Vec4 => (Z 0) ^ 2 + (Z 1) ^ 2 := funext tmRhoSq4_eq
    rw [hfn]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2))
  have hV_cd : ContDiffAt ℝ ∞ tmV4 X :=
    (contDiffAt_sqrt_of_pos hrhoSq_cd.contDiffAt hrhoSq_pos).sub contDiffAt_const
  have hxi_cd : ContDiff ℝ ∞ (fun W : Vec4 => rotXi c₀ s₀ (tmPlaneProj3 W)) :=
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
     (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).comp tmPlaneProj3.contDiff
  have heta_cd : ContDiff ℝ ∞ (fun W : Vec4 => rotEta c₀ s₀ (tmPlaneProj3 W)) :=
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
     (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).comp tmPlaneProj3.contDiff
  have hz_cd : ContDiffAt ℝ ∞ (fun W : Vec4 => 5 * rotPhi c₀ s₀ (tmPlaneProj3 W)) X :=
    contDiffAt_const.mul
      (Real.contDiff_arctan.contDiffAt.comp X
        (heta_cd.contDiffAt.div hxi_cd.contDiffAt (ne_of_gt hxi_pos)))
  have hu_cd : ContDiffAt ℝ ∞
      (fun W : Vec4 => Real.exp (-(5 * rotPhi c₀ s₀ (tmPlaneProj3 W)))) X :=
    Real.contDiff_exp.contDiffAt.comp X hz_cd.neg
  have hv_cd : ContDiffAt ℝ ∞
      (fun W : Vec4 => -(tmV4 W) * Real.exp (5 * rotPhi c₀ s₀ (tmPlaneProj3 W))) X :=
    hV_cd.neg.mul (Real.contDiff_exp.contDiffAt.comp X hz_cd)
  unfold tmNullFwd mkVec4
  exact (((hu_cd.smul contDiffAt_const).add (hv_cd.smul contDiffAt_const)).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffAt).smul contDiffAt_const) |>.add
    (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt).smul contDiffAt_const)).contDiffWithinAt

lemma tmNullInv_comp_fwd {c₀ s₀ : ℝ} (hcs : c₀ ^ 2 + s₀ ^ 2 = 1)
    {X : Vec4} (hX : X ∈ tmNullSrc c₀ s₀) :
    tmNullInv c₀ s₀ (tmNullFwd c₀ s₀ X) = X := by
  let w := tmPlaneProj3 X
  let φ := rotPhi c₀ s₀ w
  let z := 5 * φ
  have hxi_pos : 0 < rotXi c₀ s₀ w := hX.2
  have hrho_sq_pos : 0 < torusRhoSq3 w := lt_trans (by norm_num) hX.1.1
  have hrho_pos : 0 < torusRho3 w := Real.sqrt_pos.mpr hrho_sq_pos
  have hF0 : (tmNullFwd c₀ s₀ X) 0 = Real.exp (-z) := by simp [tmNullFwd, w, φ, z]
  have hF1 : (tmNullFwd c₀ s₀ X) 1 = -(tmV4 X) * Real.exp z := by simp [tmNullFwd, w, φ, z]
  have hF2 : (tmNullFwd c₀ s₀ X) 2 = X 2 := by simp [tmNullFwd]
  have hF3 : (tmNullFwd c₀ s₀ X) 3 = X 3 := by simp [tmNullFwd]
  have hphi_rec : -(1 / 5 : ℝ) * Real.log ((tmNullFwd c₀ s₀ X) 0) = φ := by
    rw [hF0, Real.log_exp]; dsimp only [z]; ring
  have hR_rec : 10 - (tmNullFwd c₀ s₀ X) 0 * (tmNullFwd c₀ s₀ X) 1 = torusRho3 w := by
    rw [hF0, hF1]
    have hexp : Real.exp (-z) * Real.exp z = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    unfold tmV4 tmRho4
    dsimp only [w]
    nlinarith [hexp]
  have hrad_eq : Real.sqrt (1 + (rotEta c₀ s₀ w / rotXi c₀ s₀ w) ^ 2) =
      torusRho3 w / rotXi c₀ s₀ w := by
    have hxi_ne : rotXi c₀ s₀ w ≠ 0 := ne_of_gt hxi_pos
    have h1 : 1 + (rotEta c₀ s₀ w / rotXi c₀ s₀ w) ^ 2 =
        torusRhoSq3 w / (rotXi c₀ s₀ w) ^ 2 := by
      rw [← rotXi_sq_add_rotEta_sq hcs w]; field_simp
    rw [h1, Real.sqrt_div hrho_sq_pos.le, Real.sqrt_sq hxi_pos.le]
    rfl
  have hxi_rec : torusRho3 w * Real.cos φ = rotXi c₀ s₀ w := by
    dsimp only [φ, rotPhi]
    rw [Real.cos_arctan, hrad_eq]
    have hxi_ne : rotXi c₀ s₀ w ≠ 0 := ne_of_gt hxi_pos
    have hrho_ne : torusRho3 w ≠ 0 := ne_of_gt hrho_pos
    field_simp
  have heta_rec : torusRho3 w * Real.sin φ = rotEta c₀ s₀ w := by
    dsimp only [φ, rotPhi]
    rw [Real.sin_arctan, hrad_eq]
    have hxi_ne : rotXi c₀ s₀ w ≠ 0 := ne_of_gt hxi_pos
    have hrho_ne : torusRho3 w ≠ 0 := ne_of_gt hrho_pos
    field_simp
  have h0_rec : torusRho3 w * (c₀ * Real.cos φ - s₀ * Real.sin φ) = X 0 := by
    calc torusRho3 w * (c₀ * Real.cos φ - s₀ * Real.sin φ)
        = c₀ * (torusRho3 w * Real.cos φ) - s₀ * (torusRho3 w * Real.sin φ) := by ring
      _ = c₀ * rotXi c₀ s₀ w - s₀ * rotEta c₀ s₀ w := by rw [hxi_rec, heta_rec]
      _ = (c₀ ^ 2 + s₀ ^ 2) * (w 0) := by unfold rotXi rotEta; ring
      _ = X 0 := by rw [hcs, one_mul]; simp [w]
  have h1_rec : torusRho3 w * (s₀ * Real.cos φ + c₀ * Real.sin φ) = X 1 := by
    calc torusRho3 w * (s₀ * Real.cos φ + c₀ * Real.sin φ)
        = s₀ * (torusRho3 w * Real.cos φ) + c₀ * (torusRho3 w * Real.sin φ) := by ring
      _ = s₀ * rotXi c₀ s₀ w + c₀ * rotEta c₀ s₀ w := by rw [hxi_rec, heta_rec]
      _ = (c₀ ^ 2 + s₀ ^ 2) * (w 1) := by unfold rotXi rotEta; ring
      _ = X 1 := by rw [hcs, one_mul]; simp [w]
  unfold tmNullInv
  dsimp only
  rw [hphi_rec, hR_rec, h0_rec, h1_rec, hF2, hF3]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp

lemma tmNullFwd_comp_inv {c₀ s₀ : ℝ} (hcs : c₀ ^ 2 + s₀ ^ 2 = 1)
    {Z : Vec4} (hZ : Z ∈ tmNullTgt c₀ s₀) :
    tmNullFwd c₀ s₀ (tmNullInv c₀ s₀ Z) = Z := by
  obtain ⟨h0, hphi_abs, hR_pos, _⟩ := hZ
  let φ := -(1 / 5 : ℝ) * Real.log (Z 0)
  let R := 10 - Z 0 * Z 1
  let ξ := R * Real.cos φ
  let η := R * Real.sin φ
  let X := tmNullInv c₀ s₀ Z
  have hphi_lt : -(Real.pi / 2) < φ ∧ φ < Real.pi / 2 := abs_lt.mp hphi_abs
  have hXw : tmPlaneProj3 X = mkVec3 (c₀ * ξ - s₀ * η) (s₀ * ξ + c₀ * η) 0 := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [X, tmNullInv, φ, R, ξ, η] <;> ring
  have hrot_xi : rotXi c₀ s₀ (tmPlaneProj3 X) = ξ := by
    rw [hXw]; unfold rotXi; simp only [mkVec3_zero, mkVec3_one]
    calc c₀ * (c₀ * ξ - s₀ * η) + s₀ * (s₀ * ξ + c₀ * η)
        = (c₀ ^ 2 + s₀ ^ 2) * ξ := by ring
      _ = ξ := by rw [hcs, one_mul]
  have hrot_eta : rotEta c₀ s₀ (tmPlaneProj3 X) = η := by
    rw [hXw]; unfold rotEta; simp only [mkVec3_zero, mkVec3_one]
    calc -s₀ * (c₀ * ξ - s₀ * η) + c₀ * (s₀ * ξ + c₀ * η)
        = (c₀ ^ 2 + s₀ ^ 2) * η := by ring
      _ = η := by rw [hcs, one_mul]
  have hrho_X : tmRho4 X = R := by
    unfold tmRho4 torusRho3
    rw [← rotXi_sq_add_rotEta_sq hcs (tmPlaneProj3 X), hrot_xi, hrot_eta]
    have hsq : ξ ^ 2 + η ^ 2 = R ^ 2 := by
      dsimp only [ξ, η]
      calc (R * Real.cos φ) ^ 2 + (R * Real.sin φ) ^ 2
          = R ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hsq, Real.sqrt_sq hR_pos.le]
  have hphi_X : rotPhi c₀ s₀ (tmPlaneProj3 X) = φ := by
    unfold rotPhi
    rw [hrot_eta, hrot_xi]
    have htan : η / ξ = Real.tan φ := by
      dsimp only [ξ, η]
      rw [mul_div_mul_left _ _ (ne_of_gt hR_pos), Real.tan_eq_sin_div_cos]
    rw [htan, Real.arctan_tan hphi_lt.1 hphi_lt.2]
  have h5phi : -(5 * φ) = Real.log (Z 0) := by
    dsimp only [φ]; ring
  have hexp0 : Real.exp (-(5 * φ)) = Z 0 := by
    rw [h5phi, Real.exp_log h0]
  have hexp1 : -(tmV4 X) * Real.exp (5 * φ) = Z 1 := by
    unfold tmV4
    rw [hrho_X]
    dsimp only [R]
    have h1 : -(10 - Z 0 * Z 1 - 10) = Z 0 * Z 1 := by ring
    rw [h1]
    have h2 : Real.exp (5 * φ) = (Z 0)⁻¹ := by
      rw [show 5 * φ = -(-(5 * φ)) by ring, Real.exp_neg, hexp0]
    rw [h2]
    have h0_ne : Z 0 ≠ 0 := ne_of_gt h0
    field_simp
  unfold tmNullFwd
  dsimp only
  rw [hphi_X, hexp0, hexp1]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [tmNullInv]

def tmNullRawChart (c₀ s₀ : ℝ) (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) :
    OpenPartialHomeomorph Vec4 Vec4 where
  toFun := tmNullFwd c₀ s₀
  invFun := tmNullInv c₀ s₀
  source := tmNullSrc c₀ s₀
  target := tmNullTgt c₀ s₀
  map_source' X hX := by
    let w := tmPlaneProj3 X
    let φ := rotPhi c₀ s₀ w
    have h0 : 0 < (tmNullFwd c₀ s₀ X) 0 := by
      simp [tmNullFwd]; exact Real.exp_pos _
    have hphi_rec : -(1 / 5 : ℝ) * Real.log ((tmNullFwd c₀ s₀ X) 0) = φ := by
      simp [tmNullFwd, w, φ]
    have hphi_abs : |-(1 / 5 : ℝ) * Real.log ((tmNullFwd c₀ s₀ X) 0)| < Real.pi / 2 := by
      rw [hphi_rec, abs_lt]
      exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have hR_pos : 0 < 10 - (tmNullFwd c₀ s₀ X) 0 * (tmNullFwd c₀ s₀ X) 1 := by
      have hexp : Real.exp (-(5 * φ)) * Real.exp (5 * φ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h1 : 10 - (tmNullFwd c₀ s₀ X) 0 * (tmNullFwd c₀ s₀ X) 1 = tmRho4 X := by
        simp only [tmNullFwd, mkVec4_zero, mkVec4_one]
        unfold tmV4
        calc 10 - Real.exp (-(5 * φ)) * (-(tmRho4 X - 10) * Real.exp (5 * φ))
            = 10 + (tmRho4 X - 10) * (Real.exp (-(5 * φ)) * Real.exp (5 * φ)) := by ring
          _ = tmRho4 X := by rw [hexp]; ring
      rw [h1]; exact lt_trans (by norm_num) (tmRho4_bounds_of_mem hX.1).1
    exact ⟨h0, hphi_abs, hR_pos, by rw [tmNullInv_comp_fwd hcs hX]; exact hX.1⟩
  map_target' Z hZ := by
    refine ⟨hZ.2.2.2, ?_⟩
    obtain ⟨_, hphi_abs, hR_pos, _⟩ := hZ
    let φ := -(1 / 5 : ℝ) * Real.log (Z 0)
    let R := 10 - Z 0 * Z 1
    let ξ := R * Real.cos φ
    let η := R * Real.sin φ
    have hphi_lt : -(Real.pi / 2) < φ ∧ φ < Real.pi / 2 := abs_lt.mp hphi_abs
    have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hphi_lt
    have hXw : tmPlaneProj3 (tmNullInv c₀ s₀ Z) =
        mkVec3 (c₀ * ξ - s₀ * η) (s₀ * ξ + c₀ * η) 0 := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [tmNullInv, φ, R, ξ, η] <;> ring
    have hrot_xi : rotXi c₀ s₀ (tmPlaneProj3 (tmNullInv c₀ s₀ Z)) = ξ := by
      rw [hXw]; unfold rotXi; simp only [mkVec3_zero, mkVec3_one]
      calc c₀ * (c₀ * ξ - s₀ * η) + s₀ * (s₀ * ξ + c₀ * η)
          = (c₀ ^ 2 + s₀ ^ 2) * ξ := by ring
        _ = ξ := by rw [hcs, one_mul]
    rw [hrot_xi]
    exact mul_pos hR_pos hcos_pos
  left_inv' _ hX := tmNullInv_comp_fwd hcs hX
  right_inv' _ hZ := tmNullFwd_comp_inv hcs hZ
  open_source := isOpen_tmNullSrc c₀ s₀
  open_target := isOpen_tmNullTgt c₀ s₀
  continuousOn_toFun := (contDiffOn_tmNullFwd c₀ s₀).continuousOn
  continuousOn_invFun :=
    (contDiffOn_tmNullInv_pos c₀ s₀).continuousOn.mono fun _ h => h.1

def tmNullChart (c₀ s₀ : ℝ) (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) :
    OpenPartialHomeomorph taubMisnerOpens4 Vec4 :=
  (opensSubtypePartialHomeomorph taubMisnerOpens4).trans (tmNullRawChart c₀ s₀ hcs)

lemma tmNullChart_isLocalIsometry {c₀ s₀ : ℝ} (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) :
    taubMisnerMetric4.IsLocalIsometry nullMinkowskiMetric4 (tmNullChart c₀ s₀ hcs) := by
  let e_O := opensSubtypePartialHomeomorph taubMisnerOpens4
  let e := tmNullChart c₀ s₀ hcs
  have he_src : ∀ q : taubMisnerOpens4, q ∈ e.source ↔ q.1 ∈ tmNullSrc c₀ s₀ := fun q => by
    change (q ∈ e_O.source ∧ e_O q ∈ (tmNullRawChart c₀ s₀ hcs).source) ↔ _
    rw [opensSubtypePartialHomeomorph_source, opensSubtypePartialHomeomorph_apply]
    exact ⟨fun h => h.2, fun h => ⟨Set.mem_univ q, h⟩⟩
  have he_apply : ∀ q : taubMisnerOpens4, e q = tmNullFwd c₀ s₀ q.1 := fun _ => rfl
  have hsm_fwd : ContMDiffOn I₄ I₄ ∞ e e.source := by
    intro q hq
    have hq_raw : q.1 ∈ tmNullSrc c₀ s₀ := (he_src q).mp hq
    have hc_raw : ContMDiffAt I₄ I₄ ∞ (tmNullFwd c₀ s₀) q.1 :=
      ((contDiffOn_tmNullFwd c₀ s₀).contDiffAt
        ((isOpen_tmNullSrc c₀ s₀).mem_nhds hq_raw)).contMDiffAt
    exact (hc_raw.comp q (contMDiff_subtype_val (n := ∞)).contMDiffAt).contMDiffWithinAt
  have hsm_inv : ContMDiffOn I₄ I₄ ∞ e.symm e.target := by
    intro Z hZ
    have hZ_tgt : Z ∈ tmNullTgt c₀ s₀ := hZ.1
    have hc_inv : ContMDiffAt I₄ I₄ ∞ (tmNullInv c₀ s₀) Z :=
      (((contDiffOn_tmNullInv_pos c₀ s₀).mono fun _ (h : _ ∈ tmNullTgt c₀ s₀) => h.1).contDiffAt
        ((isOpen_tmNullTgt c₀ s₀).mem_nhds hZ_tgt)).contMDiffAt
    have hinv_mem : tmNullInv c₀ s₀ Z ∈ e_O.target := by
      rw [opensSubtypePartialHomeomorph_target]; exact hZ_tgt.2.2.2
    have hc_symm : ContMDiffAt I₄ I₄ ∞ e_O.symm (tmNullInv c₀ s₀ Z) :=
      (opensSubtypePartialHomeomorph_symm_contMDiffOn taubMisnerOpens4).contMDiffAt
        (e_O.open_target.mem_nhds hinv_mem)
    exact (hc_symm.comp Z hc_inv).contMDiffWithinAt
  refine ⟨hsm_fwd, hsm_inv, fun q hq (u : Vec4) (v : Vec4) => ?_⟩
  have hq_raw : q.1 ∈ tmNullSrc c₀ s₀ := (he_src q).mp hq
  have hfd := hasFDerivAt_tmNullFwd hcs hq_raw
  have hmf (a : Vec4) : (mfderiv I₄ I₄ e q a : Vec4) = fderiv ℝ (tmNullFwd c₀ s₀) q.1 a := by
    have hfn : (e : taubMisnerOpens4 → Vec4) = tmNullFwd c₀ s₀ ∘ Subtype.val := funext he_apply
    have hmd_raw : MDifferentiableAt I₄ I₄ (tmNullFwd c₀ s₀) q.1 :=
      mdifferentiableAt_iff_differentiableAt.mpr hfd.differentiableAt
    have hmd_sub : MDifferentiableAt I₄ I₄ (Subtype.val : taubMisnerOpens4 → Vec4) q :=
      (contMDiff_subtype_val (n := ∞) q).mdifferentiableAt (by simp)
    rw [hfn, mfderiv_comp_apply q hmd_raw hmd_sub a,
      opens_mfderiv_subtypeVal taubMisnerOpens4 q a, mfderiv_eq_fderiv]
    rfl
  change nullMinkowskiBilin4 (mfderiv I₄ I₄ e q u : Vec4) (mfderiv I₄ I₄ e q v : Vec4) =
    taubMisnerBilin4 q.1 u v
  rw [hmf u, hmf v, hfd.fderiv]
  let z := 5 * rotPhi c₀ s₀ (tmPlaneProj3 q.1)
  have hexp_cancel : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  let L := ((-Real.exp (-z)) • tmDPsi4 q.1).smulRight (basisVec4 0) +
    ((-Real.exp z) • tmDV4 q.1 + (-(tmV4 q.1) * Real.exp z) • tmDPsi4 q.1).smulRight (basisVec4 1) +
    tmDX2.smulRight (basisVec4 2) + tmDX3.smulRight (basisVec4 3)
  have hL0 (a : Vec4) : (L a) 0 = -Real.exp (-z) * tmDPsi4 q.1 a := by
    simp [L, basisVec4]
  have hL1 (a : Vec4) : (L a) 1 = -Real.exp z * tmDV4 q.1 a + (-(tmV4 q.1) * Real.exp z) * tmDPsi4 q.1 a := by
    simp [L, basisVec4]
  have hL2 (a : Vec4) : (L a) 2 = a 2 := by
    simp [L, tmDX2, basisVec4, EuclideanSpace.proj]
  have hL3 (a : Vec4) : (L a) 3 = a 3 := by
    simp [L, tmDX3, basisVec4, EuclideanSpace.proj]
  change nullMinkowskiBilin4 (L u) (L v) = taubMisnerBilin4 q.1 u v
  rw [nullMinkowskiBilin4_apply, taubMisnerBilin4_apply,
    hL0 u, hL0 v, hL1 u, hL1 v, hL2 u, hL2 v, hL3 u, hL3 v]
  calc -(1 / 2 : ℝ) *
        (((-Real.exp (-z) * tmDPsi4 q.1 u) *
          (-Real.exp z * tmDV4 q.1 v + (-(tmV4 q.1) * Real.exp z) * tmDPsi4 q.1 v)) +
         ((-Real.exp z * tmDV4 q.1 u + (-(tmV4 q.1) * Real.exp z) * tmDPsi4 q.1 u) *
          (-Real.exp (-z) * tmDPsi4 q.1 v))) +
        u 2 * v 2 + u 3 * v 3
      = -(1 / 2 : ℝ) * (Real.exp (-z) * Real.exp z) *
          (tmDV4 q.1 u * tmDPsi4 q.1 v + tmDPsi4 q.1 u * tmDV4 q.1 v) -
        (Real.exp (-z) * Real.exp z) * tmV4 q.1 * (tmDPsi4 q.1 u * tmDPsi4 q.1 v) +
        u 2 * v 2 + u 3 * v 3 := by ring
    _ = -(1 / 2 : ℝ) * (tmDV4 q.1 u * tmDPsi4 q.1 v + tmDPsi4 q.1 u * tmDV4 q.1 v) -
        tmV4 q.1 * (tmDPsi4 q.1 u * tmDPsi4 q.1 v) + u 2 * v 2 + u 3 * v 3 := by
        rw [hexp_cancel]; ring

/-- `taubMisnerMetric4` satisfies the exact 4D vacuum Einstein equation `Ric(g) = 0`. -/
theorem taubMisnerMetric4_isVacuum : taubMisnerMetric4.IsVacuum := by
  apply MGHD.isVacuum_of_open_cover
  intro q
  have hrho_sq_pos : 0 < tmRhoSq4 q.1 := lt_trans (by norm_num) q.2.1
  have hrho_pos : 0 < tmRho4 q.1 := Real.sqrt_pos.mpr hrho_sq_pos
  let c₀ := q.1 0 / tmRho4 q.1
  let s₀ := q.1 1 / tmRho4 q.1
  have hcs : c₀ ^ 2 + s₀ ^ 2 = 1 := by
    dsimp only [c₀, s₀]
    have hsq : (tmRho4 q.1) ^ 2 = tmRhoSq4 q.1 := Real.sq_sqrt hrho_sq_pos.le
    calc (q.1 0 / tmRho4 q.1) ^ 2 + (q.1 1 / tmRho4 q.1) ^ 2
        = ((q.1 0) ^ 2 + (q.1 1) ^ 2) / (tmRho4 q.1) ^ 2 := by field_simp
      _ = tmRhoSq4 q.1 / tmRhoSq4 q.1 := by rw [hsq, ← tmRhoSq4_eq]
      _ = 1 := div_self (ne_of_gt hrho_sq_pos)
  have hxi_q : 0 < rotXi c₀ s₀ (tmPlaneProj3 q.1) := by
    unfold rotXi
    dsimp only [c₀, s₀]
    simp only [tmPlaneProj3_zero, tmPlaneProj3_one]
    have hsq : (tmRho4 q.1) ^ 2 = tmRhoSq4 q.1 := Real.sq_sqrt hrho_sq_pos.le
    have h1 : (q.1 0 / tmRho4 q.1) * q.1 0 + (q.1 1 / tmRho4 q.1) * q.1 1 = tmRho4 q.1 := by
      calc (q.1 0 / tmRho4 q.1) * q.1 0 + (q.1 1 / tmRho4 q.1) * q.1 1
          = ((q.1 0) ^ 2 + (q.1 1) ^ 2) / tmRho4 q.1 := by field_simp
        _ = (tmRho4 q.1) ^ 2 / tmRho4 q.1 := by rw [← tmRhoSq4_eq, hsq]
        _ = tmRho4 q.1 := by field_simp
    rw [h1]; exact hrho_pos
  refine ⟨Vec4, inferInstance, inferInstance, inferInstance,
    nullMinkowskiMetric4, tmNullChart c₀ s₀ hcs, ?_,
    tmNullChart_isLocalIsometry hcs, nullMinkowskiMetric4_isVacuum⟩
  show q ∈ (opensSubtypePartialHomeomorph taubMisnerOpens4).source ∧
    opensSubtypePartialHomeomorph taubMisnerOpens4 q ∈ tmNullSrc c₀ s₀
  exact ⟨by rw [opensSubtypePartialHomeomorph_source]; exact Set.mem_univ q,
    by rw [opensSubtypePartialHomeomorph_apply]; exact ⟨q.2, hxi_q⟩⟩

/-- Time orientation `T_tm = 5 ∂_V + ∂_ψ` (`g_tm(T_tm, T_tm) = -(5 + V) < -4 < 0`) on
`taubMisnerOpens4`. -/
def taubMisnerOrientVec4 (X : Vec4) : Vec4 :=
  (5 : ℝ) • tmVecV4 X + tmVecPsi4 X

lemma contDiffOn_taubMisnerOrientVec4 :
    ContDiffOn ℝ ∞ taubMisnerOrientVec4 taubMisnerSet4 := by
  intro X hX
  have hrhoSq_pos : 0 < tmRhoSq4 X := lt_trans (by norm_num) hX.1
  have hrho_pos : 0 < tmRho4 X := Real.sqrt_pos.mpr hrhoSq_pos
  have hrhoSq_cd : ContDiff ℝ ∞ tmRhoSq4 := by
    have hfn : tmRhoSq4 = fun Z : Vec4 => (Z 0) ^ 2 + (Z 1) ^ 2 := funext tmRhoSq4_eq
    rw [hfn]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2))
  have hrho_cd : ContDiffAt ℝ ∞ tmRho4 X :=
    contDiffAt_sqrt_of_pos hrhoSq_cd.contDiffAt hrhoSq_pos
  have hV_cd : ContDiffAt ℝ ∞ tmVecV4 X := by
    unfold tmVecV4 mkVec4
    exact ((((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt.div
        hrho_cd (ne_of_gt hrho_pos)).smul contDiffAt_const).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt.div
        hrho_cd (ne_of_gt hrho_pos)).smul contDiffAt_const)).add
      contDiffAt_const).add contDiffAt_const)
  have hPsi_cd : ContDiff ℝ ∞ tmVecPsi4 := by
    unfold tmVecPsi4 mkVec4
    have h1 : ContDiff ℝ ∞ (fun Z : Vec4 => -Z 1 / 5) := by
      have hfn : (fun Z : Vec4 => -Z 1 / 5) = fun Z : Vec4 => -(1 / 5 : ℝ) * Z 1 := by
        funext Z; ring
      rw [hfn]
      exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    have h2 : ContDiff ℝ ∞ (fun Z : Vec4 => Z 0 / 5) := by
      have hfn : (fun Z : Vec4 => Z 0 / 5) = fun Z : Vec4 => (1 / 5 : ℝ) * Z 0 := by
        funext Z; ring
      rw [hfn]
      exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    exact (((h1.smul contDiff_const).add (h2.smul contDiff_const)).add
      contDiff_const).add contDiff_const
  unfold taubMisnerOrientVec4
  exact ((hV_cd.const_smul 5).add hPsi_cd.contDiffAt).contDiffWithinAt

def taubMisnerOrient4 : TimeOrientation taubMisnerMetric4 where
  field q := taubMisnerOrientVec4 q.1
  continuous :=
    (contMDiff_field_of_contDiffOn_opens4 taubMisnerOpens4
      taubMisnerOrientVec4 contDiffOn_taubMisnerOrientVec4).continuous
  timelike q := by
    have hrhoSq_pos : 0 < tmRhoSq4 q.1 := lt_trans (by norm_num) q.2.1
    have hV := (tmV4_bounds_of_mem q.2).1
    change taubMisnerBilin4 q.1 (taubMisnerOrientVec4 q.1) (taubMisnerOrientVec4 q.1) < 0
    have hdV : tmDV4 q.1 (taubMisnerOrientVec4 q.1) = 5 := by
      simp [taubMisnerOrientVec4, tmDV4_tmVecV4 hrhoSq_pos, tmDV4_tmVecPsi4]
    have hdPsi : tmDPsi4 q.1 (taubMisnerOrientVec4 q.1) = 1 := by
      simp [taubMisnerOrientVec4, tmDPsi4_tmVecV4, tmDPsi4_tmVecPsi4 hrhoSq_pos]
    have h2 : (taubMisnerOrientVec4 q.1) 2 = 0 := by simp [taubMisnerOrientVec4, tmVecV4, tmVecPsi4]
    have h3 : (taubMisnerOrientVec4 q.1) 3 = 0 := by simp [taubMisnerOrientVec4, tmVecV4, tmVecPsi4]
    rw [taubMisnerBilin4_apply, hdV, hdPsi, h2, h3]
    linarith

/-- Smooth `1`-periodic closed future-directed timelike curve at `V = 1/2` (`R = 21/2`) inside
`taubMisnerOpens4`. -/
def tmCTCVec4 (s : ℝ) : Vec4 :=
  mkVec4 ((21 / 2 : ℝ) * Real.cos (2 * Real.pi * s))
    ((21 / 2 : ℝ) * Real.sin (2 * Real.pi * s)) 0 0

lemma tmCTCVec4_mem (s : ℝ) : tmCTCVec4 s ∈ taubMisnerSet4 := by
  have hrho : tmRhoSq4 (tmCTCVec4 s) = (441 / 4 : ℝ) := by
    rw [tmRhoSq4_eq]
    simp only [tmCTCVec4, mkVec4_zero, mkVec4_one]
    calc ((21 / 2 : ℝ) * Real.cos (2 * Real.pi * s)) ^ 2 +
          ((21 / 2 : ℝ) * Real.sin (2 * Real.pi * s)) ^ 2
        = (441 / 4 : ℝ) * (Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2) := by
            ring
      _ = 441 / 4 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  refine ⟨by rw [hrho]; norm_num, by rw [hrho]; norm_num, ?_⟩
  simp [tmCTCVec4]

def tmCTC4 (s : ℝ) : taubMisnerOpens4 :=
  ⟨tmCTCVec4 s, tmCTCVec4_mem s⟩

lemma contMDiff_tmCTC4 : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ tmCTC4 := by
  intro s
  let e_O := opensSubtypePartialHomeomorph taubMisnerOpens4
  have hs_tgt : tmCTCVec4 s ∈ e_O.target := by
    rw [opensSubtypePartialHomeomorph_target]; exact tmCTCVec4_mem s
  have hvec_cd : ContDiff ℝ ∞ tmCTCVec4 := by
    unfold tmCTCVec4
    exact contDiff_mkVec4
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
      contDiff_const contDiff_const
  have hsym : ContMDiffAt I₄ I₄ ∞ e_O.symm (tmCTCVec4 s) :=
    (opensSubtypePartialHomeomorph_symm_contMDiffOn taubMisnerOpens4).contMDiffAt
      (e_O.open_target.mem_nhds hs_tgt)
  refine (hsym.comp s hvec_cd.contDiffAt.contMDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => ?_)
  exact (opensSubtypePartialHomeomorph_symm_eq taubMisnerOpens4 (tmCTCVec4_mem u)).symm

lemma periodic_tmCTC4 : Function.Periodic tmCTC4 1 := by
  intro s
  ext1
  change tmCTCVec4 (s + 1) = tmCTCVec4 s
  unfold tmCTCVec4
  have h1 : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
  rw [h1, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma tmCTC4_futureTimelike (s : ℝ) :
    taubMisnerMetric4.form (tmCTC4 s) (curveVelocity (I := I₄) tmCTC4 s)
      (curveVelocity (I := I₄) tmCTC4 s) < 0 ∧
    taubMisnerMetric4.form (tmCTC4 s) (taubMisnerOrient4.field (tmCTC4 s))
      (curveVelocity (I := I₄) tmCTC4 s) < 0 := by
  have hd_sub := hasDerivAt_subtypeVal_curve_opens4 (s := s) contMDiff_tmCTC4.contMDiffAt
  let wFreq : ℝ := 2 * Real.pi
  let v₀ : Vec4 := mkVec4 (-(21 / 2 : ℝ) * wFreq * Real.sin (wFreq * s))
    ((21 / 2 : ℝ) * wFreq * Real.cos (wFreq * s)) 0 0
  have hd_vec : HasDerivAt tmCTCVec4 v₀ s := by
    have hlin : HasDerivAt (fun u : ℝ => wFreq * u) wFreq s := by
      simpa using (hasDerivAt_id s).const_mul wFreq
    have hc : HasDerivAt (fun u : ℝ => (21 / 2 : ℝ) * Real.cos (wFreq * u))
        (-(21 / 2 : ℝ) * wFreq * Real.sin (wFreq * s)) s := by
      refine (((Real.hasDerivAt_cos (wFreq * s)).comp s hlin).const_mul (21 / 2 : ℝ)).congr_deriv ?_
      ring
    have hs : HasDerivAt (fun u : ℝ => (21 / 2 : ℝ) * Real.sin (wFreq * u))
        ((21 / 2 : ℝ) * wFreq * Real.cos (wFreq * s)) s := by
      refine (((Real.hasDerivAt_sin (wFreq * s)).comp s hlin).const_mul (21 / 2 : ℝ)).congr_deriv ?_
      ring
    unfold tmCTCVec4 mkVec4
    refine (((hc.smul_const (basisVec4 0)).add (hs.smul_const (basisVec4 1))).add
      ((hasDerivAt_const s (0 : ℝ)).smul_const (basisVec4 2)) |>.add
      ((hasDerivAt_const s (0 : ℝ)).smul_const (basisVec4 3))).congr_deriv ?_
    rfl
  have hvel : (curveVelocity (I := I₄) tmCTC4 s : Vec4) = v₀ :=
    hd_sub.unique hd_vec
  have hrhoSq : tmRhoSq4 (tmCTCVec4 s) = (21 / 2 : ℝ) ^ 2 := by
    rw [tmRhoSq4_eq]
    simp only [tmCTCVec4, mkVec4_zero, mkVec4_one]
    calc ((21 / 2 : ℝ) * Real.cos (wFreq * s)) ^ 2 + ((21 / 2 : ℝ) * Real.sin (wFreq * s)) ^ 2
        = (21 / 2 : ℝ) ^ 2 * (Real.cos (wFreq * s) ^ 2 + Real.sin (wFreq * s) ^ 2) := by ring
      _ = (21 / 2 : ℝ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hrho : tmRho4 (tmCTCVec4 s) = (21 / 2 : ℝ) := by
    unfold tmRho4 torusRho3
    change Real.sqrt (tmRhoSq4 (tmCTCVec4 s)) = 21 / 2
    rw [hrhoSq, Real.sqrt_sq (by norm_num)]
  have hV : tmV4 (tmCTCVec4 s) = (1 / 2 : ℝ) := by
    unfold tmV4; rw [hrho]; norm_num
  have hdV_v : tmDV4 (tmCTCVec4 s) v₀ = 0 := by
    rw [tmDV4_apply, hrho]
    simp only [tmCTCVec4, v₀, mkVec4_zero, mkVec4_one]
    ring
  have hdPsi_v : tmDPsi4 (tmCTCVec4 s) v₀ = 10 * Real.pi := by
    rw [tmDPsi4_apply, hrhoSq]
    simp only [tmCTCVec4, v₀, mkVec4_zero, mkVec4_one, wFreq]
    have hcs : Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    calc 5 * (-((21 / 2 : ℝ) * Real.sin (2 * Real.pi * s)) *
            (-(21 / 2 : ℝ) * (2 * Real.pi) * Real.sin (2 * Real.pi * s)) +
          ((21 / 2 : ℝ) * Real.cos (2 * Real.pi * s)) *
            ((21 / 2 : ℝ) * (2 * Real.pi) * Real.cos (2 * Real.pi * s))) / (21 / 2 : ℝ) ^ 2
        = 10 * Real.pi *
            (Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2) := by ring
      _ = 10 * Real.pi := by rw [hcs, mul_one]
  have hrhoSq_pos : 0 < tmRhoSq4 (tmCTCVec4 s) := by rw [hrhoSq]; positivity
  have hdV_T : tmDV4 (tmCTCVec4 s) (taubMisnerOrientVec4 (tmCTCVec4 s)) = 5 := by
    simp [taubMisnerOrientVec4, tmDV4_tmVecV4 hrhoSq_pos, tmDV4_tmVecPsi4]
  have hdPsi_T : tmDPsi4 (tmCTCVec4 s) (taubMisnerOrientVec4 (tmCTCVec4 s)) = 1 := by
    simp [taubMisnerOrientVec4, tmDPsi4_tmVecV4, tmDPsi4_tmVecPsi4 hrhoSq_pos]
  change taubMisnerBilin4 (tmCTCVec4 s) (curveVelocity (I := I₄) tmCTC4 s : Vec4)
      (curveVelocity (I := I₄) tmCTC4 s : Vec4) < 0 ∧
    taubMisnerBilin4 (tmCTCVec4 s) (taubMisnerOrientVec4 (tmCTCVec4 s))
      (curveVelocity (I := I₄) tmCTC4 s : Vec4) < 0
  rw [hvel, taubMisnerBilin4_apply, taubMisnerBilin4_apply,
    hdV_v, hdPsi_v, hdV_T, hdPsi_T, hV]
  simp only [v₀, mkVec4_two, mkVec4_three, mul_zero, add_zero]
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨by nlinarith [sq_pos_of_pos hpi], by linarith⟩

/-! ### 4b. Branch-Cut-Free Opposite-Twist Local Isometries `twistChart4 (±1)` -/

/-- Attachment collar `Ω_att = {Y ∈ ℝ⁴ | -1 < Y₀ < 0 ∧ (torusX3 w)² + (torusY3 w)² < 1/16}`. -/
def twistSrcSet4 : Set Vec4 :=
  {Y : Vec4 | (-1 : ℝ) < Y 0 ∧ Y 0 < 0 ∧
    (torusX3 (spaceProj4 Y)) ^ 2 + (torusY3 (spaceProj4 Y)) ^ 2 < (1 / 16 : ℝ)}

lemma isOpen_twistSrcSet4 : IsOpen twistSrcSet4 := by
  have ht : Continuous (fun Y : Vec4 => Y 0) := (EuclideanSpace.proj (0 : Fin 4)).continuous
  have hxy : Continuous (fun Y : Vec4 =>
      (torusX3 (spaceProj4 Y)) ^ 2 + (torusY3 (spaceProj4 Y)) ^ 2) := by
    have hrho : Continuous torusRho3 :=
      Real.continuous_sqrt.comp
        (((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 2).add
         ((EuclideanSpace.proj (1 : Fin 3)).continuous.pow 2))
    exact (((hrho.sub continuous_const).comp spaceProj4.continuous).pow 2).add
      (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp spaceProj4.continuous).pow 2)
  exact (isOpen_lt continuous_const ht).inter
    ((isOpen_lt ht continuous_const).inter (isOpen_lt hxy continuous_const))

lemma twistSrcSet4_subset_cone : twistSrcSet4 ⊆ misnerConeSet4 := by
  intro Y ⟨ht_gt, ht_lt, hxy⟩
  have hr_sq : torusRSmSq3 (spaceProj4 Y) < (1 / 2 : ℝ) ^ 2 := by
    unfold torusRSmSq3; linarith
  have hr : torusRSm3 (spaceProj4 Y) < (1 / 2 : ℝ) := by
    calc torusRSm3 (spaceProj4 Y) < Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by unfold torusRSmSq3; positivity) hr_sq
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  exact ⟨ht_lt, by linarith, by linarith⟩

/-- Target collar `{X ∈ ℝ⁴ | 81 < X₀² + X₁² < 100 ∧ X₂² + X₃² < 1/16}` (`V ∈ (-1, 0)`). -/
def twistTgtSet4 : Set Vec4 :=
  {X : Vec4 | (81 : ℝ) < tmRhoSq4 X ∧ tmRhoSq4 X < 100 ∧
    (X 2) ^ 2 + (X 3) ^ 2 < (1 / 16 : ℝ)}

lemma isOpen_twistTgtSet4 : IsOpen twistTgtSet4 := by
  have hr : Continuous tmRhoSq4 := by
    have hfn : tmRhoSq4 = fun X : Vec4 => (X 0) ^ 2 + (X 1) ^ 2 := funext tmRhoSq4_eq
    rw [hfn]
    exact (((EuclideanSpace.proj (0 : Fin 4)).continuous.pow 2).add
      ((EuclideanSpace.proj (1 : Fin 4)).continuous.pow 2))
  have h23 : Continuous (fun X : Vec4 => (X 2) ^ 2 + (X 3) ^ 2) :=
    (((EuclideanSpace.proj (2 : Fin 4)).continuous.pow 2).add
      ((EuclideanSpace.proj (3 : Fin 4)).continuous.pow 2))
  exact (isOpen_lt continuous_const hr).inter
    ((isOpen_lt hr continuous_const).inter (isOpen_lt h23 continuous_const))

lemma twistTgtSet4_subset_tm : twistTgtSet4 ⊆ taubMisnerSet4 :=
  fun _ ⟨h1, h2, h3⟩ => ⟨h1, lt_trans h2 (by norm_num), h3⟩

/-- Logarithmic twist phase `α(t) = -(1/5) ln(-t)`. -/
def twistAlpha (t : ℝ) : ℝ :=
  -(1 / 5 : ℝ) * Real.log (-t)

/-- Global branch-cut-free twist map `Φ_ε` (`ε ∈ {+1, -1}`) sending `twistSrcSet4` onto
`twistTgtSet4` via `R = 10 - t²` and `θ_X = ε θ_Y - (1/5) ln(-t)`. -/
def twistFwd4 (ε : ℝ) (Y : Vec4) : Vec4 :=
  let t := Y 0
  let w := spaceProj4 Y
  let ρ := torusRho3 w
  let R := 10 - t ^ 2
  let α := twistAlpha t
  let cY := w 0 / ρ
  let sY := ε * (w 1 / ρ)
  mkVec4 (R * (cY * Real.cos α - sY * Real.sin α))
    (R * (cY * Real.sin α + sY * Real.cos α))
    (torusX3 w) (torusY3 w)

/-- Global branch-cut-free inverse `Φ_ε⁻¹` on `twistTgtSet4`. -/
def twistInv4 (ε : ℝ) (X : Vec4) : Vec4 :=
  let R := tmRho4 X
  let t := -Real.sqrt (10 - R)
  let α := twistAlpha t
  let ρ := 10 + X 2
  let cX := X 0 / R
  let sX := X 1 / R
  let cY := cX * Real.cos α + sX * Real.sin α
  let sY_eps := -cX * Real.sin α + sX * Real.cos α
  mkVec4 t (ρ * cY) (ρ * (ε * sY_eps)) (X 3)

lemma contDiffOn_twistFwd4 (ε : ℝ) :
    ContDiffOn ℝ ∞ (twistFwd4 ε) twistSrcSet4 := by
  intro Y hY
  have ht_neg : Y 0 < 0 := hY.2.1
  have hrhoSq_pos : 0 < torusRhoSq3 (spaceProj4 Y) :=
    lt_trans (by norm_num) (misnerConeSet4_rhoSq_gt (twistSrcSet4_subset_cone hY))
  have hrho_pos : 0 < torusRho3 (spaceProj4 Y) := Real.sqrt_pos.mpr hrhoSq_pos
  have hrhoSq_cd : ContDiff ℝ ∞ (fun Z : Vec4 => torusRhoSq3 (spaceProj4 Z)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add
     ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)).comp spaceProj4.contDiff
  have hrho_cd : ContDiffAt ℝ ∞ (fun Z : Vec4 => torusRho3 (spaceProj4 Z)) Y :=
    contDiffAt_sqrt_of_pos hrhoSq_cd.contDiffAt hrhoSq_pos
  have hR_cd : ContDiff ℝ ∞ (fun Z : Vec4 => 10 - (Z 0) ^ 2) :=
    contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2)
  have hα_cd : ContDiffAt ℝ ∞ (fun Z : Vec4 => twistAlpha (Z 0)) Y :=
    contDiffAt_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.neg.contDiffAt).log
        (ne_of_gt (neg_pos.mpr ht_neg)))
  have hcY : ContDiffAt ℝ ∞ (fun Z : Vec4 => (spaceProj4 Z) 0 / torusRho3 (spaceProj4 Z)) Y :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp spaceProj4.contDiff).contDiffAt).div
      hrho_cd (ne_of_gt hrho_pos)
  have hsY : ContDiffAt ℝ ∞
      (fun Z : Vec4 => ε * ((spaceProj4 Z) 1 / torusRho3 (spaceProj4 Z))) Y :=
    contDiffAt_const.mul
      ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp spaceProj4.contDiff).contDiffAt).div
        hrho_cd (ne_of_gt hrho_pos))
  have hcos : ContDiffAt ℝ ∞ (fun Z : Vec4 => Real.cos (twistAlpha (Z 0))) Y :=
    Real.contDiff_cos.contDiffAt.comp Y hα_cd
  have hsin : ContDiffAt ℝ ∞ (fun Z : Vec4 => Real.sin (twistAlpha (Z 0))) Y :=
    Real.contDiff_sin.contDiffAt.comp Y hα_cd
  have hf0 := hR_cd.contDiffAt.mul ((hcY.mul hcos).sub (hsY.mul hsin))
  have hf1 := hR_cd.contDiffAt.mul ((hcY.mul hsin).add (hsY.mul hcos))
  have hf2 : ContDiffAt ℝ ∞ (fun Z : Vec4 => torusX3 (spaceProj4 Z)) Y :=
    hrho_cd.sub contDiffAt_const
  have hf3 : ContDiff ℝ ∞ (fun Z : Vec4 => torusY3 (spaceProj4 Z)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp spaceProj4.contDiff
  unfold twistFwd4 mkVec4
  exact (((hf0.smul contDiffAt_const).add (hf1.smul contDiffAt_const)).add
    (hf2.smul contDiffAt_const) |>.add (hf3.contDiffAt.smul contDiffAt_const)).contDiffWithinAt

lemma contDiffOn_twistInv4 (ε : ℝ) :
    ContDiffOn ℝ ∞ (twistInv4 ε) twistTgtSet4 := by
  intro X hX
  have hrhoSq_pos : 0 < tmRhoSq4 X := lt_trans (by norm_num) hX.1
  have hR_lt10 : tmRho4 X < 10 := by
    calc tmRho4 X < Real.sqrt 100 := Real.sqrt_lt_sqrt hrhoSq_pos.le hX.2.1
      _ = 10 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h10R_pos : 0 < 10 - tmRho4 X := sub_pos.mpr hR_lt10
  have hR_pos : 0 < tmRho4 X := Real.sqrt_pos.mpr hrhoSq_pos
  have hrhoSq_cd : ContDiff ℝ ∞ tmRhoSq4 := by
    have hfn : tmRhoSq4 = fun Z : Vec4 => (Z 0) ^ 2 + (Z 1) ^ 2 := funext tmRhoSq4_eq
    rw [hfn]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2))
  have hR_cd : ContDiffAt ℝ ∞ tmRho4 X :=
    contDiffAt_sqrt_of_pos hrhoSq_cd.contDiffAt hrhoSq_pos
  have hsqrt_cd : ContDiffAt ℝ ∞ (fun Z : Vec4 => Real.sqrt (10 - tmRho4 Z)) X :=
    contDiffAt_sqrt_of_pos (contDiffAt_const.sub hR_cd) h10R_pos
  have ht_cd : ContDiffAt ℝ ∞ (fun Z : Vec4 => -Real.sqrt (10 - tmRho4 Z)) X :=
    hsqrt_cd.neg
  have hα_cd : ContDiffAt ℝ ∞
      (fun Z : Vec4 => twistAlpha (-Real.sqrt (10 - tmRho4 Z))) X := by
    have hfn : (fun Z : Vec4 => twistAlpha (-Real.sqrt (10 - tmRho4 Z))) =
        fun Z : Vec4 => -(1 / 5 : ℝ) * Real.log (Real.sqrt (10 - tmRho4 Z)) := by
      funext Z; unfold twistAlpha; rw [neg_neg]
    rw [hfn]
    exact contDiffAt_const.mul
      (hsqrt_cd.log (ne_of_gt (Real.sqrt_pos.mpr h10R_pos)))
  have hcX : ContDiffAt ℝ ∞ (fun Z : Vec4 => Z 0 / tmRho4 Z) X :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt).div hR_cd (ne_of_gt hR_pos)
  have hsX : ContDiffAt ℝ ∞ (fun Z : Vec4 => Z 1 / tmRho4 Z) X :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt).div hR_cd (ne_of_gt hR_pos)
  have hcos := Real.contDiff_cos.contDiffAt.comp X hα_cd
  have hsin := Real.contDiff_sin.contDiffAt.comp X hα_cd
  have hρ_cd : ContDiff ℝ ∞ (fun Z : Vec4 => 10 + Z 2) :=
    contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hw0 := hρ_cd.contDiffAt.mul ((hcX.mul hcos).add (hsX.mul hsin))
  have hw1 := hρ_cd.contDiffAt.mul
    ((contDiffAt_const (c := ε)).mul ((hsX.mul hcos).sub (hcX.mul hsin)))
  have hw1' : ContDiffAt ℝ ∞
      (fun Z : Vec4 => (10 + Z 2) * (ε * (-(Z 0 / tmRho4 Z) *
          Real.sin (twistAlpha (-Real.sqrt (10 - tmRho4 Z))) +
        (Z 1 / tmRho4 Z) *
          Real.cos (twistAlpha (-Real.sqrt (10 - tmRho4 Z)))))) X := by
    refine hw1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z => ?_)
    dsimp only [Function.comp_apply]
    ring
  unfold twistInv4 mkVec4
  exact (((ht_cd.smul contDiffAt_const).add (hw0.smul contDiffAt_const)).add
    (hw1'.smul contDiffAt_const) |>.add
    (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt).smul
      contDiffAt_const)).contDiffWithinAt

lemma twistFwd4_mem_tgt {ε : ℝ} (hε : ε ^ 2 = 1) {Y : Vec4} (hY : Y ∈ twistSrcSet4) :
    twistFwd4 ε Y ∈ twistTgtSet4 := by
  let t := Y 0
  let w := spaceProj4 Y
  let ρ := torusRho3 w
  let R := 10 - t ^ 2
  let α := twistAlpha t
  let cY := w 0 / ρ
  let sY := ε * (w 1 / ρ)
  have ht_gt : -1 < t := hY.1
  have ht_lt : t < 0 := hY.2.1
  have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero (ne_of_lt ht_lt)
  have ht_sq_lt1 : t ^ 2 < 1 := by nlinarith
  have hrhoSq_pos : 0 < torusRhoSq3 w :=
    lt_trans (by norm_num) (misnerConeSet4_rhoSq_gt (twistSrcSet4_subset_cone hY))
  have hrho_ne : ρ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrhoSq_pos)
  have hρ_sq : ρ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := Real.sq_sqrt hrhoSq_pos.le
  have hcYsY : cY ^ 2 + sY ^ 2 = 1 := by
    dsimp only [cY, sY]
    have h1 : (w 0 / ρ) ^ 2 + (ε * (w 1 / ρ)) ^ 2 =
        ((w 0) ^ 2 + ε ^ 2 * (w 1) ^ 2) / ρ ^ 2 := by ring
    rw [h1, hε, one_mul, ← hρ_sq, div_self (pow_ne_zero 2 hrho_ne)]
  have hrho_X : tmRhoSq4 (twistFwd4 ε Y) = R ^ 2 := by
    rw [tmRhoSq4_eq]
    simp only [twistFwd4, mkVec4_zero, mkVec4_one]
    change (R * (cY * Real.cos α - sY * Real.sin α)) ^ 2 +
      (R * (cY * Real.sin α + sY * Real.cos α)) ^ 2 = R ^ 2
    calc (R * (cY * Real.cos α - sY * Real.sin α)) ^ 2 +
          (R * (cY * Real.sin α + sY * Real.cos α)) ^ 2
        = R ^ 2 * (cY ^ 2 + sY ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
      _ = R ^ 2 := by rw [hcYsY, Real.cos_sq_add_sin_sq]; ring
  have hR_gt9 : 9 < R := by dsimp only [R]; linarith
  have hR_lt10 : R < 10 := by dsimp only [R]; linarith
  refine ⟨by rw [hrho_X]; nlinarith, by rw [hrho_X]; nlinarith, ?_⟩
  simpa [twistFwd4] using hY.2.2

lemma twistInv4_comp_fwd4 {ε : ℝ} (hε : ε ^ 2 = 1) {Y : Vec4} (hY : Y ∈ twistSrcSet4) :
    twistInv4 ε (twistFwd4 ε Y) = Y := by
  let t := Y 0
  let w := spaceProj4 Y
  let ρ := torusRho3 w
  let R := 10 - t ^ 2
  let α := twistAlpha t
  let cY := w 0 / ρ
  let sY := ε * (w 1 / ρ)
  let X := twistFwd4 ε Y
  have ht_gt : -1 < t := hY.1
  have ht_lt : t < 0 := hY.2.1
  have hnt_pos : 0 < -t := neg_pos.mpr ht_lt
  have ht_sq_lt1 : t ^ 2 < 1 := by nlinarith
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hrhoSq_pos : 0 < torusRhoSq3 w :=
    lt_trans (by norm_num) (misnerConeSet4_rhoSq_gt (twistSrcSet4_subset_cone hY))
  have hrho_pos : 0 < ρ := Real.sqrt_pos.mpr hrhoSq_pos
  have hrho_ne : ρ ≠ 0 := ne_of_gt hrho_pos
  have hρ_sq : ρ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := Real.sq_sqrt hrhoSq_pos.le
  have hcYsY : cY ^ 2 + sY ^ 2 = 1 := by
    dsimp only [cY, sY]
    have h1 : (w 0 / ρ) ^ 2 + (ε * (w 1 / ρ)) ^ 2 =
        ((w 0) ^ 2 + ε ^ 2 * (w 1) ^ 2) / ρ ^ 2 := by ring
    rw [h1, hε, one_mul, ← hρ_sq, div_self (pow_ne_zero 2 hrho_ne)]
  have hrho_X : tmRho4 X = R := by
    unfold tmRho4 torusRho3
    change Real.sqrt (tmRhoSq4 X) = R
    have hsq : tmRhoSq4 X = R ^ 2 := by
      rw [tmRhoSq4_eq]
      simp only [X, twistFwd4, mkVec4_zero, mkVec4_one]
      change (R * (cY * Real.cos α - sY * Real.sin α)) ^ 2 +
        (R * (cY * Real.sin α + sY * Real.cos α)) ^ 2 = R ^ 2
      calc (R * (cY * Real.cos α - sY * Real.sin α)) ^ 2 +
            (R * (cY * Real.sin α + sY * Real.cos α)) ^ 2
          = R ^ 2 * (cY ^ 2 + sY ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
        _ = R ^ 2 := by rw [hcYsY, Real.cos_sq_add_sin_sq]; ring
    rw [hsq, Real.sqrt_sq hR_pos.le]
  have ht_rec : -Real.sqrt (10 - tmRho4 X) = t := by
    rw [hrho_X]
    have h1 : 10 - R = (-t) ^ 2 := by dsimp only [R]; ring
    rw [h1, Real.sqrt_sq hnt_pos.le, neg_neg]
  have hρ_rec : 10 + X 2 = ρ := by
    simp only [X, twistFwd4, mkVec4_two, torusX3]
    dsimp only [w, ρ]; ring
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hcX_eq : X 0 / tmRho4 X = cY * Real.cos α - sY * Real.sin α := by
    rw [hrho_X]; simp only [X, twistFwd4, mkVec4_zero]
    exact mul_div_cancel_left₀ _ hR_ne
  have hsX_eq : X 1 / tmRho4 X = cY * Real.sin α + sY * Real.cos α := by
    rw [hrho_X]; simp only [X, twistFwd4, mkVec4_one]
    exact mul_div_cancel_left₀ _ hR_ne
  have hcY_rec : (cY * Real.cos α - sY * Real.sin α) * Real.cos α +
      (cY * Real.sin α + sY * Real.cos α) * Real.sin α = cY := by
    calc (cY * Real.cos α - sY * Real.sin α) * Real.cos α +
          (cY * Real.sin α + sY * Real.cos α) * Real.sin α
        = cY * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
      _ = cY := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hsY_rec : -(cY * Real.cos α - sY * Real.sin α) * Real.sin α +
      (cY * Real.sin α + sY * Real.cos α) * Real.cos α = sY := by
    calc -(cY * Real.cos α - sY * Real.sin α) * Real.sin α +
          (cY * Real.sin α + sY * Real.cos α) * Real.cos α
        = sY * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
      _ = sY := by rw [Real.cos_sq_add_sin_sq, mul_one]
  unfold twistInv4
  dsimp only
  rw [ht_rec, hρ_rec, hcX_eq, hsX_eq]
  change mkVec4 t (ρ * ((cY * Real.cos α - sY * Real.sin α) * Real.cos α +
        (cY * Real.sin α + sY * Real.cos α) * Real.sin α))
      (ρ * (ε * (-(cY * Real.cos α - sY * Real.sin α) * Real.sin α +
        (cY * Real.sin α + sY * Real.cos α) * Real.cos α)))
      (X 3) = Y
  rw [hcY_rec, hsY_rec]
  have hw0 : ρ * cY = w 0 := mul_div_cancel₀ _ hrho_ne
  have hw1 : ρ * (ε * sY) = w 1 := by
    dsimp only [sY]
    calc ρ * (ε * (ε * (w 1 / ρ))) = ε ^ 2 * (ρ * (w 1 / ρ)) := by ring
      _ = w 1 := by rw [hε, one_mul, mul_div_cancel₀ _ hrho_ne]
  have hX3 : X 3 = w 2 := by simp [X, twistFwd4, torusY3, w]
  rw [hw0, hw1, hX3]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [t, w]

lemma twistInv4_mem_src {ε : ℝ} (hε : ε ^ 2 = 1) {X : Vec4} (hX : X ∈ twistTgtSet4) :
    twistInv4 ε X ∈ twistSrcSet4 := by
  let R := tmRho4 X
  let t := -Real.sqrt (10 - R)
  let α := twistAlpha t
  let ρ := 10 + X 2
  let cX := X 0 / R
  let sX := X 1 / R
  let cY := cX * Real.cos α + sX * Real.sin α
  let sY_eps := -cX * Real.sin α + sX * Real.cos α
  let Y := twistInv4 ε X
  have hR_gt9 : 9 < R := (tmRho4_bounds_of_mem (twistTgtSet4_subset_tm hX)).1
  have hrhoSq_pos : 0 < tmRhoSq4 X := lt_trans (by norm_num) hX.1
  have hR_lt10 : R < 10 := by
    calc R < Real.sqrt 100 := Real.sqrt_lt_sqrt hrhoSq_pos.le hX.2.1
      _ = 10 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h10R_pos : 0 < 10 - R := sub_pos.mpr hR_lt10
  have h10R_lt1 : 10 - R < 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (10 - R) := Real.sqrt_pos.mpr h10R_pos
  have hsqrt_lt1 : Real.sqrt (10 - R) < 1 := by
    calc Real.sqrt (10 - R) < Real.sqrt 1 := Real.sqrt_lt_sqrt h10R_pos.le h10R_lt1
      _ = 1 := Real.sqrt_one
  have hX2_sq : (X 2) ^ 2 < 1 / 16 := by nlinarith [sq_nonneg (X 3), hX.2.2]
  have hX2_abs : |X 2| < 1 / 4 := by
    have : |X 2| ^ 2 < (1 / 4 : ℝ) ^ 2 := by rw [sq_abs]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [(abs_lt.mp hX2_abs).1]
  have hR_ne : R ≠ 0 := ne_of_gt (lt_trans (by norm_num) hR_gt9)
  have hR_sq : R ^ 2 = (X 0) ^ 2 + (X 1) ^ 2 := by
    dsimp only [R]; rw [← tmRhoSq4_eq]; exact Real.sq_sqrt hrhoSq_pos.le
  have hcXsX : cX ^ 2 + sX ^ 2 = 1 := by
    dsimp only [cX, sX]
    rw [div_pow, div_pow, ← add_div, ← hR_sq, div_self (pow_ne_zero 2 hR_ne)]
  have hcYsY : cY ^ 2 + (ε * sY_eps) ^ 2 = 1 := by
    calc cY ^ 2 + (ε * sY_eps) ^ 2 = cY ^ 2 + ε ^ 2 * sY_eps ^ 2 := by ring
      _ = cY ^ 2 + sY_eps ^ 2 := by rw [hε, one_mul]
      _ = (cX ^ 2 + sX ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
          dsimp only [cY, sY_eps]; ring
      _ = 1 := by rw [hcXsX, Real.cos_sq_add_sin_sq, one_mul]
  have hrho_Y : torusRho3 (spaceProj4 Y) = ρ := by
    unfold torusRho3 torusRhoSq3
    have h0 : (spaceProj4 Y) 0 = ρ * cY := by simp [Y, twistInv4, R, t, α, ρ, cX, sX, cY]
    have h1 : (spaceProj4 Y) 1 = ρ * (ε * sY_eps) := by
      simp [Y, twistInv4, R, t, α, ρ, cX, sX, sY_eps]
    rw [h0, h1]
    have hsq : (ρ * cY) ^ 2 + (ρ * (ε * sY_eps)) ^ 2 = ρ ^ 2 := by
      calc (ρ * cY) ^ 2 + (ρ * (ε * sY_eps)) ^ 2
          = ρ ^ 2 * (cY ^ 2 + (ε * sY_eps) ^ 2) := by ring
        _ = ρ ^ 2 := by rw [hcYsY, mul_one]
    rw [hsq, Real.sqrt_sq hρ_pos.le]
  have hY0 : Y 0 = t := by simp [Y, twistInv4, t, R]
  refine ⟨by rw [hY0]; dsimp only [t]; linarith, by rw [hY0]; dsimp only [t]; linarith, ?_⟩
  unfold torusX3 torusY3
  rw [hrho_Y]
  have hY3 : (spaceProj4 Y) 2 = X 3 := by simp [Y, twistInv4]
  rw [hY3]
  have hρ_sub : ρ - 10 = X 2 := by dsimp only [ρ]; ring
  rw [hρ_sub]
  exact hX.2.2

lemma twistFwd4_comp_inv4 {ε : ℝ} (hε : ε ^ 2 = 1) {X : Vec4} (hX : X ∈ twistTgtSet4) :
    twistFwd4 ε (twistInv4 ε X) = X := by
  let R := tmRho4 X
  let t := -Real.sqrt (10 - R)
  let α := twistAlpha t
  let ρ := 10 + X 2
  let cX := X 0 / R
  let sX := X 1 / R
  let cY := cX * Real.cos α + sX * Real.sin α
  let sY_eps := -cX * Real.sin α + sX * Real.cos α
  let Y := twistInv4 ε X
  have hR_gt9 : 9 < R := (tmRho4_bounds_of_mem (twistTgtSet4_subset_tm hX)).1
  have hrhoSq_pos : 0 < tmRhoSq4 X := lt_trans (by norm_num) hX.1
  have hR_lt10 : R < 10 := by
    calc R < Real.sqrt 100 := Real.sqrt_lt_sqrt hrhoSq_pos.le hX.2.1
      _ = 10 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h10R_pos : 0 < 10 - R := sub_pos.mpr hR_lt10
  have hX2_sq : (X 2) ^ 2 < 1 / 16 := by nlinarith [sq_nonneg (X 3), hX.2.2]
  have hX2_abs : |X 2| < 1 / 4 := by
    have : |X 2| ^ 2 < (1 / 4 : ℝ) ^ 2 := by rw [sq_abs]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [(abs_lt.mp hX2_abs).1]
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have hR_pos : 0 < R := lt_trans (by norm_num) hR_gt9
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hR_sq : R ^ 2 = (X 0) ^ 2 + (X 1) ^ 2 := by
    dsimp only [R]; rw [← tmRhoSq4_eq]; exact Real.sq_sqrt hrhoSq_pos.le
  have hcXsX : cX ^ 2 + sX ^ 2 = 1 := by
    dsimp only [cX, sX]
    rw [div_pow, div_pow, ← add_div, ← hR_sq, div_self (pow_ne_zero 2 hR_ne)]
  have hcYsY : cY ^ 2 + (ε * sY_eps) ^ 2 = 1 := by
    calc cY ^ 2 + (ε * sY_eps) ^ 2 = cY ^ 2 + ε ^ 2 * sY_eps ^ 2 := by ring
      _ = cY ^ 2 + sY_eps ^ 2 := by rw [hε, one_mul]
      _ = (cX ^ 2 + sX ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
          dsimp only [cY, sY_eps]; ring
      _ = 1 := by rw [hcXsX, Real.cos_sq_add_sin_sq, one_mul]
  have hrho_Y : torusRho3 (spaceProj4 Y) = ρ := by
    unfold torusRho3 torusRhoSq3
    have h0 : (spaceProj4 Y) 0 = ρ * cY := by simp [Y, twistInv4, R, t, α, ρ, cX, sX, cY]
    have h1 : (spaceProj4 Y) 1 = ρ * (ε * sY_eps) := by
      simp [Y, twistInv4, R, t, α, ρ, cX, sX, sY_eps]
    rw [h0, h1]
    have hsq : (ρ * cY) ^ 2 + (ρ * (ε * sY_eps)) ^ 2 = ρ ^ 2 := by
      calc (ρ * cY) ^ 2 + (ρ * (ε * sY_eps)) ^ 2
          = ρ ^ 2 * (cY ^ 2 + (ε * sY_eps) ^ 2) := by ring
        _ = ρ ^ 2 := by rw [hcYsY, mul_one]
    rw [hsq, Real.sqrt_sq hρ_pos.le]
  have hY0 : Y 0 = t := by simp [Y, twistInv4, t, R]
  have hR_rec : 10 - (Y 0) ^ 2 = R := by
    rw [hY0]; dsimp only [t]
    rw [neg_sq, Real.sq_sqrt h10R_pos.le]; ring
  have hcY_div : (spaceProj4 Y) 0 / torusRho3 (spaceProj4 Y) = cY := by
    rw [hrho_Y]
    have h0 : (spaceProj4 Y) 0 = ρ * cY := by simp [Y, twistInv4, R, t, α, ρ, cX, sX, cY]
    rw [h0]; exact mul_div_cancel_left₀ _ hρ_ne
  have hsY_div : ε * ((spaceProj4 Y) 1 / torusRho3 (spaceProj4 Y)) = sY_eps := by
    rw [hrho_Y]
    have h1 : (spaceProj4 Y) 1 = ρ * (ε * sY_eps) := by
      simp [Y, twistInv4, R, t, α, ρ, cX, sX, sY_eps]
    rw [h1, mul_div_cancel_left₀ _ hρ_ne]
    calc ε * (ε * sY_eps) = ε ^ 2 * sY_eps := by ring
      _ = sY_eps := by rw [hε, one_mul]
  have hcX_rec : cY * Real.cos α - sY_eps * Real.sin α = cX := by
    calc cY * Real.cos α - sY_eps * Real.sin α
        = cX * (Real.cos α ^ 2 + Real.sin α ^ 2) := by dsimp only [cY, sY_eps]; ring
      _ = cX := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hsX_rec : cY * Real.sin α + sY_eps * Real.cos α = sX := by
    calc cY * Real.sin α + sY_eps * Real.cos α
        = sX * (Real.cos α ^ 2 + Real.sin α ^ 2) := by dsimp only [cY, sY_eps]; ring
      _ = sX := by rw [Real.cos_sq_add_sin_sq, mul_one]
  unfold twistFwd4
  dsimp only
  rw [hR_rec, hcY_div, hsY_div, hY0]
  change mkVec4 (R * (cY * Real.cos α - sY_eps * Real.sin α))
    (R * (cY * Real.sin α + sY_eps * Real.cos α))
    (torusX3 (spaceProj4 Y)) (torusY3 (spaceProj4 Y)) = X
  rw [hcX_rec, hsX_rec]
  have hX0 : R * cX = X 0 := mul_div_cancel₀ _ hR_ne
  have hX1 : R * sX = X 1 := mul_div_cancel₀ _ hR_ne
  have hX2 : torusX3 (spaceProj4 Y) = X 2 := by
    unfold torusX3; rw [hrho_Y]; dsimp only [ρ]; ring
  have hX3 : torusY3 (spaceProj4 Y) = X 3 := by simp [torusY3, Y, twistInv4]
  rw [hX0, hX1, hX2, hX3]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp

def twistRawChart4 (ε : ℝ) (hε : ε ^ 2 = 1) : OpenPartialHomeomorph Vec4 Vec4 where
  toFun := twistFwd4 ε
  invFun := twistInv4 ε
  source := twistSrcSet4
  target := twistTgtSet4
  map_source' _ hY := twistFwd4_mem_tgt hε hY
  map_target' _ hX := twistInv4_mem_src hε hX
  left_inv' _ hY := twistInv4_comp_fwd4 hε hY
  right_inv' _ hX := twistFwd4_comp_inv4 hε hX
  open_source := isOpen_twistSrcSet4
  open_target := isOpen_twistTgtSet4
  continuousOn_toFun := (contDiffOn_twistFwd4 ε).continuousOn
  continuousOn_invFun := (contDiffOn_twistInv4 ε).continuousOn

/-- Opposite-twist open partial homeomorphism `misnerConeOpens4 → taubMisnerOpens4`
for `ε ∈ {+1, -1}`. -/
def twistChart4 (ε : ℝ) (hε : ε ^ 2 = 1) :
    OpenPartialHomeomorph misnerConeOpens4 taubMisnerOpens4 :=
  ((opensSubtypePartialHomeomorph misnerConeOpens4).trans (twistRawChart4 ε hε)).trans
    (opensSubtypePartialHomeomorph taubMisnerOpens4).symm

lemma twistChart4_source {ε : ℝ} (hε : ε ^ 2 = 1) :
    (twistChart4 ε hε).source = {q : misnerConeOpens4 | q.1 ∈ twistSrcSet4} := by
  ext q
  change ((q ∈ (opensSubtypePartialHomeomorph misnerConeOpens4).source ∧ q.1 ∈ twistSrcSet4) ∧
      twistFwd4 ε q.1 ∈ (opensSubtypePartialHomeomorph taubMisnerOpens4).target) ↔
    q.1 ∈ twistSrcSet4
  rw [opensSubtypePartialHomeomorph_source, opensSubtypePartialHomeomorph_target]
  exact ⟨fun h => h.1.2,
    fun h => ⟨⟨Set.mem_univ q, h⟩, twistTgtSet4_subset_tm (twistFwd4_mem_tgt hε h)⟩⟩

lemma twistChart4_target {ε : ℝ} (hε : ε ^ 2 = 1) :
    (twistChart4 ε hε).target = {p : taubMisnerOpens4 | p.1 ∈ twistTgtSet4} := by
  ext p
  dsimp only [twistChart4, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.symm_symm, Set.mem_inter_iff, Set.mem_preimage]
  rw [opensSubtypePartialHomeomorph_source, opensSubtypePartialHomeomorph_target]
  exact ⟨fun h => h.2.1,
    fun (h : p.1 ∈ twistTgtSet4) =>
      ⟨Set.mem_univ p, h, twistSrcSet4_subset_cone (twistInv4_mem_src hε h)⟩⟩

lemma twistChart4_apply_val {ε : ℝ} (hε : ε ^ 2 = 1) {q : misnerConeOpens4}
    (hq : q.1 ∈ twistSrcSet4) :
    (twistChart4 ε hε q).1 = twistFwd4 ε q.1 := by
  have hmem : twistFwd4 ε q.1 ∈ (taubMisnerOpens4 : Set Vec4) :=
    twistTgtSet4_subset_tm (twistFwd4_mem_tgt hε hq)
  exact opensSubtypePartialHomeomorph_symm_val taubMisnerOpens4 hmem

lemma hasFDerivAt_twistFwd4 {ε : ℝ} (hε : ε ^ 2 = 1) {Y : Vec4} (hY : Y ∈ twistSrcSet4) :
    let t := Y 0
    let w := spaceProj4 Y
    let ρ := torusRho3 w
    let R := 10 - t ^ 2
    let α := twistAlpha t
    let cY := w 0 / ρ
    let sY := ε * (w 1 / ρ)
    let C := cY * Real.cos α - sY * Real.sin α
    let S := cY * Real.sin α + sY * Real.cos α
    let Lθ : Vec4 →L[ℝ] ℝ := (ε / 5) • dZ4 Y + (-(1 / (5 * t))) • dT4
    let L0 : Vec4 →L[ℝ] ℝ := ((-2 * t) * C) • dT4 - (R * S) • Lθ
    let L1 : Vec4 →L[ℝ] ℝ := ((-2 * t) * S) • dT4 + (R * C) • Lθ
    HasFDerivAt (twistFwd4 ε)
      (L0.smulRight (basisVec4 0) + L1.smulRight (basisVec4 1) +
       (dX4 Y).smulRight (basisVec4 2) + dY4.smulRight (basisVec4 3)) Y := by
  intro t w ρ R α cY sY C S Lθ L0 L1
  have ht_lt : t < 0 := hY.2.1
  have hnt_pos : 0 < -t := neg_pos.mpr ht_lt
  have hrhoSq_pos : 0 < torusRhoSq3 w :=
    lt_trans (by norm_num) (misnerConeSet4_rhoSq_gt (twistSrcSet4_subset_cone hY))
  have hrho_pos : 0 < ρ := Real.sqrt_pos.mpr hrhoSq_pos
  have hrho_ne : ρ ≠ 0 := ne_of_gt hrho_pos
  have hρ_sq : ρ ^ 2 = torusRhoSq3 w := Real.sq_sqrt hrhoSq_pos.le
  have hd_R : HasFDerivAt (fun Z : Vec4 => 10 - (Z 0) ^ 2) ((-2 * t) • dT4) Y := by
    have hsq := (dT4.hasFDerivAt (x := Y)).pow 2
    refine ((hasFDerivAt_const (10 : ℝ) Y).sub hsq).congr_fderiv ?_
    ext a; simp [dT4, t, EuclideanSpace.proj]
  have hd_α : HasFDerivAt (fun Z : Vec4 => twistAlpha (Z 0)) ((-(1 / (5 * t))) • dT4) Y := by
    have hlog := (Real.hasDerivAt_log (ne_of_gt hnt_pos)).comp_hasFDerivAt Y
      (dT4.hasFDerivAt (x := Y)).neg
    refine (hlog.const_mul (-(1 / 5 : ℝ))).congr_fderiv ?_
    ext a
    simp only [smul_apply, neg_apply, smul_eq_mul]
    have ht_ne : t ≠ 0 := ne_of_lt ht_lt
    field_simp
  have hd_ρ : HasFDerivAt (fun Z : Vec4 => torusRho3 (spaceProj4 Z)) (dX4 Y) Y := by
    simpa [Function.comp_def, dX4, w] using
      (hasFDerivAt_torusRho3 (w := w) hrhoSq_pos).comp Y spaceProj4.hasFDerivAt
  have hd_w0 : HasFDerivAt (fun Z : Vec4 => (spaceProj4 Z) 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp spaceProj4) Y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp spaceProj4).hasFDerivAt
  have hd_w1 : HasFDerivAt (fun Z : Vec4 => (spaceProj4 Z) 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp spaceProj4) Y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp spaceProj4).hasFDerivAt
  have hd_invρ : HasFDerivAt (fun Z : Vec4 => (torusRho3 (spaceProj4 Z))⁻¹)
      ((-(1 / ρ ^ 2)) • dX4 Y) Y :=
    ((hasDerivAt_inv hrho_ne).comp_hasFDerivAt Y hd_ρ).congr_fderiv (by
      ext a; simp only [smul_apply, smul_eq_mul]; ring)
  have hd_cY : HasFDerivAt
      (fun Z : Vec4 => (spaceProj4 Z) 0 / torusRho3 (spaceProj4 Z))
      ((-(w 1 / (5 * ρ))) • dZ4 Y) Y := by
    have hfn : (fun Z : Vec4 => (spaceProj4 Z) 0 / torusRho3 (spaceProj4 Z)) =
        fun Z : Vec4 => (spaceProj4 Z) 0 * (torusRho3 (spaceProj4 Z))⁻¹ := by
      funext Z; exact div_eq_mul_inv _ _
    rw [hfn]
    refine (hd_w0.mul hd_invρ).congr_fderiv ?_
    ext a
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      EuclideanSpace.proj, PiLp.proj_apply, dX4, dZ4]
    dsimp only [w, ρ] at *
    rw [dX3_apply, dZ3_apply, ← hρ_sq]
    have hsum_w : ((spaceProj4 Y) 0) ^ 2 + ((spaceProj4 Y) 1) ^ 2 =
        (torusRho3 (spaceProj4 Y)) ^ 2 := hρ_sq.symm
    field_simp
    linear_combination (-(spaceProj4 a) 0) * hsum_w
  have hd_sY : HasFDerivAt
      (fun Z : Vec4 => ε * ((spaceProj4 Z) 1 / torusRho3 (spaceProj4 Z)))
      ((ε * (w 0 / (5 * ρ))) • dZ4 Y) Y := by
    have hfn : (fun Z : Vec4 => ε * ((spaceProj4 Z) 1 / torusRho3 (spaceProj4 Z))) =
        fun Z : Vec4 => ε * ((spaceProj4 Z) 1 * (torusRho3 (spaceProj4 Z))⁻¹) := by
      funext Z; rw [div_eq_mul_inv]
    rw [hfn]
    refine ((hd_w1.mul hd_invρ).const_mul ε).congr_fderiv ?_
    ext a
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      EuclideanSpace.proj, PiLp.proj_apply, dX4, dZ4]
    dsimp only [w, ρ] at *
    rw [dX3_apply, dZ3_apply, ← hρ_sq]
    have hsum_w : ((spaceProj4 Y) 0) ^ 2 + ((spaceProj4 Y) 1) ^ 2 =
        (torusRho3 (spaceProj4 Y)) ^ 2 := hρ_sq.symm
    field_simp
    linear_combination (-ε * (spaceProj4 a) 1) * hsum_w
  have hd_cos := (Real.hasDerivAt_cos α).comp_hasFDerivAt Y hd_α
  have hd_sin := (Real.hasDerivAt_sin α).comp_hasFDerivAt Y hd_α
  have hd_C : HasFDerivAt
      (fun Z : Vec4 =>
        ((spaceProj4 Z) 0 / torusRho3 (spaceProj4 Z)) * Real.cos (twistAlpha (Z 0)) -
        (ε * ((spaceProj4 Z) 1 / torusRho3 (spaceProj4 Z))) * Real.sin (twistAlpha (Z 0)))
      ((-S) • Lθ) Y := by
    refine ((hd_cY.mul hd_cos).sub (hd_sY.mul hd_sin)).congr_fderiv ?_
    ext a
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Function.comp_apply, Lθ, S, cY, sY]
    dsimp only [α, t, w, ρ] at *
    field_simp
    ring_nf
    rw [hε]
    ring
  have hd_S : HasFDerivAt
      (fun Z : Vec4 =>
        ((spaceProj4 Z) 0 / torusRho3 (spaceProj4 Z)) * Real.sin (twistAlpha (Z 0)) +
        (ε * ((spaceProj4 Z) 1 / torusRho3 (spaceProj4 Z))) * Real.cos (twistAlpha (Z 0)))
      (C • Lθ) Y := by
    refine ((hd_cY.mul hd_sin).add (hd_sY.mul hd_cos)).congr_fderiv ?_
    ext a
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, Lθ, C, cY, sY]
    dsimp only [α, t, w, ρ] at *
    field_simp
    ring_nf
    rw [hε]
    ring
  have hd_0 : HasFDerivAt
      (fun Z : Vec4 => (10 - (Z 0) ^ 2) *
        (((spaceProj4 Z) 0 / torusRho3 (spaceProj4 Z)) * Real.cos (twistAlpha (Z 0)) -
         (ε * ((spaceProj4 Z) 1 / torusRho3 (spaceProj4 Z))) * Real.sin (twistAlpha (Z 0))))
      L0 Y := by
    refine (hd_R.mul hd_C).congr_fderiv ?_
    ext a; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, L0, R, C, cY, sY]; ring
  have hd_1 : HasFDerivAt
      (fun Z : Vec4 => (10 - (Z 0) ^ 2) *
        (((spaceProj4 Z) 0 / torusRho3 (spaceProj4 Z)) * Real.sin (twistAlpha (Z 0)) +
         (ε * ((spaceProj4 Z) 1 / torusRho3 (spaceProj4 Z))) * Real.cos (twistAlpha (Z 0))))
      L1 Y := by
    refine (hd_R.mul hd_S).congr_fderiv ?_
    ext a; simp only [add_apply, smul_apply, smul_eq_mul, L1, R, S, cY, sY]; ring
  have hd_2 : HasFDerivAt (fun Z : Vec4 => torusX3 (spaceProj4 Z)) (dX4 Y) Y := by
    simpa [Function.comp_def, dX4, w] using
      (hasFDerivAt_torusX3 (w := w) hrhoSq_pos).comp Y spaceProj4.hasFDerivAt
  have hd_3 : HasFDerivAt (fun Z : Vec4 => torusY3 (spaceProj4 Z)) dY4 Y :=
    (hasFDerivAt_torusY3 (spaceProj4 Y)).comp Y spaceProj4.hasFDerivAt
  exact hasFDerivAt_mkVec4 hd_0 hd_1 hd_2 hd_3

lemma twistFwd4_coframe_pullback {ε : ℝ} (hε : ε ^ 2 = 1) {Y : Vec4} (hY : Y ∈ twistSrcSet4)
    (a : Vec4) :
    let X := twistFwd4 ε Y
    let dX := fderiv ℝ (twistFwd4 ε) Y a
    tmV4 X = -(Y 0) ^ 2 ∧
    tmDV4 X dX = -2 * (Y 0) * (a 0) ∧
    tmDPsi4 X dX = ε * dZ3 (spaceProj4 Y) (spaceProj4 a) - (a 0) / (Y 0) ∧
    dX 2 = dX3 (spaceProj4 Y) (spaceProj4 a) ∧
    dX 3 = dY3 (spaceProj4 a) := by
  intro X dX
  let t := Y 0
  let w := spaceProj4 Y
  let ρ := torusRho3 w
  let R := 10 - t ^ 2
  let α := twistAlpha t
  let cY := w 0 / ρ
  let sY := ε * (w 1 / ρ)
  let C := cY * Real.cos α - sY * Real.sin α
  let S := cY * Real.sin α + sY * Real.cos α
  have ht_gt : -1 < t := hY.1
  have ht_lt : t < 0 := hY.2.1
  have ht_sq_lt1 : t ^ 2 < 1 := by nlinarith
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hrhoSq_pos : 0 < torusRhoSq3 w :=
    lt_trans (by norm_num) (misnerConeSet4_rhoSq_gt (twistSrcSet4_subset_cone hY))
  have hrho_ne : ρ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrhoSq_pos)
  have hρ_sq : ρ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := Real.sq_sqrt hrhoSq_pos.le
  have hcYsY : cY ^ 2 + sY ^ 2 = 1 := by
    dsimp only [cY, sY]
    have h1 : (w 0 / ρ) ^ 2 + (ε * (w 1 / ρ)) ^ 2 =
        ((w 0) ^ 2 + ε ^ 2 * (w 1) ^ 2) / ρ ^ 2 := by ring
    rw [h1, hε, one_mul, ← hρ_sq, div_self (pow_ne_zero 2 hrho_ne)]
  have hCS : C ^ 2 + S ^ 2 = 1 := by
    calc C ^ 2 + S ^ 2 = (cY ^ 2 + sY ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
          dsimp only [C, S]; ring
      _ = 1 := by rw [hcYsY, Real.cos_sq_add_sin_sq, one_mul]
  have hX0 : X 0 = R * C := by simp [X, twistFwd4, t, w, ρ, R, α, cY, sY, C]
  have hX1 : X 1 = R * S := by simp [X, twistFwd4, t, w, ρ, R, α, cY, sY, S]
  have hrhoSq_X : tmRhoSq4 X = R ^ 2 := by
    rw [tmRhoSq4_eq, hX0, hX1]
    calc (R * C) ^ 2 + (R * S) ^ 2 = R ^ 2 * (C ^ 2 + S ^ 2) := by ring
      _ = R ^ 2 := by rw [hCS, mul_one]
  have hrho_X : tmRho4 X = R := by
    unfold tmRho4 torusRho3
    change Real.sqrt (tmRhoSq4 X) = R
    rw [hrhoSq_X, Real.sqrt_sq hR_pos.le]
  have hfd := (hasFDerivAt_twistFwd4 hε hY).fderiv
  have hdX0 : dX 0 = (-2 * t * C) * (a 0) - (R * S) * ((ε / 5) * dZ3 w (spaceProj4 a) - (a 0) / (5 * t)) := by
    dsimp only [dX]
    rw [hfd]
    simp [dT4, dZ4, basisVec4, EuclideanSpace.proj, t, w, ρ, R, α, cY, sY, C, S]
    ring
  have hdX1 : dX 1 = (-2 * t * S) * (a 0) + (R * C) * ((ε / 5) * dZ3 w (spaceProj4 a) - (a 0) / (5 * t)) := by
    dsimp only [dX]
    rw [hfd]
    simp [dT4, dZ4, basisVec4, EuclideanSpace.proj, t, w, ρ, R, α, cY, sY, C, S]
    ring
  have hdX2 : dX 2 = dX3 w (spaceProj4 a) := by
    dsimp only [dX]; rw [hfd]; simp [dX4, basisVec4, w]
  have hdX3 : dX 3 = dY3 (spaceProj4 a) := by
    dsimp only [dX]; rw [hfd]; simp [dY4, basisVec4]
  refine ⟨?_, ?_, ?_, hdX2, hdX3⟩
  · unfold tmV4; rw [hrho_X]; dsimp only [R, t]; ring
  · rw [tmDV4_apply, hrho_X, hX0, hX1, hdX0, hdX1]
    have hnum : R * C * ((-2 * t * C) * a 0 -
          R * S * (ε / 5 * dZ3 w (spaceProj4 a) - a 0 / (5 * t))) +
        R * S * ((-2 * t * S) * a 0 +
          R * C * (ε / 5 * dZ3 w (spaceProj4 a) - a 0 / (5 * t))) =
        R * (-2 * t * (C ^ 2 + S ^ 2) * a 0) := by ring
    rw [hnum, hCS, mul_div_cancel_left₀ _ hR_ne]; ring
  · rw [tmDPsi4_apply, hrhoSq_X, hX0, hX1, hdX0, hdX1]
    have hnum : 5 * (-(R * S) * ((-2 * t * C) * a 0 -
          R * S * (ε / 5 * dZ3 w (spaceProj4 a) - a 0 / (5 * t))) +
        R * C * ((-2 * t * S) * a 0 +
          R * C * (ε / 5 * dZ3 w (spaceProj4 a) - a 0 / (5 * t)))) =
        R ^ 2 * ((C ^ 2 + S ^ 2) * (ε * dZ3 w (spaceProj4 a) - a 0 / t)) := by ring
    rw [hnum, hCS, one_mul, mul_div_cancel_left₀ _ (pow_ne_zero 2 hR_ne)]

lemma twistChart4_isLocalIsometry {ε : ℝ} (hε : ε ^ 2 = 1) :
    misnerConeMetric4.IsLocalIsometry taubMisnerMetric4 (twistChart4 ε hε) := by
  let e_M := opensSubtypePartialHomeomorph misnerConeOpens4
  let e_T := opensSubtypePartialHomeomorph taubMisnerOpens4
  let e := twistChart4 ε hε
  have hsm_fwd : ContMDiffOn I₄ I₄ ∞ e e.source := by
    intro q hq
    have hq_raw : q.1 ∈ twistSrcSet4 := by rwa [twistChart4_source hε] at hq
    have hc_raw : ContMDiffAt I₄ I₄ ∞ (twistFwd4 ε) q.1 :=
      ((contDiffOn_twistFwd4 ε).contDiffAt
        (isOpen_twistSrcSet4.mem_nhds hq_raw)).contMDiffAt
    have hmem : twistFwd4 ε q.1 ∈ e_T.target := by
      rw [opensSubtypePartialHomeomorph_target]
      exact twistTgtSet4_subset_tm (twistFwd4_mem_tgt hε hq_raw)
    have hc_symm : ContMDiffAt I₄ I₄ ∞ e_T.symm (twistFwd4 ε q.1) :=
      (opensSubtypePartialHomeomorph_symm_contMDiffOn taubMisnerOpens4).contMDiffAt
        (e_T.open_target.mem_nhds hmem)
    exact ((hc_symm.comp q
      (hc_raw.comp q (contMDiff_subtype_val (n := ∞)).contMDiffAt))).contMDiffWithinAt
  have hsm_inv : ContMDiffOn I₄ I₄ ∞ e.symm e.target := by
    intro p hp
    have hp_raw : p.1 ∈ twistTgtSet4 := by rwa [twistChart4_target hε] at hp
    have hc_raw : ContMDiffAt I₄ I₄ ∞ (twistInv4 ε) p.1 :=
      ((contDiffOn_twistInv4 ε).contDiffAt
        (isOpen_twistTgtSet4.mem_nhds hp_raw)).contMDiffAt
    have hmem : twistInv4 ε p.1 ∈ e_M.target := by
      rw [opensSubtypePartialHomeomorph_target]
      exact twistSrcSet4_subset_cone (twistInv4_mem_src hε hp_raw)
    have hc_symm : ContMDiffAt I₄ I₄ ∞ e_M.symm (twistInv4 ε p.1) :=
      (opensSubtypePartialHomeomorph_symm_contMDiffOn misnerConeOpens4).contMDiffAt
        (e_M.open_target.mem_nhds hmem)
    have hcomp := hc_symm.comp p (hc_raw.comp p (contMDiff_subtype_val (n := ∞)).contMDiffAt)
    refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [e.open_target.mem_nhds hp] with r _
    ext1
    change (e_M.symm (twistInv4 ε (e_T.symm.symm r))).1 =
      (e_M.symm (twistInv4 ε r.1)).1
    rfl
  refine ⟨hsm_fwd, hsm_inv, fun q hq (u : Vec4) (v : Vec4) => ?_⟩
  have hq_raw : q.1 ∈ twistSrcSet4 := by rwa [twistChart4_source hε] at hq
  have hmf (a : Vec4) : (mfderiv I₄ I₄ e q a : Vec4) = fderiv ℝ (twistFwd4 ε) q.1 a := by
    let g_vec : Vec4 → Vec4 := fun Y => (e (e_M.symm Y)).1
    have hfn : ((Subtype.val : taubMisnerOpens4 → Vec4) ∘ e) =
        (g_vec ∘ (Subtype.val : misnerConeOpens4 → Vec4)) := by
      funext r
      change (e r).1 = (e (e_M.symm r.1)).1
      have hr_src : r ∈ e_M.source := by
        rw [opensSubtypePartialHomeomorph_source]; exact Set.mem_univ r
      have hleft : e_M.symm r.1 = r := e_M.left_inv hr_src
      rw [hleft]
    have hev : g_vec =ᶠ[𝓝 q.1] twistFwd4 ε := by
      filter_upwards [isOpen_twistSrcSet4.mem_nhds hq_raw] with Y hY
      have hY_cone : Y ∈ (misnerConeOpens4 : Set Vec4) := twistSrcSet4_subset_cone hY
      have hval : (e_M.symm Y).1 = Y :=
        opensSubtypePartialHomeomorph_symm_val misnerConeOpens4 hY_cone
      have hsym_src : (e_M.symm Y).1 ∈ twistSrcSet4 := by rwa [hval]
      change (e (e_M.symm Y)).1 = twistFwd4 ε Y
      rw [twistChart4_apply_val hε hsym_src, hval]
    have hfd_raw := hasFDerivAt_twistFwd4 hε hq_raw
    have hfd_g := hfd_raw.congr_of_eventuallyEq hev
    have hmd_val : MDifferentiableAt I₄ I₄ (Subtype.val : taubMisnerOpens4 → Vec4) (e q) :=
      (contMDiff_subtype_val (n := ∞) (e q)).mdifferentiableAt (by simp)
    have hmd_e : MDifferentiableAt I₄ I₄ e q :=
      (hsm_fwd.contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp_apply q hmd_val hmd_e a
    rw [opens_mfderiv_subtypeVal taubMisnerOpens4 (e q)] at h1
    have hmd_g : MDifferentiableAt I₄ I₄ g_vec q.1 :=
      mdifferentiableAt_iff_differentiableAt.mpr hfd_g.differentiableAt
    have hmd_sub : MDifferentiableAt I₄ I₄ (Subtype.val : misnerConeOpens4 → Vec4) q :=
      (contMDiff_subtype_val (n := ∞) q).mdifferentiableAt (by simp)
    have h2 : mfderiv I₄ I₄ ((Subtype.val : taubMisnerOpens4 → Vec4) ∘ e) q a =
        fderiv ℝ (twistFwd4 ε) q.1 a := by
      rw [hfn, mfderiv_comp_apply q hmd_g hmd_sub a,
        opens_mfderiv_subtypeVal misnerConeOpens4 q a, mfderiv_eq_fderiv,
        hfd_g.fderiv, hfd_raw.fderiv]
      rfl
    exact h1.symm.trans h2
  change taubMisnerBilin4 (e q).1 (mfderiv I₄ I₄ e q u : Vec4) (mfderiv I₄ I₄ e q v : Vec4) =
    misnerConeBilin4 q.1 u v
  rw [twistChart4_apply_val hε hq_raw, hmf u, hmf v]
  obtain ⟨hV, hdVu, hdPsiu, h2u, h3u⟩ := twistFwd4_coframe_pullback hε hq_raw u
  obtain ⟨_, hdVv, hdPsiv, h2v, h3v⟩ := twistFwd4_coframe_pullback hε hq_raw v
  rw [taubMisnerBilin4_apply, misnerConeBilin4_apply,
    hV, hdVu, hdVv, hdPsiu, hdPsiv, h2u, h2v, h3u, h3v]
  have ht_ne : q.1 0 ≠ 0 := ne_of_lt hq_raw.2.1
  calc -(1 / 2 : ℝ) *
        (-2 * q.1 0 * u 0 * (ε * dZ3 (spaceProj4 q.1) (spaceProj4 v) - v 0 / q.1 0) +
         (ε * dZ3 (spaceProj4 q.1) (spaceProj4 u) - u 0 / q.1 0) * (-2 * q.1 0 * v 0)) -
        -(q.1 0) ^ 2 *
          ((ε * dZ3 (spaceProj4 q.1) (spaceProj4 u) - u 0 / q.1 0) *
           (ε * dZ3 (spaceProj4 q.1) (spaceProj4 v) - v 0 / q.1 0)) +
        dX3 (spaceProj4 q.1) (spaceProj4 u) * dX3 (spaceProj4 q.1) (spaceProj4 v) +
        dY3 (spaceProj4 u) * dY3 (spaceProj4 v)
      = -u 0 * v 0 +
        dX3 (spaceProj4 q.1) (spaceProj4 u) * dX3 (spaceProj4 q.1) (spaceProj4 v) +
        dY3 (spaceProj4 u) * dY3 (spaceProj4 v) +
        ε ^ 2 * (q.1 0) ^ 2 *
          (dZ3 (spaceProj4 q.1) (spaceProj4 u) * dZ3 (spaceProj4 q.1) (spaceProj4 v)) := by
        field_simp; ring
    _ = -u 0 * v 0 +
        dX3 (spaceProj4 q.1) (spaceProj4 u) * dX3 (spaceProj4 q.1) (spaceProj4 v) +
        dY3 (spaceProj4 u) * dY3 (spaceProj4 v) +
        (q.1 0) ^ 2 *
          (dZ3 (spaceProj4 q.1) (spaceProj4 u) * dZ3 (spaceProj4 q.1) (spaceProj4 v)) := by
        rw [hε, one_mul]

lemma twistChart4_preserves_orient {ε : ℝ} (hε : ε ^ 2 = 1) :
    misnerConeOrient4.Preserves taubMisnerOrient4 (twistChart4 ε hε) := by
  let e := twistChart4 ε hε
  have hiso := twistChart4_isLocalIsometry hε
  intro q hq
  have hq_raw : q.1 ∈ twistSrcSet4 := by rwa [twistChart4_source hε] at hq
  have hmf : (mfderiv I₄ I₄ e q (basisVec4 0) : Vec4) =
      fderiv ℝ (twistFwd4 ε) q.1 (basisVec4 0) := by
    let e_M := opensSubtypePartialHomeomorph misnerConeOpens4
    let g_vec : Vec4 → Vec4 := fun Y => (e (e_M.symm Y)).1
    have hfn : ((Subtype.val : taubMisnerOpens4 → Vec4) ∘ e) =
        (g_vec ∘ (Subtype.val : misnerConeOpens4 → Vec4)) := by
      funext r
      change (e r).1 = (e (e_M.symm r.1)).1
      have hr_src : r ∈ e_M.source := by
        rw [opensSubtypePartialHomeomorph_source]; exact Set.mem_univ r
      have hleft : e_M.symm r.1 = r := e_M.left_inv hr_src
      rw [hleft]
    have hev : g_vec =ᶠ[𝓝 q.1] twistFwd4 ε := by
      filter_upwards [isOpen_twistSrcSet4.mem_nhds hq_raw] with Y hY
      have hY_cone : Y ∈ (misnerConeOpens4 : Set Vec4) := twistSrcSet4_subset_cone hY
      have hval : (e_M.symm Y).1 = Y :=
        opensSubtypePartialHomeomorph_symm_val misnerConeOpens4 hY_cone
      have hsym_src : (e_M.symm Y).1 ∈ twistSrcSet4 := by rwa [hval]
      change (e (e_M.symm Y)).1 = twistFwd4 ε Y
      rw [twistChart4_apply_val hε hsym_src, hval]
    have hfd_raw := hasFDerivAt_twistFwd4 hε hq_raw
    have hfd_g := hfd_raw.congr_of_eventuallyEq hev
    have hmd_val : MDifferentiableAt I₄ I₄ (Subtype.val : taubMisnerOpens4 → Vec4) (e q) :=
      (contMDiff_subtype_val (n := ∞) (e q)).mdifferentiableAt (by simp)
    have hmd_e : MDifferentiableAt I₄ I₄ e q :=
      (hiso.1.contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp_apply q hmd_val hmd_e (basisVec4 0)
    rw [opens_mfderiv_subtypeVal taubMisnerOpens4 (e q)] at h1
    have hmd_g : MDifferentiableAt I₄ I₄ g_vec q.1 :=
      mdifferentiableAt_iff_differentiableAt.mpr hfd_g.differentiableAt
    have hmd_sub : MDifferentiableAt I₄ I₄ (Subtype.val : misnerConeOpens4 → Vec4) q :=
      (contMDiff_subtype_val (n := ∞) q).mdifferentiableAt (by simp)
    have h2 : mfderiv I₄ I₄ ((Subtype.val : taubMisnerOpens4 → Vec4) ∘ e) q (basisVec4 0) =
        fderiv ℝ (twistFwd4 ε) q.1 (basisVec4 0) := by
      rw [hfn, mfderiv_comp_apply q hmd_g hmd_sub (basisVec4 0),
        opens_mfderiv_subtypeVal misnerConeOpens4 q (basisVec4 0), mfderiv_eq_fderiv,
        hfd_g.fderiv, hfd_raw.fderiv]
      rfl
    exact h1.symm.trans h2
  change taubMisnerBilin4 (e q).1 (taubMisnerOrientVec4 (e q).1)
    (mfderiv I₄ I₄ e q (basisVec4 0) : Vec4) < 0
  have hrhoSq_pos : 0 < tmRhoSq4 (e q).1 := lt_trans (by norm_num) (e q).2.1
  have hdV_T : tmDV4 (e q).1 (taubMisnerOrientVec4 (e q).1) = 5 := by
    simp [taubMisnerOrientVec4, tmDV4_tmVecV4 hrhoSq_pos, tmDV4_tmVecPsi4]
  have hdPsi_T : tmDPsi4 (e q).1 (taubMisnerOrientVec4 (e q).1) = 1 := by
    simp [taubMisnerOrientVec4, tmDPsi4_tmVecV4, tmDPsi4_tmVecPsi4 hrhoSq_pos]
  have hT2 : (taubMisnerOrientVec4 (e q).1) 2 = 0 := by
    simp [taubMisnerOrientVec4, tmVecV4, tmVecPsi4]
  have hT3 : (taubMisnerOrientVec4 (e q).1) 3 = 0 := by
    simp [taubMisnerOrientVec4, tmVecV4, tmVecPsi4]
  rw [hmf, taubMisnerBilin4_apply, hdV_T, hdPsi_T, hT2, hT3]
  rw [twistChart4_apply_val hε hq_raw]
  obtain ⟨hV, hdVu, hdPsiu, _, _⟩ := twistFwd4_coframe_pullback hε hq_raw (basisVec4 0)
  have hsp0 : spaceProj4 (basisVec4 0) = 0 := by
    refine PiLp.ext fun i => ?_; fin_cases i <;> simp [basisVec4]
  have hb0 : (basisVec4 0) 0 = 1 := by simp [basisVec4]
  rw [hV, hdVu, hdPsiu, hsp0, map_zero, hb0]
  have ht_lt : q.1 0 < 0 := hq_raw.2.1
  have ht_ne : q.1 0 ≠ 0 := ne_of_lt ht_lt
  have hval : -(1 / 2 : ℝ) * (5 * (ε * 0 - 1 / q.1 0) + 1 * (-2 * q.1 0 * 1)) -
      -(q.1 0) ^ 2 * (1 * (ε * 0 - 1 / q.1 0)) + 0 * (fderiv ℝ (twistFwd4 ε) q.1 (basisVec4 0)) 2 +
      0 * (fderiv ℝ (twistFwd4 ε) q.1 (basisVec4 0)) 3 = (5 : ℝ) / (2 * q.1 0) := by
    field_simp; ring
  rw [hval]
  exact div_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg (by norm_num) ht_lt)

/-! ### 4c. Gluing Attachment Charts onto Any MGHD and Topological Hausdorffness via Winding Obstruction -/

lemma isLocalIsometry_trans4
    {M₁ M₂ M₃ : Type*}
    [TopologicalSpace M₁] [ChartedSpace Vec4 M₁] [IsManifold I₄ ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace Vec4 M₂] [IsManifold I₄ ∞ M₂]
    [TopologicalSpace M₃] [ChartedSpace Vec4 M₃] [IsManifold I₄ ∞ M₃]
    {g₁ : LorentzianMetric I₄ M₁} {g₂ : LorentzianMetric I₄ M₂} {g₃ : LorentzianMetric I₄ M₃}
    {e₁ : OpenPartialHomeomorph M₁ M₂} {e₂ : OpenPartialHomeomorph M₂ M₃}
    (h₁ : g₁.IsLocalIsometry g₂ e₁) (h₂ : g₂.IsLocalIsometry g₃ e₂) :
    g₁.IsLocalIsometry g₃ (e₁.trans e₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact ((h₂.1.contMDiffAt (e₂.open_source.mem_nhds hx.2)).comp x
      (h₁.1.contMDiffAt (e₁.open_source.mem_nhds hx.1))).contMDiffWithinAt
  · intro z hz
    exact ((h₁.2.1.contMDiffAt (e₁.open_target.mem_nhds hz.2)).comp z
      (h₂.2.1.contMDiffAt (e₂.open_target.mem_nhds hz.1))).contMDiffWithinAt
  · intro x hx u v
    have hmd₁ : MDifferentiableAt I₄ I₄ e₁ x :=
      (h₁.1.contMDiffAt (e₁.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp)
    have hmd₂ : MDifferentiableAt I₄ I₄ e₂ (e₁ x) :=
      (h₂.1.contMDiffAt (e₂.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp)
    change g₃.form (e₂ (e₁ x))
      (mfderiv I₄ I₄ (e₂ ∘ e₁) x u) (mfderiv I₄ I₄ (e₂ ∘ e₁) x v) = g₁.form x u v
    rw [mfderiv_comp_apply x hmd₂ hmd₁ u, mfderiv_comp_apply x hmd₂ hmd₁ v,
      h₂.2.2 (e₁ x) hx.2, h₁.2.2 x hx.1]

lemma preserves_trans4
    {M₁ M₂ M₃ : Type*}
    [TopologicalSpace M₁] [ChartedSpace Vec4 M₁] [IsManifold I₄ ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace Vec4 M₂] [IsManifold I₄ ∞ M₂]
    [TopologicalSpace M₃] [ChartedSpace Vec4 M₃] [IsManifold I₄ ∞ M₃]
    {g₁ : LorentzianMetric I₄ M₁} {g₂ : LorentzianMetric I₄ M₂} {g₃ : LorentzianMetric I₄ M₃}
    {T₁ : TimeOrientation g₁} {T₂ : TimeOrientation g₂} {T₃ : TimeOrientation g₃}
    {e₁ : OpenPartialHomeomorph M₁ M₂} {e₂ : OpenPartialHomeomorph M₂ M₃}
    (h₁ : g₁.IsLocalIsometry g₂ e₁) (h₂ : g₂.IsLocalIsometry g₃ e₂)
    (o₁ : T₁.Preserves T₂ e₁) (o₂ : T₂.Preserves T₃ e₂) :
    T₁.Preserves T₃ (e₁.trans e₂) := by
  intro x hx
  have hmd₁ : MDifferentiableAt I₄ I₄ e₁ x :=
    (h₁.1.contMDiffAt (e₁.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp)
  have hmd₂ : MDifferentiableAt I₄ I₄ e₂ (e₁ x) :=
    (h₂.1.contMDiffAt (e₂.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp)
  change g₃.form (e₂ (e₁ x)) (T₃.field (e₂ (e₁ x)))
    (mfderiv I₄ I₄ (e₂ ∘ e₁) x (T₁.field x)) < 0
  rw [mfderiv_comp_apply x hmd₂ hmd₁ (T₁.field x)]
  let u₂ := mfderiv I₄ I₄ e₁ x (T₁.field x)
  let d₂ := mfderiv I₄ I₄ e₂ (e₁ x)
  have htt₂ : g₃.form (e₂ (e₁ x)) (d₂ (T₂.field (e₁ x))) (d₂ (T₂.field (e₁ x))) < 0 :=
    (h₂.2.2 (e₁ x) hx.2 _ _).trans_lt (T₂.timelike (e₁ x))
  have hts₃ : g₃.form (e₂ (e₁ x)) (d₂ (T₂.field (e₁ x))) (T₃.field (e₂ (e₁ x))) < 0 := by
    rw [g₃.symmetric]; exact o₂ (e₁ x) hx.2
  have huu₃ : g₃.form (e₂ (e₁ x)) (d₂ u₂) (d₂ u₂) < 0 :=
    (h₂.2.2 (e₁ x) hx.2 u₂ u₂).trans_lt
      ((h₁.2.2 x hx.1 _ _).trans_lt (T₁.timelike x))
  have htu₃ : g₃.form (e₂ (e₁ x)) (d₂ (T₂.field (e₁ x))) (d₂ u₂) < 0 :=
    (h₂.2.2 (e₁ x) hx.2 _ _).trans_lt (o₁ x hx.1)
  have hnz : d₂ u₂ ≠ 0 := fun h0 => by rw [h0, map_zero] at huu₃; exact lt_irrefl 0 huu₃
  exact g₃.pair_neg_of_future htt₂ (T₃.timelike _) hts₃ ⟨huu₃.le, htu₃.le⟩ hnz

lemma push_chronological_of_full_isometry4
    {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace Vec4 M₁] [IsManifold I₄ ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace Vec4 M₂] [IsManifold I₄ ∞ M₂]
    {g₁ : LorentzianMetric I₄ M₁} {g₂ : LorentzianMetric I₄ M₂}
    {T₁ : TimeOrientation g₁} {T₂ : TimeOrientation g₂}
    {ι : M₁ → M₂} (hsm : ContMDiff I₄ I₄ ∞ ι)
    (hiso : ∀ (x : M₁) (u v : TangentSpace I₄ x),
      g₂.form (ι x) (mfderiv I₄ I₄ ι x u) (mfderiv I₄ I₄ ι x v) = g₁.form x u v)
    (hori : ∀ x : M₁,
      g₂.form (ι x) (T₂.field (ι x)) (mfderiv I₄ I₄ ι x (T₁.field x)) < 0)
    {p q : M₁} (h : T₁.Chronological p q) :
    T₂.Chronological (ι p) (ι q) := by
  have hpiece : ∀ {a b : M₁}, T₁.TimelikePiece a b → T₂.TimelikePiece (ι a) (ι b) := by
    rintro a b ⟨c, hc⟩
    let c' : SmoothCurvePiece I₄ (ι a) (ι b) :=
      { start := c.start, finish := c.finish, ordered := c.ordered
        curve := ι ∘ c.curve
        start_eq := congrArg ι c.start_eq
        finish_eq := congrArg ι c.finish_eq
        smooth := fun t ht => (hsm (c.curve t)).comp t (c.smooth t ht) }
    refine ⟨c', fun t ht => (c'.smooth t ht).contMDiffWithinAt, fun t ht => ?_⟩
    let x := c.curve t
    let v := curveVelocity (I := I₄) c.curve t
    let d := mfderiv I₄ I₄ ι x
    have hvel : curveVelocity (I := I₄) (ι ∘ c.curve) t = d v :=
      mfderiv_comp_apply t ((hsm x).mdifferentiableAt (by simp))
        ((c.smooth t ht).mdifferentiableAt (by simp)) (1 : ℝ)
    change g₂.form (ι x) (curveVelocity (I := I₄) (ι ∘ c.curve) t)
        (curveVelocity (I := I₄) (ι ∘ c.curve) t) < 0 ∧
      g₂.form (ι x) (T₂.field (ι x)) (curveVelocity (I := I₄) (ι ∘ c.curve) t) < 0
    rw [hvel]
    have hvv : g₂.form (ι x) (d v) (d v) < 0 := (hiso x v v).trans_lt (hc.2 t ht).1
    have htt : g₂.form (ι x) (d (T₁.field x)) (d (T₁.field x)) < 0 :=
      (hiso x _ _).trans_lt (T₁.timelike x)
    have htv : g₂.form (ι x) (d (T₁.field x)) (d v) < 0 :=
      (hiso x _ _).trans_lt (hc.2 t ht).2
    have hts : g₂.form (ι x) (d (T₁.field x)) (T₂.field (ι x)) < 0 := by
      rw [g₂.symmetric]; exact hori x
    have hnz : d v ≠ 0 := fun h0 => by rw [h0, map_zero] at hvv; exact lt_irrefl 0 hvv
    exact ⟨hvv, g₂.pair_neg_of_future htt (T₂.timelike (ι x)) hts ⟨hvv.le, htv.le⟩ hnz⟩
  induction h with
  | single hp => exact Relation.TransGen.single (hpiece hp)
  | tail _ hp ih => exact Relation.TransGen.tail ih (hpiece hp)

lemma misnerCone_chronological_of_vec4_curve
    {a b : ℝ} (hab : a < b) (γ_vec v_vec : ℝ → Vec4)
    (hcd : ContDiff ℝ ∞ γ_vec)
    (hderiv : ∀ s ∈ Icc a b, HasDerivAt γ_vec (v_vec s) s)
    (hmem : ∀ s ∈ Icc a b, γ_vec s ∈ misnerConeSet4)
    (htl : ∀ s ∈ Icc a b,
      misnerConeBilin4 (γ_vec s) (v_vec s) (v_vec s) < 0 ∧
      0 < (v_vec s) 0) :
    misnerConeOrient4.Chronological
      ⟨γ_vec a, hmem a (left_mem_Icc.mpr hab.le)⟩
      ⟨γ_vec b, hmem b (right_mem_Icc.mpr hab.le)⟩ := by
  let e_O := opensSubtypePartialHomeomorph misnerConeOpens4
  let γ (s : ℝ) : misnerConeOpens4 :=
    if h : γ_vec s ∈ misnerConeSet4 then ⟨γ_vec s, h⟩
    else ⟨misnerConeCenterPt4, misnerConeCenterPt4_mem⟩
  have hU_open : IsOpen {u : ℝ | γ_vec u ∈ misnerConeSet4} :=
    isOpen_misnerConeSet4.preimage hcd.continuous
  have hγ_sm : ∀ s ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ s := by
    intro s hs
    have hs_tgt : γ_vec s ∈ e_O.target := by
      rw [opensSubtypePartialHomeomorph_target]; exact hmem s hs
    have hsym : ContMDiffAt I₄ I₄ ∞ e_O.symm (γ_vec s) :=
      (opensSubtypePartialHomeomorph_symm_contMDiffOn misnerConeOpens4).contMDiffAt
        (e_O.open_target.mem_nhds hs_tgt)
    refine (hsym.comp s hcd.contDiffAt.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds (hmem s hs)] with u hu
    dsimp only [γ, Function.comp_apply]
    rw [dite_eq_left hu]
    exact (opensSubtypePartialHomeomorph_symm_eq misnerConeOpens4 hu).symm
  let p_start : misnerConeOpens4 := ⟨γ_vec a, hmem a (left_mem_Icc.mpr hab.le)⟩
  let p_finish : misnerConeOpens4 := ⟨γ_vec b, hmem b (right_mem_Icc.mpr hab.le)⟩
  let c : SmoothCurvePiece I₄ p_start p_finish :=
    { start := a, finish := b, ordered := hab, curve := γ
      start_eq := dite_eq_left (hmem a (left_mem_Icc.mpr hab.le))
      finish_eq := dite_eq_left (hmem b (right_mem_Icc.mpr hab.le))
      smooth := hγ_sm }
  refine Relation.TransGen.single ⟨c, fun s hs => (hγ_sm s hs).contMDiffWithinAt, fun s hs => ?_⟩
  have hd_sub := hasDerivAt_subtypeVal_curve_opens4 (s := s) (hγ_sm s hs)
  have hev_val : (fun u => (γ u).1) =ᶠ[𝓝 s] γ_vec := by
    filter_upwards [hU_open.mem_nhds (hmem s hs)] with u hu
    dsimp only [γ]; rw [dite_eq_left hu]
  have hvel : (curveVelocity (I := I₄) γ s : Vec4) = v_vec s :=
    hd_sub.unique ((hderiv s hs).congr_of_eventuallyEq hev_val)
  have hγ_val : (γ s).1 = γ_vec s := by
    dsimp only [γ]; rw [dite_eq_left (hmem s hs)]
  change misnerConeBilin4 (γ s).1 (curveVelocity (I := I₄) γ s : Vec4)
      (curveVelocity (I := I₄) γ s : Vec4) < 0 ∧
    misnerConeBilin4 (γ s).1 (basisVec4 0) (curveVelocity (I := I₄) γ s : Vec4) < 0
  rw [hγ_val, hvel]
  refine ⟨(htl s hs).1, ?_⟩
  rw [misnerConeBilin4_apply]
  have hsp0 : spaceProj4 (basisVec4 0) = 0 := by
    refine PiLp.ext fun i => ?_; fin_cases i <;> simp [basisVec4]
  have hb0 : (basisVec4 0) 0 = 1 := by simp [basisVec4]
  rw [hsp0, hb0]
  simp only [map_zero, mul_zero, zero_mul, add_zero]
  linarith [(htl s hs).2]

/-- Polar solid-torus point `((10 + x) cos θ, (10 + x) sin θ, y) ∈ Vec3`. -/
def torusPolarVec3 (x y θ : ℝ) : Vec3 :=
  mkVec3 ((10 + x) * Real.cos θ) ((10 + x) * Real.sin θ) y

lemma torusPolarVec3_props {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < (1 / 16 : ℝ)) (θ : ℝ) :
    0 < 10 + x ∧
    torusRhoSq3 (torusPolarVec3 x y θ) = (10 + x) ^ 2 ∧
    torusRho3 (torusPolarVec3 x y θ) = 10 + x ∧
    torusX3 (torusPolarVec3 x y θ) = x ∧
    torusY3 (torusPolarVec3 x y θ) = y ∧
    torusRSm3 (torusPolarVec3 x y θ) < (1 / 2 : ℝ) := by
  have hx_sq : x ^ 2 < (1 / 16 : ℝ) := by nlinarith [sq_nonneg y]
  have hx_gt : -1 < x := by nlinarith [sq_nonneg (x + 1)]
  have h10x : 0 < 10 + x := by linarith
  have hrhoSq : torusRhoSq3 (torusPolarVec3 x y θ) = (10 + x) ^ 2 := by
    unfold torusRhoSq3 torusPolarVec3
    simp only [mkVec3_zero, mkVec3_one]
    calc ((10 + x) * Real.cos θ) ^ 2 + ((10 + x) * Real.sin θ) ^ 2
        = (10 + x) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = (10 + x) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hrho : torusRho3 (torusPolarVec3 x y θ) = 10 + x := by
    unfold torusRho3; rw [hrhoSq, Real.sqrt_sq h10x.le]
  have hx_eq : torusX3 (torusPolarVec3 x y θ) = x := by
    unfold torusX3; rw [hrho]; ring
  have hy_eq : torusY3 (torusPolarVec3 x y θ) = y := by
    unfold torusY3 torusPolarVec3; simp
  have hrsm : torusRSm3 (torusPolarVec3 x y θ) < (1 / 2 : ℝ) := by
    unfold torusRSm3 torusRSmSq3
    rw [hx_eq, hy_eq]
    calc Real.sqrt ((1 / 16 : ℝ) + x ^ 2 + y ^ 2)
        < Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by linarith)
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  exact ⟨h10x, hrhoSq, hrho, hx_eq, hy_eq, hrsm⟩

lemma mkTimeSpace4_torusPolar_mem_cone {t x y : ℝ}
    (ht : (-5 / 4 : ℝ) < t ∧ t < 0) (hxy : x ^ 2 + y ^ 2 < (1 / 16 : ℝ)) (θ : ℝ) :
    mkTimeSpace4 t (torusPolarVec3 x y θ) ∈ misnerConeSet4 := by
  have hp := torusPolarVec3_props hxy θ
  have ht0 : (mkTimeSpace4 t (torusPolarVec3 x y θ)) 0 = t := by simp [mkTimeSpace4]
  have hsp : spaceProj4 (mkTimeSpace4 t (torusPolarVec3 x y θ)) = torusPolarVec3 x y θ :=
    spaceProj4_mkTimeSpace4 _ _
  refine ⟨by rw [ht0]; exact ht.2, ?_, ?_⟩
  · rw [hsp, ht0]; linarith [hp.2.2.2.2.2, ht.2]
  · rw [hsp, ht0]; linarith [hp.2.2.2.2.2, ht.1]

lemma neg_exp_neg_bounds_of_nonneg {σ : ℝ} (hσ : 0 ≤ σ) :
    (-5 / 4 : ℝ) < -Real.exp (-σ) ∧ -Real.exp (-σ) < 0 := by
  have hle1 : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpos : 0 < Real.exp (-σ) := Real.exp_pos _
  exact ⟨by linarith, by linarith⟩

/-- Logarithmic-time polar point `(-exp(-σ), (10 + x) cos θ, (10 + x) sin θ, y) ∈ misnerConeOpens4`
for `0 ≤ σ` and `x² + y² < 1/16`. -/
def conePolarPt4 (σ x y θ : ℝ) (hσ : 0 ≤ σ) (hxy : x ^ 2 + y ^ 2 < (1 / 16 : ℝ)) :
    misnerConeOpens4 :=
  ⟨mkTimeSpace4 (-Real.exp (-σ)) (torusPolarVec3 x y θ),
    mkTimeSpace4_torusPolar_mem_cone (neg_exp_neg_bounds_of_nonneg hσ) hxy θ⟩

lemma misnerCone_chronological_xy_shift
    {σ₀ x₁ y₁ x₂ y₂ : ℝ} (hσ₀ : 0 ≤ σ₀)
    (hxy₁ : x₁ ^ 2 + y₁ ^ 2 < (1 / 16 : ℝ))
    (hxy₂ : x₂ ^ 2 + y₂ ^ 2 < (1 / 16 : ℝ))
    (hdist : (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 < (1 / 2 : ℝ) * Real.exp (-2 * (σ₀ + 1))) :
    misnerConeOrient4.Chronological
      (conePolarPt4 σ₀ x₁ y₁ 0 hσ₀ hxy₁)
      (conePolarPt4 (σ₀ + 1) x₂ y₂ 0 (by linarith) hxy₂) := by
  let x_fn (σ : ℝ) : ℝ := (1 - (σ - σ₀)) * x₁ + (σ - σ₀) * x₂
  let y_fn (σ : ℝ) : ℝ := (1 - (σ - σ₀)) * y₁ + (σ - σ₀) * y₂
  let γ_vec (σ : ℝ) : Vec4 := mkTimeSpace4 (-Real.exp (-σ)) (torusPolarVec3 (x_fn σ) (y_fn σ) 0)
  let v_vec (σ : ℝ) : Vec4 := mkVec4 (Real.exp (-σ)) (x₂ - x₁) 0 (y₂ - y₁)
  have hxy_on : ∀ σ ∈ Icc σ₀ (σ₀ + 1), (x_fn σ) ^ 2 + (y_fn σ) ^ 2 < (1 / 16 : ℝ) := by
    intro σ ⟨h1, h2⟩
    let a := 1 - (σ - σ₀)
    let b := σ - σ₀
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hab : a + b = 1 := by dsimp [a, b]; ring
    have hdiff : a * (x₁ ^ 2 + y₁ ^ 2) + b * (x₂ ^ 2 + y₂ ^ 2) -
        ((x_fn σ) ^ 2 + (y_fn σ) ^ 2) =
        a * b * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
      dsimp only [x_fn, y_fn, a, b]; ring
    have hnn : 0 ≤ a * b * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by positivity
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · have hb1 : b = 1 := by linarith
      have : a * (x₁ ^ 2 + y₁ ^ 2) + b * (x₂ ^ 2 + y₂ ^ 2) < 1 / 16 := by
        rw [← ha0, hb1]; linarith
      linarith
    · have hlt1 : a * (x₁ ^ 2 + y₁ ^ 2) < a * (1 / 16 : ℝ) :=
        mul_lt_mul_of_pos_left hxy₁ ha_pos
      have hlt2 : b * (x₂ ^ 2 + y₂ ^ 2) ≤ b * (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left hxy₂.le hb
      have : a * (x₁ ^ 2 + y₁ ^ 2) + b * (x₂ ^ 2 + y₂ ^ 2) < (a + b) * (1 / 16 : ℝ) := by
        linarith
      rw [hab, one_mul] at this
      linarith
  have hmem : ∀ σ ∈ Icc σ₀ (σ₀ + 1), γ_vec σ ∈ misnerConeSet4 := fun σ hσ =>
    mkTimeSpace4_torusPolar_mem_cone (neg_exp_neg_bounds_of_nonneg (le_trans hσ₀ hσ.1))
      (hxy_on σ hσ) 0
  have hγ_eq : γ_vec = fun σ : ℝ =>
      mkVec4 (-Real.exp (-σ)) (10 + x_fn σ) 0 (y_fn σ) := by
    funext σ
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [γ_vec, mkTimeSpace4, torusPolarVec3]
  have hcd : ContDiff ℝ ∞ γ_vec := by
    rw [hγ_eq]
    have hx_cd : ContDiff ℝ ∞ (fun σ : ℝ => 10 + x_fn σ) :=
      contDiff_const.add
        (((contDiff_const.sub (contDiff_id.sub contDiff_const)).mul contDiff_const).add
          ((contDiff_id.sub contDiff_const).mul contDiff_const))
    have hy_cd : ContDiff ℝ ∞ y_fn :=
      (((contDiff_const.sub (contDiff_id.sub contDiff_const)).mul contDiff_const).add
        ((contDiff_id.sub contDiff_const).mul contDiff_const))
    exact contDiff_mkVec4 (Real.contDiff_exp.comp contDiff_neg).neg hx_cd contDiff_const hy_cd
  have hderiv : ∀ σ ∈ Icc σ₀ (σ₀ + 1), HasDerivAt γ_vec (v_vec σ) σ := by
    intro σ _
    rw [hγ_eq]
    have ht : HasDerivAt (fun u : ℝ => -Real.exp (-u)) (Real.exp (-σ)) σ := by
      refine ((Real.hasDerivAt_exp (-σ)).comp σ (hasDerivAt_id σ).neg).neg.congr_deriv ?_
      ring
    have hx : HasDerivAt (fun u : ℝ => 10 + x_fn u) (x₂ - x₁) σ := by
      have hfn : (fun u : ℝ => 10 + x_fn u) =
          fun u : ℝ => (10 + x₁ - σ₀ * (x₂ - x₁)) + u * (x₂ - x₁) := by
        funext u; dsimp only [x_fn]; ring
      rw [hfn]
      refine ((hasDerivAt_const σ _).add ((hasDerivAt_id σ).mul_const (x₂ - x₁))).congr_deriv ?_
      ring
    have hy : HasDerivAt y_fn (y₂ - y₁) σ := by
      have hfn : y_fn = fun u : ℝ => (y₁ - σ₀ * (y₂ - y₁)) + u * (y₂ - y₁) := by
        funext u; dsimp only [y_fn]; ring
      rw [hfn]
      refine ((hasDerivAt_const σ _).add ((hasDerivAt_id σ).mul_const (y₂ - y₁))).congr_deriv ?_
      ring
    unfold mkVec4
    refine (((ht.smul_const (basisVec4 0)).add (hx.smul_const (basisVec4 1))).add
      ((hasDerivAt_const σ (0 : ℝ)).smul_const (basisVec4 2)) |>.add
      (hy.smul_const (basisVec4 3))).congr_deriv ?_
    rfl
  have htl : ∀ σ ∈ Icc σ₀ (σ₀ + 1),
      misnerConeBilin4 (γ_vec σ) (v_vec σ) (v_vec σ) < 0 ∧ 0 < (v_vec σ) 0 := by
    intro σ hσ
    have hp := torusPolarVec3_props (hxy_on σ hσ) 0
    have hsp_γ : spaceProj4 (γ_vec σ) = torusPolarVec3 (x_fn σ) (y_fn σ) 0 :=
      spaceProj4_mkTimeSpace4 _ _
    have hdX_v : dX3 (spaceProj4 (γ_vec σ)) (spaceProj4 (v_vec σ)) = x₂ - x₁ := by
      rw [hsp_γ, dX3_apply, hp.2.2.1]
      simp only [torusPolarVec3, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
        mkVec3_zero, mkVec3_one, v_vec, spaceProj4_zero, spaceProj4_one,
        mkVec4_one, mkVec4_two]
      have hne : 10 + x_fn σ ≠ 0 := ne_of_gt hp.1
      field_simp; ring
    have hdY_v : dY3 (spaceProj4 (v_vec σ)) = y₂ - y₁ := by
      rw [dY3_apply]; simp [v_vec, spaceProj4_two, mkVec4_three]
    have hdZ_v : dZ3 (spaceProj4 (γ_vec σ)) (spaceProj4 (v_vec σ)) = 0 := by
      rw [hsp_γ, dZ3_apply]
      simp [torusPolarVec3, v_vec, spaceProj4_zero, spaceProj4_one, mkVec4_one, mkVec4_two]
    have hv0 : (v_vec σ) 0 = Real.exp (-σ) := by simp [v_vec]
    refine ⟨?_, by rw [hv0]; exact Real.exp_pos _⟩
    rw [misnerConeBilin4_apply, hdX_v, hdY_v, hdZ_v, hv0]
    have hexp_le : Real.exp (-2 * (σ₀ + 1)) ≤ (Real.exp (-σ)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by push_cast; linarith [hσ.2])
    nlinarith
  have hstart : (⟨γ_vec σ₀, hmem σ₀ (left_mem_Icc.mpr (by linarith))⟩ : misnerConeOpens4) =
      conePolarPt4 σ₀ x₁ y₁ 0 hσ₀ hxy₁ := by
    ext1; dsimp only [γ_vec, conePolarPt4, x_fn, y_fn]
    congr 2 <;> ring
  have hfinish : (⟨γ_vec (σ₀ + 1), hmem (σ₀ + 1) (right_mem_Icc.mpr (by linarith))⟩ :
      misnerConeOpens4) =
      conePolarPt4 (σ₀ + 1) x₂ y₂ 0 (by linarith) hxy₂ := by
    ext1; dsimp only [γ_vec, conePolarPt4, x_fn, y_fn]
    congr 2 <;> ring
  rw [← hstart, ← hfinish]
  exact misnerCone_chronological_of_vec4_curve (by linarith) γ_vec v_vec hcd hderiv hmem htl

lemma misnerCone_chronological_rot
    {σ₁ σ₂ x y θ₁ θ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hlt : σ₁ < σ₂)
    (hxy : x ^ 2 + y ^ 2 < (1 / 16 : ℝ))
    (hrot : |5 * (θ₂ - θ₁)| < σ₂ - σ₁) :
    misnerConeOrient4.Chronological
      (conePolarPt4 σ₁ x y θ₁ hσ₁ hxy)
      (conePolarPt4 σ₂ x y θ₂ (le_trans hσ₁ hlt.le) hxy) := by
  let wRot : ℝ := (θ₂ - θ₁) / (σ₂ - σ₁)
  let θ_fn (σ : ℝ) : ℝ := θ₁ + (σ - σ₁) * wRot
  let γ_vec (σ : ℝ) : Vec4 := mkTimeSpace4 (-Real.exp (-σ)) (torusPolarVec3 x y (θ_fn σ))
  let v_vec (σ : ℝ) : Vec4 :=
    mkVec4 (Real.exp (-σ)) (-(10 + x) * wRot * Real.sin (θ_fn σ))
      ((10 + x) * wRot * Real.cos (θ_fn σ)) 0
  have hmem : ∀ σ ∈ Icc σ₁ σ₂, γ_vec σ ∈ misnerConeSet4 := fun σ hσ =>
    mkTimeSpace4_torusPolar_mem_cone (neg_exp_neg_bounds_of_nonneg (le_trans hσ₁ hσ.1))
      hxy (θ_fn σ)
  have hγ_eq : γ_vec = fun σ : ℝ =>
      mkVec4 (-Real.exp (-σ)) ((10 + x) * Real.cos (θ_fn σ))
        ((10 + x) * Real.sin (θ_fn σ)) y := by
    funext σ
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [γ_vec, mkTimeSpace4, torusPolarVec3]
  have hθ_cd : ContDiff ℝ ∞ θ_fn :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul contDiff_const)
  have hcd : ContDiff ℝ ∞ γ_vec := by
    rw [hγ_eq]
    exact contDiff_mkVec4 (Real.contDiff_exp.comp contDiff_neg).neg
      (contDiff_const.mul (Real.contDiff_cos.comp hθ_cd))
      (contDiff_const.mul (Real.contDiff_sin.comp hθ_cd))
      contDiff_const
  have hderiv : ∀ σ ∈ Icc σ₁ σ₂, HasDerivAt γ_vec (v_vec σ) σ := by
    intro σ _
    rw [hγ_eq]
    have ht : HasDerivAt (fun u : ℝ => -Real.exp (-u)) (Real.exp (-σ)) σ := by
      refine ((Real.hasDerivAt_exp (-σ)).comp σ (hasDerivAt_id σ).neg).neg.congr_deriv ?_
      ring
    have hθ_d : HasDerivAt θ_fn wRot σ := by
      have hfn : θ_fn = fun u : ℝ => (θ₁ - σ₁ * wRot) + u * wRot := by
        funext u; dsimp only [θ_fn]; ring
      rw [hfn]
      refine ((hasDerivAt_const σ _).add ((hasDerivAt_id σ).mul_const wRot)).congr_deriv ?_
      ring
    have hc : HasDerivAt (fun u : ℝ => (10 + x) * Real.cos (θ_fn u))
        (-(10 + x) * wRot * Real.sin (θ_fn σ)) σ := by
      refine (((Real.hasDerivAt_cos (θ_fn σ)).comp σ hθ_d).const_mul (10 + x)).congr_deriv ?_
      ring
    have hs : HasDerivAt (fun u : ℝ => (10 + x) * Real.sin (θ_fn u))
        ((10 + x) * wRot * Real.cos (θ_fn σ)) σ := by
      refine (((Real.hasDerivAt_sin (θ_fn σ)).comp σ hθ_d).const_mul (10 + x)).congr_deriv ?_
      ring
    unfold mkVec4
    refine (((ht.smul_const (basisVec4 0)).add (hc.smul_const (basisVec4 1))).add
      (hs.smul_const (basisVec4 2)) |>.add
      ((hasDerivAt_const σ y).smul_const (basisVec4 3))).congr_deriv ?_
    rfl
  have htl : ∀ σ ∈ Icc σ₁ σ₂,
      misnerConeBilin4 (γ_vec σ) (v_vec σ) (v_vec σ) < 0 ∧ 0 < (v_vec σ) 0 := by
    intro σ _
    have hp := torusPolarVec3_props hxy (θ_fn σ)
    have hsp_γ : spaceProj4 (γ_vec σ) = torusPolarVec3 x y (θ_fn σ) :=
      spaceProj4_mkTimeSpace4 _ _
    have hdX_v : dX3 (spaceProj4 (γ_vec σ)) (spaceProj4 (v_vec σ)) = 0 := by
      rw [hsp_γ, dX3_apply, hp.2.2.1]
      simp only [torusPolarVec3, mkVec3_zero, mkVec3_one, v_vec,
        spaceProj4_zero, spaceProj4_one, mkVec4_one, mkVec4_two]
      have hne : 10 + x ≠ 0 := ne_of_gt hp.1
      field_simp; ring
    have hdY_v : dY3 (spaceProj4 (v_vec σ)) = 0 := by
      rw [dY3_apply]; simp [v_vec, spaceProj4_two, mkVec4_three]
    have hdZ_v : dZ3 (spaceProj4 (γ_vec σ)) (spaceProj4 (v_vec σ)) = 5 * wRot := by
      rw [hsp_γ, dZ3_apply, hp.2.1]
      simp only [torusPolarVec3, mkVec3_zero, mkVec3_one, v_vec,
        spaceProj4_zero, spaceProj4_one, mkVec4_one, mkVec4_two]
      have hne : (10 + x) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hp.1)
      calc 5 * (-((10 + x) * Real.sin (θ_fn σ)) * (-(10 + x) * wRot * Real.sin (θ_fn σ)) +
            ((10 + x) * Real.cos (θ_fn σ)) * ((10 + x) * wRot * Real.cos (θ_fn σ))) /
              (10 + x) ^ 2
          = 5 * wRot * (Real.cos (θ_fn σ) ^ 2 + Real.sin (θ_fn σ) ^ 2) *
              (10 + x) ^ 2 / (10 + x) ^ 2 := by ring
        _ = 5 * wRot := by
            rw [Real.cos_sq_add_sin_sq, mul_one, mul_div_cancel_right₀ _ hne]
    have hv0 : (v_vec σ) 0 = Real.exp (-σ) := by simp [v_vec]
    have hγ0 : (γ_vec σ) 0 = -Real.exp (-σ) := by simp [γ_vec, mkTimeSpace4]
    refine ⟨?_, by rw [hv0]; exact Real.exp_pos _⟩
    rw [misnerConeBilin4_apply, hdX_v, hdY_v, hdZ_v, hv0, hγ0]
    have hΔ_pos : 0 < σ₂ - σ₁ := sub_pos.mpr hlt
    have habs_lt : |5 * wRot| < 1 := by
      dsimp only [wRot]
      rw [show 5 * ((θ₂ - θ₁) / (σ₂ - σ₁)) = (5 * (θ₂ - θ₁)) / (σ₂ - σ₁) by ring,
        abs_div, abs_of_pos hΔ_pos, div_lt_one hΔ_pos]
      exact hrot
    have hsq_lt : (5 * wRot) ^ 2 < 1 := by
      have h1 := sq_lt_sq.mpr (show |5 * wRot| < |1| by simpa using habs_lt)
      simpa using h1
    have hexp_sq_pos : 0 < (Real.exp (-σ)) ^ 2 := sq_pos_of_pos (Real.exp_pos _)
    have hquad : -Real.exp (-σ) * Real.exp (-σ) + 0 * 0 + 0 * 0 +
        (-Real.exp (-σ)) ^ 2 * (5 * wRot * (5 * wRot)) =
        -(Real.exp (-σ)) ^ 2 * (1 - (5 * wRot) ^ 2) := by ring
    rw [hquad]
    nlinarith
  have hstart : (⟨γ_vec σ₁, hmem σ₁ (left_mem_Icc.mpr hlt.le)⟩ : misnerConeOpens4) =
      conePolarPt4 σ₁ x y θ₁ hσ₁ hxy := by
    ext1; dsimp only [γ_vec, conePolarPt4, θ_fn]
    congr 2; ring
  have hΔ_ne : σ₂ - σ₁ ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
  have hfinish : (⟨γ_vec σ₂, hmem σ₂ (right_mem_Icc.mpr hlt.le)⟩ : misnerConeOpens4) =
      conePolarPt4 σ₂ x y θ₂ (le_trans hσ₁ hlt.le) hxy := by
    ext1; dsimp only [γ_vec, conePolarPt4, θ_fn, wRot]
    congr 2
    field_simp
    ring
  rw [← hstart, ← hfinish]
  exact misnerCone_chronological_of_vec4_curve hlt γ_vec v_vec hcd hderiv hmem htl

/-- Attachment open partial homeomorphism `M → taubMisnerOpens4` formed by composing the inverse of
the MGHD Misner-cone embedding `ι : misnerConeOpens4 ↪ M` with `twistChart4 ε hε`. -/
def attachChart4 {M : Type*} [TopologicalSpace M]
    (ι : misnerConeOpens4 → M) (h_oe : Topology.IsOpenEmbedding ι)
    (ε : ℝ) (hε : ε ^ 2 = 1) : OpenPartialHomeomorph M taubMisnerOpens4 :=
  (h_oe.toOpenPartialHomeomorph ι).symm.trans (twistChart4 ε hε)

lemma attachChart4_target {M : Type*} [TopologicalSpace M]
    (ι : misnerConeOpens4 → M) (h_oe : Topology.IsOpenEmbedding ι)
    {ε : ℝ} (hε : ε ^ 2 = 1) :
    (attachChart4 ι h_oe ε hε).target = {p : taubMisnerOpens4 | p.1 ∈ twistTgtSet4} := by
  let e_ι := h_oe.toOpenPartialHomeomorph ι
  have heι_src : e_ι.source = Set.univ :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ h_oe
  ext p
  change p ∈ (twistChart4 ε hε).target ∧ (twistChart4 ε hε).symm p ∈ e_ι.symm.target ↔
    p.1 ∈ twistTgtSet4
  rw [twistChart4_target hε, OpenPartialHomeomorph.symm_target, heι_src]
  exact ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩

lemma attachChart4_source_nonempty {M : Type*} [TopologicalSpace M]
    (ι : misnerConeOpens4 → M) (h_oe : Topology.IsOpenEmbedding ι)
    {ε : ℝ} (hε : ε ^ 2 = 1) :
    (attachChart4 ι h_oe ε hε).source.Nonempty := by
  let e_ι := h_oe.toOpenPartialHomeomorph ι
  have heι_src : e_ι.source = Set.univ :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ h_oe
  have heι_tgt : e_ι.target = Set.range ι :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ h_oe
  have heι_coe : (e_ι : misnerConeOpens4 → M) = ι :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ h_oe
  have hxy0 : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < (1 / 16 : ℝ) := by norm_num
  let q₀ : misnerConeOpens4 :=
    ⟨mkTimeSpace4 (-1 / 2) (torusPolarVec3 0 0 0),
      mkTimeSpace4_torusPolar_mem_cone ⟨by norm_num, by norm_num⟩ hxy0 0⟩
  have hq₀_src : q₀ ∈ (twistChart4 ε hε).source := by
    rw [twistChart4_source hε]
    have hp := torusPolarVec3_props hxy0 0
    have ht0 : q₀.1 0 = -1 / 2 := by simp [q₀, mkTimeSpace4]
    have hsp : spaceProj4 q₀.1 = torusPolarVec3 0 0 0 := spaceProj4_mkTimeSpace4 _ _
    refine ⟨by rw [ht0]; norm_num, by rw [ht0]; norm_num, ?_⟩
    rw [hsp, hp.2.2.2.1, hp.2.2.2.2.1]; norm_num
  refine ⟨ι q₀, ?_⟩
  change ι q₀ ∈ e_ι.symm.source ∧ e_ι.symm (ι q₀) ∈ (twistChart4 ε hε).source
  rw [OpenPartialHomeomorph.symm_source, heι_tgt]
  refine ⟨Set.mem_range_self q₀, ?_⟩
  have hleft : e_ι.symm (ι q₀) = q₀ := by
    rw [← heι_coe]; exact e_ι.left_inv (heι_src ▸ Set.mem_univ q₀)
  rwa [hleft]

/-- **Topological Hausdorffness of the Taub–Misner Collar Gluing**:
In any maximal globally hyperbolic vacuum development `(M, g, T, m)` of initial data `D` on a
smooth 3-manifold `S` admitting a continuous circle map `π_S1 : S → Circle` with unit winding on
the core ring `(10 cos θ, 10 sin θ, 0)` of `c_tor`, the glued four-manifold
`GlueSpace4 (attachChart4 ι h_oe ε hε)` is Hausdorff (`T2Space`). -/
theorem attachChart4_t2Space
    {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (π_S1 : S → Circle) (hπ_cont : Continuous π_S1)
    (c_tor : OpenPartialHomeomorph S Vec3)
    (hc_tgt : c_tor.target = torusBaseSet3)
    (hπ_ring : ∀ θ : ℝ,
      π_S1 (c_tor.symm (mkVec3 (10 * Real.cos θ) (10 * Real.sin θ) 0)) = Circle.exp θ)
    {D : VacuumInitialData Vec3 S}
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {m : SpacelikeMarking g Vec3 S}
    (hdev : IsGloballyHyperbolicVacuumDevelopment4 D g T m)
    (ι : misnerConeOpens4 → M) (h_oe : Topology.IsOpenEmbedding ι)
    (hiso_ι : misnerConeMetric4.IsLocalIsometry g (h_oe.toOpenPartialHomeomorph ι))
    (hori_ι : misnerConeOrient4.Preserves T (h_oe.toOpenPartialHomeomorph ι))
    (hfix_ι : ∀ u : torusOpens3 c_tor, ι (misnerConeMap4 c_tor hc_tgt u) = m.map u.1)
    {ε : ℝ} (hε : ε ^ 2 = 1) :
    T2Space (GlueSpace4 (attachChart4 ι h_oe ε hε)) := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Vec4 M
  let _ : SigmaCompactSpace M := inferInstance
  let e_ι := h_oe.toOpenPartialHomeomorph ι
  let e_att := attachChart4 ι h_oe ε hε
  have heι_src : e_ι.source = Set.univ :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ h_oe
  have heι_coe : (e_ι : misnerConeOpens4 → M) = ι :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ h_oe
  have hsm_ι : ContMDiff I₄ I₄ ∞ ι := fun q => by
    have h := hiso_ι.1.contMDiffAt (e_ι.open_source.mem_nhds (heι_src ▸ Set.mem_univ q))
    rwa [heι_coe] at h
  have hiso_full : ∀ (q : misnerConeOpens4) (u v : TangentSpace I₄ q),
      g.form (ι q) (mfderiv I₄ I₄ ι q u) (mfderiv I₄ I₄ ι q v) = misnerConeMetric4.form q u v := by
    intro q u v
    have h := hiso_ι.2.2 q (heι_src ▸ Set.mem_univ q) u v
    rwa [heι_coe] at h
  have hori_full : ∀ q : misnerConeOpens4,
      g.form (ι q) (T.field (ι q)) (mfderiv I₄ I₄ ι q (misnerConeOrient4.field q)) < 0 := by
    intro q
    have h := hori_ι q (heι_src ▸ Set.mem_univ q)
    rwa [heι_coe] at h
  refine GlueSpace4.t2Space_of_limit_mem_source e_att fun x p₁ p₂ hx hp₁ hp₂ => ?_
  let y (n : ℕ) : misnerConeOpens4 := e_ι.symm (x n)
  have hxy (n : ℕ) : ι (y n) = x n := by
    have h1 : x n ∈ e_ι.target := (hx n).1
    rw [← heι_coe]; exact e_ι.right_inv h1
  have hy_src (n : ℕ) : (y n).1 ∈ twistSrcSet4 := by
    have h2 : y n ∈ (twistChart4 ε hε).source := (hx n).2
    rwa [twistChart4_source hε] at h2
  have he_val (n : ℕ) : (e_att (x n)).1 = twistFwd4 ε (y n).1 :=
    twistChart4_apply_val hε (hy_src n)
  have hp₂_val : Tendsto (fun n => twistFwd4 ε (y n).1) atTop (𝓝 p₂.1) := by
    have h := (continuous_subtype_val.tendsto p₂).comp hp₂
    exact h.congr fun n => he_val n
  have hrho_cont : Continuous tmRho4 :=
    Real.continuous_sqrt.comp
      ((((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 2).add
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.pow 2)).comp tmPlaneProj3.continuous)
  have hrho_n (n : ℕ) : tmRho4 (twistFwd4 ε (y n).1) = 10 - ((y n).1 0) ^ 2 := by
    have hV := (twistFwd4_coframe_pullback hε (hy_src n) 0).1
    unfold tmV4 at hV
    linarith
  have hrho_tend : Tendsto (fun n => 10 - ((y n).1 0) ^ 2) atTop (𝓝 (tmRho4 p₂.1)) :=
    ((hrho_cont.tendsto p₂.1).comp hp₂_val).congr hrho_n
  have hrho_le10 : tmRho4 p₂.1 ≤ 10 :=
    le_of_tendsto' hrho_tend fun n => by nlinarith [sq_nonneg ((y n).1 0)]
  rcases lt_or_eq_of_le hrho_le10 with hrho_lt | hrho_eq
  · have hp₂_tgt : p₂ ∈ e_att.target := by
      rw [attachChart4_target ι h_oe hε]
      have hp₂_tm : p₂.1 ∈ taubMisnerSet4 := p₂.2
      refine ⟨hp₂_tm.1, ?_, hp₂_tm.2.2⟩
      have hnn : 0 ≤ tmRhoSq4 p₂.1 := le_trans (by norm_num) hp₂_tm.1.le
      have hsq : (tmRho4 p₂.1) ^ 2 = tmRhoSq4 p₂.1 := Real.sq_sqrt hnn
      rw [← hsq]
      have hrho_nn : 0 ≤ tmRho4 p₂.1 := Real.sqrt_nonneg _
      calc (tmRho4 p₂.1) ^ 2 < (10 : ℝ) ^ 2 :=
            sq_lt_sq' (by linarith) hrho_lt
        _ = 100 := by norm_num
    have hsym_lim : Tendsto (fun n => e_att.symm (e_att (x n))) atTop (𝓝 (e_att.symm p₂)) :=
      (e_att.continuousAt_symm hp₂_tgt).tendsto.comp hp₂
    have hx_lim : Tendsto x atTop (𝓝 (e_att.symm p₂)) :=
      hsym_lim.congr fun n => e_att.left_inv (hx n)
    rw [tendsto_nhds_unique hp₁ hx_lim]
    exact e_att.map_target hp₂_tgt
  · exfalso
    -- Horizon limit `tmRho4 p₂.1 = 10`: `(y n).1 0 → 0⁻` and `(x_n, y_n) → (x_*, y_*)`.
    let x_star : ℝ := p₂.1 2
    let y_star : ℝ := p₂.1 3
    have hxy_star : x_star ^ 2 + y_star ^ 2 < (1 / 16 : ℝ) := p₂.2.2.2
    have htsq_tend : Tendsto (fun n => ((y n).1 0) ^ 2) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (10 : ℝ))).sub hrho_tend
      rw [hrho_eq, sub_self] at h
      exact h.congr fun n => by ring
    have habs_t_tend : Tendsto (fun n => |(y n).1 0|) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp htsq_tend
      rw [Real.sqrt_zero] at h
      exact h.congr fun n => Real.sqrt_sq_eq_abs ((y n).1 0)
    have hneg_t_tend : Tendsto (fun n => -((y n).1 0)) atTop (𝓝 0) :=
      habs_t_tend.congr fun n => abs_of_neg (hy_src n).2.1
    have hneg_t_nhdsGT : Tendsto (fun n => -((y n).1 0)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hneg_t_tend
        (Filter.Eventually.of_forall fun n => neg_pos.mpr (hy_src n).2.1)
    have hσ_atTop : Tendsto (fun n => -Real.log (-((y n).1 0))) atTop atTop :=
      Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hneg_t_nhdsGT)
    have hx_tend : Tendsto (fun n => torusX3 (spaceProj4 (y n).1)) atTop (𝓝 x_star) := by
      have h := ((EuclideanSpace.proj (2 : Fin 4)).continuous.tendsto p₂.1).comp hp₂_val
      exact h.congr fun n => by simp [twistFwd4]
    have hy_tend : Tendsto (fun n => torusY3 (spaceProj4 (y n).1)) atTop (𝓝 y_star) := by
      have h := ((EuclideanSpace.proj (3 : Fin 4)).continuous.tendsto p₂.1).comp hp₂_val
      exact h.congr fun n => by simp [twistFwd4]
    have hdist_tend : Tendsto (fun n =>
        (torusX3 (spaceProj4 (y n).1) - x_star) ^ 2 +
        (torusY3 (spaceProj4 (y n).1) - y_star) ^ 2) atTop (𝓝 0) := by
      simpa using
        (((hx_tend.sub (tendsto_const_nhds (x := x_star))).pow 2).add
          ((hy_tend.sub (tendsto_const_nhds (x := y_star))).pow 2))
    -- Step 1: Future chronological anchor `q_+` after `p₁` via a maximal timelike flow `F`.
    obtain ⟨F⟩ := CauchySplitting.exists_timelike_maximal_flow (T := T)
    obtain ⟨δ, hδ_pos, hδ_dom, _⟩ := F.small_times p₁
    let q_plus : M := F.native.flow δ p₁
    have hch_p₁ : T.Chronological p₁ q_plus := by
      simpa [F.native.initial] using F.orbit_chronological (F.orbitDomain_zero p₁) hδ_dom hδ_pos
    have hev_ch_yn : ∀ᶠ n in atTop, T.Chronological (ι (y n)) q_plus := by
      have h := hp₁.eventually hch_p₁.eventually_left
      exact h.mono fun n hn => by rwa [hxy n]
    -- Step 2: Vertical timelike sequence `γ_seq m` trapped below `q_plus`.
    let L_step : ℝ := 10 * Real.pi + 4
    have hL_pos : 0 < L_step := by dsimp [L_step]; positivity
    let γ_seq (m_idx : ℕ) : M :=
      ι (conePolarPt4 (L_step * (m_idx : ℝ)) x_star y_star 0 (by positivity) hxy_star)
    have hmono_seq : ∀ {a b : ℕ}, a ≤ b → T.Causal (γ_seq a) (γ_seq b) := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact Relation.ReflTransGen.refl
      · have hab_r : L_step * (a : ℝ) < L_step * (b : ℝ) :=
          mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlt) hL_pos
        have hch_cone := misnerCone_chronological_rot (θ₁ := 0) (θ₂ := 0)
          (by positivity) hab_r hxy_star (by simp; linarith)
        exact (push_chronological_of_full_isometry4 hsm_ι hiso_full hori_full hch_cone).causal
    have htrap_seq : ∀ m_idx : ℕ, T.Causal (γ_seq m_idx) q_plus := by
      intro m_idx
      let σ₀ : ℝ := L_step * (m_idx : ℝ)
      have hσ₀ : 0 ≤ σ₀ := by dsimp [σ₀]; positivity
      have hev1 : ∀ᶠ n in atTop,
          (torusX3 (spaceProj4 (y n).1) - x_star) ^ 2 +
          (torusY3 (spaceProj4 (y n).1) - y_star) ^ 2 <
            (1 / 2 : ℝ) * Real.exp (-2 * (σ₀ + 1)) :=
        hdist_tend.eventually (gt_mem_nhds (by positivity))
      have hev2 : ∀ᶠ n in atTop, σ₀ + 1 + L_step < -Real.log (-((y n).1 0)) :=
        hσ_atTop.eventually (eventually_gt_atTop _)
      obtain ⟨n, ⟨hn_dist, hn_σ⟩, hn_ch⟩ := ((hev1.and hev2).and hev_ch_yn).exists
      let w_n := spaceProj4 (y n).1
      let x_n := torusX3 w_n
      let y_n_c := torusY3 w_n
      let σ_n := -Real.log (-((y n).1 0))
      have hxy_n : x_n ^ 2 + y_n_c ^ 2 < (1 / 16 : ℝ) := (hy_src n).2.2
      have hσ_n_gt : σ₀ + 1 < σ_n := by dsimp [σ_n]; linarith
      have hσ_n_nn : 0 ≤ σ_n := by linarith
      obtain ⟨θ_n, hθ_n, hcos_n, hsin_n⟩ := exists_polar_angle_in_window (w_n 0) (w_n 1) 0
      rw [zero_add] at hθ_n
      have hrho_wn : Real.sqrt ((w_n 0) ^ 2 + (w_n 1) ^ 2) = 10 + x_n := by
        change torusRho3 w_n = 10 + torusX3 w_n
        unfold torusX3; ring
      rw [hrho_wn] at hcos_n hsin_n
      have hyn_eq : conePolarPt4 σ_n x_n y_n_c θ_n hσ_n_nn hxy_n = y n := by
        ext1
        have ht_eq : -Real.exp (-σ_n) = (y n).1 0 := by
          dsimp only [σ_n]
          rw [neg_neg, Real.exp_log (neg_pos.mpr (hy_src n).2.1), neg_neg]
        refine PiLp.ext fun i => ?_
        fin_cases i
        · simp [conePolarPt4, mkTimeSpace4, ht_eq]
        · simp [conePolarPt4, mkTimeSpace4, torusPolarVec3, hcos_n, w_n, spaceProj4_zero]
        · simp [conePolarPt4, mkTimeSpace4, torusPolarVec3, hsin_n, w_n, spaceProj4_one]
        · simp [conePolarPt4, mkTimeSpace4, torusPolarVec3, y_n_c, torusY3, w_n, spaceProj4_two]
      have hseg1 := misnerCone_chronological_xy_shift hσ₀ hxy_star hxy_n hn_dist
      have hrot_bd : |5 * (θ_n - 0)| < σ_n - (σ₀ + 1) := by
        rw [sub_zero, abs_of_nonneg (by linarith [hθ_n.1])]
        dsimp only [L_step] at hn_σ
        dsimp only [σ_n]
        linarith [hθ_n.2]
      have hseg2 := misnerCone_chronological_rot (by linarith) hσ_n_gt hxy_n hrot_bd
      rw [hyn_eq] at hseg2
      have hch_12 := push_chronological_of_full_isometry4 hsm_ι hiso_full hori_full
        (hseg1.trans hseg2)
      exact (hch_12.trans hn_ch).causal
    -- Step 3: Non-imprisonment forces `γ_seq → z_star ∈ M`.
    have hex_lim : ∃ z_star : M, Tendsto γ_seq atTop (𝓝 z_star) := by
      by_contra hno
      push Not at hno
      have hesc := GeodesicExponential.future_escape hdev.strongly_causal
        hdev.compact_diamonds hmono_seq hno q_plus
      obtain ⟨m_idx, hm_esc⟩ := hesc.exists
      exact hm_esc (htrap_seq m_idx)
    obtain ⟨z_star, hz_star⟩ := hex_lim
    -- Step 4: Global continuous retraction `Ψ : M → Circle` via Geroch Cauchy-section projection.
    let h_homeo : S ≃ₜ Set.range m.map :=
      m.embedded.isEmbedding.toHomeomorph
    let secSub (q : M) : Set.range m.map :=
      ⟨F.sectionPoint hdev.strongly_causal hdev.cauchy_slice q,
        F.sectionPoint_mem hdev.strongly_causal hdev.cauchy_slice q⟩
    let Ψ (q : M) : Circle := π_S1 (h_homeo.symm (secSub q))
    have hΨ_cont : Continuous Ψ :=
      hπ_cont.comp (h_homeo.symm.continuous.comp
        ((F.sectionPoint_continuous hdev.strongly_causal hdev.cauchy_slice
          hdev.achronal_slice).subtype_mk _))
    have hΨ_mark : ∀ s : S, Ψ (m.map s) = π_S1 s := by
      intro s
      have hsec_eq : secSub (m.map s) = h_homeo s :=
        Subtype.ext (show F.sectionPoint hdev.strongly_causal hdev.cauchy_slice (m.map s) = m.map s
          from F.sectionPoint_fixed hdev.strongly_causal hdev.cauchy_slice (Set.mem_range_self s))
      dsimp only [Ψ]
      rw [hsec_eq, Homeomorph.symm_apply_apply]
    -- Step 5: Causal-convexity capture of the late constant-time loop `P(θ)` and winding contradiction.
    let W_arc : Set M := {q : M | ‖(Ψ q : ℂ) - (Ψ z_star : ℂ)‖ < (1 / 2 : ℝ)}
    have oW_arc : IsOpen W_arc :=
      isOpen_lt ((continuous_subtype_val.comp hΨ_cont).sub continuous_const).norm continuous_const
    have hz_W : z_star ∈ W_arc := by
      change ‖(Ψ z_star : ℂ) - (Ψ z_star : ℂ)‖ < 1 / 2
      rw [sub_self, norm_zero]; norm_num
    obtain ⟨V_cap, oV_cap, hz_V, hVW, hcap⟩ :=
      hdev.strongly_causal z_star W_arc oW_arc hz_W
    have hev_V : ∀ᶠ m_idx in atTop, γ_seq m_idx ∈ V_cap :=
      hz_star.eventually (oV_cap.mem_nhds hz_V)
    have hev_V2 : ∀ᶠ m_idx in atTop, γ_seq (m_idx + 2) ∈ V_cap :=
      (tendsto_add_atTop_nat 2).eventually hev_V
    obtain ⟨M₀, hM₀_V, hM₀2_V⟩ := (hev_V.and hev_V2).exists
    let σ_mid : ℝ := L_step * ((M₀ : ℝ) + 1)
    have hσ_mid_nn : 0 ≤ σ_mid := by dsimp [σ_mid]; positivity
    have hP_in_W : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        ι (conePolarPt4 σ_mid x_star y_star θ hσ_mid_nn hxy_star) ∈ W_arc := by
      intro θ hθ
      have h1 : L_step * (M₀ : ℝ) < σ_mid := by
        dsimp only [σ_mid]; linarith
      have h2 : σ_mid < L_step * ((M₀ + 2 : ℕ) : ℝ) := by
        dsimp only [σ_mid]; push_cast; linarith
      have hrot1 : |5 * (θ - 0)| < σ_mid - L_step * (M₀ : ℝ) := by
        rw [sub_zero, abs_of_nonneg (by linarith [hθ.1])]
        dsimp only [σ_mid, L_step]
        linarith [hθ.2]
      have hrot2 : |5 * (0 - θ)| < L_step * ((M₀ + 2 : ℕ) : ℝ) - σ_mid := by
        rw [show 5 * (0 - θ) = -(5 * θ) by ring, abs_neg, abs_of_nonneg (by linarith [hθ.1])]
        dsimp only [σ_mid, L_step]
        push_cast
        linarith [hθ.2]
      have hc1 := push_chronological_of_full_isometry4 hsm_ι hiso_full hori_full
        (misnerCone_chronological_rot (by positivity) h1 hxy_star hrot1)
      have hc2 := push_chronological_of_full_isometry4 hsm_ι hiso_full hori_full
        (misnerCone_chronological_rot hσ_mid_nn h2 hxy_star hrot2)
      exact GeodesicExponential.captured_between hcap hM₀_V hM₀2_V hc1.causal hc2.causal
    let K_box : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)
    let t_hom (τ : ℝ) : ℝ := (1 - τ) * (-1) + τ * (-Real.exp (-σ_mid))
    let H_vec (p : ℝ × ℝ) : Vec4 :=
      mkTimeSpace4 (t_hom p.1) (torusPolarVec3 (p.1 * x_star) (p.1 * y_star) p.2)
    have hH_mem : ∀ p ∈ K_box, H_vec p ∈ misnerConeSet4 := by
      rintro ⟨τ, θ⟩ ⟨⟨hτ0, hτ1⟩, _⟩
      have hexp_bd := neg_exp_neg_bounds_of_nonneg hσ_mid_nn
      have hexp_ge : (-1 : ℝ) ≤ -Real.exp (-σ_mid) := by
        have := Real.exp_le_one_iff.mpr (show -σ_mid ≤ 0 by linarith)
        linarith
      have ht_bd : (-5 / 4 : ℝ) < t_hom τ ∧ t_hom τ < 0 := by
        dsimp only [t_hom]
        constructor
        · nlinarith
        · rcases eq_or_lt_of_le hτ1 with rfl | hτ_lt
          · simpa using hexp_bd.2
          · nlinarith [mul_nonpos_of_nonneg_of_nonpos hτ0 hexp_bd.2.le]
      have hxy_τ : (τ * x_star) ^ 2 + (τ * y_star) ^ 2 < (1 / 16 : ℝ) := by
        have hτ2 : τ ^ 2 ≤ 1 := by nlinarith
        calc (τ * x_star) ^ 2 + (τ * y_star) ^ 2
            = τ ^ 2 * (x_star ^ 2 + y_star ^ 2) := by ring
          _ ≤ 1 * (x_star ^ 2 + y_star ^ 2) :=
              mul_le_mul_of_nonneg_right hτ2 (by positivity)
          _ < 1 / 16 := by linarith
      exact mkTimeSpace4_torusPolar_mem_cone ht_bd hxy_τ θ
    let H_cone (p : ℝ × ℝ) : misnerConeOpens4 :=
      if h : H_vec p ∈ misnerConeSet4 then ⟨H_vec p, h⟩
      else ⟨misnerConeCenterPt4, misnerConeCenterPt4_mem⟩
    have hH_vec_cont : Continuous H_vec := by
      have hfn : H_vec = fun p : ℝ × ℝ =>
          mkVec4 (t_hom p.1) ((10 + p.1 * x_star) * Real.cos p.2)
            ((10 + p.1 * x_star) * Real.sin p.2) (p.1 * y_star) := by
        funext p; refine PiLp.ext fun i => ?_
        fin_cases i <;> simp [H_vec, mkTimeSpace4, torusPolarVec3]
      rw [hfn]
      have ht_c : Continuous (fun p : ℝ × ℝ => t_hom p.1) :=
        (((continuous_const.sub continuous_fst).mul continuous_const).add
          (continuous_fst.mul continuous_const))
      have hr_c : Continuous (fun p : ℝ × ℝ => 10 + p.1 * x_star) :=
        continuous_const.add (continuous_fst.mul continuous_const)
      have hc0 := hr_c.mul (Real.continuous_cos.comp continuous_snd)
      have hc1 := hr_c.mul (Real.continuous_sin.comp continuous_snd)
      have hc2 : Continuous (fun p : ℝ × ℝ => p.1 * y_star) :=
        continuous_fst.mul continuous_const
      unfold mkVec4
      exact (((ht_c.smul continuous_const).add (hc0.smul continuous_const)).add
        (hc1.smul continuous_const)).add (hc2.smul continuous_const)
    have hH_cone_cont : ContinuousOn H_cone K_box := by
      intro p hp
      have hU : IsOpen {q : ℝ × ℝ | H_vec q ∈ misnerConeSet4} :=
        isOpen_misnerConeSet4.preimage hH_vec_cont
      let e_O := opensSubtypePartialHomeomorph misnerConeOpens4
      have hp_tgt : H_vec p ∈ e_O.target := by
        rw [opensSubtypePartialHomeomorph_target]; exact hH_mem p hp
      have hcomp : ContinuousAt (e_O.symm ∘ H_vec) p :=
        (e_O.continuousAt_symm hp_tgt).comp hH_vec_cont.continuousAt
      refine (hcomp.congr ?_).continuousWithinAt
      filter_upwards [hU.mem_nhds (hH_mem p hp)] with q hq
      dsimp only [H_cone, Function.comp_apply]
      rw [dite_eq_left hq]
      exact opensSubtypePartialHomeomorph_symm_eq misnerConeOpens4 hq
    let H (p : ℝ × ℝ) : Circle := Ψ (ι (H_cone p))
    have hH_cont : ContinuousOn H K_box :=
      (hΨ_cont.comp hsm_ι.continuous).comp_continuousOn hH_cone_cont
    have hH_per : ∀ τ ∈ Icc (0 : ℝ) 1, H (τ, 2 * Real.pi) = H (τ, 0) := by
      intro τ hτ
      have hvec_eq : H_vec (τ, 2 * Real.pi) = H_vec (τ, 0) := by
        dsimp only [H_vec, torusPolarVec3]
        rw [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
      have hcone_eq : H_cone (τ, 2 * Real.pi) = H_cone (τ, 0) := by
        have h1 : (τ, 2 * Real.pi) ∈ K_box := ⟨hτ, ⟨by positivity, le_rfl⟩⟩
        have h2 : (τ, (0 : ℝ)) ∈ K_box := ⟨hτ, ⟨le_rfl, by positivity⟩⟩
        dsimp only [H_cone]
        rw [dite_eq_left (hH_mem _ h1), dite_eq_left (hH_mem _ h2)]
        exact Subtype.ext hvec_eq
      dsimp only [H]; rw [hcone_eq]
    have hH_zero : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), H (0, θ) = Circle.exp θ := by
      intro θ hθ
      let w_θ : Vec3 := mkVec3 (10 * Real.cos θ) (10 * Real.sin θ) 0
      have hw_θ : w_θ ∈ torusBaseSet3 := by
        have hp := torusPolarVec3_props (show (0 : ℝ) ^ 2 + 0 ^ 2 < 1 / 16 by norm_num) θ
        have hweq : torusPolarVec3 0 0 θ = w_θ := by
          dsimp only [torusPolarVec3, w_θ]; simp
        rw [← hweq]; change torusRSm3 _ < 3 / 2; linarith [hp.2.2.2.2.2]
      have hw_t : w_θ ∈ c_tor.target := hc_tgt ▸ hw_θ
      let u_θ : torusOpens3 c_tor := ⟨c_tor.symm w_θ, c_tor.map_target hw_t⟩
      have h0_mem : ((0 : ℝ), θ) ∈ K_box := ⟨⟨le_rfl, zero_le_one⟩, hθ⟩
      have hcone_eq : H_cone (0, θ) = misnerConeMap4 c_tor hc_tgt u_θ := by
        ext1
        dsimp only [H_cone]
        rw [dite_eq_left (hH_mem _ h0_mem)]
        change H_vec (0, θ) = mkTimeSpace4 (-1) (c_tor (c_tor.symm w_θ))
        rw [c_tor.right_inv hw_t]
        dsimp only [H_vec, t_hom, torusPolarVec3, w_θ]
        congr 1
        · ring
        · simp
      dsimp only [H]
      rw [hcone_eq, hfix_ι u_θ, hΨ_mark u_θ.1]
      exact hπ_ring θ
    have hH_one : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖(H (1, θ) : ℂ) - (Ψ z_star : ℂ)‖ < (1 / 2 : ℝ) := by
      intro θ hθ
      have h1_mem : ((1 : ℝ), θ) ∈ K_box := ⟨⟨zero_le_one, le_rfl⟩, hθ⟩
      have hcone_eq : H_cone (1, θ) =
          conePolarPt4 σ_mid x_star y_star θ hσ_mid_nn hxy_star := by
        ext1
        dsimp only [H_cone]
        rw [dite_eq_left (hH_mem _ h1_mem)]
        dsimp only [H_vec, conePolarPt4, t_hom]
        congr 1
        · ring
        · simp
      dsimp only [H]
      rw [hcone_eq]
      exact hP_in_W θ hθ
    exact not_circle_homotopic_exp_to_arc H hH_cont hH_per hH_zero (Ψ z_star) hH_one

/-! ### 4d. Bifurcating Smooth 4D Vacuum Horizon Extensions, Compact Initial Past, CTCs, and `C^0 ∩ W^{1,2}_{loc}` Extendibility -/

/-- Horizon boundary point `(10, 0, 0, 0) ∈ taubMisnerOpens4` (`V = 0`). -/
def taubMisnerHorizonPt10_0 : taubMisnerOpens4 :=
  ⟨mkVec4 10 0 0 0, by
    have h : tmRhoSq4 (mkVec4 10 0 0 0) = 100 := by rw [tmRhoSq4_eq]; simp; norm_num
    exact ⟨by rw [h]; norm_num, by rw [h]; norm_num, by simp⟩⟩

/-- Orthogonal horizon boundary point `(0, 10, 0, 0) ∈ taubMisnerOpens4` (`V = 0`). -/
def taubMisnerHorizonPt0_10 : taubMisnerOpens4 :=
  ⟨mkVec4 0 10 0 0, by
    have h : tmRhoSq4 (mkVec4 0 10 0 0) = 100 := by rw [tmRhoSq4_eq]; simp; norm_num
    exact ⟨by rw [h]; norm_num, by rw [h]; norm_num, by simp⟩⟩

lemma inr_horizonPt10_0_not_mem_range_inl
    {M : Type*} [TopologicalSpace M]
    (ι : misnerConeOpens4 → M) (h_oe : Topology.IsOpenEmbedding ι)
    {ε : ℝ} (hε : ε ^ 2 = 1) :
    GlueSpace4.inr (attachChart4 ι h_oe ε hε) taubMisnerHorizonPt10_0 ∉
      Set.range (GlueSpace4.inl (attachChart4 ι h_oe ε hε)) := by
  let e_att := attachChart4 ι h_oe ε hε
  rintro ⟨x, hx⟩
  obtain ⟨hxs, hmy⟩ := (GlueSpace4.inl_eq_inr_iff e_att x taubMisnerHorizonPt10_0).1 hx
  have htgt : taubMisnerHorizonPt10_0 ∈ e_att.target := hmy ▸ e_att.map_source hxs
  rw [attachChart4_target ι h_oe hε] at htgt
  have h100 : tmRhoSq4 taubMisnerHorizonPt10_0.1 = 100 := by
    rw [tmRhoSq4_eq]; simp [taubMisnerHorizonPt10_0]; norm_num
  linarith [htgt.2]

/-- **No Common Hausdorff `C^1` Open-Embedding Extension of the `+1` and `-1` Twist Collars**:
Two explicit sequences `yA_k` and `yB_k` in `twistSrcSet4` both converge to `(10, 0, 0, 0)` under
`twistFwd4 (+1)` while converging to `(10, 0, 0, 0)` and `(0, 10, 0, 0)` respectively under
`twistFwd4 (-1)`, violating Hausdorffness/injectivity in any common `C^1` target manifold `N`. -/
theorem not_hasCommonHausdorffC1Extension4_attach
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M}
    (ι : misnerConeOpens4 → M) (h_oe : Topology.IsOpenEmbedding ι)
    (hiso_ι : misnerConeMetric4.IsLocalIsometry g (h_oe.toOpenPartialHomeomorph ι))
    [T2Space (GlueSpace4 (attachChart4 ι h_oe 1 (by norm_num)))]
    [T2Space (GlueSpace4 (attachChart4 ι h_oe (-1) (by norm_num)))] :
    let e_plus := attachChart4 ι h_oe 1 (by norm_num)
    let e_minus := attachChart4 ι h_oe (-1) (by norm_num)
    let hiso_p := isLocalIsometry_trans4 hiso_ι.inverse
      (twistChart4_isLocalIsometry (ε := 1) (by norm_num))
    let hiso_m := isLocalIsometry_trans4 hiso_ι.inverse
      (twistChart4_isLocalIsometry (ε := -1) (by norm_num))
    letI : ChartedSpace Vec4 (GlueSpace4 e_plus) := GlueSpace4.chartedSpace e_plus
    letI : IsManifold I₄ ∞ (GlueSpace4 e_plus) :=
      GlueSpace4.isManifold e_plus hiso_p.1 hiso_p.2.1
    letI : ChartedSpace Vec4 (GlueSpace4 e_minus) := GlueSpace4.chartedSpace e_minus
    letI : IsManifold I₄ ∞ (GlueSpace4 e_minus) :=
      GlueSpace4.isManifold e_minus hiso_m.1 hiso_m.2.1
    ¬ HasCommonHausdorffC1Extension4 (GlueSpace4.inl e_plus) (GlueSpace4.inl e_minus) := by
  let e_ι := h_oe.toOpenPartialHomeomorph ι
  have heι_src : e_ι.source = Set.univ :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ h_oe
  have heι_tgt : e_ι.target = Set.range ι :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ h_oe
  have heι_coe : (e_ι : misnerConeOpens4 → M) = ι :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ h_oe
  let e_plus := attachChart4 ι h_oe 1 (by norm_num)
  let e_minus := attachChart4 ι h_oe (-1) (by norm_num)
  let hiso_p := isLocalIsometry_trans4 hiso_ι.inverse
    (twistChart4_isLocalIsometry (ε := 1) (by norm_num))
  let hiso_m := isLocalIsometry_trans4 hiso_ι.inverse
    (twistChart4_isLocalIsometry (ε := -1) (by norm_num))
  let _ : ChartedSpace Vec4 (GlueSpace4 e_plus) := GlueSpace4.chartedSpace e_plus
  let _ : IsManifold I₄ ∞ (GlueSpace4 e_plus) :=
    GlueSpace4.isManifold e_plus hiso_p.1 hiso_p.2.1
  let _ : ChartedSpace Vec4 (GlueSpace4 e_minus) := GlueSpace4.chartedSpace e_minus
  let _ : IsManifold I₄ ∞ (GlueSpace4 e_minus) :=
    GlueSpace4.isManifold e_minus hiso_m.1 hiso_m.2.1
  dsimp only
  intro hcommon
  obtain ⟨N, tsN, hcommon⟩ := hcommon
  let _ : TopologicalSpace N := tsN
  obtain ⟨ht2N, csN, hcommon⟩ := hcommon
  let _ : T2Space N := ht2N
  let _ : ChartedSpace Vec4 N := csN
  obtain ⟨_, E₁, E₂, hE₁_src, hE₂_src, hE₁_sm, _, hE₂_sm, _, hagree⟩ := hcommon
  have hE₁_cont : Continuous E₁ := hE₁_sm.continuous
  have hE₂_cont : Continuous E₂ := hE₂_sm.continuous
  have hxy0 : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < (1 / 16 : ℝ) := by norm_num
  have hbridge {ε : ℝ} (hε : ε ^ 2 = 1) (q : misnerConeOpens4) (hq : q.1 ∈ twistSrcSet4) :
      GlueSpace4.inl (attachChart4 ι h_oe ε hε) (ι q) =
        GlueSpace4.inr (attachChart4 ι h_oe ε hε) (twistChart4 ε hε q) := by
    have hleft : e_ι.symm (ι q) = q := by
      rw [← heι_coe]; exact e_ι.left_inv (heι_src ▸ Set.mem_univ q)
    have hsrc : ι q ∈ (attachChart4 ι h_oe ε hε).source := by
      change ι q ∈ e_ι.symm.source ∧ e_ι.symm (ι q) ∈ (twistChart4 ε hε).source
      rw [OpenPartialHomeomorph.symm_source, heι_tgt, hleft, twistChart4_source hε]
      exact ⟨Set.mem_range_self q, hq⟩
    refine (GlueSpace4.inl_eq_inr_iff (attachChart4 ι h_oe ε hε) (ι q) _).2 ⟨hsrc, ?_⟩
    change twistChart4 ε hε (e_ι.symm (ι q)) = twistChart4 ε hε q
    rw [hleft]
  -- Helper: convergence in `Vec4` lifts to `taubMisnerOpens4`.
  have hlift_tend {seq : ℕ → taubMisnerOpens4} {pt : taubMisnerOpens4}
      (h : Tendsto (fun k => (seq k).1) atTop (𝓝 pt.1)) :
      Tendsto seq atTop (𝓝 pt) :=
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr h
  -- Sequence A: `σA_k = 10 π (k + 1)`, `θ = 0`.
  let σA (k : ℕ) : ℝ := 10 * Real.pi * ((k : ℝ) + 1)
  have hσA_pos (k : ℕ) : 0 < σA k := by dsimp [σA]; positivity
  let yA (k : ℕ) : misnerConeOpens4 := conePolarPt4 (σA k) 0 0 0 (hσA_pos k).le hxy0
  have hyA_src (k : ℕ) : (yA k).1 ∈ twistSrcSet4 := by
    have hp := torusPolarVec3_props hxy0 0
    have ht0 : (yA k).1 0 = -Real.exp (-σA k) := by simp [yA, conePolarPt4, mkTimeSpace4]
    have hsp : spaceProj4 (yA k).1 = torusPolarVec3 0 0 0 := spaceProj4_mkTimeSpace4 _ _
    have hexp_lt1 : Real.exp (-σA k) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hσA_pos k))
    have hexp_pos : 0 < Real.exp (-σA k) := Real.exp_pos _
    refine ⟨by rw [ht0]; linarith, by rw [ht0]; linarith, ?_⟩
    rw [hsp, hp.2.2.2.1, hp.2.2.2.2.1]; norm_num
  have hyA_fwd {ε : ℝ} (hε : ε ^ 2 = 1) (k : ℕ) :
      (twistChart4 ε hε (yA k)).1 = mkVec4 (10 - Real.exp (-σA k) ^ 2) 0 0 0 := by
    rw [twistChart4_apply_val hε (hyA_src k)]
    have hp := torusPolarVec3_props hxy0 0
    have ht0 : (yA k).1 0 = -Real.exp (-σA k) := by simp [yA, conePolarPt4, mkTimeSpace4]
    have hsp : spaceProj4 (yA k).1 = torusPolarVec3 0 0 0 := spaceProj4_mkTimeSpace4 _ _
    have hα : twistAlpha ((yA k).1 0) = ((0 : ℝ) + ((k + 1 : ℕ) : ℤ) * (2 * Real.pi)) := by
      rw [ht0]; unfold twistAlpha
      rw [neg_neg, Real.log_exp]
      dsimp only [σA]; push_cast; ring
    have hcos_α : Real.cos (twistAlpha ((yA k).1 0)) = 1 := by
      rw [hα, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    have hsin_α : Real.sin (twistAlpha ((yA k).1 0)) = 0 := by
      rw [hα, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    unfold twistFwd4
    dsimp only
    rw [hcos_α, hsin_α, ht0, hsp, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1]
    simp only [torusPolarVec3, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      mkVec3_zero, mkVec3_one]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp
  have hσA_atTop : Tendsto σA atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact h1.const_mul_atTop (by positivity)
  have hexpA_zero : Tendsto (fun k => Real.exp (-σA k)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hσA_atTop
  have hvecA_tend : Tendsto (fun k => mkVec4 (10 - Real.exp (-σA k) ^ 2) 0 0 0) atTop
      (𝓝 taubMisnerHorizonPt10_0.1) := by
    have hR : Tendsto (fun k => 10 - Real.exp (-σA k) ^ 2) atTop (𝓝 10) := by
      simpa using (tendsto_const_nhds (x := (10 : ℝ))).sub (hexpA_zero.pow 2)
    change Tendsto _ atTop (𝓝 (mkVec4 10 0 0 0))
    unfold mkVec4
    exact (((hR.smul tendsto_const_nhds).add tendsto_const_nhds).add
      tendsto_const_nhds).add tendsto_const_nhds
  have hA_eq : E₁ (GlueSpace4.inr e_plus taubMisnerHorizonPt10_0) =
      E₂ (GlueSpace4.inr e_minus taubMisnerHorizonPt10_0) := by
    have h1 : Tendsto (fun k => E₁ (GlueSpace4.inr e_plus (twistChart4 1 (by norm_num) (yA k))))
        atTop (𝓝 (E₁ (GlueSpace4.inr e_plus taubMisnerHorizonPt10_0))) :=
      (hE₁_cont.comp (GlueSpace4.inr_isOpenEmbedding e_plus).continuous).tendsto _ |>.comp
        (hlift_tend (hvecA_tend.congr fun k => (hyA_fwd (by norm_num) k).symm))
    have h2 : Tendsto (fun k => E₂ (GlueSpace4.inr e_minus (twistChart4 (-1) (by norm_num) (yA k))))
        atTop (𝓝 (E₂ (GlueSpace4.inr e_minus taubMisnerHorizonPt10_0))) :=
      (hE₂_cont.comp (GlueSpace4.inr_isOpenEmbedding e_minus).continuous).tendsto _ |>.comp
        (hlift_tend (hvecA_tend.congr fun k => (hyA_fwd (by norm_num) k).symm))
    have heq_seq : ∀ k : ℕ,
        E₁ (GlueSpace4.inr e_plus (twistChart4 1 (by norm_num) (yA k))) =
        E₂ (GlueSpace4.inr e_minus (twistChart4 (-1) (by norm_num) (yA k))) := fun k => by
      rw [← hbridge (by norm_num) (yA k) (hyA_src k),
        ← hbridge (by norm_num) (yA k) (hyA_src k)]
      exact hagree (ι (yA k))
    exact tendsto_nhds_unique h1 (h2.congr fun k => (heq_seq k).symm)
  -- Sequence B: `σB_k = 5 π / 4 + 10 π (k + 1)`, `θ = -π / 4`.
  let σB (k : ℕ) : ℝ := 5 * Real.pi / 4 + 10 * Real.pi * ((k : ℝ) + 1)
  have hσB_pos (k : ℕ) : 0 < σB k := by dsimp [σB]; positivity
  let yB (k : ℕ) : misnerConeOpens4 :=
    conePolarPt4 (σB k) 0 0 (-(Real.pi / 4)) (hσB_pos k).le hxy0
  have hyB_src (k : ℕ) : (yB k).1 ∈ twistSrcSet4 := by
    have hp := torusPolarVec3_props hxy0 (-(Real.pi / 4))
    have ht0 : (yB k).1 0 = -Real.exp (-σB k) := by simp [yB, conePolarPt4, mkTimeSpace4]
    have hsp : spaceProj4 (yB k).1 = torusPolarVec3 0 0 (-(Real.pi / 4)) :=
      spaceProj4_mkTimeSpace4 _ _
    have hexp_lt1 : Real.exp (-σB k) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hσB_pos k))
    have hexp_pos : 0 < Real.exp (-σB k) := Real.exp_pos _
    refine ⟨by rw [ht0]; linarith, by rw [ht0]; linarith, ?_⟩
    rw [hsp, hp.2.2.2.1, hp.2.2.2.2.1]; norm_num
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hyB_fwd_plus (k : ℕ) :
      (twistChart4 1 (by norm_num) (yB k)).1 =
        mkVec4 (10 - Real.exp (-σB k) ^ 2) 0 0 0 := by
    rw [twistChart4_apply_val (by norm_num) (hyB_src k)]
    have hp := torusPolarVec3_props hxy0 (-(Real.pi / 4))
    have ht0 : (yB k).1 0 = -Real.exp (-σB k) := by simp [yB, conePolarPt4, mkTimeSpace4]
    have hsp : spaceProj4 (yB k).1 = torusPolarVec3 0 0 (-(Real.pi / 4)) :=
      spaceProj4_mkTimeSpace4 _ _
    have hα : twistAlpha ((yB k).1 0) = (Real.pi / 4 + ((k + 1 : ℕ) : ℤ) * (2 * Real.pi)) := by
      rw [ht0]; unfold twistAlpha
      rw [neg_neg, Real.log_exp]
      dsimp only [σB]; push_cast; ring
    have hcos_α : Real.cos (twistAlpha ((yB k).1 0)) = Real.sqrt 2 / 2 := by
      rw [hα, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_four]
    have hsin_α : Real.sin (twistAlpha ((yB k).1 0)) = Real.sqrt 2 / 2 := by
      rw [hα, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_four]
    unfold twistFwd4
    dsimp only
    rw [hcos_α, hsin_α, ht0, hsp, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1]
    simp only [torusPolarVec3, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four, mkVec3_zero, mkVec3_one]
    refine PiLp.ext fun i => ?_
    fin_cases i
    · change (mkVec4 _ _ _ _) 0 = (mkVec4 _ _ _ _) 0
      simp only [mkVec4_zero]
      linear_combination ((10 - Real.exp (-σB k) ^ 2) / 2) * hsq2
    · change (mkVec4 _ _ _ _) 1 = (mkVec4 _ _ _ _) 1
      simp only [mkVec4_one]
      ring
    · simp
    · simp
  have hyB_fwd_minus (k : ℕ) :
      (twistChart4 (-1) (by norm_num) (yB k)).1 =
        mkVec4 0 (10 - Real.exp (-σB k) ^ 2) 0 0 := by
    rw [twistChart4_apply_val (by norm_num) (hyB_src k)]
    have hp := torusPolarVec3_props hxy0 (-(Real.pi / 4))
    have ht0 : (yB k).1 0 = -Real.exp (-σB k) := by simp [yB, conePolarPt4, mkTimeSpace4]
    have hsp : spaceProj4 (yB k).1 = torusPolarVec3 0 0 (-(Real.pi / 4)) :=
      spaceProj4_mkTimeSpace4 _ _
    have hα : twistAlpha ((yB k).1 0) = (Real.pi / 4 + ((k + 1 : ℕ) : ℤ) * (2 * Real.pi)) := by
      rw [ht0]; unfold twistAlpha
      rw [neg_neg, Real.log_exp]
      dsimp only [σB]; push_cast; ring
    have hcos_α : Real.cos (twistAlpha ((yB k).1 0)) = Real.sqrt 2 / 2 := by
      rw [hα, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_four]
    have hsin_α : Real.sin (twistAlpha ((yB k).1 0)) = Real.sqrt 2 / 2 := by
      rw [hα, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_four]
    unfold twistFwd4
    dsimp only
    rw [hcos_α, hsin_α, ht0, hsp, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1]
    simp only [torusPolarVec3, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four, mkVec3_zero, mkVec3_one]
    refine PiLp.ext fun i => ?_
    fin_cases i
    · change (mkVec4 _ _ _ _) 0 = (mkVec4 _ _ _ _) 0
      simp only [mkVec4_zero]
      ring
    · change (mkVec4 _ _ _ _) 1 = (mkVec4 _ _ _ _) 1
      simp only [mkVec4_one]
      linear_combination ((10 - Real.exp (-σB k) ^ 2) / 2) * hsq2
    · simp
    · simp
  have hσB_atTop : Tendsto σB atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => 10 * Real.pi * ((k : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
    exact tendsto_const_nhds.add_atTop h1
  have hexpB_zero : Tendsto (fun k => Real.exp (-σB k)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hσB_atTop
  have hR_B : Tendsto (fun k => 10 - Real.exp (-σB k) ^ 2) atTop (𝓝 10) := by
    simpa using (tendsto_const_nhds (x := (10 : ℝ))).sub (hexpB_zero.pow 2)
  have hvecB_plus : Tendsto (fun k => mkVec4 (10 - Real.exp (-σB k) ^ 2) 0 0 0) atTop
      (𝓝 taubMisnerHorizonPt10_0.1) := by
    change Tendsto _ atTop (𝓝 (mkVec4 10 0 0 0))
    unfold mkVec4
    exact (((hR_B.smul tendsto_const_nhds).add tendsto_const_nhds).add
      tendsto_const_nhds).add tendsto_const_nhds
  have hvecB_minus : Tendsto (fun k => mkVec4 0 (10 - Real.exp (-σB k) ^ 2) 0 0) atTop
      (𝓝 taubMisnerHorizonPt0_10.1) := by
    change Tendsto _ atTop (𝓝 (mkVec4 0 10 0 0))
    unfold mkVec4
    exact (((tendsto_const_nhds.add (hR_B.smul tendsto_const_nhds)).add
      tendsto_const_nhds).add tendsto_const_nhds)
  have hB_eq : E₁ (GlueSpace4.inr e_plus taubMisnerHorizonPt10_0) =
      E₂ (GlueSpace4.inr e_minus taubMisnerHorizonPt0_10) := by
    have h1 : Tendsto (fun k => E₁ (GlueSpace4.inr e_plus (twistChart4 1 (by norm_num) (yB k))))
        atTop (𝓝 (E₁ (GlueSpace4.inr e_plus taubMisnerHorizonPt10_0))) :=
      (hE₁_cont.comp (GlueSpace4.inr_isOpenEmbedding e_plus).continuous).tendsto _ |>.comp
        (hlift_tend (hvecB_plus.congr fun k => (hyB_fwd_plus k).symm))
    have h2 : Tendsto (fun k => E₂ (GlueSpace4.inr e_minus (twistChart4 (-1) (by norm_num) (yB k))))
        atTop (𝓝 (E₂ (GlueSpace4.inr e_minus taubMisnerHorizonPt0_10))) :=
      (hE₂_cont.comp (GlueSpace4.inr_isOpenEmbedding e_minus).continuous).tendsto _ |>.comp
        (hlift_tend (hvecB_minus.congr fun k => (hyB_fwd_minus k).symm))
    have heq_seq : ∀ k : ℕ,
        E₁ (GlueSpace4.inr e_plus (twistChart4 1 (by norm_num) (yB k))) =
        E₂ (GlueSpace4.inr e_minus (twistChart4 (-1) (by norm_num) (yB k))) := fun k => by
      rw [← hbridge (by norm_num) (yB k) (hyB_src k),
        ← hbridge (by norm_num) (yB k) (hyB_src k)]
      exact hagree (ι (yB k))
    exact tendsto_nhds_unique h1 (h2.congr fun k => (heq_seq k).symm)
  have hE₂_eq : E₂ (GlueSpace4.inr e_minus taubMisnerHorizonPt10_0) =
      E₂ (GlueSpace4.inr e_minus taubMisnerHorizonPt0_10) :=
    hA_eq.symm.trans hB_eq
  have hinr_eq := E₂.injOn (hE₂_src ▸ Set.mem_univ _) (hE₂_src ▸ Set.mem_univ _) hE₂_eq
  have hpt_eq := GlueSpace4.inr_injective e_minus hinr_eq
  have h0_eq : (taubMisnerHorizonPt10_0.1 0) = (taubMisnerHorizonPt0_10.1 0) :=
    congrArg (fun p : taubMisnerOpens4 => p.1 0) hpt_eq
  simp [taubMisnerHorizonPt10_0, taubMisnerHorizonPt0_10] at h0_eq

/-- Smooth future-directed timelike horizon-crossing curve in `taubMisnerOpens4` reaching
`taubMisnerHorizonPt10_0 = (10, 0, 0, 0)` at `s = 1` from `twistTgtSet4` (`s ∈ [0, 1)`). -/
def tmBoundaryCurveVec4 (s : ℝ) : Vec4 :=
  let V := (s - 1) / (4 + (s - 1) ^ 2)
  let θ := (1 / 20 : ℝ) * (s - 1)
  mkVec4 ((10 + V) * Real.cos θ) ((10 + V) * Real.sin θ) 0 0

lemma tmBoundaryCurveVec4_mem (s : ℝ) : tmBoundaryCurveVec4 s ∈ taubMisnerSet4 := by
  let V := (s - 1) / (4 + (s - 1) ^ 2)
  let θ := (1 / 20 : ℝ) * (s - 1)
  have hden : 0 < 4 + (s - 1) ^ 2 := by positivity
  have hV_gt : (-1 / 2 : ℝ) < V := by
    dsimp only [V]
    rw [lt_div_iff₀ hden]
    nlinarith [sq_nonneg ((s - 1) + 1)]
  have hV_lt : V < (1 / 2 : ℝ) := by
    dsimp only [V]
    rw [div_lt_iff₀ hden]
    nlinarith [sq_nonneg ((s - 1) - 1)]
  have hrho : tmRhoSq4 (tmBoundaryCurveVec4 s) = (10 + V) ^ 2 := by
    rw [tmRhoSq4_eq]
    simp only [tmBoundaryCurveVec4, mkVec4_zero, mkVec4_one]
    calc ((10 + V) * Real.cos θ) ^ 2 + ((10 + V) * Real.sin θ) ^ 2
        = (10 + V) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = (10 + V) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  refine ⟨by rw [hrho]; nlinarith, by rw [hrho]; nlinarith, by simp [tmBoundaryCurveVec4]⟩

def tmBoundaryCurve4 (s : ℝ) : taubMisnerOpens4 :=
  ⟨tmBoundaryCurveVec4 s, tmBoundaryCurveVec4_mem s⟩

lemma contMDiff_tmBoundaryCurve4 : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ tmBoundaryCurve4 := by
  intro s
  let e_O := opensSubtypePartialHomeomorph taubMisnerOpens4
  have hs_tgt : tmBoundaryCurveVec4 s ∈ e_O.target := by
    rw [opensSubtypePartialHomeomorph_target]; exact tmBoundaryCurveVec4_mem s
  have hV_cd : ContDiff ℝ ∞ (fun u : ℝ => (u - 1) / (4 + (u - 1) ^ 2)) :=
    (contDiff_id.sub contDiff_const).div
      (contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2))
      (fun u => ne_of_gt (by positivity))
  have hθ_cd : ContDiff ℝ ∞ (fun u : ℝ => (1 / 20 : ℝ) * (u - 1)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hvec_cd : ContDiff ℝ ∞ tmBoundaryCurveVec4 := by
    unfold tmBoundaryCurveVec4
    exact contDiff_mkVec4
      ((contDiff_const.add hV_cd).mul (Real.contDiff_cos.comp hθ_cd))
      ((contDiff_const.add hV_cd).mul (Real.contDiff_sin.comp hθ_cd))
      contDiff_const contDiff_const
  have hsym : ContMDiffAt I₄ I₄ ∞ e_O.symm (tmBoundaryCurveVec4 s) :=
    (opensSubtypePartialHomeomorph_symm_contMDiffOn taubMisnerOpens4).contMDiffAt
      (e_O.open_target.mem_nhds hs_tgt)
  refine (hsym.comp s hvec_cd.contDiffAt.contMDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => ?_)
  exact (opensSubtypePartialHomeomorph_symm_eq taubMisnerOpens4 (tmBoundaryCurveVec4_mem u)).symm

lemma tmBoundaryCurve4_one : tmBoundaryCurve4 1 = taubMisnerHorizonPt10_0 := by
  ext1
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [tmBoundaryCurve4, tmBoundaryCurveVec4, taubMisnerHorizonPt10_0]

lemma tmBoundaryCurve4_mem_twistTgt_of_lt_one {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (tmBoundaryCurve4 s).1 ∈ twistTgtSet4 := by
  have htm := tmBoundaryCurveVec4_mem s
  refine ⟨htm.1, ?_, htm.2.2⟩
  let V := (s - 1) / (4 + (s - 1) ^ 2)
  have hden : 0 < 4 + (s - 1) ^ 2 := by positivity
  have hV_neg : V < 0 := div_neg_of_neg_of_pos (by linarith [hs.2]) hden
  have hV_gt : (-1 / 2 : ℝ) < V := by
    dsimp only [V]; rw [lt_div_iff₀ hden]; nlinarith [sq_nonneg ((s - 1) + 1)]
  have hrho : tmRhoSq4 (tmBoundaryCurveVec4 s) = (10 + V) ^ 2 := by
    rw [tmRhoSq4_eq]
    simp only [tmBoundaryCurveVec4, mkVec4_zero, mkVec4_one]
    calc ((10 + V) * Real.cos ((1 / 20 : ℝ) * (s - 1))) ^ 2 +
          ((10 + V) * Real.sin ((1 / 20 : ℝ) * (s - 1))) ^ 2
        = (10 + V) ^ 2 *
            (Real.cos ((1 / 20 : ℝ) * (s - 1)) ^ 2 + Real.sin ((1 / 20 : ℝ) * (s - 1)) ^ 2) := by
            ring
      _ = (10 + V) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  change tmRhoSq4 (tmBoundaryCurveVec4 s) < 100
  rw [hrho]
  nlinarith

lemma tmBoundaryCurve4_futureTimelike {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    taubMisnerMetric4.form (tmBoundaryCurve4 s)
      (curveVelocity (I := I₄) tmBoundaryCurve4 s)
      (curveVelocity (I := I₄) tmBoundaryCurve4 s) < 0 ∧
    taubMisnerMetric4.form (tmBoundaryCurve4 s)
      (taubMisnerOrient4.field (tmBoundaryCurve4 s))
      (curveVelocity (I := I₄) tmBoundaryCurve4 s) < 0 := by
  have hd_sub := hasDerivAt_subtypeVal_curve_opens4 (s := s) contMDiff_tmBoundaryCurve4.contMDiffAt
  let u := s - 1
  let D_den := 4 + u ^ 2
  have hden_pos : 0 < D_den := by dsimp [D_den]; positivity
  have hden_ne : D_den ≠ 0 := ne_of_gt hden_pos
  let V := u / D_den
  let dV := (4 - u ^ 2) / D_den ^ 2
  let θ := (1 / 20 : ℝ) * u
  let v₀ : Vec4 :=
    mkVec4 (dV * Real.cos θ - (10 + V) * (1 / 20 : ℝ) * Real.sin θ)
      (dV * Real.sin θ + (10 + V) * (1 / 20 : ℝ) * Real.cos θ) 0 0
  have hd_vec : HasDerivAt tmBoundaryCurveVec4 v₀ s := by
    have hu : HasDerivAt (fun r : ℝ => r - 1) 1 s := by
      simpa using (hasDerivAt_id s).sub_const (1 : ℝ)
    have hden_d : HasDerivAt (fun r : ℝ => 4 + (r - 1) ^ 2) (2 * u) s := by
      refine ((hasDerivAt_const s (4 : ℝ)).add (hu.pow 2)).congr_deriv ?_
      dsimp only [u]; ring
    have hinv_d : HasDerivAt (fun r : ℝ => (4 + (r - 1) ^ 2)⁻¹) (-(2 * u) / D_den ^ 2) s := by
      refine ((hasDerivAt_inv hden_ne).comp s hden_d).congr_deriv ?_
      dsimp only [D_den]; ring
    have hV_d : HasDerivAt (fun r : ℝ => (r - 1) / (4 + (r - 1) ^ 2)) dV s := by
      have hfn : (fun r : ℝ => (r - 1) / (4 + (r - 1) ^ 2)) =
          fun r : ℝ => (r - 1) * (4 + (r - 1) ^ 2)⁻¹ := by
        funext r; exact div_eq_mul_inv _ _
      rw [hfn]
      refine (hu.mul hinv_d).congr_deriv ?_
      dsimp only [dV, D_den, u]
      field_simp
      ring
    have hR_d : HasDerivAt (fun r : ℝ => 10 + (r - 1) / (4 + (r - 1) ^ 2)) dV s :=
      ((hasDerivAt_const s (10 : ℝ)).add hV_d).congr_deriv (by ring)
    have hθ_d : HasDerivAt (fun r : ℝ => (1 / 20 : ℝ) * (r - 1)) (1 / 20 : ℝ) s := by
      refine (hu.const_mul (1 / 20 : ℝ)).congr_deriv ?_
      ring
    have hcos_d := (Real.hasDerivAt_cos θ).comp s hθ_d
    have hsin_d := (Real.hasDerivAt_sin θ).comp s hθ_d
    have h0_d : HasDerivAt
        (fun r : ℝ => (10 + (r - 1) / (4 + (r - 1) ^ 2)) * Real.cos ((1 / 20 : ℝ) * (r - 1)))
        (dV * Real.cos θ - (10 + V) * (1 / 20 : ℝ) * Real.sin θ) s := by
      refine (hR_d.mul hcos_d).congr_deriv ?_
      dsimp only [Function.comp_apply, V, D_den, u, θ]; ring
    have h1_d : HasDerivAt
        (fun r : ℝ => (10 + (r - 1) / (4 + (r - 1) ^ 2)) * Real.sin ((1 / 20 : ℝ) * (r - 1)))
        (dV * Real.sin θ + (10 + V) * (1 / 20 : ℝ) * Real.cos θ) s := by
      refine (hR_d.mul hsin_d).congr_deriv ?_
      dsimp only [Function.comp_apply, V, D_den, u, θ]; ring
    unfold tmBoundaryCurveVec4 mkVec4
    refine (((h0_d.smul_const (basisVec4 0)).add (h1_d.smul_const (basisVec4 1))).add
      ((hasDerivAt_const s (0 : ℝ)).smul_const (basisVec4 2)) |>.add
      ((hasDerivAt_const s (0 : ℝ)).smul_const (basisVec4 3))).congr_deriv ?_
    rfl
  have hvel : (curveVelocity (I := I₄) tmBoundaryCurve4 s : Vec4) = v₀ :=
    hd_sub.unique hd_vec
  have hu_bd : (-1 : ℝ) ≤ u ∧ u ≤ 0 := ⟨by dsimp [u]; linarith [hs.1], by dsimp [u]; linarith [hs.2]⟩
  have hu2_bd : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith⟩
  have hV_bd : (-1 / 5 : ℝ) ≤ V ∧ V ≤ 0 := by
    constructor
    · dsimp only [V, D_den]; rw [le_div_iff₀ (by positivity)]; nlinarith
    · exact div_nonpos_of_nonpos_of_nonneg hu_bd.2 hden_pos.le
  have hdV_ge : (3 / 25 : ℝ) ≤ dV := by
    dsimp only [dV, D_den]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hu2_bd.1, hu2_bd.2]
  have h10V_pos : 0 < 10 + V := by linarith
  have hrhoSq : tmRhoSq4 (tmBoundaryCurveVec4 s) = (10 + V) ^ 2 := by
    rw [tmRhoSq4_eq]
    simp only [tmBoundaryCurveVec4, mkVec4_zero, mkVec4_one]
    calc ((10 + V) * Real.cos θ) ^ 2 + ((10 + V) * Real.sin θ) ^ 2
        = (10 + V) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = (10 + V) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hrho : tmRho4 (tmBoundaryCurveVec4 s) = 10 + V := by
    unfold tmRho4 torusRho3
    change Real.sqrt (tmRhoSq4 (tmBoundaryCurveVec4 s)) = 10 + V
    rw [hrhoSq, Real.sqrt_sq h10V_pos.le]
  have hV_eq : tmV4 (tmBoundaryCurveVec4 s) = V := by
    unfold tmV4; rw [hrho]; ring
  have hdV_v : tmDV4 (tmBoundaryCurveVec4 s) v₀ = dV := by
    rw [tmDV4_apply, hrho]
    simp only [tmBoundaryCurveVec4, v₀, mkVec4_zero, mkVec4_one]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hne : 10 + V ≠ 0 := ne_of_gt h10V_pos
    have hnum : ((10 + V) * Real.cos θ * (dV * Real.cos θ - (10 + V) * (1 / 20 : ℝ) * Real.sin θ) +
        (10 + V) * Real.sin θ * (dV * Real.sin θ + (10 + V) * (1 / 20 : ℝ) * Real.cos θ)) =
        (10 + V) * dV * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
      dsimp only [V, D_den, u, θ]; ring
    rw [hnum, hcs, mul_one, mul_div_cancel_left₀ _ hne]
  have hdPsi_v : tmDPsi4 (tmBoundaryCurveVec4 s) v₀ = (1 / 4 : ℝ) := by
    rw [tmDPsi4_apply, hrhoSq]
    simp only [tmBoundaryCurveVec4, v₀, mkVec4_zero, mkVec4_one]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hne : (10 + V) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt h10V_pos)
    have hnum : 5 * (-((10 + V) * Real.sin θ) *
          (dV * Real.cos θ - (10 + V) * (1 / 20 : ℝ) * Real.sin θ) +
        (10 + V) * Real.cos θ *
          (dV * Real.sin θ + (10 + V) * (1 / 20 : ℝ) * Real.cos θ)) =
        (1 / 4 : ℝ) * (10 + V) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
      dsimp only [V, D_den, u, θ]; ring
    rw [hnum, hcs, mul_one, mul_div_cancel_right₀ _ hne]
  have hrhoSq_pos : 0 < tmRhoSq4 (tmBoundaryCurveVec4 s) := by rw [hrhoSq]; positivity
  have hdV_T : tmDV4 (tmBoundaryCurveVec4 s) (taubMisnerOrientVec4 (tmBoundaryCurveVec4 s)) = 5 := by
    simp [taubMisnerOrientVec4, tmDV4_tmVecV4 hrhoSq_pos, tmDV4_tmVecPsi4]
  have hdPsi_T : tmDPsi4 (tmBoundaryCurveVec4 s)
      (taubMisnerOrientVec4 (tmBoundaryCurveVec4 s)) = 1 := by
    simp [taubMisnerOrientVec4, tmDPsi4_tmVecV4, tmDPsi4_tmVecPsi4 hrhoSq_pos]
  change taubMisnerBilin4 (tmBoundaryCurveVec4 s)
      (curveVelocity (I := I₄) tmBoundaryCurve4 s : Vec4)
      (curveVelocity (I := I₄) tmBoundaryCurve4 s : Vec4) < 0 ∧
    taubMisnerBilin4 (tmBoundaryCurveVec4 s)
      (taubMisnerOrientVec4 (tmBoundaryCurveVec4 s))
      (curveVelocity (I := I₄) tmBoundaryCurve4 s : Vec4) < 0
  rw [hvel, taubMisnerBilin4_apply, taubMisnerBilin4_apply,
    hdV_v, hdPsi_v, hdV_T, hdPsi_T, hV_eq]
  simp only [v₀, mkVec4_two, mkVec4_three, mul_zero, add_zero]
  exact ⟨by linarith [hdV_ge, hV_bd.1], by linarith [hdV_ge, hV_bd.1]⟩

/-- **Complete 4D Spacetime Half of `Claim.unconditional_af_pure_vacuum_compact_past_cauchy_horizon`**:
For any smooth 3-manifold `S` admitting a continuous circle map `π_S1 : S → Circle` and a
solid-torus chart `c_tor` (`c_tor.source ⊆ K₀`) on which the 3D vacuum initial data `D` coincide
with the flat-Misner slice `(misner3MetricBilin, misner3SecondBilin)`, every maximal globally
hyperbolic 4D vacuum development `(M, g, T, m)` of `D` admits two incompatible smooth time-oriented
4D Einstein vacuum (`Ric = 0`) proper extensions with compact initial past in `K₀` and smooth
periodic closed future-directed timelike curves, and is future `C^0 ∩ W^{1,2}_{loc}` extendible. -/
public theorem misnerCore_horizon_extensions_of_chart
    {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [Nonempty S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (π_S1 : S → Circle) (hπ_cont : Continuous π_S1)
    (c_tor : OpenPartialHomeomorph S Vec3)
    (hc_atlas : c_tor ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (hc_tgt : c_tor.target = torusBaseSet3)
    (hπ_ring : ∀ θ : ℝ,
      π_S1 (c_tor.symm (mkVec3 (10 * Real.cos θ) (10 * Real.sin θ) 0)) = Circle.exp θ)
    (K₀ : Set S) (hU_sub_K₀ : c_tor.source ⊆ K₀)
    (D : VacuumInitialData Vec3 S)
    (hD_met : ∀ s ∈ c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
      D.metric.form s v₁ v₂ =
        misner3MetricBilin (c_tor s) (mfderiv I₃ I₃ c_tor s v₁) (mfderiv I₃ I₃ c_tor s v₂))
    (hD_sec : ∀ s ∈ c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
      D.second s v₁ v₂ =
        misner3SecondBilin (c_tor s) (mfderiv I₃ I₃ c_tor s v₁) (mfderiv I₃ I₃ c_tor s v₂))
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {m : SpacelikeMarking g Vec3 S}
    (hmax : IsMaximalGloballyHyperbolicVacuumDevelopment4 D g T m) :
    (∃ (M_ext₁ : Type) (ts₁ : TopologicalSpace M_ext₁)
       (M_ext₂ : Type) (ts₂ : TopologicalSpace M_ext₂),
      letI : TopologicalSpace M_ext₁ := ts₁
      letI : TopologicalSpace M_ext₂ := ts₂
      ∃ (_ : T2Space M_ext₁) (_ : SecondCountableTopology M_ext₁)
        (_ : ConnectedSpace M_ext₁) (cs₁ : ChartedSpace Vec4 M_ext₁)
        (_ : T2Space M_ext₂) (_ : SecondCountableTopology M_ext₂)
        (_ : ConnectedSpace M_ext₂) (cs₂ : ChartedSpace Vec4 M_ext₂),
        letI : ChartedSpace Vec4 M_ext₁ := cs₁
        letI : ChartedSpace Vec4 M_ext₂ := cs₂
        ∃ (_ : IsManifold I₄ ∞ M_ext₁)
          (_ : IsManifold I₄ ∞ M_ext₂)
          (g_ext₁ : LorentzianMetric I₄ M_ext₁)
          (T_ext₁ : TimeOrientation g_ext₁) (ι₁ : M → M_ext₁)
          (g_ext₂ : LorentzianMetric I₄ M_ext₂)
          (T_ext₂ : TimeOrientation g_ext₂) (ι₂ : M → M_ext₂),
          IsProperSmoothVacuumExtension4 g T g_ext₁ T_ext₁ ι₁ ∧
          IsProperSmoothVacuumExtension4 g T g_ext₂ T_ext₂ ι₂ ∧
          ¬ HasCommonHausdorffC1Extension4 ι₁ ι₂ ∧
          (∃ p₁ ∈ smoothFutureBoundary4 g T g_ext₁ ι₁,
            ∃ W₁ : Set M_ext₁, IsOpen W₁ ∧ p₁ ∈ W₁ ∧
              ∀ (s : S) (q : M), ι₁ q ∈ W₁ → T.Causal (m.map s) q → s ∈ K₀) ∧
          HasClosedFutureTimelikeCurve4 g_ext₁ T_ext₁ ∧
          (∃ p₂ ∈ smoothFutureBoundary4 g T g_ext₂ ι₂,
            ∃ W₂ : Set M_ext₂, IsOpen W₂ ∧ p₂ ∈ W₂ ∧
              ∀ (s : S) (q : M), ι₂ q ∈ W₂ → T.Causal (m.map s) q → s ∈ K₀) ∧
          HasClosedFutureTimelikeCurve4 g_ext₂ T_ext₂) ∧
    IsFutureC0W12LocExtendible4 g T := by
  obtain ⟨ι, h_oe, hiso_ι, hori_ι, hfix_ι, hdom_ι⟩ :=
    exists_misnerCone_embedding_in_mghd4 c_tor hc_atlas hc_tgt D hD_met hD_sec hmax
  -- Single-collar package for any `ε` with `ε ^ 2 = 1`.
  have hcollar : ∀ {ε : ℝ} (hε : ε ^ 2 = 1),
      let e_att := attachChart4 ι h_oe ε hε
      let hiso_att := isLocalIsometry_trans4 hiso_ι.inverse (twistChart4_isLocalIsometry hε)
      letI : T2Space (GlueSpace4 e_att) :=
        attachChart4_t2Space π_S1 hπ_cont c_tor hc_tgt hπ_ring hmax.toDevelopment
          ι h_oe hiso_ι hori_ι hfix_ι hε
      letI : ConnectedSpace (GlueSpace4 e_att) :=
        GlueSpace4.connectedSpace e_att (attachChart4_source_nonempty ι h_oe hε)
      letI : ChartedSpace Vec4 (GlueSpace4 e_att) := GlueSpace4.chartedSpace e_att
      letI : IsManifold I₄ ∞ (GlueSpace4 e_att) :=
        GlueSpace4.isManifold e_att hiso_att.1 hiso_att.2.1
      let g_ext := GlueSpace4.gluedLorentzianMetric4 e_att g taubMisnerMetric4 hiso_att
      ∃ T_ext : TimeOrientation g_ext,
        IsProperSmoothVacuumExtension4 g T g_ext T_ext (GlueSpace4.inl e_att) ∧
        (∃ p_ext ∈ smoothFutureBoundary4 g T g_ext (GlueSpace4.inl e_att),
          ∃ W_ext : Set (GlueSpace4 e_att), IsOpen W_ext ∧ p_ext ∈ W_ext ∧
            ∀ (s : S) (q : M), GlueSpace4.inl e_att q ∈ W_ext → T.Causal (m.map s) q → s ∈ K₀) ∧
        HasClosedFutureTimelikeCurve4 g_ext T_ext := by
    intro ε hε
    let e_att := attachChart4 ι h_oe ε hε
    let hiso_att := isLocalIsometry_trans4 hiso_ι.inverse (twistChart4_isLocalIsometry hε)
    have hori_att : T.Preserves taubMisnerOrient4 e_att :=
      preserves_trans4 hiso_ι.inverse (twistChart4_isLocalIsometry hε)
        (hori_ι.inverse hiso_ι) (twistChart4_preserves_orient hε)
    let _ : T2Space (GlueSpace4 e_att) :=
      attachChart4_t2Space π_S1 hπ_cont c_tor hc_tgt hπ_ring hmax.toDevelopment
        ι h_oe hiso_ι hori_ι hfix_ι hε
    let _ : ConnectedSpace (GlueSpace4 e_att) :=
      GlueSpace4.connectedSpace e_att (attachChart4_source_nonempty ι h_oe hε)
    let _ : ChartedSpace Vec4 (GlueSpace4 e_att) := GlueSpace4.chartedSpace e_att
    let _ : IsManifold I₄ ∞ (GlueSpace4 e_att) :=
      GlueSpace4.isManifold e_att hiso_att.1 hiso_att.2.1
    let g_ext := GlueSpace4.gluedLorentzianMetric4 e_att g taubMisnerMetric4 hiso_att
    have hiso₁ := GlueSpace4.gluedLorentzianMetric4_inl_isLocalIsometry
      e_att g taubMisnerMetric4 hiso_att
    have hiso₂ := GlueSpace4.gluedLorentzianMetric4_inr_isLocalIsometry
      e_att g taubMisnerMetric4 hiso_att
    obtain ⟨T_ext, hori₁, hori₂⟩ := GlueSpace4.gluedTimeOrientation4
      e_att g taubMisnerMetric4 hiso_att T taubMisnerOrient4 hori_att
    let e₁ := (GlueSpace4.inl_isOpenEmbedding e_att).toOpenPartialHomeomorph
      (GlueSpace4.inl e_att)
    let e₂ := (GlueSpace4.inr_isOpenEmbedding e_att).toOpenPartialHomeomorph
      (GlueSpace4.inr e_att)
    have he₁_src : e₁.source = Set.univ :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _
        (GlueSpace4.inl_isOpenEmbedding e_att)
    have he₁_tgt : e₁.target = Set.range (GlueSpace4.inl e_att) :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _
        (GlueSpace4.inl_isOpenEmbedding e_att)
    have he₁_coe : (e₁ : M → GlueSpace4 e_att) = GlueSpace4.inl e_att :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _
        (GlueSpace4.inl_isOpenEmbedding e_att)
    have he₂_src : e₂.source = Set.univ :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _
        (GlueSpace4.inr_isOpenEmbedding e_att)
    have he₂_tgt : e₂.target = Set.range (GlueSpace4.inr e_att) :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _
        (GlueSpace4.inr_isOpenEmbedding e_att)
    have he₂_coe : (e₂ : taubMisnerOpens4 → GlueSpace4 e_att) = GlueSpace4.inr e_att :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _
        (GlueSpace4.inr_isOpenEmbedding e_att)
    have hsm_inl : ContMDiff I₄ I₄ ∞ (GlueSpace4.inl e_att) :=
      GlueSpace4.inl_contMDiff e_att hiso_att.1 hiso_att.2.1
    have hsm_inr : ContMDiff I₄ I₄ ∞ (GlueSpace4.inr e_att) :=
      GlueSpace4.inr_contMDiff e_att hiso_att.1 hiso_att.2.1
    have hiso_inl_full : ∀ (x : M) (u v : TangentSpace I₄ x),
        g_ext.form (GlueSpace4.inl e_att x)
          (mfderiv I₄ I₄ (GlueSpace4.inl e_att) x u)
          (mfderiv I₄ I₄ (GlueSpace4.inl e_att) x v) = g.form x u v := by
      intro x u v
      have h := hiso₁.2.2 x (he₁_src ▸ Set.mem_univ x) u v
      rwa [he₁_coe] at h
    have hiso_inr_full : ∀ (y : taubMisnerOpens4) (u v : TangentSpace I₄ y),
        g_ext.form (GlueSpace4.inr e_att y)
          (mfderiv I₄ I₄ (GlueSpace4.inr e_att) y u)
          (mfderiv I₄ I₄ (GlueSpace4.inr e_att) y v) = taubMisnerMetric4.form y u v := by
      intro y u v
      have h := hiso₂.2.2 y (he₂_src ▸ Set.mem_univ y) u v
      rwa [he₂_coe] at h
    have hori_inl_full : ∀ x : M,
        g_ext.form (GlueSpace4.inl e_att x) (T_ext.field (GlueSpace4.inl e_att x))
          (mfderiv I₄ I₄ (GlueSpace4.inl e_att) x (T.field x)) < 0 := by
      intro x
      have h := hori₁ x (he₁_src ▸ Set.mem_univ x)
      rwa [he₁_coe] at h
    have hori_inr_full : ∀ y : taubMisnerOpens4,
        g_ext.form (GlueSpace4.inr e_att y) (T_ext.field (GlueSpace4.inr e_att y))
          (mfderiv I₄ I₄ (GlueSpace4.inr e_att) y (taubMisnerOrient4.field y)) < 0 := by
      intro y
      have h := hori₂ y (he₂_src ▸ Set.mem_univ y)
      rwa [he₂_coe] at h
    have hvac_ext : g_ext.IsVacuum := by
      apply MGHD.isVacuum_of_open_cover
      intro p
      rcases (GlueSpace4.range_inl_union_range_inr e_att).symm ▸ Set.mem_univ p with hp1 | hp2
      · refine ⟨M, inferInstance, inferInstance, inferInstance, g, e₁.symm,
          by rwa [OpenPartialHomeomorph.symm_source, he₁_tgt],
          hiso₁.inverse, hmax.toDevelopment.is_vacuum⟩
      · refine ⟨taubMisnerOpens4, inferInstance, inferInstance, inferInstance,
          taubMisnerMetric4, e₂.symm,
          by rwa [OpenPartialHomeomorph.symm_source, he₂_tgt],
          hiso₂.inverse, taubMisnerMetric4_isVacuum⟩
    have hprop_range : Set.range (GlueSpace4.inl e_att) ≠ Set.univ := by
      intro hall
      have hmem : GlueSpace4.inr e_att taubMisnerHorizonPt10_0 ∈
          Set.range (GlueSpace4.inl e_att) := hall.symm ▸ Set.mem_univ _
      exact inr_horizonPt10_0_not_mem_range_inl ι h_oe hε hmem
    have hproper_ext : IsProperSmoothVacuumExtension4 g T g_ext T_ext (GlueSpace4.inl e_att) :=
      { is_vacuum := hvac_ext
        smooth_emb := hsm_inl
        injective := GlueSpace4.inl_injective e_att
        isOpenMap := (GlueSpace4.inl_isOpenEmbedding e_att).isOpenMap
        proper_range := hprop_range
        isometry := hiso_inl_full
        time_orient := hori_inl_full }
    -- Smooth future boundary point `inr taubMisnerHorizonPt10_0` & compact initial past in `K₀`.
    let p_hor_ext : GlueSpace4 e_att := GlueSpace4.inr e_att taubMisnerHorizonPt10_0
    let γ_ext : ℝ → GlueSpace4 e_att := GlueSpace4.inr e_att ∘ tmBoundaryCurve4
    have hγ_ext_sm : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ_ext :=
      hsm_inr.comp contMDiff_tmBoundaryCurve4
    have hvel_inr (s : ℝ) :
        curveVelocity (I := I₄) γ_ext s =
          mfderiv I₄ I₄ (GlueSpace4.inr e_att) (tmBoundaryCurve4 s)
            (curveVelocity (I := I₄) tmBoundaryCurve4 s) :=
      mfderiv_comp_apply s
        ((hsm_inr (tmBoundaryCurve4 s)).mdifferentiableAt (by simp))
        ((contMDiff_tmBoundaryCurve4 s).mdifferentiableAt (by simp)) (1 : ℝ)
    have hp_bdy : p_hor_ext ∈ smoothFutureBoundary4 g T g_ext (GlueSpace4.inl e_att) := by
      refine ⟨inr_horizonPt10_0_not_mem_range_inl ι h_oe hε, γ_ext, hγ_ext_sm, ?_, ?_, ?_⟩
      · dsimp only [γ_ext, p_hor_ext, Function.comp_apply]
        rw [tmBoundaryCurve4_one]
      · intro s hs
        dsimp only [γ_ext, Function.comp_apply]
        rw [hvel_inr s, hiso_inr_full]
        exact (tmBoundaryCurve4_futureTimelike hs).1
      · intro s hs
        have hy_tgt : tmBoundaryCurve4 s ∈ e_att.target := by
          rw [attachChart4_target ι h_oe hε]
          exact tmBoundaryCurve4_mem_twistTgt_of_lt_one hs
        let x := e_att.symm (tmBoundaryCurve4 s)
        have hx_src : x ∈ e_att.source := e_att.map_target hy_tgt
        have hx_eq : GlueSpace4.inl e_att x = γ_ext s :=
          (GlueSpace4.inl_eq_inr_iff e_att x (tmBoundaryCurve4 s)).2
            ⟨hx_src, e_att.right_inv hy_tgt⟩
        refine ⟨x, hx_eq, ?_⟩
        have hft_tm := tmBoundaryCurve4_futureTimelike (Ico_subset_Icc_self hs)
        let y := tmBoundaryCurve4 s
        let v_tm := curveVelocity (I := I₄) tmBoundaryCurve4 s
        let d_inr := mfderiv I₄ I₄ (GlueSpace4.inr e_att) y
        let v_ext := curveVelocity (I := I₄) γ_ext s
        have hv_eq : v_ext = d_inr v_tm := hvel_inr s
        have hvv_ext : g_ext.form (GlueSpace4.inr e_att y) v_ext v_ext < 0 := by
          rw [hv_eq, hiso_inr_full]; exact hft_tm.1
        have htt_inr : g_ext.form (GlueSpace4.inr e_att y)
            (d_inr (taubMisnerOrient4.field y)) (d_inr (taubMisnerOrient4.field y)) < 0 :=
          (hiso_inr_full y _ _).trans_lt (taubMisnerOrient4.timelike y)
        have htv_inr : g_ext.form (GlueSpace4.inr e_att y)
            (d_inr (taubMisnerOrient4.field y)) v_ext < 0 := by
          rw [hv_eq, hiso_inr_full]; exact hft_tm.2
        have hts_inr : g_ext.form (GlueSpace4.inr e_att y)
            (d_inr (taubMisnerOrient4.field y))
            (T_ext.field (GlueSpace4.inr e_att y)) < 0 := by
          rw [g_ext.symmetric]; exact hori_inr_full y
        have hnz_v : v_ext ≠ 0 := fun h0 => by
          rw [h0, map_zero] at hvv_ext; exact lt_irrefl 0 hvv_ext
        have hText_v : g_ext.form (GlueSpace4.inr e_att y)
            (T_ext.field (GlueSpace4.inr e_att y)) v_ext < 0 :=
          g_ext.pair_neg_of_future htt_inr (T_ext.timelike _) hts_inr
            ⟨hvv_ext.le, htv_inr.le⟩ hnz_v
        have hText_v' : g_ext.form (GlueSpace4.inl e_att x)
            (T_ext.field (GlueSpace4.inl e_att x)) v_ext < 0 := by
          dsimp only [γ_ext, Function.comp_apply, y] at hx_eq
          exact hx_eq.symm ▸ hText_v
        have hvv_ext' : g_ext.form (GlueSpace4.inl e_att x) v_ext v_ext < 0 := by
          dsimp only [γ_ext, Function.comp_apply, y] at hx_eq
          exact hx_eq.symm ▸ hvv_ext
        have hnz_v' : (v_ext : TangentSpace I₄ (GlueSpace4.inl e_att x)) ≠ 0 := hnz_v
        let u_inl := mfderiv I₄ I₄ (GlueSpace4.inl e_att) x (T.field x)
        have huu_inl : g_ext.form (GlueSpace4.inl e_att x) u_inl u_inl < 0 :=
          (hiso_inl_full x _ _).trans_lt (T.timelike x)
        exact g_ext.pair_neg_of_future (T_ext.timelike _) huu_inl (hori_inl_full x)
          ⟨hvv_ext'.le, hText_v'.le⟩ hnz_v'
    -- Open neighborhood `W_ext = range (inr e_att)` whose initial past on `S` lies in `K₀`.
    let W_ext : Set (GlueSpace4 e_att) := Set.range (GlueSpace4.inr e_att)
    have hW_past : ∀ (s : S) (q : M),
        GlueSpace4.inl e_att q ∈ W_ext → T.Causal (m.map s) q → s ∈ K₀ := by
      intro s q ⟨y, hy⟩ hsq
      obtain ⟨hq_src, _⟩ := (GlueSpace4.inl_eq_inr_iff e_att q y).1 hy.symm
      have hq_rng : q ∈ Set.range ι := by
        have h1 : q ∈ (h_oe.toOpenPartialHomeomorph ι).symm.source := hq_src.1
        rwa [OpenPartialHomeomorph.symm_source,
          Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ h_oe] at h1
      have hq_dom : q ∈ domainOfDependence4 T m c_tor.source := hdom_ι hq_rng
      exact hU_sub_K₀ (hq_dom.1 ⟨m.map s, Set.mem_range_self s, hsq⟩ hsq)
    -- Closed future-directed timelike curve `inr e_att ∘ tmCTC4`.
    have hctc : HasClosedFutureTimelikeCurve4 g_ext T_ext := by
      let γ_ctc : ℝ → GlueSpace4 e_att := GlueSpace4.inr e_att ∘ tmCTC4
      refine ⟨γ_ctc, hsm_inr.comp contMDiff_tmCTC4, periodic_tmCTC4.comp (GlueSpace4.inr e_att),
        fun s => ?_⟩
      have hvel_c : curveVelocity (I := I₄) γ_ctc s =
          mfderiv I₄ I₄ (GlueSpace4.inr e_att) (tmCTC4 s)
            (curveVelocity (I := I₄) tmCTC4 s) :=
        mfderiv_comp_apply s
          ((hsm_inr (tmCTC4 s)).mdifferentiableAt (by simp))
          ((contMDiff_tmCTC4 s).mdifferentiableAt (by simp)) (1 : ℝ)
      have hft := tmCTC4_futureTimelike s
      let y := tmCTC4 s
      let d := mfderiv I₄ I₄ (GlueSpace4.inr e_att) y
      let vc := curveVelocity (I := I₄) tmCTC4 s
      dsimp only [γ_ctc, Function.comp_apply]
      rw [hvel_c]
      have hvv : g_ext.form (GlueSpace4.inr e_att y) (d vc) (d vc) < 0 :=
        (hiso_inr_full y vc vc).trans_lt hft.1
      have htt : g_ext.form (GlueSpace4.inr e_att y)
          (d (taubMisnerOrient4.field y)) (d (taubMisnerOrient4.field y)) < 0 :=
        (hiso_inr_full y _ _).trans_lt (taubMisnerOrient4.timelike y)
      have htv : g_ext.form (GlueSpace4.inr e_att y)
          (d (taubMisnerOrient4.field y)) (d vc) < 0 :=
        (hiso_inr_full y _ _).trans_lt hft.2
      have hts : g_ext.form (GlueSpace4.inr e_att y)
          (d (taubMisnerOrient4.field y)) (T_ext.field (GlueSpace4.inr e_att y)) < 0 := by
        rw [g_ext.symmetric]; exact hori_inr_full y
      have hnz : d vc ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hvv; exact lt_irrefl 0 hvv
      exact ⟨hvv, g_ext.pair_neg_of_future htt (T_ext.timelike _) hts ⟨hvv.le, htv.le⟩ hnz⟩
    exact ⟨T_ext, hproper_ext,
      ⟨p_hor_ext, hp_bdy, W_ext, (GlueSpace4.inr_isOpenEmbedding e_att).isOpen_range,
        Set.mem_range_self _, hW_past⟩,
      hctc⟩
  -- Instantiate both `+1` and `-1` twist collars.
  have hε_p : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hε_m : (-1 : ℝ) ^ 2 = 1 := by norm_num
  let e_plus := attachChart4 ι h_oe 1 hε_p
  let e_minus := attachChart4 ι h_oe (-1) hε_m
  let hiso_p := isLocalIsometry_trans4 hiso_ι.inverse (twistChart4_isLocalIsometry hε_p)
  let hiso_m := isLocalIsometry_trans4 hiso_ι.inverse (twistChart4_isLocalIsometry hε_m)
  let ht2_p : T2Space (GlueSpace4 e_plus) :=
    attachChart4_t2Space π_S1 hπ_cont c_tor hc_tgt hπ_ring hmax.toDevelopment
      ι h_oe hiso_ι hori_ι hfix_ι hε_p
  let ht2_m : T2Space (GlueSpace4 e_minus) :=
    attachChart4_t2Space π_S1 hπ_cont c_tor hc_tgt hπ_ring hmax.toDevelopment
      ι h_oe hiso_ι hori_ι hfix_ι hε_m
  let hconn_p : ConnectedSpace (GlueSpace4 e_plus) :=
    GlueSpace4.connectedSpace e_plus (attachChart4_source_nonempty ι h_oe hε_p)
  let hconn_m : ConnectedSpace (GlueSpace4 e_minus) :=
    GlueSpace4.connectedSpace e_minus (attachChart4_source_nonempty ι h_oe hε_m)
  let cs_p : ChartedSpace Vec4 (GlueSpace4 e_plus) := GlueSpace4.chartedSpace e_plus
  let cs_m : ChartedSpace Vec4 (GlueSpace4 e_minus) := GlueSpace4.chartedSpace e_minus
  let hm_p : IsManifold I₄ ∞ (GlueSpace4 e_plus) :=
    GlueSpace4.isManifold e_plus hiso_p.1 hiso_p.2.1
  let hm_m : IsManifold I₄ ∞ (GlueSpace4 e_minus) :=
    GlueSpace4.isManifold e_minus hiso_m.1 hiso_m.2.1
  let g_ext₁ : LorentzianMetric I₄ (GlueSpace4 e_plus) :=
    GlueSpace4.gluedLorentzianMetric4 e_plus g taubMisnerMetric4 hiso_p
  let g_ext₂ : LorentzianMetric I₄ (GlueSpace4 e_minus) :=
    GlueSpace4.gluedLorentzianMetric4 e_minus g taubMisnerMetric4 hiso_m
  obtain ⟨T_ext₁, hprop₁, hbdy₁, hctc₁⟩ := hcollar hε_p
  obtain ⟨T_ext₂, hprop₂, hbdy₂, hctc₂⟩ := hcollar hε_m
  have hno_common :
      ¬ HasCommonHausdorffC1Extension4 (GlueSpace4.inl e_plus) (GlueSpace4.inl e_minus) :=
    not_hasCommonHausdorffC1Extension4_attach ι h_oe hiso_ι
  refine ⟨?_, ?_⟩
  · exact ⟨GlueSpace4 e_plus, inferInstance, GlueSpace4 e_minus, inferInstance,
      ht2_p, inferInstance, hconn_p, cs_p,
      ht2_m, inferInstance, hconn_m, cs_m,
      hm_p, hm_m,
      g_ext₁, T_ext₁, GlueSpace4.inl e_plus,
      g_ext₂, T_ext₂, GlueSpace4.inl e_minus,
      hprop₁, hprop₂, hno_common, hbdy₁, hctc₁, hbdy₂, hctc₂⟩
  · obtain ⟨p₁, hp₁_bdy, _⟩ := hbdy₁
    exact ⟨GlueSpace4 e_plus, inferInstance, ht2_p, inferInstance, hconn_p, cs_p, hm_p,
      toContinuousLorentzianMetric4 g_ext₁, GlueSpace4.inl e_plus,
      { smooth_emb := hprop₁.smooth_emb
        injective := hprop₁.injective
        isOpenMap := hprop₁.isOpenMap
        proper_range := hprop₁.proper_range
        isometry := hprop₁.isometry
        weak_w12 := hasWeakChartDerivativesInL2Loc4_of_smooth g_ext₁ },
      ⟨p₁, hp₁_bdy⟩⟩

end TruthMines.Results.CompactPastVacuumCauchyHorizon
