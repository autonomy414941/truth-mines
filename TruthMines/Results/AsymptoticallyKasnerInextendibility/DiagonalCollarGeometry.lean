module

public import TruthMines.Results.AsymptoticallyKasnerInextendibility.BoundaryBoxChart
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Four-Dimensional `(τ, θ)`-Diagonal Collar Geometry on `ℝ⁴`

Intrinsic smooth Lorentzian metric realization, Levi-Civita Christoffel symbols, Riemann/Ricci
tensors, pure Einstein vacuum criterion (`LorentzianMetric.IsVacuum`), and basis-invariant
full-rank Riemann bivector holonomy criterion (`HasNonspecialHolonomyAt4`) for four-dimensional
diagonal collar metrics on `(0, T₀)_τ × ℝ³_{(z, θ, y)}` pulled back to `Vec4` along the global
logistic collar chart `collarChart4 T₀`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle
open scoped Manifold ContDiff Matrix BigOperators Classical

namespace TruthMines.Results.AsymptoticallyKasnerInextendibility

open TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4 (
  spatialProj4 joinTimeSpatial4 joinTimeSpatial4_zero spatialProj4_joinTimeSpatial4
  joinTimeSpatial4_spatialProj4 contDiff_spatialProj4 continuous_spatialProj4
  contDiff_joinTimeSpatial4 continuous_joinTimeSpatial4)

open TruthMines.Core.Geometry.Lorentzian

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ### 1. Logistic Collar Diffeomorphism `ℝ ≃ (0, T₀)` and Global Collar Chart on `Vec4` -/

/-- Smooth strictly increasing bijection `σ_{T₀}(s) = T₀ e^s / (1 + e^s) : ℝ → (0, T₀)`. -/
def sigmaCollar (T₀ s : ℝ) : ℝ :=
  T₀ * (Real.exp s / (1 + Real.exp s))

/-- Smooth inverse `σ_{T₀}⁻¹(τ) = log(τ / (T₀ - τ)) : (0, T₀) → ℝ`. -/
def sigmaCollarInv (T₀ τ : ℝ) : ℝ :=
  Real.log (τ / (T₀ - τ))

/-- Strictly positive derivative `σ'_{T₀}(s) = T₀ e^s / (1 + e^s)²`. -/
def dsigmaCollar (T₀ s : ℝ) : ℝ :=
  T₀ * Real.exp s / (1 + Real.exp s) ^ 2

lemma one_add_exp_pos (s : ℝ) : 0 < 1 + Real.exp s := by
  linarith [Real.exp_pos s]

lemma sigmaCollar_pos {T₀ : ℝ} (hT₀ : 0 < T₀) (s : ℝ) : 0 < sigmaCollar T₀ s :=
  mul_pos hT₀ (div_pos (Real.exp_pos s) (one_add_exp_pos s))

lemma sigmaCollar_lt {T₀ : ℝ} (hT₀ : 0 < T₀) (s : ℝ) : sigmaCollar T₀ s < T₀ := by
  unfold sigmaCollar
  have hlt : Real.exp s / (1 + Real.exp s) < 1 := by
    rw [div_lt_one (one_add_exp_pos s)]
    linarith
  nlinarith

lemma sigmaCollar_mem_Ioo {T₀ : ℝ} (hT₀ : 0 < T₀) (s : ℝ) :
    sigmaCollar T₀ s ∈ Set.Ioo 0 T₀ :=
  ⟨sigmaCollar_pos hT₀ s, sigmaCollar_lt hT₀ s⟩

lemma dsigmaCollar_pos {T₀ : ℝ} (hT₀ : 0 < T₀) (s : ℝ) : 0 < dsigmaCollar T₀ s :=
  div_pos (mul_pos hT₀ (Real.exp_pos s)) (sq_pos_of_pos (one_add_exp_pos s))

lemma sigmaCollarInv_left {T₀ : ℝ} (hT₀ : 0 < T₀) (s : ℝ) :
    sigmaCollarInv T₀ (sigmaCollar T₀ s) = s := by
  unfold sigmaCollarInv sigmaCollar
  have h1 : (1 + Real.exp s) ≠ 0 := (one_add_exp_pos s).ne'
  have hT : T₀ ≠ 0 := hT₀.ne'
  have hrat : T₀ * (Real.exp s / (1 + Real.exp s)) /
      (T₀ - T₀ * (Real.exp s / (1 + Real.exp s))) = Real.exp s := by
    have hsub : T₀ - T₀ * (Real.exp s / (1 + Real.exp s)) = T₀ / (1 + Real.exp s) := by
      field_simp [h1]; ring
    rw [hsub]
    field_simp [h1, hT]
  rw [hrat, Real.log_exp]

lemma sigmaCollarInv_right {T₀ τ : ℝ} (hτ : τ ∈ Set.Ioo 0 T₀) :
    sigmaCollar T₀ (sigmaCollarInv T₀ τ) = τ := by
  unfold sigmaCollar sigmaCollarInv
  have hsub : 0 < T₀ - τ := sub_pos.mpr hτ.2
  have hrat_pos : 0 < τ / (T₀ - τ) := div_pos hτ.1 hsub
  rw [Real.exp_log hrat_pos]
  have hden : 1 + τ / (T₀ - τ) = T₀ / (T₀ - τ) := by
    field_simp [hsub.ne']; ring
  rw [hden]
  have hT₀ : T₀ ≠ 0 := (hτ.1.trans hτ.2).ne'
  field_simp [hsub.ne', hT₀]

lemma contDiff_sigmaCollar (T₀ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (sigmaCollar T₀) :=
  contDiff_const.mul
    (Real.contDiff_exp.div (contDiff_const.add Real.contDiff_exp)
      fun s => (one_add_exp_pos s).ne')

lemma contDiff_dsigmaCollar (T₀ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (dsigmaCollar T₀) :=
  (contDiff_const.mul Real.contDiff_exp).div
    ((contDiff_const.add Real.contDiff_exp).pow 2)
    fun s => pow_ne_zero 2 (one_add_exp_pos s).ne'

lemma contDiffOn_sigmaCollarInv (T₀ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sigmaCollarInv T₀) (Set.Ioo 0 T₀) := by
  intro τ hτ
  have hrat : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => t / (T₀ - t)) τ :=
    contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) (sub_pos.mpr hτ.2).ne'
  have hpos : τ / (T₀ - τ) ≠ 0 := (div_pos hτ.1 (sub_pos.mpr hτ.2)).ne'
  exact ((Real.contDiffAt_log.mpr hpos).comp τ hrat).contDiffWithinAt

lemma hasDerivAt_sigmaCollar (T₀ s : ℝ) :
    HasDerivAt (sigmaCollar T₀) (dsigmaCollar T₀ s) s := by
  unfold sigmaCollar dsigmaCollar
  have h1 : (1 + Real.exp s) ≠ 0 := (one_add_exp_pos s).ne'
  have hden : HasDerivAt (fun t : ℝ => 1 + Real.exp t) (Real.exp s) s :=
    ((hasDerivAt_const s (1 : ℝ)).add (Real.hasDerivAt_exp s)).congr_deriv (zero_add _)
  have hdiv : HasDerivAt (fun t : ℝ => Real.exp t / (1 + Real.exp t))
      ((Real.exp s * (1 + Real.exp s) - Real.exp s * Real.exp s) / (1 + Real.exp s) ^ 2) s :=
    (Real.hasDerivAt_exp s).div hden h1
  exact (hdiv.const_mul T₀).congr_deriv (by field_simp [h1]; ring)

/-- Global smooth collar chart `Vec4 → (0, T₀) × ℝ³` mapping `(s, x) ↦ (σ_{T₀}(s), x)`. -/
def collarChart4 (T₀ : ℝ) (hT₀ : 0 < T₀) : OpenPartialHomeomorph Vec4 Vec4 where
  toFun p := joinTimeSpatial4 (sigmaCollar T₀ (p 0)) (spatialProj4 p)
  invFun y := joinTimeSpatial4 (sigmaCollarInv T₀ (y 0)) (spatialProj4 y)
  source := Set.univ
  target := {y : Vec4 | y 0 ∈ Set.Ioo 0 T₀ ∧ spatialProj4 y ∈ Set.univ}
  map_source' p _ := ⟨sigmaCollar_mem_Ioo hT₀ (p 0), Set.mem_univ _⟩
  map_target' _ _ := Set.mem_univ _
  left_inv' p _ := by
    dsimp only
    rw [joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4,
      sigmaCollarInv_left hT₀, joinTimeSpatial4_spatialProj4]
  right_inv' y hy := by
    dsimp only
    rw [joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4,
      sigmaCollarInv_right hy.1, joinTimeSpatial4_spatialProj4]
  open_source := isOpen_univ
  open_target := by
    have hc0 : Continuous fun y : Vec4 => y 0 := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0
    have heq : {y : Vec4 | y 0 ∈ Set.Ioo 0 T₀ ∧ spatialProj4 y ∈ Set.univ} =
        (fun y : Vec4 => y 0) ⁻¹' Set.Ioo 0 T₀ := by
      ext y; simp
    rw [heq]
    exact isOpen_Ioo.preimage hc0
  continuousOn_toFun := by
    refine Continuous.continuousOn ?_
    exact continuous_joinTimeSpatial4.comp
      (((contDiff_sigmaCollar T₀).continuous.comp (contDiff_coord0_vec4.continuous)).prodMk
        continuous_spatialProj4)
  continuousOn_invFun := by
    have hc0 : ContinuousOn (fun y : Vec4 => sigmaCollarInv T₀ (y 0))
        {y : Vec4 | y 0 ∈ Set.Ioo 0 T₀ ∧ spatialProj4 y ∈ Set.univ} :=
      (contDiffOn_sigmaCollarInv T₀).continuousOn.comp
        (contDiff_coord0_vec4.continuous.continuousOn) (fun y hy => hy.1)
    exact continuous_joinTimeSpatial4.comp_continuousOn
      (hc0.prodMk continuous_spatialProj4.continuousOn)

lemma contDiff_collarChart4 (T₀ : ℝ) (hT₀ : 0 < T₀) :
    ContDiff ℝ (⊤ : ℕ∞) (collarChart4 T₀ hT₀) :=
  contDiff_joinTimeSpatial4.comp
    (((contDiff_sigmaCollar T₀).comp contDiff_coord0_vec4).prodMk contDiff_spatialProj4)

lemma contDiffOn_collarChart4_symm (T₀ : ℝ) (hT₀ : 0 < T₀) :
    ContDiffOn ℝ (⊤ : ℕ∞) (collarChart4 T₀ hT₀).symm (collarChart4 T₀ hT₀).target := by
  have hc0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => sigmaCollarInv T₀ (y 0))
      (collarChart4 T₀ hT₀).target :=
    (contDiffOn_sigmaCollarInv T₀).comp contDiff_coord0_vec4.contDiffOn (fun y hy => hy.1)
  exact contDiff_joinTimeSpatial4.comp_contDiffOn
    (hc0.prodMk contDiff_spatialProj4.contDiffOn)

lemma collarChart4_mem_maximalAtlas (T₀ : ℝ) (hT₀ : 0 < T₀) :
    collarChart4 T₀ hT₀ ∈ IsManifold.maximalAtlas I₄ ∞ Vec4 := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (contDiff_collarChart4 T₀ hT₀).contDiffOn.contMDiffOn
  · exact (contDiffOn_collarChart4_symm T₀ hT₀).contMDiffOn

/-- Any global chart `c : OpenPartialHomeomorph Vec4 Vec4` with `c.source = univ` whose target has
strictly positive time coordinate satisfies `hboundary_collar`: no sequence in `c.target` with
`seq k 0 → 0` has `c.symm (seq k)` converging in `Vec4`. -/
lemma global_chart_hboundary_collar (c : OpenPartialHomeomorph Vec4 Vec4)
    (hsrc : c.source = Set.univ) (htgt_pos : ∀ y ∈ c.target, 0 < y 0)
    (seq : ℕ → Vec4) (x_lim : Vec3) (p : Vec4)
    (hseq_tgt : ∀ k : ℕ, seq k ∈ c.target)
    (hseq0 : Tendsto (fun k : ℕ => seq k 0) atTop (𝓝 0))
    (_hseq_sp : Tendsto (fun k : ℕ => spatialProj4 (seq k)) atTop (𝓝 x_lim))
    (_hx_lim : x_lim ∈ (Set.univ : Set Vec3)) :
    ¬ Tendsto (fun k : ℕ => c.symm (seq k)) atTop (𝓝 p) := by
  intro hconv
  have hp_src : p ∈ c.source := by rw [hsrc]; trivial
  have hc_cont : ContinuousAt c p :=
    c.continuousOn.continuousAt (c.open_source.mem_nhds hp_src)
  have himg : Tendsto (fun k : ℕ => c (c.symm (seq k))) atTop (𝓝 (c p)) :=
    hc_cont.tendsto.comp hconv
  have hright : (fun k : ℕ => c (c.symm (seq k))) = seq := by
    ext k μ; rw [c.right_inv (hseq_tgt k)]
  rw [hright] at himg
  have hc0 : Tendsto (fun k : ℕ => seq k 0) atTop (𝓝 (c p 0)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).continuousAt.tendsto.comp himg
  have heq0 : c p 0 = 0 := tendsto_nhds_unique hc0 hseq0
  have hpos : 0 < c p 0 := htgt_pos (c p) (c.map_source hp_src)
  linarith

/-- Explicit Fréchet derivative of `collarChart4 T₀ hT₀` at `p : Vec4`. -/
def collarChartDerivCLM4 (T₀ : ℝ) (p : Vec4) : Vec4 →L[ℝ] Vec4 :=
  (dsigmaCollar T₀ (p 0)) • ((coordCLM4 0).smulRight (basisVec4 0)) +
    ∑ i : Fin 3, (coordCLM4 i.succ).smulRight (basisVec4 i.succ)

lemma hasFDerivAt_collarChart4 (T₀ : ℝ) (hT₀ : 0 < T₀) (p : Vec4) :
    HasFDerivAt (collarChart4 T₀ hT₀) (collarChartDerivCLM4 T₀ p) p := by
  have hrew : (collarChart4 T₀ hT₀ : Vec4 → Vec4) =
      fun q : Vec4 => sigmaCollar T₀ (q 0) • basisVec4 0 +
        ∑ i : Fin 3, q i.succ • basisVec4 i.succ := by
    ext q ν
    change (joinTimeSpatial4 (sigmaCollar T₀ (q 0)) (spatialProj4 q)) ν = _
    fin_cases ν
    · simp [basisVec4_apply, Fin.sum_univ_three]
    · change (spatialProj4 q) 0 = _; simp [basisVec4_apply, Fin.sum_univ_three]
    · change (spatialProj4 q) 1 = _; simp [basisVec4_apply, Fin.sum_univ_three]
    · change (spatialProj4 q) 2 = _; simp [basisVec4_apply, Fin.sum_univ_three]
  rw [hrew]
  have hc0 : HasFDerivAt (fun q : Vec4 => q 0) (coordCLM4 0) p := (coordCLM4 0).hasFDerivAt
  have hd0 : HasFDerivAt (fun q : Vec4 => sigmaCollar T₀ (q 0))
      ((dsigmaCollar T₀ (p 0)) • coordCLM4 0) p := by
    convert HasDerivAt.comp_hasFDerivAt p (hasDerivAt_sigmaCollar T₀ (p 0)) hc0 using 1
    ext v; simp
  have hterm0 : HasFDerivAt (fun q : Vec4 => sigmaCollar T₀ (q 0) • basisVec4 0)
      ((dsigmaCollar T₀ (p 0)) • ((coordCLM4 0).smulRight (basisVec4 0))) p := by
    convert hd0.smul_const (basisVec4 0) using 1
    ext v ν
    simp [ContinuousLinearMap.smulRight_apply, mul_comm]
  have hsum : HasFDerivAt (fun q : Vec4 => ∑ i : Fin 3, q i.succ • basisVec4 i.succ)
      (∑ i : Fin 3, (coordCLM4 i.succ).smulRight (basisVec4 i.succ)) p :=
    HasFDerivAt.fun_sum fun i _ => (coordCLM4 i.succ).hasFDerivAt.smul_const (basisVec4 i.succ)
  exact hterm0.add hsum

@[simp] private lemma coordCLM4_apply_eq (ν : Fin 4) (w : Vec4) : coordCLM4 ν w = w ν := rfl

lemma collarChartDerivCLM4_apply (T₀ : ℝ) (p v : Vec4) :
    collarChartDerivCLM4 T₀ p v =
      (dsigmaCollar T₀ (p 0) * v 0) • basisVec4 0 +
        ∑ i : Fin 3, v i.succ • basisVec4 i.succ := by
  simp [collarChartDerivCLM4, ContinuousLinearMap.smulRight_apply, smul_smul]

lemma collarChart4_field_zero (T₀ : ℝ) (hT₀ : 0 < T₀) (p : Vec4) :
    AtlasChart.field (collarChart4 T₀ hT₀) (basisVec4 0) p =
      (dsigmaCollar T₀ (p 0))⁻¹ • basisVec4 0 := by
  let c := collarChart4 T₀ hT₀
  have hc := collarChart4_mem_maximalAtlas T₀ hT₀
  have hp : p ∈ c.source := Set.mem_univ p
  apply (AtlasChart.deriv_invertible c hc hp).injective
  rw [AtlasChart.push_field c hc (basisVec4 0) hp]
  symm
  rw [(hasFDerivAt_collarChart4 T₀ hT₀ p).hasMFDerivAt.mfderiv]
  change collarChartDerivCLM4 T₀ p ((dsigmaCollar T₀ (p 0))⁻¹ • basisVec4 0) = basisVec4 0
  rw [collarChartDerivCLM4_apply]
  have hds_ne : dsigmaCollar T₀ (p 0) ≠ 0 := (dsigmaCollar_pos hT₀ (p 0)).ne'
  ext ν
  fin_cases ν <;>
    simp [basisVec4_apply, hds_ne]

lemma collarChart4_field_succ (T₀ : ℝ) (hT₀ : 0 < T₀) (i : Fin 3) (p : Vec4) :
    AtlasChart.field (collarChart4 T₀ hT₀) (basisVec4 i.succ) p = basisVec4 i.succ := by
  let c := collarChart4 T₀ hT₀
  have hc := collarChart4_mem_maximalAtlas T₀ hT₀
  have hp : p ∈ c.source := Set.mem_univ p
  apply (AtlasChart.deriv_invertible c hc hp).injective
  rw [AtlasChart.push_field c hc (basisVec4 i.succ) hp]
  symm
  rw [(hasFDerivAt_collarChart4 T₀ hT₀ p).hasMFDerivAt.mfderiv]
  change collarChartDerivCLM4 T₀ p (basisVec4 i.succ) = basisVec4 i.succ
  rw [collarChartDerivCLM4_apply]
  ext ν
  fin_cases i <;> fin_cases ν <;>
    simp [basisVec4_apply, Fin.sum_univ_three]

/-! ### 2. `(τ, θ)`-Diagonal Lorentzian Collar Metric Data and Intrinsic Realization on `Vec4` -/

/-- Constant rank-one symmetric bilinear form `(u, v) ↦ u μ * v μ` on `Vec4`. -/
def coordSqBilin4 (μ : Fin 4) : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v : Vec4 => u μ * v μ)
    (fun u₁ u₂ v => by simp [add_mul])
    (fun r u v => by simp [mul_assoc])
    (fun u v₁ v₂ => by simp [mul_add])
    (fun r u v => by simp; ring)).toContinuousBilinearMap

@[simp] lemma coordSqBilin4_apply (μ : Fin 4) (u v : Vec4) :
    coordSqBilin4 μ u v = u μ * v μ := rfl

/-- Signature sign `ε_0 = -1, ε_{1,2,3} = +1`. -/
def lorSign4 (μ : Fin 4) : ℝ :=
  if μ = 0 then -1 else 1

lemma lorSign4_ne_zero (μ : Fin 4) : lorSign4 μ ≠ 0 := by
  fin_cases μ <;> norm_num [lorSign4]

/-- Smooth four-dimensional `(τ, θ)`-diagonal collar metric specification on
`(0, T₀)_τ × ℝ³_{(z, θ, y)}` (`g = -e^{2 f₀(τ, θ)} dτ² + ∑_{i=1}^3 e^{2 f_i(τ, θ)} (dx^i)²`),
bundled with explicit first and second partial derivatives in `(τ, θ)`. -/
structure DiagCollarData4 where
  T₀ : ℝ
  hT₀_pos : 0 < T₀
  f : Fin 4 → ℝ → ℝ → ℝ
  df_τ : Fin 4 → ℝ → ℝ → ℝ
  df_θ : Fin 4 → ℝ → ℝ → ℝ
  d2f_ττ : Fin 4 → ℝ → ℝ → ℝ
  d2f_τθ : Fin 4 → ℝ → ℝ → ℝ
  d2f_θθ : Fin 4 → ℝ → ℝ → ℝ
  hf_smooth : ∀ μ : Fin 4,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => f μ p.1 p.2) (Set.Ioo 0 T₀ ×ˢ Set.univ)
  hdf_τ_smooth : ∀ μ : Fin 4,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => df_τ μ p.1 p.2) (Set.Ioo 0 T₀ ×ˢ Set.univ)
  hdf_θ_smooth : ∀ μ : Fin 4,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => df_θ μ p.1 p.2) (Set.Ioo 0 T₀ ×ˢ Set.univ)
  hdf_τ : ∀ μ : Fin 4, ∀ τ ∈ Set.Ioo 0 T₀, ∀ θ : ℝ,
    HasDerivAt (fun t => f μ t θ) (df_τ μ τ θ) τ
  hdf_θ : ∀ μ : Fin 4, ∀ τ ∈ Set.Ioo 0 T₀, ∀ θ : ℝ,
    HasDerivAt (fun u => f μ τ u) (df_θ μ τ θ) θ
  hd2f_ττ : ∀ μ : Fin 4, ∀ τ ∈ Set.Ioo 0 T₀, ∀ θ : ℝ,
    HasDerivAt (fun t => df_τ μ t θ) (d2f_ττ μ τ θ) τ
  hd2f_τθ : ∀ μ : Fin 4, ∀ τ ∈ Set.Ioo 0 T₀, ∀ θ : ℝ,
    HasDerivAt (fun t => df_θ μ t θ) (d2f_τθ μ τ θ) τ
  hd2f_θτ : ∀ μ : Fin 4, ∀ τ ∈ Set.Ioo 0 T₀, ∀ θ : ℝ,
    HasDerivAt (fun u => df_τ μ τ u) (d2f_τθ μ τ θ) θ
  hd2f_θθ : ∀ μ : Fin 4, ∀ τ ∈ Set.Ioo 0 T₀, ∀ θ : ℝ,
    HasDerivAt (fun u => df_θ μ τ u) (d2f_θθ μ τ θ) θ

namespace DiagCollarData4

/-- Global collar chart on `Vec4` associated to `E : DiagCollarData4`. -/
def chart (E : DiagCollarData4) : OpenPartialHomeomorph Vec4 Vec4 :=
  collarChart4 E.T₀ E.hT₀_pos

lemma chart_mem (E : DiagCollarData4) :
    E.chart ∈ IsManifold.maximalAtlas I₄ ∞ Vec4 :=
  collarChart4_mem_maximalAtlas E.T₀ E.hT₀_pos

/-- Diagonal metric weight on `Vec4` in `(s, z, θ, y)` model coordinates. -/
def modelScale (E : DiagCollarData4) (μ : Fin 4) (p : Vec4) : ℝ :=
  let τ := sigmaCollar E.T₀ (p 0)
  let θ := p 2
  if μ = 0 then
    -(dsigmaCollar E.T₀ (p 0)) ^ 2 * Real.exp (2 * E.f 0 τ θ)
  else
    Real.exp (2 * E.f μ τ θ)

lemma contDiff_modelScale (E : DiagCollarData4) (μ : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (E.modelScale μ) := by
  have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec4 => (sigmaCollar E.T₀ (p 0), p 2)) :=
    ((contDiff_sigmaCollar E.T₀).comp contDiff_coord0_vec4).prodMk (coordCLM4 2).contDiff
  have hf_comp : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec4 => E.f μ (sigmaCollar E.T₀ (p 0)) (p 2)) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    have hmem : (sigmaCollar E.T₀ (p 0), p 2) ∈ Set.Ioo 0 E.T₀ ×ˢ Set.univ :=
      ⟨sigmaCollar_mem_Ioo E.hT₀_pos (p 0), Set.mem_univ _⟩
    have hopen : IsOpen (Set.Ioo 0 E.T₀ ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    exact ((E.hf_smooth μ).contDiffAt (hopen.mem_nhds hmem)).comp p hpair.contDiffAt
  have hexp : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Vec4 => Real.exp (2 * E.f μ (sigmaCollar E.T₀ (p 0)) (p 2))) :=
    (contDiff_const.mul hf_comp).exp
  by_cases hμ : μ = 0
  · subst hμ
    have heq : E.modelScale 0 = fun p : Vec4 =>
        -((dsigmaCollar E.T₀ (p 0)) ^ 2) *
          Real.exp (2 * E.f 0 (sigmaCollar E.T₀ (p 0)) (p 2)) := by
      ext p; simp [modelScale]
    rw [heq]
    exact ((((contDiff_dsigmaCollar E.T₀).comp contDiff_coord0_vec4).pow 2).neg).mul hexp
  · have heq : E.modelScale μ = fun p : Vec4 =>
        Real.exp (2 * E.f μ (sigmaCollar E.T₀ (p 0)) (p 2)) := by
      ext p; simp [modelScale, hμ]
    rw [heq]; exact hexp

/-- Bilinear metric form on `Vec4`. -/
def form4 (E : DiagCollarData4) (p : Vec4) : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ :=
  ∑ μ : Fin 4, E.modelScale μ p • coordSqBilin4 μ

/-- Tangent-bundle typed wrapper of `E.form4`. -/
def formAt (E : DiagCollarData4) (p : Vec4) :
    TangentSpace I₄ p →L[ℝ] TangentSpace I₄ p →L[ℝ] ℝ :=
  E.form4 p

lemma formAt_eval (E : DiagCollarData4) (p : Vec4) (u v : Vec4) :
    E.formAt p u v = ∑ μ : Fin 4, E.modelScale μ p * (u μ * v μ) := by
  change E.form4 p u v = _
  simp [form4]

lemma contDiff_form4 (E : DiagCollarData4) :
    ContDiff ℝ (⊤ : ℕ∞) E.form4 := by
  rw [← contDiffOn_univ]
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  have heq : (fun p : Vec4 => E.form4 p u v) =
      fun p : Vec4 => ∑ μ : Fin 4, E.modelScale μ p * (u μ * v μ) := by
    ext p; exact E.formAt_eval p u v
  rw [heq]
  exact (ContDiff.sum fun μ _ => (E.contDiff_modelScale μ).mul contDiff_const).contDiffOn

lemma modelScale_zero_neg (E : DiagCollarData4) (p : Vec4) :
    E.modelScale 0 p < 0 := by
  dsimp [modelScale]
  have h1 : 0 < (dsigmaCollar E.T₀ (p 0)) ^ 2 :=
    sq_pos_of_pos (dsigmaCollar_pos E.hT₀_pos (p 0))
  have h2 : 0 < Real.exp (2 * E.f 0 (sigmaCollar E.T₀ (p 0)) (p 2)) := Real.exp_pos _
  nlinarith

lemma modelScale_succ_pos (E : DiagCollarData4) (i : Fin 3) (p : Vec4) :
    0 < E.modelScale i.succ p := by
  unfold modelScale
  simp only [Fin.succ_ne_zero, ↓reduceIte]
  exact Real.exp_pos _

/-- Intrinsic smooth Lorentzian metric on `Vec4` induced by `E : DiagCollarData4`. -/
def metric (E : DiagCollarData4) : LorentzianMetric I₄ Vec4 where
  form := E.formAt
  smooth_form := by
    intro x
    rw [contMDiffAt_section]
    convert (E.contDiff_form4.contMDiff x) using 1
    funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp [ContinuousLinearMap.inCoordinates, hom_trivializationAt_apply, formAt]
    rfl
  symmetric p u v := by
    change E.formAt p (u : Vec4) (v : Vec4) = E.formAt p (v : Vec4) (u : Vec4)
    rw [E.formAt_eval, E.formAt_eval]
    refine Finset.sum_congr rfl fun μ _ => ?_
    ring
  nondegenerate p u v huv := by
    let u' : Vec4 := u
    let v' : Vec4 := v
    have hvec : u' = v' := by
      ext μ
      have he : E.formAt p u' (basisVec4 μ) = E.formAt p v' (basisVec4 μ) :=
        DFunLike.congr_fun huv (basisVec4 μ)
      rw [E.formAt_eval, E.formAt_eval] at he
      simp only [Fin.sum_univ_four, basisVec4_apply] at he
      fin_cases μ
      · have hne : E.modelScale 0 p ≠ 0 := (E.modelScale_zero_neg p).ne
        simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero] at he
        exact mul_left_cancel₀ hne he
      · have hne : E.modelScale 1 p ≠ 0 := (E.modelScale_succ_pos 0 p).ne'
        simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add, add_zero] at he
        exact mul_left_cancel₀ hne he
      · have hne : E.modelScale 2 p ≠ 0 := (E.modelScale_succ_pos 1 p).ne'
        simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add, add_zero] at he
        exact mul_left_cancel₀ hne he
      · have hne : E.modelScale 3 p ≠ 0 := (E.modelScale_succ_pos 2 p).ne'
        simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add, add_zero] at he
        exact mul_left_cancel₀ hne he
    exact hvec
  index_one p := by
    let c0 := dsigmaCollar E.T₀ (p 0) * Real.exp (E.f 0 (sigmaCollar E.T₀ (p 0)) (p 2))
    have hds_ne : dsigmaCollar E.T₀ (p 0) ≠ 0 := (dsigmaCollar_pos E.hT₀_pos (p 0)).ne'
    have hexp_ne : Real.exp (E.f 0 (sigmaCollar E.T₀ (p 0)) (p 2)) ≠ 0 := (Real.exp_pos _).ne'
    have hc0_pos : 0 < c0 :=
      mul_pos (dsigmaCollar_pos E.hT₀_pos (p 0)) (Real.exp_pos _)
    let t0 : Vec4 := c0⁻¹ • basisVec4 0
    refine ⟨t0, ?_, ?_⟩
    · change E.formAt p t0 t0 = -1
      rw [E.formAt_eval]
      simp only [t0, Fin.sum_univ_four, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, mul_one]
      dsimp only [modelScale, c0]
      simp only [↓reduceIte]
      have hsq : Real.exp (2 * E.f 0 (sigmaCollar E.T₀ (p 0)) (p 2)) =
          (Real.exp (E.f 0 (sigmaCollar E.T₀ (p 0)) (p 2))) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]
      field_simp [hds_ne, hexp_ne]
    · intro u hort hu_ne
      let uv : Vec4 := u
      change E.formAt p t0 uv = 0 at hort
      rw [E.formAt_eval] at hort
      simp only [t0, Fin.sum_univ_four, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, mul_one] at hort
      have hsc_ne : E.modelScale 0 p ≠ 0 := (E.modelScale_zero_neg p).ne
      have hu0 : uv 0 = 0 := by
        have h1 := (mul_eq_zero.mp hort).resolve_left hsc_ne
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hc0_pos.ne')
      have hex : ∃ i : Fin 3, uv i.succ ≠ 0 := by
        by_contra! hall
        apply hu_ne
        have huv0 : uv = (0 : Vec4) := by
          ext ν
          fin_cases ν
          · exact hu0
          · exact hall 0
          · exact hall 1
          · exact hall 2
        exact huv0
      obtain ⟨i, hi⟩ := hex
      change 0 < E.formAt p uv uv
      rw [E.formAt_eval, Fin.sum_univ_succ]
      simp only [hu0, mul_zero, zero_add]
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · exact mul_nonneg (E.modelScale_succ_pos j p).le (mul_self_nonneg (uv j.succ))
      · exact mul_pos (E.modelScale_succ_pos i p) (mul_self_pos.mpr hi)

/-- Future-crushing global time orientation `T = -∂_s` (pointing toward `τ ↓ 0`). -/
def timeOrient (E : DiagCollarData4) : TimeOrientation E.metric where
  field p := (-(basisVec4 0 : Vec4) : TangentSpace I₄ p)
  continuous :=
    (tangentBundleModelSpaceHomeomorph I₄).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (-(basisVec4 0 : Vec4)))))
  timelike p := by
    let v0 : Vec4 := -(basisVec4 0 : Vec4)
    show E.formAt p v0 v0 < 0
    rw [E.formAt_eval]
    simp only [v0, Fin.sum_univ_four, PiLp.neg_apply, basisVec4_apply,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, neg_mul, mul_neg,
      neg_neg, mul_one]
    exact E.modelScale_zero_neg p

/-- Vector-valued representation of `AtlasChart.field E.chart (basisVec4 μ) p`. -/
lemma chart_field_eq_vec (E : DiagCollarData4) (μ : Fin 4) (p : Vec4) :
    (AtlasChart.field E.chart (basisVec4 μ) p : Vec4) =
      if μ = 0 then (dsigmaCollar E.T₀ (p 0))⁻¹ • basisVec4 0 else basisVec4 μ := by
  dsimp [chart]
  fin_cases μ
  · simpa using collarChart4_field_zero E.T₀ E.hT₀_pos p
  · simpa using collarChart4_field_succ E.T₀ E.hT₀_pos 0 p
  · simpa using collarChart4_field_succ E.T₀ E.hT₀_pos 1 p
  · simpa using collarChart4_field_succ E.T₀ E.hT₀_pos 2 p

/-- Exact diagonal metric components in the collar chart `E.chart` at `y ∈ E.chart.target`. -/
lemma chart_metric_eval (E : DiagCollarData4) {y : Vec4} (hy : y ∈ E.chart.target)
    (μ ν : Fin 4) :
    let p := E.chart.symm y
    E.metric.form p (AtlasChart.field E.chart (basisVec4 μ) p)
      (AtlasChart.field E.chart (basisVec4 ν) p) =
      if μ = ν then lorSign4 μ * Real.exp (2 * E.f μ (y 0) (y 2)) else 0 := by
  intro p
  have hp0 : sigmaCollar E.T₀ (p 0) = y 0 := by
    dsimp [p, chart, collarChart4]
    exact sigmaCollarInv_right hy.1
  have hp2 : p 2 = y 2 := rfl
  have hds_ne : dsigmaCollar E.T₀ (p 0) ≠ 0 := (dsigmaCollar_pos E.hT₀_pos (p 0)).ne'
  let u_vec : Vec4 := AtlasChart.field E.chart (basisVec4 μ) p
  let v_vec : Vec4 := AtlasChart.field E.chart (basisVec4 ν) p
  have hu : u_vec = if μ = 0 then (dsigmaCollar E.T₀ (p 0))⁻¹ • basisVec4 0 else basisVec4 μ :=
    E.chart_field_eq_vec μ p
  have hv : v_vec = if ν = 0 then (dsigmaCollar E.T₀ (p 0))⁻¹ • basisVec4 0 else basisVec4 ν :=
    E.chart_field_eq_vec ν p
  change E.formAt p u_vec v_vec = _
  rw [E.formAt_eval, hu, hv]
  fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Fin.sum_univ_four, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, lorSign4]
  · dsimp [modelScale]; rw [hp0, hp2]; field_simp [hds_ne]
  · dsimp [modelScale]; simp [hp0, hp2]
  · dsimp [modelScale]; simp [hp0, hp2]
  · dsimp [modelScale]; simp [hp0, hp2]

lemma chart_time_orient (E : DiagCollarData4) {y : Vec4} (_hy : y ∈ E.chart.target) :
    let p := E.chart.symm y
    E.metric.form p (E.timeOrient.field p) (-AtlasChart.field E.chart (basisVec4 0) p) < 0 := by
  intro p
  let u_vec : Vec4 := -basisVec4 0
  let w_vec : Vec4 := AtlasChart.field E.chart (basisVec4 0) p
  have hw : w_vec = (dsigmaCollar E.T₀ (p 0))⁻¹ • basisVec4 0 := by
    simpa using E.chart_field_eq_vec 0 p
  change E.formAt p u_vec (-w_vec) < 0
  rw [E.formAt_eval, hw]
  simp only [u_vec, Fin.sum_univ_four, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    basisVec4_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, mul_one]
  have h1 : E.modelScale 0 p < 0 := E.modelScale_zero_neg p
  have h2 : 0 < (dsigmaCollar E.T₀ (p 0))⁻¹ := inv_pos.mpr (dsigmaCollar_pos E.hT₀_pos (p 0))
  nlinarith [mul_neg_of_neg_of_pos h1 h2]

/-! ### 3. Closed-Form Christoffel, Riemann, and Ricci Formulas via `ChartCurvature` -/

/-- Standard Euclidean basis of `Vec4`. -/
def stdBasis4 : Module.Basis (Fin 4) ℝ Vec4 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

@[simp] lemma stdBasis4_apply (μ : Fin 4) : stdBasis4 μ = basisVec4 μ := by
  ext ν; simp [stdBasis4, basisVec4]

@[simp] lemma stdBasis4_repr (v : Vec4) (μ : Fin 4) : stdBasis4.repr v μ = v μ := by
  simp [stdBasis4]

/-- Directional derivative on `Vec4` of a smooth function of `(z 0, z 2)` along `basisVec4 α`. -/
lemma fderiv_comp_coords02 (ϕ : ℝ → ℝ → ℝ) (y : Vec4) {dτ dθ : ℝ}
    (hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => ϕ p.1 p.2) (y 0, y 2))
    (hτ : HasDerivAt (fun t => ϕ t (y 2)) dτ (y 0))
    (hθ : HasDerivAt (fun u => ϕ (y 0) u) dθ (y 2)) :
    fderiv ℝ (fun z : Vec4 => ϕ (z 0) (z 2)) y (basisVec4 0) = dτ ∧
    fderiv ℝ (fun z : Vec4 => ϕ (z 0) (z 2)) y (basisVec4 1) = 0 ∧
    fderiv ℝ (fun z : Vec4 => ϕ (z 0) (z 2)) y (basisVec4 2) = dθ ∧
    fderiv ℝ (fun z : Vec4 => ϕ (z 0) (z 2)) y (basisVec4 3) = 0 := by
  let P02 : Vec4 →L[ℝ] ℝ × ℝ := (coordCLM4 0).prod (coordCLM4 2)
  have hP_eq : P02 y = (y 0, y 2) := rfl
  have hcomp : HasFDerivAt (fun z : Vec4 => ϕ (z 0) (z 2))
      ((fderiv ℝ (fun p : ℝ × ℝ => ϕ p.1 p.2) (y 0, y 2)).comp P02) y := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => ϕ p.1 p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => ϕ p.1 p.2) (y 0, y 2)) (P02 y) := by
      rw [hP_eq]; exact hdiff.hasFDerivAt
    exact h1.comp y P02.hasFDerivAt
  have hγ0 : HasDerivAt (fun t : ℝ => (t, y 2)) (1, 0) (y 0) :=
    HasDerivAt.prodMk (hasDerivAt_id (y 0)) (hasDerivAt_const (y 0) (y 2))
  have hγ2 : HasDerivAt (fun u : ℝ => (y 0, u)) (0, 1) (y 2) :=
    HasDerivAt.prodMk (hasDerivAt_const (y 2) (y 0)) (hasDerivAt_id (y 2))
  have hdu0 := HasFDerivAt.comp_hasDerivAt (y 0) hdiff.hasFDerivAt hγ0
  have hdu : HasDerivAt (fun t : ℝ => ϕ t (y 2))
      (fderiv ℝ (fun p : ℝ × ℝ => ϕ p.1 p.2) (y 0, y 2) (1, 0)) (y 0) := hdu0
  have hdv0 := HasFDerivAt.comp_hasDerivAt (y 2) hdiff.hasFDerivAt hγ2
  have hdv : HasDerivAt (fun u : ℝ => ϕ (y 0) u)
      (fderiv ℝ (fun p : ℝ × ℝ => ϕ p.1 p.2) (y 0, y 2) (0, 1)) (y 2) := hdv0
  have hdu_eq : dτ = fderiv ℝ (fun p : ℝ × ℝ => ϕ p.1 p.2) (y 0, y 2) (1, 0) :=
    hτ.unique hdu
  have hdv_eq : dθ = fderiv ℝ (fun p : ℝ × ℝ => ϕ p.1 p.2) (y 0, y 2) (0, 1) :=
    hθ.unique hdv
  rw [hcomp.fderiv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P02, coordCLM4, basisVec4_apply, hdu_eq]
  · have h0 : P02 (basisVec4 1) = 0 := by ext <;> simp [P02, coordCLM4, basisVec4_apply]
    simp [h0]
  · simp [P02, coordCLM4, basisVec4_apply, hdv_eq]
  · have h0 : P02 (basisVec4 3) = 0 := by ext <;> simp [P02, coordCLM4, basisVec4_apply]
    simp [h0]

/-- Closed-form Christoffel symbols `Γ^σ_{ij}(τ, θ)` of `E.metric` in `E.chart`. -/
def christoffelVal (E : DiagCollarData4) (τ θ : ℝ) (σ i j : Fin 4) : ℝ :=
  match σ.val, i.val, j.val with
  | 0, 0, 0 => E.df_τ 0 τ θ
  | 0, 0, 2 => E.df_θ 0 τ θ
  | 0, 2, 0 => E.df_θ 0 τ θ
  | 0, 1, 1 => Real.exp (2 * E.f 1 τ θ - 2 * E.f 0 τ θ) * E.df_τ 1 τ θ
  | 0, 2, 2 => Real.exp (2 * E.f 2 τ θ - 2 * E.f 0 τ θ) * E.df_τ 2 τ θ
  | 0, 3, 3 => Real.exp (2 * E.f 3 τ θ - 2 * E.f 0 τ θ) * E.df_τ 3 τ θ
  | 1, 0, 1 => E.df_τ 1 τ θ
  | 1, 1, 0 => E.df_τ 1 τ θ
  | 1, 1, 2 => E.df_θ 1 τ θ
  | 1, 2, 1 => E.df_θ 1 τ θ
  | 2, 0, 0 => Real.exp (2 * E.f 0 τ θ - 2 * E.f 2 τ θ) * E.df_θ 0 τ θ
  | 2, 0, 2 => E.df_τ 2 τ θ
  | 2, 2, 0 => E.df_τ 2 τ θ
  | 2, 1, 1 => -(Real.exp (2 * E.f 1 τ θ - 2 * E.f 2 τ θ) * E.df_θ 1 τ θ)
  | 2, 2, 2 => E.df_θ 2 τ θ
  | 2, 3, 3 => -(Real.exp (2 * E.f 3 τ θ - 2 * E.f 2 τ θ) * E.df_θ 3 τ θ)
  | 3, 0, 3 => E.df_τ 3 τ θ
  | 3, 3, 0 => E.df_τ 3 τ θ
  | 3, 2, 3 => E.df_θ 3 τ θ
  | 3, 3, 2 => E.df_θ 3 τ θ
  | _, _, _ => 0

/-- Closed-form coordinate derivatives `∂_α Γ^σ_{ij}(τ, θ)` in `E.chart`. -/
def dChristoffelVal (E : DiagCollarData4) (τ θ : ℝ) (α σ i j : Fin 4) : ℝ :=
  match α.val with
  | 0 =>
    match σ.val, i.val, j.val with
    | 0, 0, 0 => E.d2f_ττ 0 τ θ
    | 0, 0, 2 => E.d2f_τθ 0 τ θ
    | 0, 2, 0 => E.d2f_τθ 0 τ θ
    | 0, 1, 1 => Real.exp (2 * E.f 1 τ θ - 2 * E.f 0 τ θ) *
        ((2 * E.df_τ 1 τ θ - 2 * E.df_τ 0 τ θ) * E.df_τ 1 τ θ + E.d2f_ττ 1 τ θ)
    | 0, 2, 2 => Real.exp (2 * E.f 2 τ θ - 2 * E.f 0 τ θ) *
        ((2 * E.df_τ 2 τ θ - 2 * E.df_τ 0 τ θ) * E.df_τ 2 τ θ + E.d2f_ττ 2 τ θ)
    | 0, 3, 3 => Real.exp (2 * E.f 3 τ θ - 2 * E.f 0 τ θ) *
        ((2 * E.df_τ 3 τ θ - 2 * E.df_τ 0 τ θ) * E.df_τ 3 τ θ + E.d2f_ττ 3 τ θ)
    | 1, 0, 1 => E.d2f_ττ 1 τ θ
    | 1, 1, 0 => E.d2f_ττ 1 τ θ
    | 1, 1, 2 => E.d2f_τθ 1 τ θ
    | 1, 2, 1 => E.d2f_τθ 1 τ θ
    | 2, 0, 0 => Real.exp (2 * E.f 0 τ θ - 2 * E.f 2 τ θ) *
        ((2 * E.df_τ 0 τ θ - 2 * E.df_τ 2 τ θ) * E.df_θ 0 τ θ + E.d2f_τθ 0 τ θ)
    | 2, 0, 2 => E.d2f_ττ 2 τ θ
    | 2, 2, 0 => E.d2f_ττ 2 τ θ
    | 2, 1, 1 => -(Real.exp (2 * E.f 1 τ θ - 2 * E.f 2 τ θ) *
        ((2 * E.df_τ 1 τ θ - 2 * E.df_τ 2 τ θ) * E.df_θ 1 τ θ + E.d2f_τθ 1 τ θ))
    | 2, 2, 2 => E.d2f_τθ 2 τ θ
    | 2, 3, 3 => -(Real.exp (2 * E.f 3 τ θ - 2 * E.f 2 τ θ) *
        ((2 * E.df_τ 3 τ θ - 2 * E.df_τ 2 τ θ) * E.df_θ 3 τ θ + E.d2f_τθ 3 τ θ))
    | 3, 0, 3 => E.d2f_ττ 3 τ θ
    | 3, 3, 0 => E.d2f_ττ 3 τ θ
    | 3, 2, 3 => E.d2f_τθ 3 τ θ
    | 3, 3, 2 => E.d2f_τθ 3 τ θ
    | _, _, _ => 0
  | 2 =>
    match σ.val, i.val, j.val with
    | 0, 0, 0 => E.d2f_τθ 0 τ θ
    | 0, 0, 2 => E.d2f_θθ 0 τ θ
    | 0, 2, 0 => E.d2f_θθ 0 τ θ
    | 0, 1, 1 => Real.exp (2 * E.f 1 τ θ - 2 * E.f 0 τ θ) *
        ((2 * E.df_θ 1 τ θ - 2 * E.df_θ 0 τ θ) * E.df_τ 1 τ θ + E.d2f_τθ 1 τ θ)
    | 0, 2, 2 => Real.exp (2 * E.f 2 τ θ - 2 * E.f 0 τ θ) *
        ((2 * E.df_θ 2 τ θ - 2 * E.df_θ 0 τ θ) * E.df_τ 2 τ θ + E.d2f_τθ 2 τ θ)
    | 0, 3, 3 => Real.exp (2 * E.f 3 τ θ - 2 * E.f 0 τ θ) *
        ((2 * E.df_θ 3 τ θ - 2 * E.df_θ 0 τ θ) * E.df_τ 3 τ θ + E.d2f_τθ 3 τ θ)
    | 1, 0, 1 => E.d2f_τθ 1 τ θ
    | 1, 1, 0 => E.d2f_τθ 1 τ θ
    | 1, 1, 2 => E.d2f_θθ 1 τ θ
    | 1, 2, 1 => E.d2f_θθ 1 τ θ
    | 2, 0, 0 => Real.exp (2 * E.f 0 τ θ - 2 * E.f 2 τ θ) *
        ((2 * E.df_θ 0 τ θ - 2 * E.df_θ 2 τ θ) * E.df_θ 0 τ θ + E.d2f_θθ 0 τ θ)
    | 2, 0, 2 => E.d2f_τθ 2 τ θ
    | 2, 2, 0 => E.d2f_τθ 2 τ θ
    | 2, 1, 1 => -(Real.exp (2 * E.f 1 τ θ - 2 * E.f 2 τ θ) *
        ((2 * E.df_θ 1 τ θ - 2 * E.df_θ 2 τ θ) * E.df_θ 1 τ θ + E.d2f_θθ 1 τ θ))
    | 2, 2, 2 => E.d2f_θθ 2 τ θ
    | 2, 3, 3 => -(Real.exp (2 * E.f 3 τ θ - 2 * E.f 2 τ θ) *
        ((2 * E.df_θ 3 τ θ - 2 * E.df_θ 2 τ θ) * E.df_θ 3 τ θ + E.d2f_θθ 3 τ θ))
    | 3, 0, 3 => E.d2f_τθ 3 τ θ
    | 3, 3, 0 => E.d2f_τθ 3 τ θ
    | 3, 2, 3 => E.d2f_θθ 3 τ θ
    | 3, 3, 2 => E.d2f_θθ 3 τ θ
    | _, _, _ => 0
  | _ => 0

lemma metricRate_chart_basis (E : DiagCollarData4) {y : Vec4} (hy : y ∈ E.chart.target)
    (α μ ν : Fin 4) :
    let p := E.chart.symm y
    E.metric.toPseudoRiemannianMetric.metricRate
      (AtlasChart.field E.chart (basisVec4 α))
      (AtlasChart.field E.chart (basisVec4 μ))
      (AtlasChart.field E.chart (basisVec4 ν)) p =
      if μ = ν then
        lorSign4 μ * 2 * Real.exp (2 * E.f μ (y 0) (y 2)) *
          (if α = 0 then E.df_τ μ (y 0) (y 2)
           else if α = 2 then E.df_θ μ (y 0) (y 2) else 0)
      else 0 := by
  intro p
  have hc := E.chart_mem
  have hp : p ∈ E.chart.source := E.chart.map_target hy
  unfold PseudoRiemannianMetric.metricRate
  rw [AtlasChart.rate E.chart hc hp, E.chart.right_inv hy]
  have hev : (fun z : Vec4 => E.metric.toPseudoRiemannianMetric.pairField
        (AtlasChart.field E.chart (basisVec4 μ))
        (AtlasChart.field E.chart (basisVec4 ν)) (E.chart.symm z)) =ᶠ[𝓝 y]
      fun z : Vec4 => if μ = ν then lorSign4 μ * Real.exp (2 * E.f μ (z 0) (z 2)) else 0 := by
    filter_upwards [E.chart.open_target.mem_nhds hy] with z hz
    exact E.chart_metric_eval hz μ ν
  rw [hev.fderiv_eq]
  by_cases hμν : μ = ν
  · subst hμν
    simp only [↓reduceIte]
    let ϕ : ℝ → ℝ → ℝ := fun τ θ => lorSign4 μ * Real.exp (2 * E.f μ τ θ)
    have hmem : (y 0, y 2) ∈ Set.Ioo 0 E.T₀ ×ˢ (Set.univ : Set ℝ) := ⟨hy.1, Set.mem_univ _⟩
    have hopen : IsOpen (Set.Ioo 0 E.T₀ ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    have hϕ_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => ϕ q.1 q.2) (y 0, y 2) :=
      ((contDiffOn_const.mul ((contDiffOn_const.mul (E.hf_smooth μ)).exp)).contDiffAt
        (hopen.mem_nhds hmem)).differentiableAt (by simp)
    have hdτ : HasDerivAt (fun t => ϕ t (y 2))
        (lorSign4 μ * 2 * Real.exp (2 * E.f μ (y 0) (y 2)) * E.df_τ μ (y 0) (y 2)) (y 0) := by
      have h1 := (((E.hdf_τ μ (y 0) hy.1 (y 2)).const_mul 2).exp).const_mul (lorSign4 μ)
      exact h1.congr_deriv (by ring)
    have hdθ : HasDerivAt (fun u => ϕ (y 0) u)
        (lorSign4 μ * 2 * Real.exp (2 * E.f μ (y 0) (y 2)) * E.df_θ μ (y 0) (y 2)) (y 2) := by
      have h1 := (((E.hdf_θ μ (y 0) hy.1 (y 2)).const_mul 2).exp).const_mul (lorSign4 μ)
      exact h1.congr_deriv (by ring)
    obtain ⟨h0, h1, h2, h3⟩ := fderiv_comp_coords02 ϕ y hϕ_diff hdτ hdθ
    fin_cases α
    · simpa [ϕ] using h0
    · simpa [ϕ] using h1
    · simpa [ϕ] using h2
    · simpa [ϕ] using h3
  · simp [hμν]

/-- Exact equality between `AtlasChart.connectionCoefficient` of any Levi-Civita connection of
`E.metric` and `E.christoffelVal` on `E.chart.target`. -/
theorem connectionCoefficient_eq_val (E : DiagCollarData4)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : Vec4 → Type _))
    (hmet : E.metric.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    {y : Vec4} (hy : y ∈ E.chart.target) (σ i j : Fin 4) :
    AtlasChart.connectionCoefficient stdBasis4 E.chart D (E.chart.symm y) σ i j =
      E.christoffelVal (y 0) (y 2) σ i j := by
  let p := E.chart.symm y
  have hc := E.chart_mem
  have hp : p ∈ E.chart.source := E.chart.map_target hy
  let w := D (AtlasChart.field E.chart (basisVec4 j)) p
    (AtlasChart.field E.chart (basisVec4 i) p)
  have hw_decomp : w = ∑ τ : Fin 4,
      (AtlasChart.connectionCoefficient stdBasis4 E.chart D p τ i j) •
        AtlasChart.field E.chart (basisVec4 τ) p := by
    apply (AtlasChart.deriv_invertible E.chart hc hp).injective
    have hsum_eq :
        (mfderiv I₄ I₄ E.chart p)
          (∑ k : Fin 4, (AtlasChart.connectionCoefficient stdBasis4 E.chart D p k i j) •
            AtlasChart.field E.chart (basisVec4 k) p) =
        ∑ k : Fin 4, (AtlasChart.connectionCoefficient stdBasis4 E.chart D p k i j) • basisVec4 k := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, AtlasChart.push_field E.chart hc (basisVec4 k) hp]
    rw [hsum_eq]
    change (mvfderiv I₄ E.chart p w : Vec4) =
      ∑ k : Fin 4, (AtlasChart.connectionCoefficient stdBasis4 E.chart D p k i j) • basisVec4 k
    ext τ
    fin_cases τ <;>
      simp [AtlasChart.connectionCoefficient, AtlasConnection.coordinateVelocity,
        CurvatureOperator.along, w, Fin.sum_univ_four, basisVec4_apply]
  have hpair_σ : E.metric.form p w (AtlasChart.field E.chart (basisVec4 σ) p) =
      AtlasChart.connectionCoefficient stdBasis4 E.chart D p σ i j *
        (lorSign4 σ * Real.exp (2 * E.f σ (y 0) (y 2))) := by
    rw [hw_decomp, map_sum, FunLike.coe_sum, Finset.sum_apply]
    have hterm : ∀ τ : Fin 4,
        (E.metric.form p
          ((AtlasChart.connectionCoefficient stdBasis4 E.chart D p τ i j) •
            AtlasChart.field E.chart (basisVec4 τ) p))
          (AtlasChart.field E.chart (basisVec4 σ) p) =
        if τ = σ then
          AtlasChart.connectionCoefficient stdBasis4 E.chart D p σ i j *
            (lorSign4 σ * Real.exp (2 * E.f σ (y 0) (y 2)))
        else 0 := by
      intro τ
      rw [map_smul, smul_apply, smul_eq_mul, E.chart_metric_eval hy τ σ]
      by_cases hτσ : τ = σ
      · subst hτσ; simp
      · simp [hτσ]
    simp_rw [hterm]
    simp
  have hkos := AtlasChart.koszul E.chart hc E.metric.toPseudoRiemannianMetric D hmet htor hp
    (basisVec4 i) (basisVec4 j) (basisVec4 σ)
  change 2 * E.metric.form p w (AtlasChart.field E.chart (basisVec4 σ) p) = _ at hkos
  rw [hpair_σ,
    E.metricRate_chart_basis hy i j σ,
    E.metricRate_chart_basis hy j σ i,
    E.metricRate_chart_basis hy σ i j] at hkos
  have hden_ne : 2 * (lorSign4 σ * Real.exp (2 * E.f σ (y 0) (y 2))) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero (lorSign4_ne_zero σ) (Real.exp_pos _).ne')
  apply mul_right_cancel₀ hden_ne
  have hlhs : AtlasChart.connectionCoefficient stdBasis4 E.chart D p σ i j *
      (2 * (lorSign4 σ * Real.exp (2 * E.f σ (y 0) (y 2)))) =
      2 * (AtlasChart.connectionCoefficient stdBasis4 E.chart D p σ i j *
        (lorSign4 σ * Real.exp (2 * E.f σ (y 0) (y 2)))) := by ring
  rw [hlhs, hkos]
  have hexp0 : Real.exp (2 * E.f 0 (y 0) (y 2)) ≠ 0 := (Real.exp_pos _).ne'
  have hexp2 : Real.exp (2 * E.f 2 (y 0) (y 2)) ≠ 0 := (Real.exp_pos _).ne'
  fin_cases σ <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      christoffelVal, lorSign4] <;>
    first
    | ring1
    | (rw [Real.exp_sub]; field_simp [hexp0, hexp2]; ring1)

private lemma hasDerivAt_exp_diff_mul {g₁ g₂ h : ℝ → ℝ} {g₁' g₂' h' x : ℝ}
    (hg₁ : HasDerivAt g₁ g₁' x) (hg₂ : HasDerivAt g₂ g₂' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun t => Real.exp (2 * g₁ t - 2 * g₂ t) * h t)
      (Real.exp (2 * g₁ x - 2 * g₂ x) * ((2 * g₁' - 2 * g₂') * h x + h')) x := by
  have hsub : HasDerivAt (fun t => 2 * g₁ t - 2 * g₂ t) (2 * g₁' - 2 * g₂') x :=
    (hg₁.const_mul 2).sub (hg₂.const_mul 2)
  have he : HasDerivAt (fun t => Real.exp (2 * g₁ t - 2 * g₂ t))
      (Real.exp (2 * g₁ x - 2 * g₂ x) * (2 * g₁' - 2 * g₂')) x := hsub.exp
  exact (he.mul hh).congr_deriv (by ring)

private lemma contDiffOn_exp_diff_mul {U : Set (ℝ × ℝ)}
    {g₁ g₂ h : ℝ → ℝ → ℝ}
    (hg₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => g₁ p.1 p.2) U)
    (hg₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => g₂ p.1 p.2) U)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => h p.1 p.2) U) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => Real.exp (2 * g₁ p.1 p.2 - 2 * g₂ p.1 p.2) * h p.1 p.2) U :=
  (((contDiffOn_const.mul hg₁).sub (contDiffOn_const.mul hg₂)).exp).mul hh

lemma contDiffOn_christoffelVal (E : DiagCollarData4) (σ i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => E.christoffelVal p.1 p.2 σ i j)
      (Set.Ioo 0 E.T₀ ×ˢ Set.univ) := by
  fin_cases σ <;> fin_cases i <;> fin_cases j <;>
    dsimp only [christoffelVal]
  all_goals
    first
    | exact contDiffOn_const
    | exact E.hdf_τ_smooth _
    | exact E.hdf_θ_smooth _
    | exact contDiffOn_exp_diff_mul (E.hf_smooth _) (E.hf_smooth _) (E.hdf_τ_smooth _)
    | exact contDiffOn_exp_diff_mul (E.hf_smooth _) (E.hf_smooth _) (E.hdf_θ_smooth _)
    | exact (contDiffOn_exp_diff_mul (E.hf_smooth _) (E.hf_smooth _) (E.hdf_θ_smooth _)).neg

lemma hasDerivAt_christoffelVal_τ (E : DiagCollarData4) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 E.T₀)
    (θ : ℝ) (σ i j : Fin 4) :
    HasDerivAt (fun t => E.christoffelVal t θ σ i j)
      (E.dChristoffelVal τ θ 0 σ i j) τ := by
  fin_cases σ <;> fin_cases i <;> fin_cases j <;>
    dsimp only [christoffelVal, dChristoffelVal]
  all_goals
    first
    | exact hasDerivAt_const τ (0 : ℝ)
    | exact E.hd2f_ττ _ τ hτ θ
    | exact E.hd2f_τθ _ τ hτ θ
    | exact hasDerivAt_exp_diff_mul (E.hdf_τ _ τ hτ θ) (E.hdf_τ _ τ hτ θ) (E.hd2f_ττ _ τ hτ θ)
    | exact hasDerivAt_exp_diff_mul (E.hdf_τ _ τ hτ θ) (E.hdf_τ _ τ hτ θ) (E.hd2f_τθ _ τ hτ θ)
    | exact (hasDerivAt_exp_diff_mul (E.hdf_τ _ τ hτ θ) (E.hdf_τ _ τ hτ θ) (E.hd2f_τθ _ τ hτ θ)).neg

lemma hasDerivAt_christoffelVal_θ (E : DiagCollarData4) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 E.T₀)
    (θ : ℝ) (σ i j : Fin 4) :
    HasDerivAt (fun u => E.christoffelVal τ u σ i j)
      (E.dChristoffelVal τ θ 2 σ i j) θ := by
  fin_cases σ <;> fin_cases i <;> fin_cases j <;>
    dsimp only [christoffelVal, dChristoffelVal]
  all_goals
    first
    | exact hasDerivAt_const θ (0 : ℝ)
    | exact E.hd2f_θτ _ τ hτ θ
    | exact E.hd2f_θθ _ τ hτ θ
    | exact hasDerivAt_exp_diff_mul (E.hdf_θ _ τ hτ θ) (E.hdf_θ _ τ hτ θ) (E.hd2f_θτ _ τ hτ θ)
    | exact hasDerivAt_exp_diff_mul (E.hdf_θ _ τ hτ θ) (E.hdf_θ _ τ hτ θ) (E.hd2f_θθ _ τ hτ θ)
    | exact (hasDerivAt_exp_diff_mul (E.hdf_θ _ τ hτ θ) (E.hdf_θ _ τ hτ θ) (E.hd2f_θθ _ τ hτ θ)).neg

/-- Exact equality between `AtlasChart.connectionCoefficientRate` and `E.dChristoffelVal`. -/
theorem connectionCoefficientRate_eq_val (E : DiagCollarData4)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : Vec4 → Type _))
    (hmet : E.metric.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    {y : Vec4} (hy : y ∈ E.chart.target) (α σ i j : Fin 4) :
    AtlasChart.connectionCoefficientRate stdBasis4 E.chart D (E.chart.symm y) α σ i j =
      E.dChristoffelVal (y 0) (y 2) α σ i j := by
  unfold AtlasChart.connectionCoefficientRate
  rw [E.chart.right_inv hy, stdBasis4_apply]
  have hev : (fun z : Vec4 =>
        AtlasChart.connectionCoefficient stdBasis4 E.chart D (E.chart.symm z) σ i j) =ᶠ[𝓝 y]
      fun z : Vec4 => E.christoffelVal (z 0) (z 2) σ i j := by
    filter_upwards [E.chart.open_target.mem_nhds hy] with z hz
    exact E.connectionCoefficient_eq_val D hmet htor hz σ i j
  rw [hev.fderiv_eq]
  have hmem : (y 0, y 2) ∈ Set.Ioo 0 E.T₀ ×ˢ (Set.univ : Set ℝ) := ⟨hy.1, Set.mem_univ _⟩
  have hopen : IsOpen (Set.Ioo 0 E.T₀ ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ => E.christoffelVal q.1 q.2 σ i j) (y 0, y 2) :=
    ((E.contDiffOn_christoffelVal σ i j).contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  obtain ⟨h0, h1, h2, h3⟩ := fderiv_comp_coords02 (fun τ θ => E.christoffelVal τ θ σ i j) y hdiff
    (E.hasDerivAt_christoffelVal_τ hy.1 (y 2) σ i j)
    (E.hasDerivAt_christoffelVal_θ hy.1 (y 2) σ i j)
  fin_cases α
  · exact h0
  · simpa [dChristoffelVal] using h1
  · exact h2
  · simpa [dChristoffelVal] using h3

/-- Closed-form Riemann components `R^σ_{w, u, v}(τ, θ)` (`R(e_u, e_v) e_w = ∑_σ R^σ_{w, u, v} e_σ`). -/
def riemannUpVal (E : DiagCollarData4) (τ θ : ℝ) (σ u v w : Fin 4) : ℝ :=
  E.dChristoffelVal τ θ u σ v w - E.dChristoffelVal τ θ v σ u w +
    ∑ k : Fin 4,
      (E.christoffelVal τ θ k v w * E.christoffelVal τ θ σ u k -
       E.christoffelVal τ θ k u w * E.christoffelVal τ θ σ v k)

/-- Closed-form lowered Riemann components `g(R(e_a, e_b) e_c, e_d)` in `E.chart`. -/
def loweredRiemannVal (E : DiagCollarData4) (τ θ : ℝ) (a b c d : Fin 4) : ℝ :=
  lorSign4 d * Real.exp (2 * E.f d τ θ) * E.riemannUpVal τ θ d a b c

/-- Closed-form Ricci components `Ric(e_j, e_i)(τ, θ)` in `E.chart`. -/
def ricciVal (E : DiagCollarData4) (τ θ : ℝ) (j i : Fin 4) : ℝ :=
  ∑ a : Fin 4, E.riemannUpVal τ θ a a i j

/-- Exact chart Ricci tensor evaluation for `E.metric`. -/
theorem ricciTensor_chart_eq_val (E : DiagCollarData4)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : Vec4 → Type _))
    (hmet : E.metric.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    (hs : ∀ U : Set Vec4, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    {y : Vec4} (hy : y ∈ E.chart.target) (i j : Fin 4) :
    let p := E.chart.symm y
    CurvatureOperator.ricciTensor D hs htor p
      (AtlasChart.field E.chart (basisVec4 j) p)
      (AtlasChart.field E.chart (basisVec4 i) p) =
      E.ricciVal (y 0) (y 2) j i := by
  intro p
  have hc := E.chart_mem
  have hp : p ∈ E.chart.source := E.chart.map_target hy
  have htr := AtlasChart.ricciTensor_basis stdBasis4 E.chart hc D hs htor hp i j
  simp only [stdBasis4_apply] at htr
  rw [htr]
  unfold ricciVal riemannUpVal
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [E.connectionCoefficientRate_eq_val D hmet htor hy a a i j,
      E.connectionCoefficientRate_eq_val D hmet htor hy i a a j]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [E.connectionCoefficient_eq_val D hmet htor hy k i j,
      E.connectionCoefficient_eq_val D hmet htor hy a a k,
      E.connectionCoefficient_eq_val D hmet htor hy k a j,
      E.connectionCoefficient_eq_val D hmet htor hy a i k]

/-- Pure Einstein vacuum criterion (`E.metric.IsVacuum`): if `E.ricciVal τ θ j i = 0` for all
`(τ, θ) ∈ (0, T₀) × ℝ` and `i, j : Fin 4`, then `E.metric.IsVacuum` holds globally on `Vec4`. -/
theorem isVacuum_of_ricciVal_zero (E : DiagCollarData4)
    (hzero : ∀ τ ∈ Set.Ioo 0 E.T₀, ∀ θ : ℝ, ∀ i j : Fin 4, E.ricciVal τ θ j i = 0) :
    E.metric.IsVacuum := by
  obtain ⟨D, hmet, htor⟩ :=
    AtlasConnection.existsCompatibleTorsionFree E.metric.toPseudoRiemannianMetric
  have hs := E.metric.toPseudoRiemannianMetric.compatible_torsionFree_smooth D hmet htor
  refine ⟨D, hmet, htor, hs, fun p => ?_⟩
  have hp : p ∈ E.chart.source := Set.mem_univ p
  have hy : E.chart p ∈ E.chart.target := E.chart.map_source hp
  have hsymm : E.chart.symm (E.chart p) = p := E.chart.left_inv hp
  obtain ⟨bt, hbt_eq, _⟩ := AtlasChart.tangentBasis_of_chart stdBasis4 E.chart E.chart_mem hp
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change (CurvatureOperator.ricciTensor D hs htor p u) v = 0
  rw [← bt.sum_repr v, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  have h_u : (CurvatureOperator.ricciTensor D hs htor p u) (bt i) =
      ∑ j : Fin 4, (bt.repr u) j * (CurvatureOperator.ricciTensor D hs htor p (bt j)) (bt i) := by
    conv_lhs => rw [← bt.sum_repr u]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_apply, smul_eq_mul]
  rw [h_u]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hbt_eq j, hbt_eq i, stdBasis4_apply, stdBasis4_apply]
  have hval := E.ricciTensor_chart_eq_val D hmet htor hs hy i j
  dsimp only at hval
  rw [hsymm] at hval
  rw [hval, hzero (E.chart p 0) hy.1 (E.chart p 2) i j, mul_zero]

/-- Exact lowered Riemann evaluation in the collar chart frame `AtlasChart.field E.chart`. -/
theorem loweredRiemann_chart_eq_val (E : DiagCollarData4)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : Vec4 → Type _))
    (hmet : E.metric.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    (hs : ∀ U : Set Vec4, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    {y : Vec4} (hy : y ∈ E.chart.target) (a b k l : Fin 4) :
    let p := E.chart.symm y
    (CurvatureOperator.loweredRiemann E.metric.toPseudoRiemannianMetric D hs htor p).eval
      (AtlasChart.field E.chart (basisVec4 a) p)
      (AtlasChart.field E.chart (basisVec4 b) p)
      (AtlasChart.field E.chart (basisVec4 k) p)
      (AtlasChart.field E.chart (basisVec4 l) p) =
      E.loweredRiemannVal (y 0) (y 2) a b k l := by
  intro p
  have hc := E.chart_mem
  have hp : p ∈ E.chart.source := E.chart.map_target hy
  rw [CurvatureOperator.loweredRiemann_eval]
  let Rvec := CurvatureOperator.curvatureTensor D hs htor p
    (AtlasChart.field E.chart (basisVec4 a) p)
    (AtlasChart.field E.chart (basisVec4 b) p)
    (AtlasChart.field E.chart (basisVec4 k) p)
  have hsym_eq : ∀ z ∈ E.chart.target, ∀ u v σ : Fin 4,
      (AtlasChart.connectionSymbol stdBasis4 E.chart D (E.chart.symm z)
        (basisVec4 u) (basisVec4 v)) σ =
        E.christoffelVal (z 0) (z 2) σ v u := by
    intro z hz u v σ
    have h1 := AtlasChart.connectionSymbol_basis stdBasis4 E.chart D (E.chart.symm z) v u
    simp only [stdBasis4_apply] at h1
    rw [h1]
    have h2 : (mvfderiv I₄ E.chart (E.chart.symm z)
        (D (AtlasChart.field E.chart (basisVec4 u)) (E.chart.symm z)
          (AtlasChart.field E.chart (basisVec4 v) (E.chart.symm z)))) σ =
        AtlasChart.connectionCoefficient stdBasis4 E.chart D (E.chart.symm z) σ v u := by
      simp [AtlasChart.connectionCoefficient, AtlasConnection.coordinateVelocity,
        CurvatureOperator.along]
    rw [h2]
    exact E.connectionCoefficient_eq_val D hmet htor hz σ v u
  have hR_push := AtlasChart.curvatureTensor_chart stdBasis4 E.chart hc D hs htor hp
    (basisVec4 a) (basisVec4 b) (basisVec4 k)
  have hfd_sym : ∀ u v w : Fin 4,
      (fderiv ℝ (fun z =>
        AtlasChart.connectionSymbol stdBasis4 E.chart D (E.chart.symm z)
          (basisVec4 w) (basisVec4 v)) y (basisVec4 u)) =
        ∑ σ : Fin 4, E.dChristoffelVal (y 0) (y 2) u σ v w • basisVec4 σ := by
    intro u v w
    have hev : (fun z : Vec4 =>
          AtlasChart.connectionSymbol stdBasis4 E.chart D (E.chart.symm z)
            (basisVec4 w) (basisVec4 v)) =ᶠ[𝓝 y]
        fun z : Vec4 => ∑ σ : Fin 4, E.christoffelVal (z 0) (z 2) σ v w • basisVec4 σ := by
      filter_upwards [E.chart.open_target.mem_nhds hy] with z hz
      ext σ
      rw [hsym_eq z hz w v σ]
      fin_cases σ <;> simp [Fin.sum_univ_four, basisVec4_apply]
    rw [hev.fderiv_eq]
    have hmem : (y 0, y 2) ∈ Set.Ioo 0 E.T₀ ×ˢ (Set.univ : Set ℝ) := ⟨hy.1, Set.mem_univ _⟩
    have hopen : IsOpen (Set.Ioo 0 E.T₀ ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    let P02 : Vec4 →L[ℝ] ℝ × ℝ := (coordCLM4 0).prod (coordCLM4 2)
    have hsum_fderiv : HasFDerivAt
        (fun z : Vec4 => ∑ σ : Fin 4, E.christoffelVal (z 0) (z 2) σ v w • basisVec4 σ)
        (∑ σ : Fin 4,
          (fderiv ℝ (fun z : Vec4 => E.christoffelVal (z 0) (z 2) σ v w) y).smulRight (basisVec4 σ)) y := by
      refine HasFDerivAt.fun_sum fun σ _ => ?_
      have hdiff_σ : DifferentiableAt ℝ (fun q : ℝ × ℝ => E.christoffelVal q.1 q.2 σ v w) (y 0, y 2) :=
        ((E.contDiffOn_christoffelVal σ v w).contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
      have hcomp_σ : DifferentiableAt ℝ (fun z : Vec4 => E.christoffelVal (z 0) (z 2) σ v w) y := by
        change DifferentiableAt ℝ ((fun q : ℝ × ℝ => E.christoffelVal q.1 q.2 σ v w) ∘ P02) y
        exact hdiff_σ.comp y P02.differentiableAt
      exact hcomp_σ.hasFDerivAt.smul_const (basisVec4 σ)
    rw [hsum_fderiv.fderiv, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ContinuousLinearMap.smulRight_apply]
    congr 1
    have hdiff_σ : DifferentiableAt ℝ (fun q : ℝ × ℝ => E.christoffelVal q.1 q.2 σ v w) (y 0, y 2) :=
      ((E.contDiffOn_christoffelVal σ v w).contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    obtain ⟨h0, h1, h2, h3⟩ := fderiv_comp_coords02 (fun τ θ => E.christoffelVal τ θ σ v w) y hdiff_σ
      (E.hasDerivAt_christoffelVal_τ hy.1 (y 2) σ v w)
      (E.hasDerivAt_christoffelVal_θ hy.1 (y 2) σ v w)
    fin_cases u
    · exact h0
    · simpa [dChristoffelVal] using h1
    · exact h2
    · simpa [dChristoffelVal] using h3
  have hbilin_sym : ∀ u v w σ : Fin 4,
      (AtlasChart.connectionSymbol stdBasis4 E.chart D p
        (AtlasChart.connectionSymbol stdBasis4 E.chart D p (basisVec4 w) (basisVec4 v))
        (basisVec4 u)) σ =
        ∑ m : Fin 4, E.christoffelVal (y 0) (y 2) m v w * E.christoffelVal (y 0) (y 2) σ u m := by
    intro u v w σ
    let W := AtlasChart.connectionSymbol stdBasis4 E.chart D p (basisVec4 w) (basisVec4 v)
    have hW : W = ∑ m : Fin 4, E.christoffelVal (y 0) (y 2) m v w • basisVec4 m := by
      ext m
      change (AtlasChart.connectionSymbol stdBasis4 E.chart D (E.chart.symm y)
        (basisVec4 w) (basisVec4 v)) m = _
      rw [hsym_eq y hy w v m]
      fin_cases m <;> simp [Fin.sum_univ_four, basisVec4_apply]
    change (AtlasChart.connectionSymbol stdBasis4 E.chart D p W (basisVec4 u)) σ = _
    rw [hW, map_sum, FunLike.coe_sum, Finset.sum_apply]
    have hsum_apply : ∀ (f_vec : Fin 4 → Vec4),
        (∑ m : Fin 4, f_vec m) σ = ∑ m : Fin 4, (f_vec m) σ := by
      intro f_vec
      simp [Fin.sum_univ_four]
    rw [hsum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [map_smul, smul_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    exact hsym_eq y hy m u σ
  have hR_comp : ∀ σ : Fin 4, (mvfderiv I₄ E.chart p Rvec) σ =
      E.riemannUpVal (y 0) (y 2) σ a b k := by
    intro σ
    have h2 := congrArg (fun v : Vec4 => v σ) hR_push
    simp only [PiLp.add_apply, PiLp.sub_apply] at h2
    rw [h2, E.chart.right_inv hy, hfd_sym a b k, hfd_sym b a k,
      hbilin_sym a b k σ, hbilin_sym b a k σ]
    have hpr : ∀ (g_sc : Fin 4 → ℝ),
        (∑ m : Fin 4, g_sc m • basisVec4 m) σ = g_sc σ := by
      intro g_sc
      fin_cases σ <;> simp [Fin.sum_univ_four, basisVec4_apply]
    rw [hpr, hpr]
    unfold riemannUpVal
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  have hR_decomp : Rvec = ∑ σ : Fin 4,
      E.riemannUpVal (y 0) (y 2) σ a b k • AtlasChart.field E.chart (basisVec4 σ) p := by
    apply (AtlasChart.deriv_invertible E.chart hc hp).injective
    have hpush_sum :
        (mfderiv I₄ I₄ E.chart p)
          (∑ m : Fin 4,
            E.riemannUpVal (y 0) (y 2) m a b k • AtlasChart.field E.chart (basisVec4 m) p) =
        ∑ m : Fin 4, E.riemannUpVal (y 0) (y 2) m a b k • basisVec4 m := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, AtlasChart.push_field E.chart hc (basisVec4 m) hp]
    rw [hpush_sum]
    change (mvfderiv I₄ E.chart p Rvec : Vec4) =
      ∑ m : Fin 4, E.riemannUpVal (y 0) (y 2) m a b k • basisVec4 m
    ext σ
    rw [hR_comp σ]
    fin_cases σ <;> simp [Fin.sum_univ_four, basisVec4_apply]
  change E.metric.form p Rvec (AtlasChart.field E.chart (basisVec4 l) p) = _
  rw [hR_decomp, map_sum, FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ σ : Fin 4,
      (E.metric.form p
        (E.riemannUpVal (y 0) (y 2) σ a b k • AtlasChart.field E.chart (basisVec4 σ) p))
        (AtlasChart.field E.chart (basisVec4 l) p) =
      if σ = l then
        E.riemannUpVal (y 0) (y 2) l a b k * (lorSign4 l * Real.exp (2 * E.f l (y 0) (y 2)))
      else 0 := by
    intro σ
    rw [map_smul, smul_apply, smul_eq_mul, E.chart_metric_eval hy σ l]
    by_cases hσl : σ = l
    · subst hσl; simp
    · simp [hσl]
  simp_rw [hterm]
  simp [loweredRiemannVal, mul_comm, mul_left_comm]

/-- Change-of-basis invariance criterion for `HasNonspecialHolonomyAt4`: if `E.loweredRiemannVal`
at `y₀ ∈ E.chart.target` has trivial kernel on skew-symmetric `4 × 4` matrices, then
`HasNonspecialHolonomyAt4 E.metric (E.chart.symm y₀)` holds in every tangent basis at `p₀`. -/
theorem hasNonspecialHolonomyAt4_of_chart_ker_trivial (E : DiagCollarData4)
    {y₀ : Vec4} (hy₀ : y₀ ∈ E.chart.target)
    (hker_triv : ∀ B : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ c d : Fin 4, B d c = -B c d) →
      (∀ a b : Fin 4,
        ∑ c : Fin 4, ∑ d : Fin 4,
          E.loweredRiemannVal (y₀ 0) (y₀ 2) a b c d * B c d = 0) →
      B = 0) :
    HasNonspecialHolonomyAt4 E.metric (E.chart.symm y₀) := by
  let p₀ := E.chart.symm y₀
  have hp₀ : p₀ ∈ E.chart.source := E.chart.map_target hy₀
  obtain ⟨D, hmet, htor⟩ :=
    AtlasConnection.existsCompatibleTorsionFree E.metric.toPseudoRiemannianMetric
  have hs := E.metric.toPseudoRiemannianMetric.compatible_torsionFree_smooth D hmet htor
  refine ⟨D, hmet, htor, hs, fun e B hskew hker => ?_⟩
  obtain ⟨e₀, he₀_eq, _⟩ :=
    AtlasChart.tangentBasis_of_chart stdBasis4 E.chart E.chart_mem hp₀
  have he₀_field : ∀ i : Fin 4, e₀ i = AtlasChart.field E.chart (basisVec4 i) p₀ := by
    intro i; rw [he₀_eq i, stdBasis4_apply]
  let R₄ := CurvatureOperator.loweredRiemann E.metric.toPseudoRiemannianMetric D hs htor p₀
  let M_chg : Matrix (Fin 4) (Fin 4) ℝ := fun i a => e₀.repr (e a) i
  let N_chg : Matrix (Fin 4) (Fin 4) ℝ := fun a i => e.repr (e₀ i) a
  have h_ea : ∀ a : Fin 4, e a = ∑ i : Fin 4, M_chg i a • e₀ i :=
    fun a => (e₀.sum_repr (e a)).symm
  have h_e0i : ∀ i : Fin 4, e₀ i = ∑ a : Fin 4, N_chg a i • e a :=
    fun i => (e.sum_repr (e₀ i)).symm
  have hNM : ∀ a c : Fin 4, ∑ i : Fin 4, N_chg a i * M_chg i c = if a = c then 1 else 0 := by
    intro a c
    have h1 : e c = ∑ a' : Fin 4, (∑ i : Fin 4, N_chg a' i * M_chg i c) • e a' := by
      calc e c = ∑ i : Fin 4, M_chg i c • e₀ i := h_ea c
        _ = ∑ i : Fin 4, M_chg i c • (∑ a' : Fin 4, N_chg a' i • e a') := by
            refine Finset.sum_congr rfl fun i _ => by rw [← h_e0i i]
        _ = ∑ i : Fin 4, ∑ a' : Fin 4, (N_chg a' i * M_chg i c) • e a' := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun a' _ => by rw [smul_smul, mul_comm]
        _ = ∑ a' : Fin 4, (∑ i : Fin 4, N_chg a' i * M_chg i c) • e a' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a' _ => (Finset.sum_smul).symm
    have h2 := congrArg (fun v => e.repr v a) h1
    simp only [Module.Basis.repr_self, Finsupp.single_apply, map_sum, map_smul,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul] at h2
    have h3 : (∑ x : Fin 4, (∑ i : Fin 4, N_chg x i * M_chg i c) *
        (if x = a then (1 : ℝ) else 0)) = ∑ i : Fin 4, N_chg a i * M_chg i c := by
      simp
    rw [h3] at h2
    by_cases hac : a = c
    · subst hac; simpa using h2.symm
    · have hca : c ≠ a := Ne.symm hac
      simpa [hac, hca] using h2.symm
  let B' : Matrix (Fin 4) (Fin 4) ℝ :=
    fun k l => ∑ c : Fin 4, ∑ d : Fin 4, M_chg k c * M_chg l d * B c d
  have hB'_skew : ∀ k l : Fin 4, B' l k = -B' k l := by
    intro k l
    dsimp [B']
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hskew c d]; ring
  have hR_lin34 : ∀ (u v : TangentSpace I₄ p₀) (c d : Fin 4),
      R₄.eval u v (e c) (e d) =
        ∑ k : Fin 4, ∑ l : Fin 4, M_chg k c * M_chg l d * R₄.eval u v (e₀ k) (e₀ l) := by
    intro u v c d
    rw [h_ea c, h_ea d]
    change R₄ ![u, v, ∑ k : Fin 4, M_chg k c • e₀ k, ∑ l : Fin 4, M_chg l d • e₀ l] = _
    have hstep3 : R₄ ![u, v, ∑ k : Fin 4, M_chg k c • e₀ k, ∑ l : Fin 4, M_chg l d • e₀ l] =
        ∑ k : Fin 4, M_chg k c * R₄ ![u, v, e₀ k, ∑ l : Fin 4, M_chg l d • e₀ l] := by
      have hu2 : (![u, v, ∑ k : Fin 4, M_chg k c • e₀ k, ∑ l : Fin 4, M_chg l d • e₀ l]) =
          Function.update ![u, v, 0, ∑ l : Fin 4, M_chg l d • e₀ l] 2
            (∑ k : Fin 4, M_chg k c • e₀ k) := by
        ext m; fin_cases m <;> rfl
      rw [hu2, R₄.map_update_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [R₄.map_update_smul, smul_eq_mul]
      congr 2; ext m; fin_cases m <;> rfl
    rw [hstep3]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hu3 : (![u, v, e₀ k, ∑ l : Fin 4, M_chg l d • e₀ l]) =
        Function.update ![u, v, e₀ k, 0] 3 (∑ l : Fin 4, M_chg l d • e₀ l) := by
      ext m; fin_cases m <;> rfl
    rw [hu3, R₄.map_update_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [R₄.map_update_smul, smul_eq_mul]
    have hrest : Function.update ![u, v, e₀ k, 0] 3 (e₀ l) = ![u, v, e₀ k, e₀ l] := by
      ext m; fin_cases m <;> rfl
    rw [hrest]; change M_chg k c * (M_chg l d * R₄.eval u v (e₀ k) (e₀ l)) = _; ring
  have hR_lin12 : ∀ (i j k l : Fin 4),
      R₄.eval (e₀ i) (e₀ j) (e₀ k) (e₀ l) =
        ∑ a : Fin 4, ∑ b : Fin 4, N_chg a i * N_chg b j * R₄.eval (e a) (e b) (e₀ k) (e₀ l) := by
    intro i j k l
    rw [h_e0i i, h_e0i j]
    change R₄ ![∑ a : Fin 4, N_chg a i • e a, ∑ b : Fin 4, N_chg b j • e b, e₀ k, e₀ l] = _
    have hu0 : (![∑ a : Fin 4, N_chg a i • e a, ∑ b : Fin 4, N_chg b j • e b, e₀ k, e₀ l]) =
        Function.update ![0, ∑ b : Fin 4, N_chg b j • e b, e₀ k, e₀ l] 0
          (∑ a : Fin 4, N_chg a i • e a) := by
      ext m; fin_cases m <;> rfl
    rw [hu0, R₄.map_update_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [R₄.map_update_smul, smul_eq_mul]
    have hu1 : Function.update ![0, ∑ b : Fin 4, N_chg b j • e b, e₀ k, e₀ l] 0 (e a) =
        Function.update ![e a, 0, e₀ k, e₀ l] 1 (∑ b : Fin 4, N_chg b j • e b) := by
      ext m; fin_cases m <;> rfl
    rw [hu1, R₄.map_update_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [R₄.map_update_smul, smul_eq_mul]
    have hrest : Function.update ![e a, 0, e₀ k, e₀ l] 1 (e b) = ![e a, e b, e₀ k, e₀ l] := by
      ext m; fin_cases m <;> rfl
    rw [hrest]; change N_chg a i * (N_chg b j * R₄.eval (e a) (e b) (e₀ k) (e₀ l)) = _; ring
  have hB'_ker : ∀ i j : Fin 4,
      ∑ k : Fin 4, ∑ l : Fin 4, E.loweredRiemannVal (y₀ 0) (y₀ 2) i j k l * B' k l = 0 := by
    intro i j
    have heval : ∀ k l : Fin 4,
        E.loweredRiemannVal (y₀ 0) (y₀ 2) i j k l = R₄.eval (e₀ i) (e₀ j) (e₀ k) (e₀ l) := by
      intro k l
      rw [he₀_field i, he₀_field j, he₀_field k, he₀_field l]
      exact (E.loweredRiemann_chart_eq_val D hmet htor hs hy₀ i j k l).symm
    calc ∑ k : Fin 4, ∑ l : Fin 4, E.loweredRiemannVal (y₀ 0) (y₀ 2) i j k l * B' k l
        = ∑ k : Fin 4, ∑ l : Fin 4, R₄.eval (e₀ i) (e₀ j) (e₀ k) (e₀ l) * B' k l := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [heval]
      _ = ∑ k : Fin 4, ∑ l : Fin 4,
            (∑ a : Fin 4, ∑ b : Fin 4, N_chg a i * N_chg b j * R₄.eval (e a) (e b) (e₀ k) (e₀ l)) *
              B' k l := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hR_lin12]
      _ = ∑ a : Fin 4, ∑ b : Fin 4, N_chg a i * N_chg b j *
            (∑ k : Fin 4, ∑ l : Fin 4, R₄.eval (e a) (e b) (e₀ k) (e₀ l) * B' k l) := by
            simp only [Fin.sum_univ_four]; ring
      _ = 0 := by
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
            have hinner : ∑ k : Fin 4, ∑ l : Fin 4, R₄.eval (e a) (e b) (e₀ k) (e₀ l) * B' k l =
                ∑ c : Fin 4, ∑ d : Fin 4, R₄.eval (e a) (e b) (e c) (e d) * B c d := by
              calc ∑ k : Fin 4, ∑ l : Fin 4, R₄.eval (e a) (e b) (e₀ k) (e₀ l) *
                    (∑ c : Fin 4, ∑ d : Fin 4, M_chg k c * M_chg l d * B c d)
                  = ∑ c : Fin 4, ∑ d : Fin 4,
                      (∑ k : Fin 4, ∑ l : Fin 4,
                        M_chg k c * M_chg l d * R₄.eval (e a) (e b) (e₀ k) (e₀ l)) * B c d := by
                      simp only [Fin.sum_univ_four]; ring
                _ = ∑ c : Fin 4, ∑ d : Fin 4, R₄.eval (e a) (e b) (e c) (e d) * B c d := by
                      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
                      rw [← hR_lin34 (e a) (e b) c d]
            rw [hinner, hker a b, mul_zero]
  have hB'_zero : B' = 0 := hker_triv B' hB'_skew hB'_ker
  ext c d
  have hrec : B c d = ∑ k : Fin 4, ∑ l : Fin 4, N_chg c k * N_chg d l * B' k l := by
    calc B c d
        = ∑ r : Fin 4, ∑ s : Fin 4,
            (if c = r then (1 : ℝ) else 0) * (if d = s then (1 : ℝ) else 0) * B r s := by
            simp
      _ = ∑ r : Fin 4, ∑ s : Fin 4,
            (∑ k : Fin 4, N_chg c k * M_chg k r) *
              (∑ l : Fin 4, N_chg d l * M_chg l s) * B r s := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            rw [hNM c r, hNM d s]
      _ = ∑ k : Fin 4, ∑ l : Fin 4, N_chg c k * N_chg d l * B' k l := by
            dsimp [B']
            simp only [Fin.sum_univ_four]; ring
  rw [hrec, hB'_zero]
  simp

end DiagCollarData4

end TruthMines.Results.AsymptoticallyKasnerInextendibility
