module

public import TruthMines.Results.AsymptoticallyKasnerInextendibility.Statement
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Axis-Aligned `(1 / 500)`-Nearly-Minkowski Boundary Charts and Comparison Cones

Self-contained `module`-clean geometric collar infrastructure at any future timelike boundary
point `p_ext = γ(1) ∉ range ι` of a proper `C⁰` Lorentzian extension `ι : (M, g) ↪ (M_ext, g_ext)`:

1. Coordinate splitting `joinTimeSpatialCLE4 : (ℝ × Vec3) ≃L[ℝ] Vec4`, orthonormal observer frames
   for `ContinuousLorentzianMetric4`, and maximal-atlas pullback charts `pullbackChart4`.
2. Centered `(1 / 500)`-nearly-Minkowski chart (`exists_alignedNearlyMinkowskiChart4`) disjoint
   from any compact `K_avoid ⊆ M_ext` (`γ 1 ∉ K_avoid`) and straightening the terminal timelike
   curve `γ ∘ σ_γ` onto the exact vertical axis `y₀ ↦ joinTimeSpatial4 y₀ 0` for `y₀ ∈ [-ε₀, 0]`.
3. Comparison-cone causality bounds on `cylSet4 ε₀ ε₁`: vectors with spatial-to-time slope
   `≤ 5 / 6` (`w 0 > 0`) are strictly future `g_ext`-timelike, while `g_ext`-causal vectors have
   spatial-to-time slope `≤ 6 / 5`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle
open scoped Manifold ContDiff Matrix BigOperators Classical

namespace TruthMines.Results.AsymptoticallyKasnerInextendibility

open TruthMines.Core.Geometry.Lorentzian

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ### 1. Time-Spatial Splitting and Minkowski Matrix Helpers -/

/-- Standard unit basis vector `e_i ∈ ℝ³`. -/
def basisVec3 (i : Fin 3) : Vec3 :=
  EuclideanSpace.single i (1 : ℝ)

@[simp] lemma basisVec4_apply (μ ν : Fin 4) :
    basisVec4 μ ν = if ν = μ then 1 else 0 := by
  simp [basisVec4, PiLp.single_apply]

@[simp] lemma basisVec3_apply (i j : Fin 3) :
    basisVec3 i j = if j = i then 1 else 0 := by
  simp [basisVec3, PiLp.single_apply]

@[simp] lemma spatialProj4_apply (y : Vec4) (i : Fin 3) :
    spatialProj4 y i = y i.succ := rfl

@[simp] lemma joinTimeSpatial4_zero (t : ℝ) (x : Vec3) :
    joinTimeSpatial4 t x 0 = t := rfl

@[simp] lemma joinTimeSpatial4_succ (t : ℝ) (x : Vec3) (i : Fin 3) :
    joinTimeSpatial4 t x i.succ = x i := rfl

@[simp] lemma spatialProj4_joinTimeSpatial4 (t : ℝ) (x : Vec3) :
    spatialProj4 (joinTimeSpatial4 t x) = x := by
  ext i; rfl

@[simp] lemma joinTimeSpatial4_spatialProj4 (y : Vec4) :
    joinTimeSpatial4 (y 0) (spatialProj4 y) = y := by
  ext a; fin_cases a <;> rfl

@[simp] lemma spatialProj4_zero : spatialProj4 (0 : Vec4) = 0 := by
  ext i; rfl

@[simp] lemma joinTimeSpatial4_zero_zero : joinTimeSpatial4 0 (0 : Vec3) = 0 := by
  ext a; fin_cases a <;> rfl

lemma norm_sq_vec4_split (y : Vec4) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + ‖spatialProj4 y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_spatialProj4_le (y : Vec4) : ‖spatialProj4 y‖ ≤ ‖y‖ := by
  have h : ‖spatialProj4 y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [norm_sq_vec4_split]; nlinarith [sq_nonneg (y 0)]
  nlinarith [norm_nonneg (spatialProj4 y), norm_nonneg y]

lemma abs_time_le_norm_vec4 (y : Vec4) : |y 0| ≤ ‖y‖ := by
  have h : (y 0) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [norm_sq_vec4_split]; nlinarith [sq_nonneg ‖spatialProj4 y‖]
  have h2 : |y 0| ^ 2 ≤ ‖y‖ ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (y 0), norm_nonneg y]

lemma contDiff_spatialProj4 : ContDiff ℝ (⊤ : ℕ∞) spatialProj4 := by
  let L : Vec4 →ₗ[ℝ] Vec3 :=
    { toFun := spatialProj4
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }
  exact L.toContinuousLinearMap.contDiff

lemma continuous_spatialProj4 : Continuous spatialProj4 :=
  contDiff_spatialProj4.continuous

lemma contDiff_joinTimeSpatial4 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => joinTimeSpatial4 p.1 p.2) := by
  let L : (ℝ × Vec3) →ₗ[ℝ] Vec4 :=
    { toFun := fun p => joinTimeSpatial4 p.1 p.2
      map_add' := fun p q => by ext a; fin_cases a <;> rfl
      map_smul' := fun c p => by ext a; fin_cases a <;> rfl }
  exact L.toContinuousLinearMap.contDiff

lemma continuous_joinTimeSpatial4 :
    Continuous (fun p : ℝ × Vec3 => joinTimeSpatial4 p.1 p.2) :=
  contDiff_joinTimeSpatial4.continuous

def coordCLM4 (ν : Fin 4) : Vec4 →L[ℝ] ℝ :=
  ({ toFun := fun w : Vec4 => w ν
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Vec4 →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp] lemma coordCLM4_apply (ν : Fin 4) (w : Vec4) : coordCLM4 ν w = w ν := rfl

lemma contDiff_coord0_vec4 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec4 => y 0) :=
  (coordCLM4 0).contDiff

/-- Minkowski diagonal `(-, +, +, +)` matrix `diag(-1, 1, 1, 1)`. -/
def minkowskiMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun a : Fin 4 => if a = 0 then (-1 : ℝ) else 1)

@[simp] lemma minkowskiMat4_zero_zero : minkowskiMat4 0 0 = -1 := rfl

@[simp] lemma minkowskiMat4_succ_succ (i : Fin 3) : minkowskiMat4 i.succ i.succ = 1 := by
  fin_cases i <;> rfl

lemma minkowskiMat4_off_diag {a b : Fin 4} (hab : a ≠ b) : minkowskiMat4 a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [minkowskiMat4]

/-- Open spacetime cylinder `(-ε₀, ε₀) × B_{ℝ³}(0, ε₁)` in `Vec4`. -/
def cylSet4 (ε₀ ε₁ : ℝ) : Set Vec4 :=
  {y : Vec4 | |y 0| < ε₀ ∧ ‖spatialProj4 y‖ < ε₁}

lemma isOpen_cylSet4 (ε₀ ε₁ : ℝ) : IsOpen (cylSet4 ε₀ ε₁) :=
  (isOpen_lt (contDiff_coord0_vec4.continuous.abs) continuous_const).inter
    (isOpen_lt (continuous_spatialProj4.norm) continuous_const)

lemma zero_mem_cylSet4 {ε₀ ε₁ : ℝ} (h₀ : 0 < ε₀) (h₁ : 0 < ε₁) :
    (0 : Vec4) ∈ cylSet4 ε₀ ε₁ := by
  simp [cylSet4, h₀, h₁]

lemma cylSet4_subset_ball {ε₀ ε₁ R₀ : ℝ} (_h₀ : 0 < ε₀) (_h₁ : 0 < ε₁)
    (hsum : ε₀ ^ 2 + ε₁ ^ 2 ≤ R₀ ^ 2) (hR : 0 < R₀) :
    cylSet4 ε₀ ε₁ ⊆ Metric.ball (0 : Vec4) R₀ := by
  intro y ⟨hy0, hy1⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hsq0 : (y 0) ^ 2 < ε₀ ^ 2 := by
    have : |y 0| ^ 2 < ε₀ ^ 2 := pow_lt_pow_left₀ hy0 (abs_nonneg _) (by norm_num)
    rwa [sq_abs] at this
  have hsq1 : ‖spatialProj4 y‖ ^ 2 < ε₁ ^ 2 :=
    pow_lt_pow_left₀ hy1 (norm_nonneg _) (by norm_num)
  have hsq : ‖y‖ ^ 2 < R₀ ^ 2 := by
    rw [norm_sq_vec4_split]; linarith
  nlinarith [norm_nonneg y]

/-! ### 2. Continuous Lorentzian Frames and Pullback Charts -/

lemma continuousMetric_positive_perpendicular
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) {x : M_ext}
    {t u : TangentSpace I₄ x}
    (ht : g_ext.form x t t < 0) (hu : u ≠ 0) (horth : g_ext.form x t u = 0) :
    0 < g_ext.form x u u := by
  obtain ⟨a, _, ha⟩ := g_ext.index_one x
  have ht0 : t ≠ 0 := fun hz => by simp [hz] at ht
  have hta : g_ext.form x a t ≠ 0 := fun hz => (not_lt_of_gt ht) (ha t hz ht0)
  let c := g_ext.form x a u / g_ext.form x a t
  have hc : c * g_ext.form x a t = g_ext.form x a u := div_mul_cancel₀ _ hta
  let w : TangentSpace I₄ x := u - c • t
  have haw : g_ext.form x a w = 0 := by simp [w, smul_eq_mul, hc]
  have htw : g_ext.form x t w = -(c * g_ext.form x t t) := by simp [w, horth, smul_eq_mul]
  have hw : w ≠ 0 := by
    intro hw0
    rw [hw0, map_zero, eq_comm, neg_eq_zero] at htw
    have hc0 := (mul_eq_zero.mp htw).resolve_right ht.ne
    exact hu (by simpa [w, hc0] using hw0)
  have hww : g_ext.form x w w = g_ext.form x u u + c ^ 2 * g_ext.form x t t := by
    simp [w, smul_eq_mul, horth, g_ext.symmetric x u t]; ring
  have hpos := ha w haw hw
  rw [hww] at hpos
  have hsmall := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) ht.le
  linarith

lemma continuousMetric_timelike_same_cone
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) {x : M_ext}
    {t v₁ v₂ : TangentSpace I₄ x}
    (ht : g_ext.form x t t < 0) (hv₁ : g_ext.form x v₁ v₁ < 0) (hv₂ : g_ext.form x v₂ v₂ < 0)
    (htv₁ : g_ext.form x t v₁ < 0) (hv₁v₂ : g_ext.form x v₁ v₂ < 0) :
    g_ext.form x t v₂ < 0 := by
  let α : ℝ := g_ext.form x v₁ t / g_ext.form x v₁ v₁
  let β : ℝ := g_ext.form x v₁ v₂ / g_ext.form x v₁ v₁
  have hα_pos : 0 < α := by
    dsimp [α]; rw [g_ext.symmetric x v₁ t]; exact div_pos_of_neg_of_neg htv₁ hv₁
  have hβ_pos : 0 < β := div_pos_of_neg_of_neg hv₁v₂ hv₁
  let wt : TangentSpace I₄ x := t - α • v₁
  let w₂ : TangentSpace I₄ x := v₂ - β • v₁
  have horth_t : g_ext.form x v₁ wt = 0 := by
    dsimp [wt, α]; simp [smul_eq_mul, div_mul_cancel₀ _ hv₁.ne]
  have horth_2 : g_ext.form x v₁ w₂ = 0 := by
    dsimp [w₂, β]; simp [smul_eq_mul, div_mul_cancel₀ _ hv₁.ne]
  have hcs_quad : ∀ c : ℝ, 0 ≤ g_ext.form x (wt + c • w₂) (wt + c • w₂) := by
    intro c
    have horth_c : g_ext.form x v₁ (wt + c • w₂) = 0 := by
      simp [horth_t, horth_2, smul_eq_mul]
    by_cases h0 : wt + c • w₂ = 0
    · simp [h0]
    · exact (continuousMetric_positive_perpendicular g_ext hv₁ h0 horth_c).le
  have hwt_eq : g_ext.form x t t = g_ext.form x wt wt + α ^ 2 * g_ext.form x v₁ v₁ := by
    have : t = wt + α • v₁ := by simp [wt]
    conv_lhs => rw [this]
    simp [horth_t, g_ext.symmetric x wt v₁, smul_eq_mul]; ring
  have hw2_eq : g_ext.form x v₂ v₂ = g_ext.form x w₂ w₂ + β ^ 2 * g_ext.form x v₁ v₁ := by
    have : v₂ = w₂ + β • v₁ := by simp [w₂]
    conv_lhs => rw [this]
    simp [horth_2, g_ext.symmetric x w₂ v₁, smul_eq_mul]; ring
  have hprod_eq : g_ext.form x t v₂ = g_ext.form x wt w₂ + α * β * g_ext.form x v₁ v₁ := by
    have ht_d : t = wt + α • v₁ := by simp [wt]
    have hv_d : v₂ = w₂ + β • v₁ := by simp [w₂]
    conv_lhs => rw [ht_d, hv_d]
    simp [horth_t, horth_2, g_ext.symmetric x wt v₁, smul_eq_mul]; ring
  have hcomb_nn : 0 ≤ g_ext.form x (wt + (-(α / β)) • w₂) (wt + (-(α / β)) • w₂) :=
    hcs_quad (-(α / β))
  have hexp : g_ext.form x (wt + (-(α / β)) • w₂) (wt + (-(α / β)) • w₂) =
      g_ext.form x wt wt - 2 * (α / β) * g_ext.form x wt w₂ +
        (α / β) ^ 2 * g_ext.form x w₂ w₂ := by
    simp [g_ext.symmetric x w₂ wt, smul_eq_mul]; ring
  rw [hexp] at hcomb_nn
  have hβ2_pos : 0 < β ^ 2 := sq_pos_of_pos hβ_pos
  have hscaled := mul_nonneg hβ2_pos.le hcomb_nn
  have hsimp : β ^ 2 * (g_ext.form x wt wt - 2 * (α / β) * g_ext.form x wt w₂ +
      (α / β) ^ 2 * g_ext.form x w₂ w₂) =
      β ^ 2 * g_ext.form x wt wt - 2 * α * β * g_ext.form x wt w₂ +
        α ^ 2 * g_ext.form x w₂ w₂ := by
    field_simp [hβ_pos.ne']
  rw [hsimp] at hscaled
  have h1' : β ^ 2 * g_ext.form x wt wt < β ^ 2 * (-α ^ 2 * g_ext.form x v₁ v₁) :=
    mul_lt_mul_of_pos_left (by linarith [ht, hwt_eq]) hβ2_pos
  have h2' : α ^ 2 * g_ext.form x w₂ w₂ < α ^ 2 * (-β ^ 2 * g_ext.form x v₁ v₁) :=
    mul_lt_mul_of_pos_left (by linarith [hv₂, hw2_eq]) (sq_pos_of_pos hα_pos)
  nlinarith [hscaled, h1', h2', hprod_eq, mul_pos hα_pos hβ_pos]

/-- Smooth Lorentzian same-cone transitivity on `(M, g)`. -/
lemma smoothMetric_timelike_same_cone
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) {x : M}
    {t v₁ v₂ : TangentSpace I₄ x}
    (ht : g.form x t t < 0) (hv₁ : g.form x v₁ v₁ < 0) (hv₂ : g.form x v₂ v₂ < 0)
    (htv₁ : g.form x t v₁ < 0) (hv₁v₂ : g.form x v₁ v₂ < 0) :
    g.form x t v₂ < 0 := by
  let g_c : ContinuousLorentzianMetric4 M :=
    { form := g.form
      continuous_form := (g.smooth_form).continuous
      symmetric := g.symmetric
      nondegenerate := g.nondegenerate
      index_one := g.index_one }
  exact continuousMetric_timelike_same_cone g_c ht hv₁ hv₂ htv₁ hv₁v₂

lemma exists_continuousObserverBasis4
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) {x : M_ext}
    {t : TangentSpace I₄ x} (ht : g_ext.form x t t = -1) :
    ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x),
      b 0 = t ∧
      ∀ i j : Fin 4, g_ext.form x (b i) (b j) = minkowskiMat4 i j := by
  classical
  let obsForm (v w : TangentSpace I₄ x) : ℝ :=
    g_ext.form x v w + 2 * (g_ext.form x t v * g_ext.form x t w)
  have hobs_pos : ∀ v : TangentSpace I₄ x, v ≠ 0 → 0 < obsForm v v := by
    intro v hv
    let a := g_ext.form x t v
    let w : TangentSpace I₄ x := v + a • t
    have htw : g_ext.form x t w = 0 := by simp [w, smul_eq_mul, ht, a]
    have hww : g_ext.form x w w + a ^ 2 = obsForm v v := by
      dsimp [obsForm, w, a]; simp [smul_eq_mul, g_ext.symmetric x v t, ht]; ring
    rw [← hww]
    by_cases hw : w = 0
    · have ha : a ≠ 0 := fun h => hv (by simpa [w, h] using hw)
      simpa [hw] using sq_pos_of_ne_zero ha
    · exact add_pos_of_pos_of_nonneg
        (continuousMetric_positive_perpendicular g_ext (by linarith) hw htw) (sq_nonneg a)
  let C : InnerProductSpace.Core ℝ (TangentSpace I₄ x) :=
    { inner := obsForm
      conj_inner_symm := fun v w => by simp [obsForm, g_ext.symmetric x w v, mul_comm]
      re_inner_nonneg := fun v => by
        change 0 ≤ obsForm v v
        by_cases hv : v = 0
        · simp [obsForm, hv]
        · exact (hobs_pos v hv).le
      add_left := fun u v w => by simp [obsForm]; ring
      smul_left := fun u v c => by simp [obsForm, smul_eq_mul]; ring
      definite := fun v h => by
        by_contra hv; exact (hobs_pos v hv).ne' h }
  let _ : InnerProductSpace.Core ℝ (TangentSpace I₄ x) := C
  let _ : NormedAddCommGroup (TangentSpace I₄ x) := C.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (TangentSpace I₄ x) :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (TangentSpace I₄ x))
  have htunit : inner ℝ t t = 1 := by
    change obsForm t t = 1; norm_num [obsForm, ht]
  let s : Set (Fin 4) := {0}
  let v_fam : Fin 4 → TangentSpace I₄ x := fun _ => t
  have hs : Orthonormal ℝ (s.domRestrict v_fam) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.property.trans j.property.symm)
    simpa [hij, v_fam] using htunit
  let e_lin : Vec4 ≃ₗ[ℝ] TangentSpace I₄ x :=
    { toFun := fun u => u
      invFun := fun u => u
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hd : Module.finrank ℝ (TangentSpace I₄ x) = Fintype.card (Fin 4) := by
    rw [← e_lin.finrank_eq]; simp [Vec4]
  obtain ⟨B, hB⟩ := hs.exists_orthonormalBasis_extension_of_card_eq hd
  let b := B.toBasis
  have hb0 : b 0 = t := hB 0 (by simp [s])
  have hh : ∀ i j : Fin 4, obsForm (b i) (b j) = if i = j then 1 else 0 :=
    fun i j => (orthonormal_iff_ite.mp B.orthonormal) i j
  have htb : ∀ i : Fin 4, g_ext.form x t (b i) = if i = 0 then -1 else 0 := by
    intro i
    have he := hh 0 i
    rw [hb0] at he
    have hf : obsForm t (b i) = -g_ext.form x t (b i) := by
      dsimp [obsForm]; rw [ht]; ring
    rw [hf] at he
    by_cases hi : i = 0
    · simp [hi, hb0, ht]
    · simpa [Ne.symm hi, hi] using he
  refine ⟨b, hb0, fun i j => ?_⟩
  by_cases hi : i = 0
  · subst hi; rw [hb0]
    fin_cases j <;> simp [htb, minkowskiMat4]
  · by_cases hj : j = 0
    · subst hj; rw [hb0, g_ext.symmetric x (b i) t]
      fin_cases i <;> simp at hi <;> simp [htb, minkowskiMat4]
    · have he := hh i j
      dsimp [obsForm] at he
      rw [htb i, htb j] at he
      fin_cases i <;> fin_cases j <;> simp at hi hj he ⊢ <;>
        simpa [minkowskiMat4] using he

lemma cMetricInChart4_continuousOn
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext)
    (c : OpenPartialHomeomorph M_ext Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (i j : Fin 4) :
    ContinuousOn (fun y => cMetricInChart4 g_ext c y i j) c.target := by
  intro y hy
  have hp : c.symm y ∈ c.source := c.map_target hy
  have hform : ContMDiffAt I₄ ((𝓘(ℝ, Vec4)).prod 𝓘(ℝ, Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)) 0
      (fun q => TotalSpace.mk' (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) q (g_ext.form q)) (c.symm y) :=
    (contMDiff_zero_iff.mpr g_ext.continuous_form).contMDiffAt
  have hfi : ContMDiffAt I₄ (𝓘(ℝ, Vec4)).tangent 0
      (fun q => TotalSpace.mk' Vec4 q (AtlasChart.field c (basisVec4 i) q)) (c.symm y) :=
    (AtlasChart.field_smooth c hc (basisVec4 i) hp).of_le zero_le
  have hfj : ContMDiffAt I₄ (𝓘(ℝ, Vec4)).tangent 0
      (fun q => TotalSpace.mk' Vec4 q (AtlasChart.field c (basisVec4 j) q)) (c.symm y) :=
    (AtlasChart.field_smooth c hc (basisVec4 j) hp).of_le zero_le
  have hpair : ContMDiffAt I₄ ((𝓘(ℝ, Vec4)).prod 𝓘(ℝ, ℝ)) 0
      (fun q => TotalSpace.mk' ℝ (E := Bundle.Trivial M_ext ℝ) q
        (g_ext.form q (AtlasChart.field c (basisVec4 i) q)
          (AtlasChart.field c (basisVec4 j) q))) (c.symm y) :=
    hform.clm_bundle_apply₂ hfi hfj
  have hsec : ContMDiffAt I₄ 𝓘(ℝ, ℝ) 0
      (fun q => g_ext.form q (AtlasChart.field c (basisVec4 i) q)
        (AtlasChart.field c (basisVec4 j) q)) (c.symm y) :=
    (Bundle.contMDiffAt_section (c.symm y)).mp hpair
  have hsymm : ContMDiffAt I₄ I₄ 0 c.symm y :=
    (contMDiffAt_symm_of_mem_maximalAtlas hc hy).of_le zero_le
  exact (hsec.comp y hsymm).continuousAt.continuousWithinAt

lemma continuousLinearEquiv_of_injective_vec4 (L : Vec4 →L[ℝ] Vec4)
    (hinj : Function.Injective L) :
    ∃ e : Vec4 ≃L[ℝ] Vec4, (e : Vec4 →L[ℝ] Vec4) = L := by
  have hbij : Function.Bijective L.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : Vec4 ≃L[ℝ] Vec4 := (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨e, by ext v; rfl⟩

def pullbackChartInvFun4
    {M : Type*} {M_ext : Type*} [TopologicalSpace M_ext] (ι : M → M_ext)
    (c : OpenPartialHomeomorph M_ext Vec4) (x_def : M) (y : Vec4) : M :=
  if h : ∃ x : M, ι x = c.symm y then Classical.choose h else x_def

lemma contMDiffAt_pullbackChartInvFun4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    (c : OpenPartialHomeomorph M_ext Vec4)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (x_def : M) {y₀ : Vec4}
    (hy₀ : y₀ ∈ c.target ∩ (c.symm ⁻¹' Set.range ι)) :
    ContMDiffAt I₄ I₄ ∞ (pullbackChartInvFun4 ι c x_def) y₀ := by
  have hex₀ : ∃ x : M, ι x = c.symm y₀ := hy₀.2
  let x₀ : M := Classical.choose hex₀
  have hx₀_eq : ι x₀ = c.symm y₀ := Classical.choose_spec hex₀
  have hx₀_src : ι x₀ ∈ c.source := hx₀_eq ▸ c.map_target hy₀.1
  have hy₀_eq : c (ι x₀) = y₀ := by rw [hx₀_eq, c.right_inv hy₀.1]
  let d₀ := chartAt Vec4 x₀
  have hd₀ : d₀ ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀_d : x₀ ∈ d₀.source := mem_chart_source Vec4 x₀
  let z₀ : Vec4 := d₀ x₀
  have hz₀_t : z₀ ∈ d₀.target := d₀.map_source hx₀_d
  let Φ : Vec4 → Vec4 := fun z => c (ι (d₀.symm z))
  have hd₀_symm_z₀ : d₀.symm z₀ = x₀ := d₀.left_inv hx₀_d
  have hΦ_z₀ : Φ z₀ = y₀ := by simp [Φ, hd₀_symm_z₀, hy₀_eq]
  have hΦ_smooth_m : ContMDiffAt I₄ I₄ ∞ Φ z₀ := by
    have h1 : ContMDiffAt I₄ I₄ ∞ d₀.symm z₀ :=
      contMDiffAt_symm_of_mem_maximalAtlas hd₀ hz₀_t
    have h2 : ContMDiffAt I₄ I₄ ∞ ι (d₀.symm z₀) :=
      hd₀_symm_z₀ ▸ h_ext.smooth_emb.contMDiffAt
    have h3 : ContMDiffAt I₄ I₄ ∞ c (ι (d₀.symm z₀)) :=
      contMDiffAt_of_mem_maximalAtlas hc (by rw [hd₀_symm_z₀]; exact hx₀_src)
    exact h3.comp z₀ (h2.comp z₀ h1)
  have hΦ_smooth : ContDiffAt ℝ ∞ Φ z₀ := hΦ_smooth_m.contDiffAt
  have hinj_Φ : Function.Injective (fderiv ℝ Φ z₀) := by
    let x₁ : M := d₀.symm z₀
    have hx₁_d : x₁ ∈ d₀.source := d₀.map_target hz₀_t
    have hx₁_src : ι x₁ ∈ c.source := by dsimp [x₁]; rw [hd₀_symm_z₀]; exact hx₀_src
    have h1 : MDifferentiableAt I₄ I₄ d₀.symm z₀ :=
      (contMDiffAt_symm_of_mem_maximalAtlas hd₀ hz₀_t).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I₄ I₄ ι x₁ :=
      h_ext.smooth_emb.contMDiffAt.mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt I₄ I₄ c (ι x₁) :=
      (contMDiffAt_of_mem_maximalAtlas hc hx₁_src).mdifferentiableAt (by simp)
    have hmf_eq : mfderiv I₄ I₄ Φ z₀ =
        (mfderiv I₄ I₄ c (ι x₁)).comp
          ((mfderiv I₄ I₄ ι x₁).comp (mfderiv I₄ I₄ d₀.symm z₀)) := by
      have hcomp1 : MDifferentiableAt I₄ I₄ (fun z => ι (d₀.symm z)) z₀ := h2.comp z₀ h1
      have hcomp2 : mfderiv I₄ I₄ (fun z => ι (d₀.symm z)) z₀ =
          (mfderiv I₄ I₄ ι x₁).comp (mfderiv I₄ I₄ d₀.symm z₀) :=
        mfderiv_comp z₀ h2 h1
      change mfderiv I₄ I₄ (c ∘ fun z => ι (d₀.symm z)) z₀ = _
      rw [mfderiv_comp z₀ h3 hcomp1, hcomp2]
    have hinj_d : Function.Injective (mfderiv I₄ I₄ d₀.symm z₀) := by
      intro u v huv
      have hd_at : MDifferentiableAt I₄ I₄ d₀ x₁ :=
        (contMDiffAt_of_mem_maximalAtlas hd₀ hx₁_d).mdifferentiableAt (by simp)
      have hcomp : mfderiv I₄ I₄ (d₀ ∘ d₀.symm) z₀ =
          (mfderiv I₄ I₄ d₀ x₁).comp (mfderiv I₄ I₄ d₀.symm z₀) :=
        mfderiv_comp z₀ hd_at h1
      have hev : d₀ ∘ d₀.symm =ᶠ[𝓝 z₀] id := by
        filter_upwards [d₀.open_target.mem_nhds hz₀_t] with z hz
        exact d₀.right_inv hz
      have hid : mfderiv I₄ I₄ (d₀ ∘ d₀.symm) z₀ =
          ContinuousLinearMap.id ℝ (TangentSpace I₄ z₀) := by
        rw [hev.mfderiv_eq, mfderiv_id]; ext w; rfl
      have hval : (mfderiv I₄ I₄ (d₀ ∘ d₀.symm) z₀) u =
          (mfderiv I₄ I₄ (d₀ ∘ d₀.symm) z₀) v := by
        rw [hcomp]; exact congrArg (mfderiv I₄ I₄ d₀ x₁) huv
      rw [hid] at hval; exact hval
    have hinj_ι : Function.Injective (mfderiv I₄ I₄ ι x₁) := by
      intro u v huv
      have hsub : mfderiv I₄ I₄ ι x₁ (u - v) = 0 := by simp [map_sub, huv]
      have hform0 : g.form x₁ (u - v) = 0 := by
        apply ContinuousLinearMap.ext; intro w
        rw [← h_ext.isometry x₁ (u - v) w, hsub]; simp
      exact sub_eq_zero.mp (g.nondegenerate x₁ (by rw [hform0, map_zero]))
    have hinj_c : Function.Injective (mfderiv I₄ I₄ c (ι x₁)) := by
      obtain ⟨J, hJ⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hx₁_src
      intro u v huv; apply J.injective
      change J.toContinuousLinearMap u = J.toContinuousLinearMap v
      rw [hJ]; exact huv
    intro u v huv
    have hm : (mfderiv I₄ I₄ Φ z₀) u = (mfderiv I₄ I₄ Φ z₀) v := by
      rwa [mfderiv_eq_fderiv]
    rw [hmf_eq] at hm
    exact hinj_d (hinj_ι (hinj_c hm))
  obtain ⟨e_Φ, he_Φ⟩ := continuousLinearEquiv_of_injective_vec4 (fderiv ℝ Φ z₀) hinj_Φ
  have hfderiv_Φ : HasFDerivAt Φ (e_Φ : Vec4 →L[ℝ] Vec4) z₀ := by
    rw [he_Φ]; exact (hΦ_smooth.differentiableAt (by simp)).hasFDerivAt
  let R := hΦ_smooth.toOpenPartialHomeomorph Φ hfderiv_Φ (by simp)
  have hR_src : z₀ ∈ R.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hΦ_smooth hfderiv_Φ (by simp)
  have hR_t : y₀ ∈ R.target := by
    rw [← hΦ_z₀]
    exact ContDiffAt.image_mem_toOpenPartialHomeomorph_target hΦ_smooth hfderiv_Φ (by simp)
  have hR_symm_y₀ : R.symm y₀ = z₀ := by rw [← hΦ_z₀]; exact R.left_inv hR_src
  have hR_symm_smooth : ContDiffAt ℝ ∞ R.symm y₀ := by
    have hloc : ContDiffAt ℝ ∞ (hΦ_smooth.localInverse hfderiv_Φ (by simp)) (Φ z₀) :=
      hΦ_smooth.to_localInverse hfderiv_Φ (by simp)
    have heq_symm : (hΦ_smooth.localInverse hfderiv_Φ (by simp)) = R.symm := rfl
    rwa [heq_symm, hΦ_z₀] at hloc
  let U_z : Set Vec4 := R.source ∩ (d₀.target ∩ (d₀.symm ⁻¹' (ι ⁻¹' c.source)))
  have hU_z_open : IsOpen U_z :=
    R.open_source.inter
      (d₀.continuousOn_symm.isOpen_inter_preimage d₀.open_target
        (c.open_source.preimage h_ext.smooth_emb.continuous))
  have hz₀_Uz : z₀ ∈ U_z := ⟨hR_src, hz₀_t, by rw [Set.mem_preimage, hd₀_symm_z₀]; exact hx₀_src⟩
  have hnhds : R.target ∩ (R.symm ⁻¹' U_z) ∩ c.target ∈ 𝓝 y₀ :=
    Filter.inter_mem
      (Filter.inter_mem (R.open_target.mem_nhds hR_t)
        (hR_symm_smooth.continuousAt.preimage_mem_nhds
          (hU_z_open.mem_nhds (hR_symm_y₀.symm ▸ hz₀_Uz))))
      (c.open_target.mem_nhds hy₀.1)
  have hev : pullbackChartInvFun4 ι c x_def =ᶠ[𝓝 y₀] fun y => d₀.symm (R.symm y) := by
    filter_upwards [hnhds] with y ⟨⟨hyR, hyU⟩, _hyc⟩
    let x : M := d₀.symm (R.symm y)
    have hx_src : ι x ∈ c.source := hyU.2.2
    have hΦ_apply : c (ι x) = y := R.right_inv hyR
    have hι_eq : ι x = c.symm y := by rw [← hΦ_apply, c.left_inv hx_src]
    have hex : ∃ x' : M, ι x' = c.symm y := ⟨x, hι_eq⟩
    dsimp [pullbackChartInvFun4]
    simp only [hex, ↓reduceDIte]
    exact h_ext.injective ((Classical.choose_spec hex).trans hι_eq.symm)
  have hcomp_smooth : ContMDiffAt I₄ I₄ ∞ (fun y => d₀.symm (R.symm y)) y₀ :=
    (hR_symm_y₀.symm ▸ contMDiffAt_symm_of_mem_maximalAtlas hd₀ hz₀_t).comp y₀
      hR_symm_smooth.contMDiffAt
  exact hcomp_smooth.congr_of_eventuallyEq hev

/-- Maximal-atlas pullback chart `c ∘ ι` on `M` associated to an extension chart `c` on `M_ext`. -/
def pullbackChart4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    (c : OpenPartialHomeomorph M_ext Vec4)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (x_def : M) : OpenPartialHomeomorph M Vec4 where
  toFun x := c (ι x)
  invFun := pullbackChartInvFun4 ι c x_def
  source := ι ⁻¹' c.source
  target := c.target ∩ (c.symm ⁻¹' Set.range ι)
  map_source' x hx := ⟨c.map_source hx, by rw [Set.mem_preimage, c.left_inv hx]; exact ⟨x, rfl⟩⟩
  map_target' y hy := by
    have hex : ∃ x : M, ι x = c.symm y := hy.2
    dsimp [pullbackChartInvFun4]; simp only [hex, ↓reduceDIte]
    rw [Set.mem_preimage, Classical.choose_spec hex]; exact c.map_target hy.1
  left_inv' x hx := by
    have hex : ∃ x' : M, ι x' = c.symm (c (ι x)) := by rw [c.left_inv hx]; exact ⟨x, rfl⟩
    dsimp [pullbackChartInvFun4]; simp only [hex, ↓reduceDIte]
    apply h_ext.injective; rw [Classical.choose_spec hex, c.left_inv hx]
  right_inv' y hy := by
    have hex : ∃ x : M, ι x = c.symm y := hy.2
    dsimp [pullbackChartInvFun4]; simp only [hex, ↓reduceDIte]
    rw [Classical.choose_spec hex, c.right_inv hy.1]
  open_source := c.open_source.preimage h_ext.smooth_emb.continuous
  open_target := c.continuousOn_symm.isOpen_inter_preimage c.open_target
    h_ext.isOpenMap.isOpen_range
  continuousOn_toFun := c.continuousOn.comp h_ext.smooth_emb.continuous.continuousOn fun _ hx => hx
  continuousOn_invFun y hy :=
    (contMDiffAt_pullbackChartInvFun4 h_ext c hc x_def hy).continuousAt.continuousWithinAt

lemma pullbackChart4_mem_maximalAtlas
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    (c : OpenPartialHomeomorph M_ext Vec4)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (x_def : M) :
    pullbackChart4 h_ext c hc x_def ∈ IsManifold.maximalAtlas I₄ ∞ M := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro x hx
    exact ((contMDiffAt_of_mem_maximalAtlas hc hx).comp x
      h_ext.smooth_emb.contMDiffAt).contMDiffWithinAt
  · intro y hy
    exact (contMDiffAt_pullbackChartInvFun4 h_ext c hc x_def hy).contMDiffWithinAt

lemma pullbackChart4_symm_ι
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    (c : OpenPartialHomeomorph M_ext Vec4)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (x_def : M) {y : Vec4} (hy : y ∈ (pullbackChart4 h_ext c hc x_def).target) :
    ι ((pullbackChart4 h_ext c hc x_def).symm y) = c.symm y := by
  have hex : ∃ x : M, ι x = c.symm y := hy.2
  change ι (pullbackChartInvFun4 ι c x_def y) = c.symm y
  dsimp [pullbackChartInvFun4]; simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

lemma mfderiv_ι_field_pullbackChart4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    (c : OpenPartialHomeomorph M_ext Vec4)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (x_def : M) {x : M} (hx : x ∈ (pullbackChart4 h_ext c hc x_def).source) (u : Vec4) :
    mfderiv I₄ I₄ ι x (AtlasChart.field (pullbackChart4 h_ext c hc x_def) u x) =
      AtlasChart.field c u (ι x) := by
  let cp := pullbackChart4 h_ext c hc x_def
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas h_ext c hc x_def
  have hx_c : ι x ∈ c.source := hx
  obtain ⟨J, hJ⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hx_c
  apply J.injective
  have hpush_c : mfderiv I₄ I₄ c (ι x) (AtlasChart.field c u (ι x)) = u :=
    AtlasChart.push_field c hc u hx_c
  have hcomp_diff : mfderiv I₄ I₄ cp x =
      (mfderiv I₄ I₄ c (ι x)).comp (mfderiv I₄ I₄ ι x) :=
    mfderiv_comp x
      ((contMDiffAt_of_mem_maximalAtlas hc hx_c).mdifferentiableAt (by simp))
      (h_ext.smooth_emb.contMDiffAt.mdifferentiableAt (by simp))
  have hpush_cp : mfderiv I₄ I₄ cp x (AtlasChart.field cp u x) = u :=
    AtlasChart.push_field cp hcp u hx
  rw [hcomp_diff] at hpush_cp
  change J.toContinuousLinearMap _ = J.toContinuousLinearMap _
  rw [hJ]; unfold mvfderiv; simp only [ContinuousLinearMap.comp_apply]
  congr 1; rw [hpush_c]; exact hpush_cp

/-- Curve velocity decomposition in any smooth maximal-atlas chart `c`: for a differentiable curve
`α : ℝ → X` with `α s ∈ c.source`, `curveVelocity α s = ∑ μ, ((c ∘ α)' s μ) • field c e_μ (α s)`. -/
lemma curveVelocity_eq_sum_chartField
    {X : Type*} [TopologicalSpace X] [ChartedSpace Vec4 X] [IsManifold I₄ ∞ X]
    (c : OpenPartialHomeomorph X Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ X)
    {α : ℝ → X} {s : ℝ} (hα : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ α s)
    (hs : α s ∈ c.source) :
    curveVelocity (I := I₄) α s =
      ∑ μ : Fin 4, deriv (fun u => c (α u) μ) s •
        AtlasChart.field c (basisVec4 μ) (α s) := by
  have hc_md : MDifferentiableAt I₄ I₄ c (α s) :=
    (contMDiffAt_of_mem_maximalAtlas hc hs).mdifferentiableAt (by simp)
  obtain ⟨J, hJ⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hs
  apply J.injective
  change J.toContinuousLinearMap _ = J.toContinuousLinearMap _
  rw [hJ]
  unfold mvfderiv
  simp only [ContinuousLinearMap.comp_apply, map_sum, map_smul]
  have hpush : ∀ μ : Fin 4,
      mfderiv I₄ I₄ c (α s) (AtlasChart.field c (basisVec4 μ) (α s)) = basisVec4 μ :=
    fun μ => AtlasChart.push_field c hc (basisVec4 μ) hs
  simp_rw [hpush]
  have hcomp_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ (c ∘ α) s := hc_md.comp s hα
  have hcomp_diff : DifferentiableAt ℝ (c ∘ α) s := hcomp_md.differentiableAt
  have hvel : mfderiv I₄ I₄ c (α s) (curveVelocity (I := I₄) α s) = deriv (c ∘ α) s := by
    unfold curveVelocity
    rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp s hc_md hα, mfderiv_eq_fderiv]
    rfl
  rw [hvel]
  have hcoord_deriv : ∀ ν : Fin 4, deriv (fun u => c (α u) ν) s = deriv (c ∘ α) s ν := by
    intro ν
    have hproj : HasFDerivAt (fun w : Vec4 => w ν) (coordCLM4 ν) ((c ∘ α) s) :=
      (coordCLM4 ν).hasFDerivAt
    exact (hproj.comp_hasDerivAt s hcomp_diff.hasDerivAt).deriv
  simp_rw [hcoord_deriv]
  change (deriv (c ∘ α) s : Vec4) =
    ∑ μ : Fin 4, (deriv (c ∘ α) s μ) • basisVec4 μ
  ext ν
  rw [Fin.sum_univ_four]
  fin_cases ν <;> simp [basisVec4_apply]

/-! ### 3. Axis-Aligned `(1 / 500)`-Nearly-Minkowski Chart Disjoint from `K_avoid` -/

def affineVec4Chart (A : Vec4 ≃L[ℝ] Vec4) (z₀ : Vec4) :
    OpenPartialHomeomorph Vec4 Vec4 where
  toFun z := A (z - z₀)
  invFun y := A.symm y + z₀
  source := Set.univ
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := trivial
  left_inv' z _ := by simp
  right_inv' y _ := by simp
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (A.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  continuousOn_invFun := (A.symm.continuous.add continuous_const).continuousOn

/-- Global smooth shear diffeomorphism `(y₀, z) ↦ (y₀, z - ζ(y₀))` on `Vec4` for any smooth curve
`ζ : ℝ → Vec3` defined on an open interval `I_t ⊆ ℝ`. -/
def spatialShearChart4 (I_t : Set ℝ) (hI_open : IsOpen I_t) (ζ : ℝ → Vec3)
    (hζ : ContDiffOn ℝ (⊤ : ℕ∞) ζ I_t) : OpenPartialHomeomorph Vec4 Vec4 where
  toFun y := joinTimeSpatial4 (y 0) (spatialProj4 y - ζ (y 0))
  invFun w := joinTimeSpatial4 (w 0) (spatialProj4 w + ζ (w 0))
  source := {y : Vec4 | y 0 ∈ I_t}
  target := {w : Vec4 | w 0 ∈ I_t}
  map_source' y hy := hy
  map_target' w hw := hw
  left_inv' y _hy := by
    simp [sub_add_cancel, joinTimeSpatial4_spatialProj4]
  right_inv' w _hw := by
    simp [add_sub_cancel_right, joinTimeSpatial4_spatialProj4]
  open_source := hI_open.preimage contDiff_coord0_vec4.continuous
  open_target := hI_open.preimage contDiff_coord0_vec4.continuous
  continuousOn_toFun := by
    let S : Set Vec4 := {y : Vec4 | y 0 ∈ I_t}
    have hc0 : ContinuousOn (fun y : Vec4 => y 0) S := contDiff_coord0_vec4.continuous.continuousOn
    have hsp : ContinuousOn spatialProj4 S := continuous_spatialProj4.continuousOn
    have hζc : ContinuousOn (fun y : Vec4 => ζ (y 0)) S := hζ.continuousOn.comp hc0 (fun _ hy => hy)
    exact continuous_joinTimeSpatial4.comp_continuousOn (hc0.prodMk (hsp.sub hζc))
  continuousOn_invFun := by
    let S : Set Vec4 := {w : Vec4 | w 0 ∈ I_t}
    have hc0 : ContinuousOn (fun w : Vec4 => w 0) S := contDiff_coord0_vec4.continuous.continuousOn
    have hsp : ContinuousOn spatialProj4 S := continuous_spatialProj4.continuousOn
    have hζc : ContinuousOn (fun w : Vec4 => ζ (w 0)) S := hζ.continuousOn.comp hc0 (fun _ hw => hw)
    exact continuous_joinTimeSpatial4.comp_continuousOn (hc0.prodMk (hsp.add hζc))

/-- Centered `(1 / 500)`-nearly-Minkowski smooth chart `c_al ∈ maximalAtlas` around `p_ext = γ 1`
avoiding any disjoint closed set `F_avoid ⊆ M_ext` (`γ 1 ∉ F_avoid`) and straightening `γ ∘ σ_γ`
onto the exact vertical coordinate axis `y₀ ↦ joinTimeSpatial4 y₀ 0` on `[-ε₀, 0]`. -/
theorem exists_alignedNearlyMinkowskiChart4
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext)
    {γ : ℝ → M_ext} (hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ)
    (hγ_time1 : g_ext.form (γ 1) (curveVelocity (I := I₄) γ 1)
      (curveVelocity (I := I₄) γ 1) < 0)
    {F_avoid : Set M_ext} (hF_closed : IsClosed F_avoid) (hp_not_mem : γ 1 ∉ F_avoid)
    {s₀ : ℝ} (hs₀ : s₀ < 1) :
    ∃ (c_al : OpenPartialHomeomorph M_ext Vec4)
      (_hc : c_al ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
      (ε₀ R₁ : ℝ) (σ_γ : ℝ → ℝ),
      0 < ε₀ ∧
      0 < R₁ ∧
      Disjoint c_al.source F_avoid ∧
      γ 1 ∈ c_al.source ∧
      c_al (γ 1) = 0 ∧
      cylSet4 ε₀ R₁ ⊆ c_al.target ∧
      cMetricInChart4 g_ext c_al 0 = minkowskiMat4 ∧
      (∀ y ∈ cylSet4 ε₀ R₁, ∀ a b : Fin 4,
        |cMetricInChart4 g_ext c_al y a b - minkowskiMat4 a b| ≤ 1 / 500) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) σ_γ (Set.Ioo (-2 * ε₀) (2 * ε₀)) ∧
      σ_γ 0 = 1 ∧
      (∀ y₀ ∈ Set.Icc (-ε₀) ε₀, 0 < deriv σ_γ y₀) ∧
      (∀ y₀ ∈ Set.Ico (-ε₀) 0, s₀ < σ_γ y₀ ∧ σ_γ y₀ < 1) ∧
      (∀ y₀ ∈ Set.Icc (-ε₀) 0,
        γ (σ_γ y₀) ∈ c_al.source ∧ c_al (γ (σ_γ y₀)) = joinTimeSpatial4 y₀ 0) := by
  classical
  let p := γ 1
  let U_safe : Set M_ext := F_avoidᶜ
  have hU_safe_open : IsOpen U_safe := hF_closed.isOpen_compl
  have hp_safe : p ∈ U_safe := hp_not_mem
  let c₀_raw := chartAt Vec4 p
  have hc₀_raw : c₀_raw ∈ IsManifold.maximalAtlas I₄ ∞ M_ext :=
    IsManifold.chart_mem_maximalAtlas p
  let c₀ := c₀_raw.restrOpen U_safe hU_safe_open
  have hc₀ : c₀ ∈ IsManifold.maximalAtlas I₄ ∞ M_ext := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · intro q hq
      exact (contMDiffAt_of_mem_maximalAtlas hc₀_raw hq.1).contMDiffWithinAt
    · intro y hy
      exact (contMDiffAt_symm_of_mem_maximalAtlas hc₀_raw hy.1).contMDiffWithinAt
  have hp₀ : p ∈ c₀.source := ⟨mem_chart_source Vec4 p, hp_safe⟩
  let v_raw : TangentSpace I₄ p := curveVelocity (I := I₄) γ 1
  let c_vel : ℝ := Real.sqrt (-g_ext.form p v_raw v_raw)
  have hc_vel_pos : 0 < c_vel := Real.sqrt_pos.mpr (neg_pos.mpr hγ_time1)
  let t₀ : TangentSpace I₄ p := c_vel⁻¹ • v_raw
  have ht₀ : g_ext.form p t₀ t₀ = -1 := by
    dsimp [t₀]; simp only [map_smul, smul_apply, smul_eq_mul]
    have hsq : c_vel ^ 2 = -g_ext.form p v_raw v_raw :=
      Real.sq_sqrt (neg_nonneg.mpr hγ_time1.le)
    field_simp [hc_vel_pos.ne']; linarith [hsq]
  obtain ⟨b, hb0, hb_orth⟩ := exists_continuousObserverBasis4 g_ext ht₀
  obtain ⟨J₀, hJ₀⟩ := AtlasConnection.mvfderiv_chart_isInvertible c₀ hc₀ hp₀
  let b_vec : Module.Basis (Fin 4) ℝ Vec4 := b.map J₀.toLinearEquiv
  let e_std : Module.Basis (Fin 4) ℝ Vec4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let A_cle : Vec4 ≃L[ℝ] Vec4 := (b_vec.equiv e_std (Equiv.refl (Fin 4))).toContinuousLinearEquiv
  have hA_apply : ∀ i : Fin 4, A_cle (J₀ (b i)) = basisVec4 i := by
    intro i
    change (b_vec.equiv e_std (Equiv.refl (Fin 4))) (b_vec i) = basisVec4 i
    rw [Module.Basis.equiv_apply]
    exact EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  let aff := affineVec4Chart A_cle (c₀ p)
  let c₁ := c₀.trans aff
  have hc₁ : c₁ ∈ IsManifold.maximalAtlas I₄ ∞ M_ext := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · intro q hq
      have h1 : ContMDiffAt I₄ I₄ ∞ c₀ q := contMDiffAt_of_mem_maximalAtlas hc₀ hq.1
      have h2 : ContDiff ℝ ∞ (fun z : Vec4 => A_cle (z - c₀ p)) :=
        A_cle.contDiff.comp (contDiff_id.sub contDiff_const)
      exact (h2.contMDiff.contMDiffAt.comp q h1).contMDiffWithinAt
    · intro y hy
      have h2 : ContDiff ℝ ∞ (fun z : Vec4 => A_cle.symm z + c₀ p) :=
        A_cle.symm.contDiff.add contDiff_const
      have h1 : ContMDiffAt I₄ I₄ ∞ c₀.symm (aff.symm y) :=
        contMDiffAt_symm_of_mem_maximalAtlas hc₀ hy.2
      exact (h1.comp y h2.contMDiff.contMDiffAt).contMDiffWithinAt
  have hp₁ : p ∈ c₁.source := ⟨hp₀, trivial⟩
  have hc₁_zero : c₁ p = 0 := by simp [c₁, aff, affineVec4Chart]
  have hmf_c₁ : mfderiv I₄ I₄ c₁ p = (A_cle : Vec4 →L[ℝ] Vec4).comp (mfderiv I₄ I₄ c₀ p) := by
    have haff_fd : HasFDerivAt (aff : Vec4 → Vec4) (A_cle : Vec4 →L[ℝ] Vec4) (c₀ p) := by
      have hsub : HasFDerivAt (fun z : Vec4 => z - c₀ p) (ContinuousLinearMap.id ℝ Vec4) (c₀ p) := by
        simpa using (hasFDerivAt_id (c₀ p)).sub_const (c₀ p)
      have hcomp0 := A_cle.hasFDerivAt.comp (c₀ p) hsub
      rw [ContinuousLinearMap.comp_id] at hcomp0; exact hcomp0
    have haff_mf : mfderiv I₄ I₄ aff (c₀ p) = (A_cle : Vec4 →L[ℝ] Vec4) :=
      haff_fd.hasMFDerivAt.mfderiv
    have hcomp := mfderiv_comp p haff_fd.hasMFDerivAt.mdifferentiableAt
      ((contMDiffAt_of_mem_maximalAtlas hc₀ hp₀).mdifferentiableAt (by simp))
    change mfderiv I₄ I₄ (aff ∘ c₀) p = _; rwa [haff_mf] at hcomp
  have hfield_c₁ : ∀ i : Fin 4, AtlasChart.field c₁ (basisVec4 i) p = b i := by
    intro i
    obtain ⟨Jc, hJc⟩ := AtlasConnection.mvfderiv_chart_isInvertible c₁ hc₁ hp₁
    apply Jc.injective
    change Jc.toContinuousLinearMap (AtlasChart.field c₁ (basisVec4 i) p) =
      Jc.toContinuousLinearMap (b i)
    rw [hJc]; unfold mvfderiv; simp only [ContinuousLinearMap.comp_apply]; congr 1
    rw [AtlasChart.push_field c₁ hc₁ (basisVec4 i) hp₁]; symm
    change (mfderiv I₄ I₄ c₁ p) (b i) = basisVec4 i
    rw [hmf_c₁]
    change A_cle (mfderiv I₄ I₄ c₀ p (b i)) = basisVec4 i
    have hJ0_b : mfderiv I₄ I₄ c₀ p (b i) = J₀ (b i) := by
      change mvfderiv I₄ c₀ p (b i) = J₀.toContinuousLinearMap (b i); rw [hJ₀]
    rw [hJ0_b, hA_apply i]
  -- Smooth curve Y := c₁ ∘ γ near s = 1 with Y(1) = 0 and Y'(1) = c_vel • e₀
  let Y : ℝ → Vec4 := c₁ ∘ γ
  have hY_smooth : ContDiffAt ℝ (⊤ : ℕ∞) Y 1 :=
    ((contMDiffAt_of_mem_maximalAtlas hc₁ hp₁).comp 1 hγ_smooth.contMDiffAt).contDiffAt
  have hY_one : Y 1 = 0 := hc₁_zero
  have hderiv_Y : HasDerivAt Y (c_vel • basisVec4 0) 1 := by
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ γ 1 :=
      hγ_smooth.contMDiffAt.mdifferentiableAt (by simp)
    have hc_md : MDifferentiableAt I₄ I₄ c₁ p :=
      (contMDiffAt_of_mem_maximalAtlas hc₁ hp₁).mdifferentiableAt (by simp)
    have hcomp_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ Y 1 := hc_md.comp 1 hγ_md
    let one_t : TangentSpace 𝓘(ℝ, ℝ) (1 : ℝ) := (1 : ℝ)
    have hcomp_mf : mfderiv 𝓘(ℝ, ℝ) I₄ Y 1 one_t = c_vel • basisVec4 0 := by
      rw [mfderiv_comp 1 hc_md hγ_md]
      change mfderiv I₄ I₄ c₁ p v_raw = c_vel • basisVec4 0
      have hv_b0 : v_raw = c_vel • b 0 := by
        rw [hb0]; dsimp [t₀]; rw [smul_smul, mul_inv_cancel₀ hc_vel_pos.ne', one_smul]
      rw [hv_b0, map_smul, ← hfield_c₁ 0,
        AtlasChart.push_field c₁ hc₁ (basisVec4 0) hp₁]
    have hfd : HasFDerivAt Y (fderiv ℝ Y 1) 1 := hcomp_md.differentiableAt.hasFDerivAt
    convert hfd.hasDerivAt using 1
    rw [← hcomp_mf, mfderiv_eq_fderiv]; rfl
  -- 1D Inverse Function Theorem on y₀_fn(s) := Y(s) 0 at s = 1
  let y₀_fn : ℝ → ℝ := fun s => Y s 0
  have hy₀_smooth : ContDiffAt ℝ (⊤ : ℕ∞) y₀_fn 1 :=
    contDiff_coord0_vec4.contDiffAt.comp 1 hY_smooth
  have hy₀_one : y₀_fn 1 = 0 := by simp [y₀_fn, hY_one]
  have hy₀_deriv : HasDerivAt y₀_fn c_vel 1 := by
    have hproj : HasFDerivAt (fun w : Vec4 => w 0) (coordCLM4 0) (Y 1) :=
      (coordCLM4 0).hasFDerivAt
    have hc : HasDerivAt y₀_fn ((coordCLM4 0) (c_vel • basisVec4 0)) 1 :=
      hproj.comp_hasDerivAt 1 hderiv_Y
    simpa [coordCLM4_apply, basisVec4_apply] using hc
  let L_vel : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 c_vel hc_vel_pos.ne')
  have hy₀_fderiv : HasFDerivAt y₀_fn (L_vel : ℝ →L[ℝ] ℝ) 1 := by
    convert hy₀_deriv.hasFDerivAt using 1
    ext; simp [L_vel, mul_comm]
  let φ_inv := hy₀_smooth.toOpenPartialHomeomorph y₀_fn hy₀_fderiv (by simp)
  have h1_src : (1 : ℝ) ∈ φ_inv.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hy₀_smooth hy₀_fderiv (by simp)
  have h0_tgt : (0 : ℝ) ∈ φ_inv.target := by
    rw [← hy₀_one]
    exact ContDiffAt.image_mem_toOpenPartialHomeomorph_target hy₀_smooth hy₀_fderiv (by simp)
  let σ_γ : ℝ → ℝ := φ_inv.symm
  have hσ_zero : σ_γ 0 = 1 := by
    change φ_inv.symm 0 = 1; rw [← hy₀_one]; exact φ_inv.left_inv h1_src
  have hσ_smooth0 : ContDiffAt ℝ (⊤ : ℕ∞) σ_γ 0 := by
    have hloc := hy₀_smooth.to_localInverse hy₀_fderiv (by simp)
    rwa [hy₀_one] at hloc
  have hσ_diff0 : DifferentiableAt ℝ σ_γ 0 := hσ_smooth0.differentiableAt (by simp)
  have hid_ev : (fun u => y₀_fn (σ_γ u)) =ᶠ[𝓝 (0 : ℝ)] id := by
    filter_upwards [φ_inv.open_target.mem_nhds h0_tgt] with u hu
    exact φ_inv.right_inv hu
  have hσ_deriv0 : HasDerivAt σ_γ c_vel⁻¹ 0 := by
    have hy₀_at : HasDerivAt y₀_fn c_vel (σ_γ 0) := by rwa [hσ_zero]
    have hcomp0 : HasDerivAt (fun u => y₀_fn (σ_γ u)) (c_vel * deriv σ_γ 0) 0 :=
      hy₀_at.comp 0 hσ_diff0.hasDerivAt
    have h1_eq : c_vel * deriv σ_γ 0 = 1 :=
      (hcomp0.congr_of_eventuallyEq hid_ev.symm).unique (hasDerivAt_id 0)
    convert hσ_diff0.hasDerivAt using 1
    exact (eq_inv_of_mul_eq_one_right h1_eq).symm
  -- y₀_fn is C^∞ on an open ball around 1 with deriv y₀_fn > 0, so IFT at s = σ_γ u gives
  -- ContDiffAt ℝ ∞ σ_γ u and 0 < deriv σ_γ u on a neighborhood of 0
  obtain ⟨δ_s, hδ_s_pos, hδ_s_src⟩ := Metric.eventually_nhds_iff_ball.mp
    (hγ_smooth.continuous.continuousAt.eventually (c₁.open_source.mem_nhds hp₁))
  have hy₀_cdAt_ball : ∀ s ∈ Metric.ball (1 : ℝ) δ_s, ContDiffAt ℝ (⊤ : ℕ∞) y₀_fn s := by
    intro s hs
    have hc₁s : ContMDiffAt I₄ I₄ ∞ c₁ (γ s) := contMDiffAt_of_mem_maximalAtlas hc₁ (hδ_s_src s hs)
    have hYs : ContDiffAt ℝ (⊤ : ℕ∞) Y s := (hc₁s.comp s hγ_smooth.contMDiffAt).contDiffAt
    exact contDiff_coord0_vec4.contDiffAt.comp s hYs
  have hy₀_cdOn_ball : ContDiffOn ℝ (⊤ : ℕ∞) y₀_fn (Metric.ball (1 : ℝ) δ_s) :=
    fun s hs => (hy₀_cdAt_ball s hs).contDiffWithinAt
  have hdy₀_cont1 : ContinuousAt (deriv y₀_fn) 1 :=
    ((hy₀_cdOn_ball.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuousOn_deriv_of_isOpen
      Metric.isOpen_ball le_rfl).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_s_pos))
  have h_s_good : ∀ᶠ s in 𝓝 (1 : ℝ),
      s ∈ Metric.ball (1 : ℝ) δ_s ∧ s ∈ φ_inv.source ∧ 0 < deriv y₀_fn s ∧ s₀ < s ∧ γ s ∈ c₁.source := by
    have hb_mem : Metric.ball (1 : ℝ) δ_s ∈ 𝓝 (1 : ℝ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_s_pos)
    have h1_pos : 0 < deriv y₀_fn 1 := by rw [hy₀_deriv.deriv]; exact hc_vel_pos
    filter_upwards [hb_mem, φ_inv.open_source.mem_nhds h1_src,
      hdy₀_cont1.eventually (isOpen_Ioi.mem_nhds h1_pos), isOpen_Ioi.mem_nhds hs₀]
      with s hs_b hs_φ hs_d hs_s₀
    exact ⟨hs_b, hs_φ, hs_d, hs_s₀, hδ_s_src s hs_b⟩
  have hnhds_τ : ∀ᶠ u in 𝓝 (0 : ℝ),
      u ∈ φ_inv.target ∧ ContDiffAt ℝ (⊤ : ℕ∞) σ_γ u ∧
        0 < deriv σ_γ u ∧ s₀ < σ_γ u ∧ γ (σ_γ u) ∈ c₁.source := by
    have hσ_ev : ∀ᶠ u in 𝓝 (0 : ℝ),
        σ_γ u ∈ Metric.ball (1 : ℝ) δ_s ∧ σ_γ u ∈ φ_inv.source ∧
          0 < deriv y₀_fn (σ_γ u) ∧ s₀ < σ_γ u ∧ γ (σ_γ u) ∈ c₁.source := by
      have htend : Tendsto σ_γ (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
        simpa [hσ_zero] using hσ_smooth0.continuousAt.tendsto
      exact htend.eventually h_s_good
    filter_upwards [φ_inv.open_target.mem_nhds h0_tgt, hσ_ev] with u hu_tgt
      ⟨hs_b, _hs_φ, hs_d, hs_s₀, hs_c₁⟩
    let s := σ_γ u
    have hy₀_s : ContDiffAt ℝ (⊤ : ℕ∞) y₀_fn s := hy₀_cdAt_ball s hs_b
    let L_s : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (deriv y₀_fn s) hs_d.ne')
    have hy₀_ds : HasDerivAt y₀_fn (deriv y₀_fn s) s :=
      (hy₀_s.differentiableAt (by simp)).hasDerivAt
    have hy₀_fds : HasFDerivAt y₀_fn (L_s : ℝ →L[ℝ] ℝ) s := by
      convert hy₀_ds.hasFDerivAt using 1
      ext; simp [L_s, mul_comm]
    let ψ_s := hy₀_s.toOpenPartialHomeomorph y₀_fn hy₀_fds (by simp)
    have hs_ψ_src : s ∈ ψ_s.source :=
      ContDiffAt.mem_toOpenPartialHomeomorph_source hy₀_s hy₀_fds (by simp)
    have hu_eq_ys : y₀_fn s = u := φ_inv.right_inv hu_tgt
    have hu_ψ_tgt : u ∈ ψ_s.target := by
      rw [← hu_eq_ys]
      exact ContDiffAt.image_mem_toOpenPartialHomeomorph_target hy₀_s hy₀_fds (by simp)
    have hloc_cd : ContDiffAt ℝ (⊤ : ℕ∞) ψ_s.symm u := by
      have h1 := hy₀_s.to_localInverse hy₀_fds (by simp)
      rwa [hu_eq_ys] at h1
    have hev_eq : σ_γ =ᶠ[𝓝 u] ψ_s.symm := by
      have hψ_cont : ContinuousAt ψ_s.symm u := hloc_cd.continuousAt
      have hψ_at_u : ψ_s.symm u = s := by
        rw [← hu_eq_ys]; exact ψ_s.left_inv hs_ψ_src
      have hψ_in_φ : ∀ᶠ w in 𝓝 u, ψ_s.symm w ∈ φ_inv.source :=
        hψ_cont.eventually (hψ_at_u.symm ▸ (φ_inv.open_source.mem_nhds (φ_inv.map_target hu_tgt)))
      filter_upwards [φ_inv.open_target.mem_nhds hu_tgt, ψ_s.open_target.mem_nhds hu_ψ_tgt, hψ_in_φ]
        with w hw_φ hw_ψ hw_in
      have h_eq_val : φ_inv (σ_γ w) = φ_inv (ψ_s.symm w) := by
        have h1 : φ_inv (σ_γ w) = w := φ_inv.right_inv hw_φ
        have h2 : φ_inv (ψ_s.symm w) = y₀_fn (ψ_s.symm w) := rfl
        have h3 : y₀_fn (ψ_s.symm w) = w := ψ_s.right_inv hw_ψ
        rw [h1, h2, h3]
      exact φ_inv.injOn (φ_inv.map_target hw_φ) hw_in h_eq_val
    have hσ_u : ContDiffAt ℝ (⊤ : ℕ∞) σ_γ u := hloc_cd.congr_of_eventuallyEq hev_eq
    have hσ_diff_u : DifferentiableAt ℝ σ_γ u := hσ_u.differentiableAt (by simp)
    have hid_u : (y₀_fn ∘ σ_γ) =ᶠ[𝓝 u] id := by
      filter_upwards [φ_inv.open_target.mem_nhds hu_tgt] with w hw
      exact φ_inv.right_inv hw
    have hcomp_u : HasDerivAt (y₀_fn ∘ σ_γ) (deriv y₀_fn s * deriv σ_γ u) u :=
      hy₀_ds.comp u hσ_diff_u.hasDerivAt
    have h1_u : deriv y₀_fn s * deriv σ_γ u = 1 :=
      (hcomp_u.congr_of_eventuallyEq hid_u.symm).unique (hasDerivAt_id u)
    have hd_pos_u : 0 < deriv σ_γ u := by
      rw [eq_inv_of_mul_eq_one_right h1_u]; exact inv_pos.mpr hs_d
    exact ⟨hu_tgt, hσ_u, hd_pos_u, hs_s₀, hs_c₁⟩
  obtain ⟨δ_τ, hδ_τ_pos, hδ_τ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hnhds_τ
  let I_t : Set ℝ := Set.Ioo (-δ_τ) δ_τ
  have hI_t_sub_ball : I_t ⊆ Metric.ball (0 : ℝ) δ_τ := by
    intro u hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hu
  have hσ_I : ContDiffOn ℝ (⊤ : ℕ∞) σ_γ I_t :=
    fun u hu => (hδ_τ_ball u (hI_t_sub_ball hu)).2.1.contDiffWithinAt
  let ζ : ℝ → Vec3 := fun u => spatialProj4 (Y (σ_γ u))
  have hζ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) ζ I_t := by
    intro u hu
    have hu_b := hδ_τ_ball u (hI_t_sub_ball hu)
    have hγu : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ (σ_γ u) := hγ_smooth.contMDiffAt
    have hc₁u : ContMDiffAt I₄ I₄ ∞ c₁ (γ (σ_γ u)) :=
      contMDiffAt_of_mem_maximalAtlas hc₁ hu_b.2.2.2.2
    have hYu : ContDiffAt ℝ (⊤ : ℕ∞) Y (σ_γ u) := (hc₁u.comp (σ_γ u) hγu).contDiffAt
    have hσu : ContDiffAt ℝ (⊤ : ℕ∞) σ_γ u :=
      hσ_I.contDiffAt ((isOpen_Ioo).mem_nhds hu)
    exact (contDiff_spatialProj4.contDiffAt.comp u (hYu.comp u hσu)).contDiffWithinAt
  have hζ_zero : ζ 0 = 0 := by simp [ζ, hσ_zero, hY_one]
  have hζ_deriv0 : HasDerivAt ζ 0 0 := by
    have hY_σ : HasDerivAt (Y ∘ σ_γ) (c_vel⁻¹ • (c_vel • basisVec4 0)) 0 := by
      have hY1 : HasDerivAt Y (c_vel • basisVec4 0) (σ_γ 0) := by rwa [hσ_zero]
      exact hY1.scomp 0 hσ_deriv0
    have hsp : HasFDerivAt spatialProj4
        (({ toFun := spatialProj4, map_add' := fun _ _ => by ext i; rfl,
            map_smul' := fun _ _ => by ext i; rfl } : Vec4 →ₗ[ℝ] Vec3).toContinuousLinearMap)
        ((Y ∘ σ_γ) 0) :=
      (({ toFun := spatialProj4, map_add' := fun _ _ => by ext i; rfl,
          map_smul' := fun _ _ => by ext i; rfl } : Vec4 →ₗ[ℝ] Vec3).toContinuousLinearMap).hasFDerivAt
    have hc : HasDerivAt ζ
        ((({ toFun := spatialProj4, map_add' := fun _ _ => by ext i; rfl,
             map_smul' := fun _ _ => by ext i; rfl } : Vec4 →ₗ[ℝ] Vec3).toContinuousLinearMap)
          (c_vel⁻¹ • (c_vel • basisVec4 0))) 0 :=
      hsp.comp_hasDerivAt 0 hY_σ
    convert hc using 1
    ext i
    change (0 : Vec3) i = spatialProj4 (c_vel⁻¹ • (c_vel • basisVec4 0)) i
    simp [spatialProj4, basisVec4_apply]
  -- Compose c₁ with spatialShearChart4
  let sh := spatialShearChart4 I_t isOpen_Ioo ζ hζ_smooth
  let c_al := c₁.trans sh
  have hsh_smooth_to : ContDiffOn ℝ (⊤ : ℕ∞) (sh : Vec4 → Vec4) sh.source := by
    have hc0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => y 0) sh.source := contDiff_coord0_vec4.contDiffOn
    have hsp : ContDiffOn ℝ (⊤ : ℕ∞) spatialProj4 sh.source := contDiff_spatialProj4.contDiffOn
    have hζc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => ζ (y 0)) sh.source :=
      hζ_smooth.comp hc0 (fun _ hy => hy)
    exact contDiff_joinTimeSpatial4.comp_contDiffOn (hc0.prodMk (hsp.sub hζc))
  have hsh_smooth_inv : ContDiffOn ℝ (⊤ : ℕ∞) (sh.symm : Vec4 → Vec4) sh.target := by
    have hc0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 0) sh.target := contDiff_coord0_vec4.contDiffOn
    have hsp : ContDiffOn ℝ (⊤ : ℕ∞) spatialProj4 sh.target := contDiff_spatialProj4.contDiffOn
    have hζc : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => ζ (w 0)) sh.target :=
      hζ_smooth.comp hc0 (fun _ hw => hw)
    exact contDiff_joinTimeSpatial4.comp_contDiffOn (hc0.prodMk (hsp.add hζc))
  have hc_al_atlas : c_al ∈ IsManifold.maximalAtlas I₄ ∞ M_ext := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · intro q hq
      have h1 : ContMDiffAt I₄ I₄ ∞ c₁ q := contMDiffAt_of_mem_maximalAtlas hc₁ hq.1
      have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (sh : Vec4 → Vec4) (c₁ q) :=
        hsh_smooth_to.contDiffAt (sh.open_source.mem_nhds hq.2)
      exact (h2.contMDiffAt.comp q h1).contMDiffWithinAt
    · intro w hw
      have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (sh.symm : Vec4 → Vec4) w :=
        hsh_smooth_inv.contDiffAt (sh.open_target.mem_nhds hw.1)
      have h1 : ContMDiffAt I₄ I₄ ∞ c₁.symm (sh.symm w) :=
        contMDiffAt_symm_of_mem_maximalAtlas hc₁ hw.2
      exact (h1.comp w h2.contMDiffAt).contMDiffWithinAt
  have h0_I_t : (0 : ℝ) ∈ I_t := ⟨by linarith, hδ_τ_pos⟩
  have hp_al : p ∈ c_al.source := ⟨hp₁, by change (c₁ p) 0 ∈ I_t; rw [hc₁_zero]; simpa using h0_I_t⟩
  have hc_al_zero : c_al p = 0 := by
    change sh (c₁ p) = 0
    rw [hc₁_zero]
    change joinTimeSpatial4 0 (spatialProj4 0 - ζ 0) = 0
    simp [hζ_zero]
  have h0_al_tgt : (0 : Vec4) ∈ c_al.target := hc_al_zero ▸ c_al.map_source hp_al
  -- Show fderiv ℝ sh 0 = id, so AtlasChart.field c_al (basisVec4 i) p = b i
  have hfderiv_sh0 : HasFDerivAt (sh : Vec4 → Vec4) (ContinuousLinearMap.id ℝ Vec4) 0 := by
    let L_join : (ℝ × Vec3) →L[ℝ] Vec4 :=
      ({ toFun := fun q : ℝ × Vec3 => joinTimeSpatial4 q.1 q.2,
         map_add' := fun _ _ => by ext a; fin_cases a <;> rfl,
         map_smul' := fun _ _ => by ext a; fin_cases a <;> rfl } :
        (ℝ × Vec3) →ₗ[ℝ] Vec4).toContinuousLinearMap
    let L_c0 : Vec4 →L[ℝ] ℝ := coordCLM4 0
    let L_sp : Vec4 →L[ℝ] Vec3 :=
      ({ toFun := spatialProj4, map_add' := fun _ _ => by ext i; rfl,
         map_smul' := fun _ _ => by ext i; rfl } : Vec4 →ₗ[ℝ] Vec3).toContinuousLinearMap
    have hζ_fd : HasFDerivAt (fun y : Vec4 => ζ (y 0)) (0 : Vec4 →L[ℝ] Vec3) 0 := by
      have hc := hζ_deriv0.hasFDerivAt.comp (0 : Vec4) L_c0.hasFDerivAt
      change HasFDerivAt (fun y : Vec4 => ζ (y 0)) _ 0 at hc
      convert hc using 1
      ext v; simp
    have hprod_fd : HasFDerivAt (fun y : Vec4 => (y 0, spatialProj4 y - ζ (y 0)))
        (L_c0.prod (L_sp - 0)) 0 :=
      L_c0.hasFDerivAt.prodMk (L_sp.hasFDerivAt.sub hζ_fd)
    have htot : HasFDerivAt (sh : Vec4 → Vec4) (L_join.comp (L_c0.prod (L_sp - 0))) 0 :=
      L_join.hasFDerivAt.comp (0 : Vec4) hprod_fd
    convert htot using 1
    ext v a
    fin_cases a <;> simp [L_join, L_c0, L_sp, joinTimeSpatial4, spatialProj4] <;> rfl
  have hfield_al : ∀ i : Fin 4, AtlasChart.field c_al (basisVec4 i) p = b i := by
    intro i
    obtain ⟨Jc, hJc⟩ := AtlasConnection.mvfderiv_chart_isInvertible c_al hc_al_atlas hp_al
    apply Jc.injective
    change Jc.toContinuousLinearMap (AtlasChart.field c_al (basisVec4 i) p) =
      Jc.toContinuousLinearMap (b i)
    rw [hJc]; unfold mvfderiv; simp only [ContinuousLinearMap.comp_apply]; congr 1
    rw [AtlasChart.push_field c_al hc_al_atlas (basisVec4 i) hp_al]; symm
    have hcomp : mfderiv I₄ I₄ (sh ∘ c₁) p =
        (mfderiv I₄ I₄ sh (c₁ p)).comp (mfderiv I₄ I₄ c₁ p) :=
      mfderiv_comp p
        (by rw [hc₁_zero]; exact hfderiv_sh0.hasMFDerivAt.mdifferentiableAt)
        ((contMDiffAt_of_mem_maximalAtlas hc₁ hp₁).mdifferentiableAt (by simp))
    have happ := DFunLike.congr_fun hcomp (b i)
    change mfderiv I₄ I₄ c_al p (b i) = mfderiv I₄ I₄ sh (c₁ p) (mfderiv I₄ I₄ c₁ p (b i)) at happ
    rw [happ, ← hfield_c₁ i, AtlasChart.push_field c₁ hc₁ (basisVec4 i) hp₁]
    rw [hc₁_zero, hfderiv_sh0.hasMFDerivAt.mfderiv]
    rfl
  have hmetric_al0 : cMetricInChart4 g_ext c_al 0 = minkowskiMat4 := by
    ext i j
    have hsymm0 : c_al.symm 0 = p := by rw [← hc_al_zero, c_al.left_inv hp_al]
    dsimp [cMetricInChart4]
    rw [hsymm0, hfield_al i, hfield_al j]
    exact hb_orth i j
  -- Continuity of cMetricInChart4 g_ext c_al at 0 gives ball 0 R₀ ⊆ c_al.target with |g̃ - η| ≤ 1/500
  have hnhds_M : ∀ᶠ y in 𝓝 (0 : Vec4),
      y ∈ c_al.target ∧
      (∀ a b : Fin 4, |cMetricInChart4 g_ext c_al y a b - minkowskiMat4 a b| ≤ 1 / 500) := by
    refine Filter.eventually_and.mpr ⟨c_al.open_target.mem_nhds h0_al_tgt, ?_⟩
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
    have hcont : ContinuousAt (fun y => cMetricInChart4 g_ext c_al y a b) 0 :=
      (cMetricInChart4_continuousOn g_ext c_al hc_al_atlas a b).continuousAt
        (c_al.open_target.mem_nhds h0_al_tgt)
    have h0_eq : cMetricInChart4 g_ext c_al 0 a b = minkowskiMat4 a b :=
      congrFun (congrFun hmetric_al0 a) b
    have hlt : ∀ᶠ y in 𝓝 (0 : Vec4),
        dist (cMetricInChart4 g_ext c_al y a b) (cMetricInChart4 g_ext c_al 0 a b) < 1 / 500 :=
      Metric.tendsto_nhds.mp hcont (1 / 500) (by norm_num)
    filter_upwards [hlt] with y hy
    rw [h0_eq, Real.dist_eq] at hy
    exact hy.le
  obtain ⟨R₀, hR₀_pos, hR₀_ball⟩ := Metric.eventually_nhds_iff_ball.mp hnhds_M
  let ε₀ : ℝ := min (δ_τ / 4) (R₀ / 3)
  let R₁ : ℝ := R₀ / 3
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hR₁_pos : 0 < R₁ := by positivity
  have hcyl_ball : cylSet4 ε₀ R₁ ⊆ Metric.ball (0 : Vec4) R₀ := by
    refine cylSet4_subset_ball hε₀_pos hR₁_pos ?_ hR₀_pos
    have hle : ε₀ ≤ R₀ / 3 := min_le_right _ _
    dsimp [R₁]
    nlinarith [hε₀_pos, hR₀_pos, hle]
  have hdisj : Disjoint c_al.source F_avoid := by
    rw [Set.disjoint_left]
    intro q hq hqF
    exact hq.1.1.2 hqF
  have hIoo_sub : Set.Ioo (-2 * ε₀) (2 * ε₀) ⊆ I_t := by
    intro u hu
    have hle : 2 * ε₀ ≤ δ_τ / 2 := by
      have : ε₀ ≤ δ_τ / 4 := min_le_left _ _
      linarith
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hIcc_sub : Set.Icc (-ε₀) ε₀ ⊆ I_t := by
    intro u hu
    have hle : ε₀ ≤ δ_τ / 4 := min_le_left _ _
    exact ⟨by linarith [hu.1, hδ_τ_pos], by linarith [hu.2, hδ_τ_pos]⟩
  refine ⟨c_al, hc_al_atlas, ε₀, R₁, σ_γ, hε₀_pos, hR₁_pos, hdisj, hp_al, hc_al_zero,
    fun y hy => (hR₀_ball y (hcyl_ball hy)).1, hmetric_al0,
    fun y hy => (hR₀_ball y (hcyl_ball hy)).2,
    hσ_I.mono hIoo_sub, hσ_zero,
    fun y₀ hy₀ => (hδ_τ_ball y₀ (hI_t_sub_ball (hIcc_sub hy₀))).2.2.1,
    fun y₀ hy₀ => ⟨(hδ_τ_ball y₀ (hI_t_sub_ball (hIcc_sub ⟨hy₀.1, by linarith [hy₀.2, hε₀_pos]⟩))).2.2.2.1, ?_⟩,
    fun y₀ hy₀ => ?_⟩
  · have hIcc_y₀ : Set.Icc y₀ 0 ⊆ I_t := fun u hu =>
      hIcc_sub ⟨by linarith [hu.1, hy₀.1], by linarith [hu.2, hε₀_pos]⟩
    obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope σ_γ (deriv σ_γ) hy₀.2
      (hσ_I.continuousOn.mono hIcc_y₀) fun u hu =>
        ((hδ_τ_ball u (hI_t_sub_ball (hIcc_y₀ ⟨hu.1.le, hu.2.le⟩))).2.1.differentiableAt (by simp)).hasDerivAt
    have hξ_pos : 0 < deriv σ_γ ξ :=
      (hδ_τ_ball ξ (hI_t_sub_ball (hIcc_y₀ ⟨hξ_Ioo.1.le, hξ_Ioo.2.le⟩))).2.2.1
    have hden_pos : 0 < 0 - y₀ := by linarith [hy₀.2]
    rw [hσ_zero, eq_div_iff hden_pos.ne'] at hξ_eq
    have hprod_pos : 0 < deriv σ_γ ξ * (0 - y₀) := mul_pos hξ_pos hden_pos
    linarith
  · have hy₀_I : y₀ ∈ I_t := hIcc_sub ⟨hy₀.1, by linarith [hy₀.2, hε₀_pos]⟩
    have hb_y₀ := hδ_τ_ball y₀ (hI_t_sub_ball hy₀_I)
    have hright : y₀_fn (σ_γ y₀) = y₀ := φ_inv.right_inv hb_y₀.1
    have hγ_c₁ : γ (σ_γ y₀) ∈ c₁.source := hb_y₀.2.2.2.2
    have hsh_mem : (c₁ (γ (σ_γ y₀))) 0 ∈ I_t := by
      change y₀_fn (σ_γ y₀) ∈ I_t; rwa [hright]
    refine ⟨⟨hγ_c₁, hsh_mem⟩, ?_⟩
    change joinTimeSpatial4 ((Y (σ_γ y₀)) 0)
      (spatialProj4 (Y (σ_γ y₀)) - ζ ((Y (σ_γ y₀)) 0)) = joinTimeSpatial4 y₀ 0
    have h0_eq : (Y (σ_γ y₀)) 0 = y₀ := hright
    rw [h0_eq]
    dsimp [ζ]
    rw [sub_self]

/-! ### 4. Comparison-Cone Causality Estimates Under `(1 / 500)`-Nearly-Minkowski Bounds -/

lemma sum_abs_vec4_sq_le (w : Vec4) :
    (∑ a : Fin 4, |w a|) ^ 2 ≤ 4 * ((w 0) ^ 2 + ‖spatialProj4 w‖ ^ 2) := by
  rw [Fin.sum_univ_four]
  have hsp : ‖spatialProj4 w‖ ^ 2 = (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsp]
  have h0 : |w 0| ^ 2 = (w 0) ^ 2 := sq_abs (w 0)
  have h1 : |w 1| ^ 2 = (w 1) ^ 2 := sq_abs (w 1)
  have h2 : |w 2| ^ 2 = (w 2) ^ 2 := sq_abs (w 2)
  have h3 : |w 3| ^ 2 = (w 3) ^ 2 := sq_abs (w 3)
  nlinarith [sq_nonneg (|w 0| - |w 1|), sq_nonneg (|w 0| - |w 2|), sq_nonneg (|w 0| - |w 3|),
    sq_nonneg (|w 1| - |w 2|), sq_nonneg (|w 1| - |w 3|), sq_nonneg (|w 2| - |w 3|)]

lemma nearlyMinkowski_quad_perturbation_bound
    (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ a b : Fin 4, |G a b - minkowskiMat4 a b| ≤ 1 / 500) (w : Vec4) :
    |(∑ a : Fin 4, ∑ b : Fin 4, G a b * w a * w b) -
      (-(w 0) ^ 2 + ‖spatialProj4 w‖ ^ 2)| ≤
      (1 / 125 : ℝ) * ((w 0) ^ 2 + ‖spatialProj4 w‖ ^ 2) := by
  have hmink : ∑ a : Fin 4, ∑ b : Fin 4, minkowskiMat4 a b * w a * w b =
      -(w 0) ^ 2 + ‖spatialProj4 w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_four]
    simp [Fin.sum_univ_four, minkowskiMat4, Real.norm_eq_abs, sq_abs]
    ring
  rw [← hmink]
  have hdiff : (∑ a : Fin 4, ∑ b : Fin 4, G a b * w a * w b) -
      (∑ a : Fin 4, ∑ b : Fin 4, minkowskiMat4 a b * w a * w b) =
      ∑ a : Fin 4, ∑ b : Fin 4, (G a b - minkowskiMat4 a b) * (w a * w b) := by
    simp_rw [← Finset.sum_sub_distrib]; congr 1; ext a; congr 1; ext b; ring
  rw [hdiff]
  calc |∑ a : Fin 4, ∑ b : Fin 4, (G a b - minkowskiMat4 a b) * (w a * w b)|
      ≤ ∑ a : Fin 4, |∑ b : Fin 4, (G a b - minkowskiMat4 a b) * (w a * w b)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, |(G a b - minkowskiMat4 a b) * (w a * w b)| :=
        Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, (1 / 500 : ℝ) * (|w a| * |w b|) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hG a b) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (1 / 500 : ℝ) * (∑ a : Fin 4, |w a|) ^ 2 := by
        simp only [Fin.sum_univ_four]
        ring
    _ ≤ (1 / 500 : ℝ) * (4 * ((w 0) ^ 2 + ‖spatialProj4 w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_abs_vec4_sq_le w) (by norm_num)
    _ = (1 / 125 : ℝ) * ((w 0) ^ 2 + ‖spatialProj4 w‖ ^ 2) := by ring

/-- If `|G - η| ≤ 1 / 500`, any vector `w` with `0 < w 0` and `‖spatialProj4 w‖ ≤ (5 / 6) * w 0`
is strictly future `G`-timelike (`∑ G_{ab} w_a w_b < 0` and `∑ G_{0b} w_b < 0`). -/
lemma nearlyMinkowski_timelike_of_slope_le_five_sixths
    (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ a b : Fin 4, |G a b - minkowskiMat4 a b| ≤ 1 / 500)
    {w : Vec4} (hw0 : 0 < w 0) (hsl : ‖spatialProj4 w‖ ≤ (5 / 6 : ℝ) * w 0) :
    (∑ a : Fin 4, ∑ b : Fin 4, G a b * w a * w b < 0) ∧
    (∑ b : Fin 4, G 0 b * w b < 0) := by
  have hpert := (abs_le.mp (nearlyMinkowski_quad_perturbation_bound G hG w)).2
  have hsl_sq : ‖spatialProj4 w‖ ^ 2 ≤ ((5 / 6 : ℝ) * w 0) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsl 2
  constructor
  · nlinarith [hpert, hsl_sq, sq_pos_of_pos hw0]
  · rw [Fin.sum_univ_four]
    have h00 : G 0 0 ≤ -1 + 1 / 500 := by
      have := (abs_le.mp (hG 0 0)).2; rw [minkowskiMat4_zero_zero] at this; linarith
    have h01 : |G 0 1| ≤ 1 / 500 := by
      have := hG 0 1; simpa [minkowskiMat4_off_diag (by decide : (0 : Fin 4) ≠ 1)] using this
    have h02 : |G 0 2| ≤ 1 / 500 := by
      have := hG 0 2; simpa [minkowskiMat4_off_diag (by decide : (0 : Fin 4) ≠ 2)] using this
    have h03 : |G 0 3| ≤ 1 / 500 := by
      have := hG 0 3; simpa [minkowskiMat4_off_diag (by decide : (0 : Fin 4) ≠ 3)] using this
    have hw_bound : ∀ i : Fin 3, |w i.succ| ≤ ‖spatialProj4 w‖ := fun i => by
      have : (w i.succ) ^ 2 ≤ ‖spatialProj4 w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        fin_cases i <;> simp [Real.norm_eq_abs, sq_abs] <;>
          nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
      have : |w i.succ| ^ 2 ≤ ‖spatialProj4 w‖ ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg (w i.succ), norm_nonneg (spatialProj4 w)]
    have p1 : G 0 1 * w 1 ≤ (1 / 500 : ℝ) * |w 1| := by
      calc G 0 1 * w 1 ≤ |G 0 1 * w 1| := le_abs_self _
        _ = |G 0 1| * |w 1| := abs_mul _ _
        _ ≤ (1 / 500 : ℝ) * |w 1| := mul_le_mul_of_nonneg_right h01 (abs_nonneg _)
    have p2 : G 0 2 * w 2 ≤ (1 / 500 : ℝ) * |w 2| := by
      calc G 0 2 * w 2 ≤ |G 0 2 * w 2| := le_abs_self _
        _ = |G 0 2| * |w 2| := abs_mul _ _
        _ ≤ (1 / 500 : ℝ) * |w 2| := mul_le_mul_of_nonneg_right h02 (abs_nonneg _)
    have p3 : G 0 3 * w 3 ≤ (1 / 500 : ℝ) * |w 3| := by
      calc G 0 3 * w 3 ≤ |G 0 3 * w 3| := le_abs_self _
        _ = |G 0 3| * |w 3| := abs_mul _ _
        _ ≤ (1 / 500 : ℝ) * |w 3| := mul_le_mul_of_nonneg_right h03 (abs_nonneg _)
    have b1 : |w 1| ≤ ‖spatialProj4 w‖ := hw_bound 0
    have b2 : |w 2| ≤ ‖spatialProj4 w‖ := hw_bound 1
    have b3 : |w 3| ≤ ‖spatialProj4 w‖ := hw_bound 2
    change G 0 0 * w 0 + G 0 1 * w 1 + G 0 2 * w 2 + G 0 3 * w 3 < 0
    have p0 : G 0 0 * w 0 ≤ (-499 / 500 : ℝ) * w 0 := by nlinarith
    linarith

/-- If `|G - η| ≤ 1 / 500`, any `G`-causal vector `w` (`∑ G_{ab} w_a w_b ≤ 0`) satisfies
`‖spatialProj4 w‖ ≤ (6 / 5) * |w 0|`, and if `∑ G_{0b} w_b < 0` then `0 < w 0`. -/
lemma nearlyMinkowski_causal_slope_le_six_fifths
    (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ a b : Fin 4, |G a b - minkowskiMat4 a b| ≤ 1 / 500)
    {w : Vec4} (hcaus : ∑ a : Fin 4, ∑ b : Fin 4, G a b * w a * w b ≤ 0) :
    ‖spatialProj4 w‖ ≤ (6 / 5 : ℝ) * |w 0| ∧
      (∑ b : Fin 4, G 0 b * w b < 0 → 0 < w 0) := by
  have hpert := (abs_le.mp (nearlyMinkowski_quad_perturbation_bound G hG w)).1
  have hsq : ‖spatialProj4 w‖ ^ 2 ≤ ((6 / 5 : ℝ) * |w 0|) ^ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith [hpert, hcaus, sq_nonneg (w 0), sq_nonneg ‖spatialProj4 w‖]
  have hsl : ‖spatialProj4 w‖ ≤ (6 / 5 : ℝ) * |w 0| := by
    nlinarith [hsq, norm_nonneg (spatialProj4 w), abs_nonneg (w 0)]
  refine ⟨hsl, fun h0 => ?_⟩
  by_contra hw0_le
  push Not at hw0_le
  rw [Fin.sum_univ_four] at h0
  have h00 : G 0 0 ≤ -1 + 1 / 500 := by
    have := (abs_le.mp (hG 0 0)).2; rw [minkowskiMat4_zero_zero] at this; linarith
  have h01 : |G 0 1| ≤ 1 / 500 := by
    have := hG 0 1; simpa [minkowskiMat4_off_diag (by decide : (0 : Fin 4) ≠ 1)] using this
  have h02 : |G 0 2| ≤ 1 / 500 := by
    have := hG 0 2; simpa [minkowskiMat4_off_diag (by decide : (0 : Fin 4) ≠ 2)] using this
  have h03 : |G 0 3| ≤ 1 / 500 := by
    have := hG 0 3; simpa [minkowskiMat4_off_diag (by decide : (0 : Fin 4) ≠ 3)] using this
  have hw_bound : ∀ i : Fin 3, |w i.succ| ≤ ‖spatialProj4 w‖ := fun i => by
    have : (w i.succ) ^ 2 ≤ ‖spatialProj4 w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      fin_cases i <;> simp [Real.norm_eq_abs, sq_abs] <;>
        nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
    have : |w i.succ| ^ 2 ≤ ‖spatialProj4 w‖ ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (w i.succ), norm_nonneg (spatialProj4 w)]
  have p1 : -(1 / 500 : ℝ) * |w 1| ≤ G 0 1 * w 1 := by
    have : |G 0 1 * w 1| ≤ (1 / 500 : ℝ) * |w 1| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right h01 (abs_nonneg _)
    linarith [(abs_le.mp this).1]
  have p2 : -(1 / 500 : ℝ) * |w 2| ≤ G 0 2 * w 2 := by
    have : |G 0 2 * w 2| ≤ (1 / 500 : ℝ) * |w 2| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right h02 (abs_nonneg _)
    linarith [(abs_le.mp this).1]
  have p3 : -(1 / 500 : ℝ) * |w 3| ≤ G 0 3 * w 3 := by
    have : |G 0 3 * w 3| ≤ (1 / 500 : ℝ) * |w 3| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right h03 (abs_nonneg _)
    linarith [(abs_le.mp this).1]
  have habs0 : |w 0| = -w 0 := abs_of_nonpos hw0_le
  rw [habs0] at hsl
  have p0 : (-499 / 500 : ℝ) * w 0 ≤ G 0 0 * w 0 := by nlinarith [h00, hw0_le]
  have b1 : |w 1| ≤ ‖spatialProj4 w‖ := hw_bound 0
  have b2 : |w 2| ≤ ‖spatialProj4 w‖ := hw_bound 1
  have b3 : |w 3| ≤ ‖spatialProj4 w‖ := hw_bound 2
  change G 0 0 * w 0 + G 0 1 * w 1 + G 0 2 * w 2 + G 0 3 * w 3 < 0 at h0
  linarith

/-- If `|G - η| ≤ 1 / 500` and `0 ≤ ∑_{a,b} G_{ab} w_a w_b` for `w = joinTimeSpatial4 a (basisVec3 i)`
(a tangent vector `(∂_i h) ∂_0 + ∂_i` to a spacelike graph), then `|a| ≤ 2`. -/
lemma nearlyMinkowski_spacelike_graph_slope_le_two
    (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ a b : Fin 4, |G a b - minkowskiMat4 a b| ≤ 1 / 500)
    (a : ℝ) (i : Fin 3)
    (hsp : 0 ≤ ∑ μ : Fin 4, ∑ ν : Fin 4,
      G μ ν * joinTimeSpatial4 a (basisVec3 i) μ * joinTimeSpatial4 a (basisVec3 i) ν) :
    |a| ≤ 2 := by
  let w := joinTimeSpatial4 a (basisVec3 i)
  have hw0 : w 0 = a := rfl
  have hwnorm : ‖spatialProj4 w‖ ^ 2 = 1 := by
    rw [spatialProj4_joinTimeSpatial4, EuclideanSpace.norm_sq_eq]
    fin_cases i <;> simp [basisVec3]
  have hpert := (abs_le.mp (nearlyMinkowski_quad_perturbation_bound G hG w)).2
  rw [hw0, hwnorm] at hpert
  have ha_sq : a ^ 2 ≤ 4 := by nlinarith [hsp, hpert]
  have habs_sq : |a| ^ 2 ≤ 2 ^ 2 := by rw [sq_abs]; norm_num; exact ha_sq
  nlinarith [abs_nonneg a]

end TruthMines.Results.AsymptoticallyKasnerInextendibility
