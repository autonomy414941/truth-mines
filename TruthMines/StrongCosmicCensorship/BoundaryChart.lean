module

public import TruthMines.StrongCosmicCensorship.ShiftedCurvatureLp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Adapted Nearly-Minkowski Charts and First-Exit `2`-Lipschitz Boundary Graphs

Geometric collar construction at any future timelike boundary point
`p_ext ∈ futureBoundary4 g T g_ext ι` of a `C⁰` Lorentzian extension `ι : (M, g) ↪ (M_ext, g_ext)`:

1. Orthonormal `(-, +, +, +)` tangent frames for `ContinuousLorentzianMetric4`, chart continuity
   and nondegeneracy of `cMetricInChart4`, and the maximal-atlas pullback chart
   `pullbackChart4 h_ext c hc x_def ∈ IsManifold.maximalAtlas I₄ ∞ M` on
   `c.target ∩ (c.symm ⁻¹' range ι)`.
2. Centered `(1 / 500)`-nearly-Minkowski smooth chart (`exists_nearlyMinkowskiBoundaryChart4`)
   mapping `p_ext ↦ 0` and aligning the terminal curve velocity `γ'(1)` with `+∂_{y₀}`.
3. Smooth causal diamonds (`HasCompactCausalDiamonds4`), homotopy no-exit principle
   (`homotopy_stays_in_range_of_compactDiamonds4`), and the first-exit `2`-Lipschitz boundary graph
   chart (`FirstExitGraphChart4`, `exists_firstExitGraphChart4`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory Classical
open scoped Manifold ContDiff NNReal Matrix

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ### 1. Pointwise Lorentzian Algebra, Chart Continuity, and Pullback Smoothness -/

/-- For a continuous Lorentzian metric `g_ext`, any nonzero vector orthogonal to a timelike vector
is spacelike (`> 0`). -/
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
    simp [w, smul_eq_mul, horth, g_ext.symmetric x u t]
    ring
  have hpos := ha w haw hw
  rw [hww] at hpos
  have hsmall := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) ht.le
  linarith

/-- Same-cone transitivity for three `g_ext`-timelike vectors: if `⟨t, v₁⟩ < 0` and `⟨v₁, v₂⟩ < 0`
for timelike `t, v₁, v₂`, then `⟨t, v₂⟩ < 0`. -/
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
    dsimp [α]
    rw [g_ext.symmetric x v₁ t]
    exact div_pos_of_neg_of_neg htv₁ hv₁
  have hβ_pos : 0 < β := div_pos_of_neg_of_neg hv₁v₂ hv₁
  let wt : TangentSpace I₄ x := t - α • v₁
  let w₂ : TangentSpace I₄ x := v₂ - β • v₁
  have horth_t : g_ext.form x v₁ wt = 0 := by
    dsimp [wt, α]
    simp [smul_eq_mul, div_mul_cancel₀ _ hv₁.ne]
  have horth_2 : g_ext.form x v₁ w₂ = 0 := by
    dsimp [w₂, β]
    simp [smul_eq_mul, div_mul_cancel₀ _ hv₁.ne]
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
    simp [horth_t, g_ext.symmetric x wt v₁, smul_eq_mul]
    ring
  have hw2_eq : g_ext.form x v₂ v₂ = g_ext.form x w₂ w₂ + β ^ 2 * g_ext.form x v₁ v₁ := by
    have : v₂ = w₂ + β • v₁ := by simp [w₂]
    conv_lhs => rw [this]
    simp [horth_2, g_ext.symmetric x w₂ v₁, smul_eq_mul]
    ring
  have hprod_eq : g_ext.form x t v₂ = g_ext.form x wt w₂ + α * β * g_ext.form x v₁ v₁ := by
    have ht_decomp : t = wt + α • v₁ := by simp [wt]
    have hv_decomp : v₂ = w₂ + β • v₁ := by simp [w₂]
    conv_lhs => rw [ht_decomp, hv_decomp]
    simp [horth_t, horth_2, g_ext.symmetric x wt v₁, smul_eq_mul]
    ring
  have hcomb_nn : 0 ≤ g_ext.form x (wt + (-(α / β)) • w₂) (wt + (-(α / β)) • w₂) :=
    hcs_quad (-(α / β))
  have hexp : g_ext.form x (wt + (-(α / β)) • w₂) (wt + (-(α / β)) • w₂) =
      g_ext.form x wt wt - 2 * (α / β) * g_ext.form x wt w₂ +
        (α / β) ^ 2 * g_ext.form x w₂ w₂ := by
    simp [g_ext.symmetric x w₂ wt, smul_eq_mul]
    ring
  rw [hexp] at hcomb_nn
  have hβ2_pos : 0 < β ^ 2 := sq_pos_of_pos hβ_pos
  have hscaled := mul_nonneg hβ2_pos.le hcomb_nn
  have hsimp_scaled : β ^ 2 * (g_ext.form x wt wt - 2 * (α / β) * g_ext.form x wt w₂ +
      (α / β) ^ 2 * g_ext.form x w₂ w₂) =
      β ^ 2 * g_ext.form x wt wt - 2 * α * β * g_ext.form x wt w₂ +
        α ^ 2 * g_ext.form x w₂ w₂ := by
    field_simp [hβ_pos.ne']
  rw [hsimp_scaled] at hscaled
  have h1 : g_ext.form x wt wt < -α ^ 2 * g_ext.form x v₁ v₁ := by linarith [ht, hwt_eq]
  have h2 : g_ext.form x w₂ w₂ < -β ^ 2 * g_ext.form x v₁ v₁ := by linarith [hv₂, hw2_eq]
  have h1' : β ^ 2 * g_ext.form x wt wt < β ^ 2 * (-α ^ 2 * g_ext.form x v₁ v₁) :=
    mul_lt_mul_of_pos_left h1 hβ2_pos
  have h2' : α ^ 2 * g_ext.form x w₂ w₂ < α ^ 2 * (-β ^ 2 * g_ext.form x v₁ v₁) :=
    mul_lt_mul_of_pos_left h2 (sq_pos_of_pos hα_pos)
  have hαβ_pos : 0 < α * β := mul_pos hα_pos hβ_pos
  nlinarith [hscaled, h1', h2', hprod_eq, hαβ_pos]

/-- Orthonormal observer-adapted Lorentzian basis `b` (`b 0 = t`, `g_ext(b i, b j) = η_{ij}`)
at a single point `x : M_ext` for any unit timelike vector `t` (`g_ext.form x t t = -1`). -/
lemma exists_continuousObserverBasis4
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) {x : M_ext}
    {t : TangentSpace I₄ x} (ht : g_ext.form x t t = -1) :
    ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x),
      b 0 = t ∧
      ∀ i j : Fin 4, g_ext.form x (b i) (b j) = minkowskiInvMat4 i j := by
  classical
  let obsForm (v w : TangentSpace I₄ x) : ℝ :=
    g_ext.form x v w + 2 * (g_ext.form x t v * g_ext.form x t w)
  have hobs_pos : ∀ v : TangentSpace I₄ x, v ≠ 0 → 0 < obsForm v v := by
    intro v hv
    let a := g_ext.form x t v
    let w : TangentSpace I₄ x := v + a • t
    have htw : g_ext.form x t w = 0 := by simp [w, smul_eq_mul, ht, a]
    have hww : g_ext.form x w w + a ^ 2 = obsForm v v := by
      dsimp [obsForm, w, a]
      simp [smul_eq_mul, g_ext.symmetric x v t, ht]
      ring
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
        by_contra hv
        exact (hobs_pos v hv).ne' h }
  let _ : InnerProductSpace.Core ℝ (TangentSpace I₄ x) := C
  let _ : NormedAddCommGroup (TangentSpace I₄ x) := C.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (TangentSpace I₄ x) :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (TangentSpace I₄ x))
  have htunit : inner ℝ t t = 1 := by
    change obsForm t t = 1
    norm_num [obsForm, ht]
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
    rw [← e_lin.finrank_eq]
    simp [Vec4]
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
  · subst hi
    rw [hb0]
    fin_cases j <;> simp [htb, minkowskiInvMat4]
  · by_cases hj : j = 0
    · subst hj
      rw [hb0, g_ext.symmetric x (b i) t]
      fin_cases i <;> simp at hi <;> simp [htb, minkowskiInvMat4]
    · have he := hh i j
      dsimp [obsForm] at he
      rw [htb i, htb j] at he
      fin_cases i <;> fin_cases j <;> simp at hi hj he ⊢ <;>
        simpa [minkowskiInvMat4] using he

lemma cMetricInChart4_symm
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext)
    (c : OpenPartialHomeomorph M_ext Vec4) (y : Vec4) (i j : Fin 4) :
    cMetricInChart4 g_ext c y i j = cMetricInChart4 g_ext c y j i :=
  g_ext.symmetric _ _ _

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

lemma cMetricInChart4_det_ne_zero
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext)
    (c : OpenPartialHomeomorph M_ext Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    {y : Vec4} (hy : y ∈ c.target) :
    (cMetricInChart4 g_ext c y).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨w, hw_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hp : c.symm y ∈ c.source := c.map_target hy
  obtain ⟨B, hB, _⟩ := exists_chartBasis4 c hc hp
  let v : TangentSpace I₄ (c.symm y) := ∑ j : Fin 4, w j • B j
  have hv_orth : ∀ i : Fin 4, g_ext.form (c.symm y) v (B i) = 0 := by
    intro i
    rw [g_ext.symmetric (c.symm y) v (B i)]
    have hrow : (cMetricInChart4 g_ext c y *ᵥ w) i = 0 := by rw [hmul]; rfl
    dsimp [v]
    simp only [map_sum, map_smul, smul_eq_mul]
    simpa [Matrix.mulVec, dotProduct, cMetricInChart4, hB, mul_comm] using hrow
  have hv_form : g_ext.form (c.symm y) v = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    rw [← B.sum_repr u, map_sum]
    simp [map_smul, hv_orth]
  have hv0 : v = 0 := g_ext.nondegenerate (c.symm y) (by rw [hv_form, map_zero])
  have hw0 : w = 0 := by
    ext j
    have := congrArg (fun u => B.repr u j) hv0
    simpa [v, map_sum, map_smul, Finsupp.single_apply] using this
  exact hw_ne hw0

/-- Any injective continuous linear endomorphism on `Vec4` is a `ContinuousLinearEquiv`. -/
lemma continuousLinearEquiv_of_injective_vec4 (L : Vec4 →L[ℝ] Vec4)
    (hinj : Function.Injective L) :
    ∃ e : Vec4 ≃L[ℝ] Vec4, (e : Vec4 →L[ℝ] Vec4) = L := by
  have hbij : Function.Bijective L.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : Vec4 ≃L[ℝ] Vec4 := (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨e, by ext v; rfl⟩

/-- Auxiliary inverse map `y ↦ ι⁻¹(c.symm y)` on `c.target ∩ (c.symm ⁻¹' range ι)`. -/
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
        rw [hev.mfderiv_eq, mfderiv_id]
        ext w
        rfl
      have hval : (mfderiv I₄ I₄ (d₀ ∘ d₀.symm) z₀) u =
          (mfderiv I₄ I₄ (d₀ ∘ d₀.symm) z₀) v := by
        rw [hcomp]
        exact congrArg (mfderiv I₄ I₄ d₀ x₁) huv
      rw [hid] at hval
      exact hval
    have hinj_ι : Function.Injective (mfderiv I₄ I₄ ι x₁) := by
      intro u v huv
      have hsub : mfderiv I₄ I₄ ι x₁ (u - v) = 0 := by simp [map_sub, huv]
      have hform0 : g.form x₁ (u - v) = 0 := by
        apply ContinuousLinearMap.ext
        intro w
        rw [← h_ext.isometry x₁ (u - v) w, hsub]
        simp
      have huv0 : u - v = 0 := g.nondegenerate x₁ (by rw [hform0, map_zero])
      exact sub_eq_zero.mp huv0
    have hinj_c : Function.Injective (mfderiv I₄ I₄ c (ι x₁)) := by
      obtain ⟨J, hJ⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hx₁_src
      intro u v huv
      apply J.injective
      change J.toContinuousLinearMap u = J.toContinuousLinearMap v
      rw [hJ]
      exact huv
    intro u v huv
    have hm : (mfderiv I₄ I₄ Φ z₀) u = (mfderiv I₄ I₄ Φ z₀) v := by
      rwa [mfderiv_eq_fderiv]
    rw [hmf_eq] at hm
    exact hinj_d (hinj_ι (hinj_c hm))
  obtain ⟨e_Φ, he_Φ⟩ := continuousLinearEquiv_of_injective_vec4 (fderiv ℝ Φ z₀) hinj_Φ
  have hfderiv_Φ : HasFDerivAt Φ (e_Φ : Vec4 →L[ℝ] Vec4) z₀ := by
    rw [he_Φ]
    exact (hΦ_smooth.differentiableAt (by simp)).hasFDerivAt
  let R := hΦ_smooth.toOpenPartialHomeomorph Φ hfderiv_Φ (by simp)
  have hR_src : z₀ ∈ R.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hΦ_smooth hfderiv_Φ (by simp)
  have hR_t : y₀ ∈ R.target := by
    rw [← hΦ_z₀]
    exact ContDiffAt.image_mem_toOpenPartialHomeomorph_target hΦ_smooth hfderiv_Φ (by simp)
  have hR_symm_y₀ : R.symm y₀ = z₀ := by
    rw [← hΦ_z₀]
    exact R.left_inv hR_src
  have hR_symm_smooth : ContDiffAt ℝ ∞ R.symm y₀ := by
    have hloc : ContDiffAt ℝ ∞ (hΦ_smooth.localInverse hfderiv_Φ (by simp)) (Φ z₀) :=
      hΦ_smooth.to_localInverse hfderiv_Φ (by simp)
    have heq_symm : (hΦ_smooth.localInverse hfderiv_Φ (by simp)) = R.symm :=
      rfl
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
    have hΦ_apply : c (ι x) = y := by
      change Φ (R.symm y) = y
      exact R.right_inv hyR
    have hι_eq : ι x = c.symm y := by
      rw [← hΦ_apply, c.left_inv hx_src]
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
    dsimp [pullbackChartInvFun4]
    simp only [hex, ↓reduceDIte]; rw [Set.mem_preimage, Classical.choose_spec hex]
    exact c.map_target hy.1
  left_inv' x hx := by
    have hex : ∃ x' : M, ι x' = c.symm (c (ι x)) := by
      rw [c.left_inv hx]; exact ⟨x, rfl⟩
    dsimp [pullbackChartInvFun4]
    simp only [hex, ↓reduceDIte]
    apply h_ext.injective
    rw [Classical.choose_spec hex, c.left_inv hx]
  right_inv' y hy := by
    have hex : ∃ x : M, ι x = c.symm y := hy.2
    dsimp [pullbackChartInvFun4]
    simp only [hex, ↓reduceDIte]; rw [Classical.choose_spec hex, c.right_inv hy.1]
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
  dsimp [pullbackChartInvFun4]
  simp only [hex, ↓reduceDIte]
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
  rw [hJ]
  unfold mvfderiv
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  rw [hpush_c]
  exact hpush_cp

/-- On `c.target ∩ (c.symm ⁻¹' range ι)`, `cMetricInChart4 g_ext c` coincides identically with
`metricInChart4 g.toPseudoRiemannianMetric (pullbackChart4 h_ext c hc x_def)`. -/
lemma cMetricInChart4_eq_metricInChart4_pullback
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    (c : OpenPartialHomeomorph M_ext Vec4)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (x_def : M) {y : Vec4} (hy : y ∈ c.target ∩ (c.symm ⁻¹' Set.range ι)) :
    cMetricInChart4 g_ext c y =
      metricInChart4 g.toPseudoRiemannianMetric (pullbackChart4 h_ext c hc x_def) y := by
  let cp := pullbackChart4 h_ext c hc x_def
  let x : M := cp.symm y
  have hx_src : x ∈ cp.source := cp.map_target hy
  have hιx : ι x = c.symm y := pullbackChart4_symm_ι h_ext c hc x_def hy
  ext i j
  change g_ext.form (c.symm y) (AtlasChart.field c (basisVec4 i) (c.symm y))
      (AtlasChart.field c (basisVec4 j) (c.symm y)) =
    g.form x (AtlasChart.field cp (basisVec4 i) x) (AtlasChart.field cp (basisVec4 j) x)
  rw [← hιx, ← mfderiv_ι_field_pullbackChart4 h_ext c hc x_def hx_src (basisVec4 i),
    ← mfderiv_ι_field_pullbackChart4 h_ext c hc x_def hx_src (basisVec4 j),
    h_ext.isometry x]

/-- Smoothness (`C^∞`) of `cMetricInChart4 g_ext c` on any open subset of
`c.target ∩ (c.symm ⁻¹' range ι)`. -/
lemma cMetricInChart4_contDiffOn_range
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    (c : OpenPartialHomeomorph M_ext Vec4)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (x_def : M) {U : Set Vec4} (hU_open : IsOpen U)
    (hU_sub : U ⊆ c.target ∩ (c.symm ⁻¹' Set.range ι)) (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => cMetricInChart4 g_ext c y i j) U := by
  let cp := pullbackChart4 h_ext c hc x_def
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas h_ext c hc x_def
  intro y hy
  have hy_t : y ∈ cp.target := hU_sub hy
  have hsmooth : ContDiffAt ℝ ∞
      (fun z => metricInChart4 g.toPseudoRiemannianMetric cp z i j) y :=
    metricInChart4_contDiffAt g.toPseudoRiemannianMetric cp hcp i j hy_t
  have hev : (fun z => cMetricInChart4 g_ext c z i j) =ᶠ[𝓝 y]
      fun z => metricInChart4 g.toPseudoRiemannianMetric cp z i j := by
    filter_upwards [hU_open.mem_nhds hy] with z hz
    exact congrFun (congrFun (cMetricInChart4_eq_metricInChart4_pullback h_ext c hc x_def (hU_sub hz)) i) j
  exact (hsmooth.congr_of_eventuallyEq hev).contDiffWithinAt

/-! ### 2. Centered `(1 / 500)`-Nearly-Minkowski Maximal-Atlas Chart at `p_ext = γ(1)` -/

lemma minkowskiInvMat4_mul_self :
    minkowskiInvMat4 * minkowskiInvMat4 = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiInvMat4, Matrix.mul_apply, Fin.sum_univ_four]

lemma minkowskiInvMat4_inv :
    minkowskiInvMat4⁻¹ = minkowskiInvMat4 :=
  Matrix.inv_eq_right_inv minkowskiInvMat4_mul_self

/-- Smooth affine `OpenPartialHomeomorph` on `Vec4` given by `z ↦ A (z - z₀)`. -/
private def affineVec4Chart (A : Vec4 ≃L[ℝ] Vec4) (z₀ : Vec4) :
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

/-- At the terminal point `γ 1` of a smooth `g_ext`-timelike curve `γ : ℝ → M_ext`, there exists a
smooth chart `c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext` and `R₀ > 0` such that `c (γ 1) = 0`,
`ball 0 R₀ ⊆ c.target`, `cMetricInChart4 g_ext c 0 = minkowskiInvMat4`, `(c ∘ γ)'(1) = c_vel • e₀`
with `c_vel > 0`, and both `g̃` and `g̃⁻¹` stay within `1 / 500` of `minkowskiInvMat4` on
`ball 0 R₀`. -/
theorem exists_nearlyMinkowskiBoundaryChart4
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext)
    {γ : ℝ → M_ext} (hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ)
    (hγ_time1 : g_ext.form (γ 1) (curveVelocity4 γ 1) (curveVelocity4 γ 1) < 0) :
    ∃ (c : OpenPartialHomeomorph M_ext Vec4)
      (_hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
      (R₀ c_vel : ℝ),
      γ 1 ∈ c.source ∧
      c (γ 1) = 0 ∧
      0 < R₀ ∧
      0 < c_vel ∧
      Metric.ball (0 : Vec4) R₀ ⊆ c.target ∧
      cMetricInChart4 g_ext c 0 = minkowskiInvMat4 ∧
      HasDerivAt (c ∘ γ) (c_vel • basisVec4 0) 1 ∧
      (∀ y ∈ Metric.ball (0 : Vec4) R₀, ∀ a b : Fin 4,
        |cMetricInChart4 g_ext c y a b - minkowskiInvMat4 a b| ≤ 1 / 500) ∧
      (∀ y ∈ Metric.ball (0 : Vec4) R₀, ∀ a b : Fin 4,
        |(cMetricInChart4 g_ext c y)⁻¹ a b - minkowskiInvMat4 a b| ≤ 1 / 500) ∧
      (∀ y ∈ Metric.ball (0 : Vec4) R₀, (cMetricInChart4 g_ext c y).det ≠ 0) := by
  classical
  let p := γ 1
  let c₀ := chartAt Vec4 p
  have hc₀ : c₀ ∈ IsManifold.maximalAtlas I₄ ∞ M_ext := IsManifold.chart_mem_maximalAtlas p
  have hp₀ : p ∈ c₀.source := mem_chart_source Vec4 p
  let v_raw : TangentSpace I₄ p := curveVelocity4 γ 1
  let c_vel : ℝ := Real.sqrt (-g_ext.form p v_raw v_raw)
  have hc_vel_pos : 0 < c_vel := Real.sqrt_pos.mpr (neg_pos.mpr hγ_time1)
  let t₀ : TangentSpace I₄ p := c_vel⁻¹ • v_raw
  have ht₀ : g_ext.form p t₀ t₀ = -1 := by
    dsimp [t₀]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hsq : c_vel ^ 2 = -g_ext.form p v_raw v_raw :=
      Real.sq_sqrt (neg_nonneg.mpr hγ_time1.le)
    field_simp [hc_vel_pos.ne']
    linarith [hsq]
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
  let c := c₀.trans aff
  have hc_atlas : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext := by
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
  have hp_src : p ∈ c.source := ⟨hp₀, trivial⟩
  have hc_zero : c p = 0 := by simp [c, aff, affineVec4Chart]
  have h0_target : (0 : Vec4) ∈ c.target := hc_zero ▸ c.map_source hp_src
  -- Identify mfderiv I₄ I₄ c p and AtlasChart.field c (basisVec4 i) p = b i
  have hmf_c : mfderiv I₄ I₄ c p = (A_cle : Vec4 →L[ℝ] Vec4).comp (mfderiv I₄ I₄ c₀ p) := by
    have haff_fderiv : HasFDerivAt (aff : Vec4 → Vec4)
        (A_cle : Vec4 →L[ℝ] Vec4) (c₀ p) := by
      have hsub : HasFDerivAt (fun z : Vec4 => z - c₀ p)
          (ContinuousLinearMap.id ℝ Vec4) (c₀ p) := by
        simpa using (hasFDerivAt_id (c₀ p)).sub_const (c₀ p)
      have hcomp0 := A_cle.hasFDerivAt.comp (c₀ p) hsub
      rw [ContinuousLinearMap.comp_id] at hcomp0
      exact hcomp0
    have haff_mf : mfderiv I₄ I₄ aff (c₀ p) = (A_cle : Vec4 →L[ℝ] Vec4) :=
      haff_fderiv.hasMFDerivAt.mfderiv
    have hcomp := mfderiv_comp p haff_fderiv.hasMFDerivAt.mdifferentiableAt
      ((contMDiffAt_of_mem_maximalAtlas hc₀ hp₀).mdifferentiableAt (by simp))
    change mfderiv I₄ I₄ (aff ∘ c₀) p = _
    rwa [haff_mf] at hcomp
  have hfield_eq : ∀ i : Fin 4, AtlasChart.field c (basisVec4 i) p = b i := by
    intro i
    obtain ⟨Jc, hJc⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc_atlas hp_src
    apply Jc.injective
    change Jc.toContinuousLinearMap (AtlasChart.field c (basisVec4 i) p) =
      Jc.toContinuousLinearMap (b i)
    rw [hJc]
    unfold mvfderiv
    simp only [ContinuousLinearMap.comp_apply]
    congr 1
    rw [AtlasChart.push_field c hc_atlas (basisVec4 i) hp_src]
    symm
    change (mfderiv I₄ I₄ c p) (b i) = basisVec4 i
    rw [hmf_c]
    change A_cle (mfderiv I₄ I₄ c₀ p (b i)) = basisVec4 i
    have hJ0_b : mfderiv I₄ I₄ c₀ p (b i) = J₀ (b i) := by
      change mvfderiv I₄ c₀ p (b i) = J₀.toContinuousLinearMap (b i)
      rw [hJ₀]
    rw [hJ0_b, hA_apply i]
  have hmetric_zero : cMetricInChart4 g_ext c 0 = minkowskiInvMat4 := by
    ext i j
    have hsymm0 : c.symm 0 = p := by rw [← hc_zero, c.left_inv hp_src]
    dsimp [cMetricInChart4]
    rw [hsymm0, hfield_eq i, hfield_eq j]
    exact hb_orth i j
  have hinv_zero : (cMetricInChart4 g_ext c 0)⁻¹ = minkowskiInvMat4 := by
    rw [hmetric_zero, minkowskiInvMat4_inv]
  -- Terminal velocity (c ∘ γ)'(1) = c_vel • basisVec4 0
  have hderiv_γ : HasDerivAt (c ∘ γ) (c_vel • basisVec4 0) 1 := by
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ γ 1 :=
      hγ_smooth.contMDiffAt.mdifferentiableAt (by simp)
    have hc_md : MDifferentiableAt I₄ I₄ c p :=
      (contMDiffAt_of_mem_maximalAtlas hc_atlas hp_src).mdifferentiableAt (by simp)
    have hcomp_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ (c ∘ γ) 1 := hc_md.comp 1 hγ_md
    let one_t : TangentSpace 𝓘(ℝ, ℝ) (1 : ℝ) := (1 : ℝ)
    have hcomp_mf : mfderiv 𝓘(ℝ, ℝ) I₄ (c ∘ γ) 1 one_t = c_vel • basisVec4 0 := by
      rw [mfderiv_comp 1 hc_md hγ_md]
      change mfderiv I₄ I₄ c p v_raw = c_vel • basisVec4 0
      have hv_b0 : v_raw = c_vel • b 0 := by
        rw [hb0]
        dsimp [t₀]
        rw [smul_smul, mul_inv_cancel₀ hc_vel_pos.ne', one_smul]
      rw [hv_b0, map_smul, ← hfield_eq 0,
        AtlasChart.push_field c hc_atlas (basisVec4 0) hp_src]
    have hfd : HasFDerivAt (c ∘ γ) (fderiv ℝ (c ∘ γ) 1) 1 :=
      hcomp_md.differentiableAt.hasFDerivAt
    convert hfd.hasDerivAt using 1
    rw [← hcomp_mf, mfderiv_eq_fderiv]
    rfl
  -- Continuity of entries and inverse entries of cMetricInChart4 g_ext c at 0
  let M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := cMetricInChart4 g_ext c
  have hM_cont0 : ∀ a b : Fin 4, ContinuousAt (fun y => M y a b) 0 := fun a b =>
    (cMetricInChart4_continuousOn g_ext c hc_atlas a b).continuousAt
      (c.open_target.mem_nhds h0_target)
  have hM_mat_cont0 : ContinuousAt M 0 :=
    continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b => hM_cont0 a b
  have hdet0 : (M 0).det ≠ 0 := cMetricInChart4_det_ne_zero g_ext c hc_atlas h0_target
  have hdet_cont0 : ContinuousAt (fun y => (M y).det) 0 :=
    (continuous_id.matrix_det : Continuous fun A : Matrix (Fin 4) (Fin 4) ℝ => A.det).continuousAt.comp
      hM_mat_cont0
  have hadj_cont0 : ContinuousAt (fun y => (M y).adjugate) 0 :=
    (Continuous.matrix_adjugate continuous_id).continuousAt.comp hM_mat_cont0
  have hinv_cont0 : ∀ a b : Fin 4, ContinuousAt (fun y => (M y)⁻¹ a b) 0 := by
    intro a b
    have hev : (fun y => (M y)⁻¹ a b) =ᶠ[𝓝 (0 : Vec4)]
        fun y => ((M y).det)⁻¹ * (M y).adjugate a b := by
      filter_upwards [hdet_cont0.eventually_ne hdet0] with y hy
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    refine ContinuousAt.congr ?_ hev.symm
    exact (hdet_cont0.inv₀ hdet0).mul
      ((continuousAt_pi.mp ((continuousAt_pi.mp hadj_cont0) a)) b)
  -- Build open neighborhood of 0 inside c.target where |M y - η| ≤ 1/500 and |(M y)⁻¹ - η| ≤ 1/500
  have hnhds_M : ∀ᶠ y in 𝓝 (0 : Vec4),
      y ∈ c.target ∧
      (∀ a b : Fin 4, |M y a b - minkowskiInvMat4 a b| ≤ 1 / 500) ∧
      (∀ a b : Fin 4, |(M y)⁻¹ a b - minkowskiInvMat4 a b| ≤ 1 / 500) := by
    refine Filter.eventually_and.mpr ⟨c.open_target.mem_nhds h0_target, Filter.eventually_and.mpr ⟨?_, ?_⟩⟩
    · rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
      have h0_eq : M 0 a b = minkowskiInvMat4 a b := congrFun (congrFun hmetric_zero a) b
      have hlt : ∀ᶠ y in 𝓝 (0 : Vec4), dist (M y a b) (M 0 a b) < 1 / 500 :=
        Metric.tendsto_nhds.mp (hM_cont0 a b) (1 / 500) (by norm_num)
      filter_upwards [hlt] with y hy
      rw [h0_eq, Real.dist_eq] at hy
      exact hy.le
    · rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
      have h0_eq : (M 0)⁻¹ a b = minkowskiInvMat4 a b := congrFun (congrFun hinv_zero a) b
      have hlt : ∀ᶠ y in 𝓝 (0 : Vec4), dist ((M y)⁻¹ a b) ((M 0)⁻¹ a b) < 1 / 500 :=
        Metric.tendsto_nhds.mp (hinv_cont0 a b) (1 / 500) (by norm_num)
      filter_upwards [hlt] with y hy
      rw [h0_eq, Real.dist_eq] at hy
      exact hy.le
  obtain ⟨R₀, hR₀_pos, hR₀_ball⟩ := Metric.eventually_nhds_iff_ball.mp hnhds_M
  refine ⟨c, hc_atlas, R₀, c_vel, hp_src, hc_zero, hR₀_pos, hc_vel_pos,
    fun y hy => (hR₀_ball y hy).1, hmetric_zero, hderiv_γ,
    fun y hy => (hR₀_ball y hy).2.1, fun y hy => (hR₀_ball y hy).2.2,
    fun y hy => cMetricInChart4_det_ne_zero g_ext c hc_atlas (hR₀_ball y hy).1⟩

/-! ### 3. Compact Causal Diamonds and the Homotopy No-Exit Principle -/

/-- A time-oriented Lorentzian manifold `(M, g, T)` has compact smooth causal diamonds if for
every pair of points `x₀, x₁ ∈ M`, the set of points lying on smooth future-directed `g`-timelike
curves `β : ℝ → M` from `β(0) = x₀` to `β(1) = x₁` has compact closure in `M`. -/
def HasCompactCausalDiamonds4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation4 g) : Prop :=
  ∀ x₀ x₁ : M,
    IsCompact (closure {z : M | ∃ β : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β ∧
      β 0 = x₀ ∧ β 1 = x₁ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        g.form (β t) (curveVelocity4 β t) (curveVelocity4 β t) < 0 ∧
        g.form (β t) (T.vec (β t)) (curveVelocity4 β t) < 0) ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, β t = z})

/-- Smooth bump equal to `1` on `[-δ/2, 1 + δ/2]` and `0` outside `(-δ, 1 + δ)` for `δ > 0`. -/
def smoothClampBump4 (δ : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((2 / δ) * t + 2) *
    (1 - Real.smoothTransition ((2 / δ) * (t - 1) - 1))

/-- Smooth clamping map equal to `t` on `[-δ/2, 1 + δ/2]` and mapping `ℝ` into `[-δ, 1 + δ]`. -/
def smoothClampInterval4 (δ : ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) + smoothClampBump4 δ t * (t - 1 / 2)

lemma contDiff_smoothClampInterval4 (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothClampInterval4 δ) := by
  unfold smoothClampInterval4 smoothClampBump4
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (2 / δ) * t + 2) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (2 / δ) * (t - 1) - 1) :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const
  exact contDiff_const.add
    (((Real.smoothTransition.contDiff.comp h1).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp h2))).mul
      (contDiff_id.sub contDiff_const))

lemma smoothClampInterval4_eq_self {δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Set.Icc (-δ / 2) (1 + δ / 2)) :
    smoothClampInterval4 δ t = t := by
  unfold smoothClampInterval4 smoothClampBump4
  have h_left : 1 ≤ (2 / δ) * t + 2 := by
    have hmul : -1 ≤ (2 / δ) * t := by
      have h1 : (2 / δ) * (-δ / 2) ≤ (2 / δ) * t :=
        mul_le_mul_of_nonneg_left ht.1 (by positivity)
      have h2 : (2 / δ) * (-δ / 2) = -1 := by field_simp [hδ.ne']
      linarith
    linarith
  have h_right : (2 / δ) * (t - 1) - 1 ≤ 0 := by
    have hmul : (2 / δ) * (t - 1) ≤ 1 := by
      have h1 : (2 / δ) * (t - 1) ≤ (2 / δ) * (δ / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
      have h2 : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
      linarith
    linarith
  rw [Real.smoothTransition.one_of_one_le h_left,
    Real.smoothTransition.zero_of_nonpos h_right]
  ring

lemma smoothClampInterval4_mem_Icc {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    smoothClampInterval4 δ t ∈ Set.Icc (-δ) (1 + δ) := by
  unfold smoothClampInterval4 smoothClampBump4
  by_cases hle : t ≤ -δ
  · have h0 : (2 / δ) * t + 2 ≤ 0 := by
      have h1 : (2 / δ) * t ≤ (2 / δ) * (-δ) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have h2 : (2 / δ) * (-δ) = -2 := by field_simp [hδ.ne']
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h0]
    refine ⟨by linarith, by linarith⟩
  · by_cases hge : 1 + δ ≤ t
    · have h1 : 1 ≤ (2 / δ) * (t - 1) - 1 := by
        have hm1 : (2 / δ) * δ ≤ (2 / δ) * (t - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hm2 : (2 / δ) * δ = 2 := by field_simp [hδ.ne']
        linarith
      rw [Real.smoothTransition.one_of_one_le h1]
      refine ⟨by linarith, by linarith⟩
    · push Not at hle hge
      let θ : ℝ := Real.smoothTransition ((2 / δ) * t + 2) *
        (1 - Real.smoothTransition ((2 / δ) * (t - 1) - 1))
      have hθ0 : 0 ≤ θ := mul_nonneg (Real.smoothTransition.nonneg _)
        (sub_nonneg.mpr (Real.smoothTransition.le_one _))
      have hθ1 : θ ≤ 1 := by
        have ha := Real.smoothTransition.le_one ((2 / δ) * t + 2)
        have hb : 1 - Real.smoothTransition ((2 / δ) * (t - 1) - 1) ≤ 1 :=
          sub_le_self 1 (Real.smoothTransition.nonneg _)
        have hb0 : 0 ≤ 1 - Real.smoothTransition ((2 / δ) * (t - 1) - 1) :=
          sub_nonneg.mpr (Real.smoothTransition.le_one _)
        nlinarith
      change (1 / 2 : ℝ) + θ * (t - 1 / 2) ∈ Set.Icc (-δ) (1 + δ)
      have hconv : (1 / 2 : ℝ) + θ * (t - 1 / 2) = (1 - θ) * (1 / 2) + θ * t := by ring
      rw [hconv]
      refine ⟨?_, ?_⟩
      · nlinarith
      · nlinarith

/-- On a `(1 / 500)`-nearly-Minkowski region (`|M_{ab} - η_{ab}| ≤ 1 / 500`), every slope-`3/4`
future vector (`0 < v 0`, `‖spatialProj4 v‖ ≤ (3 / 4) * v 0`) is timelike (`vᵀ M v < 0`) and pairs
negatively with `+e₀` (`∑_b M_{0b} v_b < 0`), while `M_{00} < 0`. -/
lemma nearlyMinkowski_cone_timelike4
    {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ a b : Fin 4, |M a b - minkowskiInvMat4 a b| ≤ 1 / 500)
    {v : Vec4} (hv0 : 0 < v 0) (hsp : ‖spatialProj4 v‖ ≤ (3 / 4 : ℝ) * v 0) :
    M 0 0 < 0 ∧
      (∑ b : Fin 4, M 0 b * v b) < 0 ∧
      (∑ a : Fin 4, ∑ b : Fin 4, M a b * v a * v b) < 0 := by
  have hsp_sq : (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 ≤ (9 / 16 : ℝ) * (v 0) ^ 2 := by
    have h1 : ‖spatialProj4 v‖ ^ 2 ≤ ((3 / 4 : ℝ) * v 0) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (spatialProj4 v)]) hsp
    have h2 : ‖spatialProj4 v‖ ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    linarith
  have hv_abs : ∀ a : Fin 4, |v a| ≤ v 0 := by
    intro a
    fin_cases a
    · exact le_of_eq (abs_of_pos hv0)
    · have hsq : (v 1) ^ 2 ≤ (v 0) ^ 2 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_pos hv0] at habs
    · have hsq : (v 2) ^ 2 ≤ (v 0) ^ 2 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 3)]
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_pos hv0] at habs
    · have hsq : (v 3) ^ 2 ≤ (v 0) ^ 2 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_pos hv0] at habs
  have hM00 : M 0 0 < 0 := by
    have h0 := (abs_le.mp (hM 0 0)).2
    have hmink : minkowskiInvMat4 0 0 = -1 := by simp [minkowskiInvMat4]
    linarith
  have hpair : (∑ b : Fin 4, M 0 b * v b) < 0 := by
    have hsplit : (∑ b : Fin 4, M 0 b * v b) =
        -v 0 + ∑ b : Fin 4, (M 0 b - minkowskiInvMat4 0 b) * v b := by
      simp [Fin.sum_univ_four, minkowskiInvMat4]
      ring
    have herr : ∀ b : Fin 4, (M 0 b - minkowskiInvMat4 0 b) * v b ≤ (1 / 500 : ℝ) * v 0 := by
      intro b
      have h1 : (M 0 b - minkowskiInvMat4 0 b) * v b ≤
          |(M 0 b - minkowskiInvMat4 0 b) * v b| := le_abs_self _
      rw [abs_mul] at h1
      exact h1.trans (by nlinarith [hM 0 b, hv_abs b, abs_nonneg (v b)])
    have hsum_err : ∑ b : Fin 4, (M 0 b - minkowskiInvMat4 0 b) * v b ≤ (4 / 500 : ℝ) * v 0 := by
      simp only [Fin.sum_univ_four]
      linarith [herr 0, herr 1, herr 2, herr 3]
    linarith
  have hquad : (∑ a : Fin 4, ∑ b : Fin 4, M a b * v a * v b) < 0 := by
    have hsplit : (∑ a : Fin 4, ∑ b : Fin 4, M a b * v a * v b) =
        (-(v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) +
          ∑ a : Fin 4, ∑ b : Fin 4, (M a b - minkowskiInvMat4 a b) * v a * v b := by
      simp [Fin.sum_univ_four, minkowskiInvMat4]
      ring
    have herr : ∀ a b : Fin 4,
        (M a b - minkowskiInvMat4 a b) * v a * v b ≤ (1 / 500 : ℝ) * (v 0) ^ 2 := by
      intro a b
      have h1 : (M a b - minkowskiInvMat4 a b) * v a * v b ≤
          |(M a b - minkowskiInvMat4 a b) * v a * v b| := le_abs_self _
      rw [abs_mul, abs_mul] at h1
      have hprod : |v a| * |v b| ≤ (v 0) ^ 2 := by
        have := mul_le_mul (hv_abs a) (hv_abs b) (abs_nonneg _) hv0.le
        simpa [sq] using this
      exact h1.trans (by nlinarith [hM a b, hprod, mul_nonneg (abs_nonneg (v a)) (abs_nonneg (v b))])
    have hrow : ∀ a : Fin 4,
        ∑ b : Fin 4, (M a b - minkowskiInvMat4 a b) * v a * v b ≤ (4 / 500 : ℝ) * (v 0) ^ 2 := by
      intro a
      simp only [Fin.sum_univ_four]
      linarith [herr a 0, herr a 1, herr a 2, herr a 3]
    have hsum_err :
        ∑ a : Fin 4, ∑ b : Fin 4, (M a b - minkowskiInvMat4 a b) * v a * v b ≤
          (16 / 500 : ℝ) * (v 0) ^ 2 := by
      have hr0 := hrow 0
      have hr1 := hrow 1
      have hr2 := hrow 2
      have hr3 := hrow 3
      rw [Fin.sum_univ_four]
      linarith
    have hv0_sq : 0 < (v 0) ^ 2 := sq_pos_of_pos hv0
    linarith
  exact ⟨hM00, hpair, hquad⟩

/-- Linearity of `AtlasChart.field c v q` in the model vector `v ∈ Vec4`. -/
lemma atlasChart_field_eq_sum4
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (c : OpenPartialHomeomorph M_ext Vec4) (q : M_ext) (v : Vec4) :
    AtlasChart.field c v q = ∑ i : Fin 4, v i • AtlasChart.field c (basisVec4 i) q := by
  have hv : v = ∑ i : Fin 4, v i • basisVec4 i := by
    ext j
    simp [basisVec4_apply]
  conv_lhs => rw [hv]
  change (mfderiv I₄ I₄ c q).inverse (∑ i : Fin 4, v i • basisVec4 i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rfl

/-- For a smooth coordinate curve `α : ℝ → Vec4` taking values in `c.target`, `γ = c.symm ∘ α` is
globally `C^∞` and its tangent velocity `curveVelocity4 γ t` equals
`AtlasChart.field c (deriv α t) (γ t)`. -/
lemma contMDiff_and_velocity_of_chartCurve4
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (c : OpenPartialHomeomorph M_ext Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    {α : ℝ → Vec4} (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hα_mem : ∀ τ : ℝ, α τ ∈ c.target) :
    ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ (fun τ => c.symm (α τ)) ∧
      ∀ t : ℝ, curveVelocity4 (fun τ => c.symm (α τ)) t =
        AtlasChart.field c (deriv α t) (c.symm (α t)) := by
  let γ : ℝ → M_ext := fun τ => c.symm (α τ)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ := fun τ =>
    (contMDiffAt_symm_of_mem_maximalAtlas hc (hα_mem τ)).comp τ hα.contMDiff.contMDiffAt
  refine ⟨hγ, fun t => ?_⟩
  have hγt_src : γ t ∈ c.source := c.map_target (hα_mem t)
  obtain ⟨Jc, hJc⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hγt_src
  apply Jc.injective
  change Jc.toContinuousLinearMap (curveVelocity4 γ t) =
    Jc.toContinuousLinearMap (AtlasChart.field c (deriv α t) (γ t))
  rw [hJc]
  unfold mvfderiv
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  rw [AtlasChart.push_field c hc (deriv α t) hγt_src]
  have hc_md : MDifferentiableAt I₄ I₄ c (γ t) :=
    (contMDiffAt_of_mem_maximalAtlas hc hγt_src).mdifferentiableAt (by simp)
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ γ t :=
    hγ.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp t hc_md hγ_md
  have h_eq_fn : c ∘ γ = α := funext fun s => c.right_inv (hα_mem s)
  have h1 : mfderiv I₄ I₄ c (γ t) (curveVelocity4 γ t) =
      mfderiv 𝓘(ℝ, ℝ) I₄ (c ∘ γ) t (1 : ℝ) := by
    dsimp [curveVelocity4]
    rw [hcomp]
    rfl
  rw [h1, h_eq_fn, mfderiv_eq_fderiv]
  exact (hα.differentiable (by simp) t).hasFDerivAt.hasDerivAt.deriv.symm

/-- Metric pairing formulas for `AtlasChart.field c v` in terms of `cMetricInChart4 g_ext c`. -/
lemma cMetricInChart4_form_field4
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext)
    (c : OpenPartialHomeomorph M_ext Vec4) {y : Vec4} (hy : y ∈ c.target) (u v : Vec4) :
    g_ext.form (c.symm y) (AtlasChart.field c u (c.symm y))
        (AtlasChart.field c v (c.symm y)) =
      ∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext c y a b * u a * v b := by
  have _ := hy
  rw [atlasChart_field_eq_sum4 c (c.symm y) u, atlasChart_field_eq_sum4 c (c.symm y) v]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  dsimp [cMetricInChart4]
  ring

/-- **Homotopy No-Exit Principle (`homotopy_stays_in_range_of_compactDiamonds4`):**
Under `HasCompactCausalDiamonds4 g T`, let `H : ℝ → ℝ → Vec4` be a smooth coordinate homotopy in
a `(1 / 500)`-nearly-Minkowski ball `ball 0 R₀ ⊆ c.target` with fixed endpoints
`H s 0 = c (ι x₀)` and `H s 1 = c (ι x₁)`, slope-`3/4` future velocity `(0 < (H_t)_0`,
`‖(H_t)'‖ ≤ (3/4) (H_t)_0)` on `[0, 1] × [0, 1]`, base curve `H 0 ([0, 1]) ⊆ c.symm ⁻¹' range ι`,
and future orientation `g_ext(dι(T(x₀)), ∂_{y₀}) < 0` at `x₀`. Then `c.symm (H s t) ∈ range ι`
for all `s, t ∈ [0, 1]`. -/
theorem homotopy_stays_in_range_of_compactDiamonds4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    (h_diam : HasCompactCausalDiamonds4 g T)
    {c : OpenPartialHomeomorph M_ext Vec4} (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    {R₀ : ℝ} (hball_target : Metric.ball (0 : Vec4) R₀ ⊆ c.target)
    (hM_near : ∀ y ∈ Metric.ball (0 : Vec4) R₀, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - minkowskiInvMat4 a b| ≤ 1 / 500)
    {x₀ x₁ : M} (hx₀ : ι x₀ ∈ c.source) (hx₁ : ι x₁ ∈ c.source)
    (hT_x₀ : g_ext.form (ι x₀) (mfderiv I₄ I₄ ι x₀ (T.vec x₀))
      (AtlasChart.field c (basisVec4 0) (ι x₀)) < 0)
    {H : ℝ → ℝ → Vec4}
    (hH_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hH_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      H s t ∈ Metric.ball (0 : Vec4) R₀)
    (hH_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1, H s 0 = c (ι x₀))
    (hH_one : ∀ s ∈ Set.Icc (0 : ℝ) 1, H s 1 = c (ι x₁))
    (hH_base : ∀ t ∈ Set.Icc (0 : ℝ) 1, c.symm (H 0 t) ∈ Set.range ι)
    (hH_cone : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < (deriv (H s) t) 0 ∧
        ‖spatialProj4 (deriv (H s) t)‖ ≤ (3 / 4 : ℝ) * (deriv (H s) t) 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, c.symm (H s t) ∈ Set.range ι := by
  let cp := pullbackChart4 h_ext c hc x₀
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas h_ext c hc x₀
  have hH_cont : Continuous (Function.uncurry H) := hH_smooth.continuous
  have hH_s_smooth : ∀ s : ℝ, ContDiff ℝ (⊤ : ℕ∞) (H s) := fun s =>
    hH_smooth.comp (contDiff_const.prodMk contDiff_id)
  -- Let K_diam be the compact closure of the smooth future-directed causal diamond from x₀ to x₁
  let D_raw : Set M := {z : M | ∃ β : ℝ → M,
    ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β ∧
    β 0 = x₀ ∧ β 1 = x₁ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      g.form (β t) (curveVelocity4 β t) (curveVelocity4 β t) < 0 ∧
      g.form (β t) (T.vec (β t)) (curveVelocity4 β t) < 0) ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, β t = z}
  let K_diam : Set M := closure D_raw
  have hK_comp : IsCompact (ι '' K_diam) :=
    (h_diam x₀ x₁).image h_ext.smooth_emb.continuous
  have hK_closed : IsClosed (ι '' K_diam) := hK_comp.isClosed
  -- Define S_good ⊆ [0, 1]
  let S_good : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 |
    ∀ t ∈ Set.Icc (0 : ℝ) 1, c.symm (H s t) ∈ Set.range ι}
  -- Key lifting lemma: any s ∈ S_good lifts H s on [0, 1] into D_raw ⊆ K_diam
  have h_lift_mem_K : ∀ s ∈ S_good, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c.symm (H s t) ∈ ι '' K_diam := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := hs.1
    -- H s ([0, 1]) ⊆ ball 0 R₀ ∩ cp.target, which is open
    let U_t : Set ℝ := (H s) ⁻¹' (Metric.ball (0 : Vec4) R₀ ∩ cp.target)
    have hU_open : IsOpen U_t :=
      (Metric.isOpen_ball.inter cp.open_target).preimage (hH_s_smooth s).continuous
    have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ U_t := fun t ht =>
      ⟨hH_ball s hs_Icc t ht, hball_target (hH_ball s hs_Icc t ht), hs.2 t ht⟩
    -- Obtain δ > 0 such that [-δ, 1 + δ] ⊆ U_t via compact-closed separation or Metric.thickening
    obtain ⟨ε, hε_pos, hε_sub⟩ := isCompact_Icc.exists_thickening_subset_open hU_open hIcc_sub
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε_pos
    have hIcc_δ : Set.Icc (-δ) (1 + δ) ⊆ U_t := by
      intro τ hτ
      apply hε_sub
      rw [Metric.mem_thickening_iff]
      by_cases h0 : τ < 0
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [Real.dist_eq]
        rw [abs_of_neg (by linarith)]
        dsimp [δ] at hτ
        linarith [hτ.1]
      · by_cases h1 : 1 < τ
        · refine ⟨1, ⟨ zero_le_one, le_rfl⟩, ?_⟩
          rw [Real.dist_eq]
          rw [abs_of_pos (by linarith)]
          dsimp [δ] at hτ
          linarith [hτ.2]
        · refine ⟨τ, ⟨by linarith, by linarith⟩, ?_⟩
          simpa using hε_pos
    -- Define clamped smooth curve α(τ) = H s (smoothClampInterval4 δ τ) ∈ ball 0 R₀ ∩ cp.target
    let ρ : ℝ → ℝ := smoothClampInterval4 δ
    let α : ℝ → Vec4 := fun τ => H s (ρ τ)
    have hα_smooth : ContDiff ℝ (⊤ : ℕ∞) α :=
      (hH_s_smooth s).comp (contDiff_smoothClampInterval4 δ)
    have hα_mem_U : ∀ τ : ℝ, α τ ∈ Metric.ball (0 : Vec4) R₀ ∩ cp.target := fun τ =>
      hIcc_δ (smoothClampInterval4_mem_Icc hδ_pos τ)
    have hα_cp : ∀ τ : ℝ, α τ ∈ cp.target := fun τ => (hα_mem_U τ).2
    have hα_c : ∀ τ : ℝ, α τ ∈ c.target := fun τ => hball_target (hα_mem_U τ).1
    let β : ℝ → M := fun τ => cp.symm (α τ)
    obtain ⟨hβ_smooth, hβ_vel⟩ := contMDiff_and_velocity_of_chartCurve4 cp hcp hα_smooth hα_cp
    -- On (-δ/2, 1 + δ/2), α agrees with H s
    have hα_eq_on : ∀ t ∈ Set.Icc (0 : ℝ) 1, α t = H s t ∧ deriv α t = deriv (H s) t := by
      intro t ht
      have ht_in : t ∈ Set.Icc (-δ / 2) (1 + δ / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hval : α t = H s t := by
        dsimp [α, ρ]
        rw [smoothClampInterval4_eq_self hδ_pos ht_in]
      have hev : α =ᶠ[𝓝 t] H s := by
        have hnhds : Set.Ioo (-δ / 2) (1 + δ / 2) ∈ 𝓝 t :=
          isOpen_Ioo.mem_nhds ⟨by linarith [ht.1], by linarith [ht.2]⟩
        filter_upwards [hnhds] with τ hτ
        dsimp [α, ρ]
        rw [smoothClampInterval4_eq_self hδ_pos ⟨hτ.1.le, hτ.2.le⟩]
      exact ⟨hval, hev.deriv_eq⟩
    have hβ_ι : ∀ τ : ℝ, ι (β τ) = c.symm (α τ) := fun τ =>
      pullbackChart4_symm_ι h_ext c hc x₀ (hα_cp τ)
    have hβ0 : β 0 = x₀ := by
      apply h_ext.injective
      rw [hβ_ι 0, (hα_eq_on 0 ⟨le_rfl, zero_le_one⟩).1, hH_zero s hs_Icc, c.left_inv hx₀]
    have hβ1 : β 1 = x₁ := by
      apply h_ext.injective
      rw [hβ_ι 1, (hα_eq_on 1 ⟨zero_le_one, le_rfl⟩).1, hH_one s hs_Icc, c.left_inv hx₁]
    -- Show g_ext(dι(T(β t)), ∂_{y₀}) < 0 on [0, 1] by connectedness from t = 0
    let φ : ℝ → ℝ := fun t =>
      g_ext.form (ι (β t)) (mfderiv I₄ I₄ ι (β t) (T.vec (β t)))
        (AtlasChart.field c (basisVec4 0) (ι (β t)))
    have hφ_cont : Continuous φ := by
      have hβ_cp_src : ∀ t : ℝ, β t ∈ cp.source := fun t => cp.map_target (hα_cp t)
      let v_T : ℝ → Vec4 := fun t => mvfderiv I₄ cp (β t) (T.vec (β t))
      have hvT_cont : Continuous v_T := by
        rw [continuous_iff_continuousAt]
        intro t
        let secT : ℝ → TangentBundle I₄ M := fun τ => TotalSpace.mk' Vec4 (β τ) (T.vec (β τ))
        have hsec_cont : Continuous secT := T.continuous_vec.comp hβ_smooth.continuous
        have htm_cont : ContinuousAt (tangentMap I₄ I₄ cp) (secT t) :=
          ((contMDiffAt_of_mem_maximalAtlas hcp (hβ_cp_src t)).contMDiffAt_tangentMap
            (m := 0) (by simp)).continuousAt
        have hsnd_cont : Continuous (fun z : TangentBundle I₄ Vec4 => z.2) :=
          (contMDiff_snd_tangentBundle_modelSpace (n := 1) Vec4 I₄).continuous
        have hvT_eq : v_T = fun τ => (tangentMap I₄ I₄ cp (secT τ)).2 := by
          ext τ
          rfl
        rw [hvT_eq]
        exact hsnd_cont.continuousAt.comp (htm_cont.comp hsec_cont.continuousAt)
      have hφ_eq : φ = fun t =>
          ∑ a : Fin 4, cMetricInChart4 g_ext c (α t) a 0 * v_T t a := by
        ext t
        have hT_frame : T.vec (β t) = AtlasChart.field cp (v_T t) (β t) :=
          (AtlasConnection.frame_velocity cp hcp (β t) (hβ_cp_src t) (T.vec (β t))).symm
        have hpush_T : mfderiv I₄ I₄ ι (β t) (T.vec (β t)) =
            AtlasChart.field c (v_T t) (c.symm (α t)) := by
          rw [hT_frame, mfderiv_ι_field_pullbackChart4 h_ext c hc x₀ (hβ_cp_src t) (v_T t),
            hβ_ι t]
        dsimp [φ]
        rw [hpush_T]
        conv_lhs => rw [hβ_ι t]
        rw [cMetricInChart4_form_field4 g_ext c (hα_c t) (v_T t) (basisVec4 0)]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [basisVec4_apply]
      rw [hφ_eq]
      refine continuous_finsetSum Finset.univ fun a _ => ?_
      have hM_a0 : Continuous (fun t : ℝ => cMetricInChart4 g_ext c (α t) a 0) := by
        rw [continuous_iff_continuousAt]
        intro t
        exact ((cMetricInChart4_continuousOn g_ext c hc a 0).continuousAt
          (c.open_target.mem_nhds (hα_c t))).comp hα_smooth.continuous.continuousAt
      exact hM_a0.mul ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) a).comp hvT_cont)
    have hφ0 : φ 0 < 0 := by
      dsimp [φ]
      rwa [hβ0]
    have hφ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≠ 0 := by
      intro t _ hzero
      have hT_time : g_ext.form (ι (β t)) (mfderiv I₄ I₄ ι (β t) (T.vec (β t)))
          (mfderiv I₄ I₄ ι (β t) (T.vec (β t))) < 0 := by
        rw [h_ext.isometry]
        exact T.timelike (β t)
      have he0_time : g_ext.form (ι (β t)) (AtlasChart.field c (basisVec4 0) (ι (β t)))
          (AtlasChart.field c (basisVec4 0) (ι (β t))) < 0 := by
        rw [hβ_ι t, cMetricInChart4_form_field4 g_ext c (hα_c t) (basisVec4 0) (basisVec4 0)]
        have hM00 : cMetricInChart4 g_ext c (α t) 0 0 < 0 := by
          have h0 := (abs_le.mp (hM_near (α t) (hα_mem_U t).1 0 0)).2
          have hmink : minkowskiInvMat4 0 0 = -1 := by simp [minkowskiInvMat4]
          linarith
        simpa [Fin.sum_univ_four, basisVec4_apply] using hM00
      have he0_ne : AtlasChart.field c (basisVec4 0) (ι (β t)) ≠ 0 := by
        intro hz
        simp [hz] at he0_time
      have hpos := continuousMetric_positive_perpendicular g_ext hT_time he0_ne hzero
      linarith
    have hφ_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t < 0 := by
      intro t ht
      by_contra hnot_neg
      push Not at hnot_neg
      have hpos : 0 < φ t := lt_of_le_of_ne hnot_neg (hφ_ne t ht).symm
      have hmem0 : (0 : ℝ) ∈ φ '' Set.Icc (0 : ℝ) t := by
        apply isPreconnected_Icc.intermediate_value (f := φ)
          ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ (hφ_cont.continuousOn.mono
            (Set.Icc_subset_Icc_right ht.2))
        exact ⟨hφ0.le, hpos.le⟩
      rcases hmem0 with ⟨τ, hτ, hφτ⟩
      exact hφ_ne τ ⟨hτ.1, hτ.2.trans ht.2⟩ hφτ
    -- Verify β is g-timelike and future-directed on [0, 1]
    have hβ_causal : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        g.form (β t) (curveVelocity4 β t) (curveVelocity4 β t) < 0 ∧
        g.form (β t) (T.vec (β t)) (curveVelocity4 β t) < 0 := by
      intro t ht
      have hβ_cp_src : β t ∈ cp.source := cp.map_target (hα_cp t)
      have hpush_vel : mfderiv I₄ I₄ ι (β t) (curveVelocity4 β t) =
          AtlasChart.field c (deriv (H s) t) (ι (β t)) := by
        rw [hβ_vel t, mfderiv_ι_field_pullbackChart4 h_ext c hc x₀ hβ_cp_src (deriv α t),
          (hα_eq_on t ht).2]
      obtain ⟨hcone0, hcone_sp⟩ := hH_cone s hs_Icc t ht
      obtain ⟨hM00, hM_pair, hM_quad⟩ := nearlyMinkowski_cone_timelike4
        (hM_near (H s t) (hH_ball s hs_Icc t ht)) hcone0 hcone_sp
      have hy_c : H s t ∈ c.target := hball_target (hH_ball s hs_Icc t ht)
      have hsymm_eq : c.symm (H s t) = ι (β t) := by
        rw [hβ_ι t, (hα_eq_on t ht).1]
      have hvel_time : g_ext.form (ι (β t)) (AtlasChart.field c (deriv (H s) t) (ι (β t)))
          (AtlasChart.field c (deriv (H s) t) (ι (β t))) < 0 := by
        rw [← hsymm_eq, cMetricInChart4_form_field4 g_ext c hy_c]
        exact hM_quad
      have he0_vel : g_ext.form (ι (β t)) (AtlasChart.field c (basisVec4 0) (ι (β t)))
          (AtlasChart.field c (deriv (H s) t) (ι (β t))) < 0 := by
        rw [← hsymm_eq, cMetricInChart4_form_field4 g_ext c hy_c]
        simpa [Fin.sum_univ_four, basisVec4_apply] using hM_pair
      have he0_time : g_ext.form (ι (β t)) (AtlasChart.field c (basisVec4 0) (ι (β t)))
          (AtlasChart.field c (basisVec4 0) (ι (β t))) < 0 := by
        rw [← hsymm_eq, cMetricInChart4_form_field4 g_ext c hy_c]
        simpa [Fin.sum_univ_four, basisVec4_apply] using hM00
      have hT_time : g_ext.form (ι (β t)) (mfderiv I₄ I₄ ι (β t) (T.vec (β t)))
          (mfderiv I₄ I₄ ι (β t) (T.vec (β t))) < 0 := by
        rw [h_ext.isometry]
        exact T.timelike (β t)
      refine ⟨?_, ?_⟩
      · rw [← h_ext.isometry, hpush_vel]
        exact hvel_time
      · rw [← h_ext.isometry, hpush_vel]
        exact continuousMetric_timelike_same_cone g_ext hT_time he0_time hvel_time
          (hφ_neg t ht) he0_vel
    -- Conclude β t ∈ D_raw ⊆ K_diam for every t ∈ [0, 1]
    intro t ht
    have hmem_D : β t ∈ D_raw := ⟨β, hβ_smooth, hβ0, hβ1, hβ_causal, t, ht, rfl⟩
    have hmem_K : β t ∈ K_diam := subset_closure hmem_D
    have hsymm_eq : c.symm (H s t) = ι (β t) := by
      rw [hβ_ι t, (hα_eq_on t ht).1]
    rw [hsymm_eq]
    exact Set.mem_image_of_mem ι hmem_K
  -- S_good is closed in ℝ because S_good = ⋂ t ∈ [0, 1], {s ∈ [0, 1] | c.symm (H s t) ∈ ι '' K_diam}
  have hS_closed : IsClosed S_good := by
    have hS_alt : S_good =
        ⋂ t ∈ Set.Icc (0 : ℝ) 1,
          {s ∈ Set.Icc (0 : ℝ) 1 | c.symm (H s t) ∈ ι '' K_diam} := by
      ext s
      simp only [S_good, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hs t ht
        exact ⟨hs.1, h_lift_mem_K s hs t ht⟩
      · intro hs
        have hs0 : s ∈ Set.Icc (0 : ℝ) 1 := (hs 0 ⟨le_rfl, zero_le_one⟩).1
        refine ⟨hs0, fun t ht => ?_⟩
        rcases (hs t ht).2 with ⟨x, _, hx⟩
        exact ⟨x, hx⟩
    rw [hS_alt]
    refine isClosed_biInter fun t ht => ?_
    have hmap_cont : ContinuousOn (fun s : ℝ => c.symm (H s t)) (Set.Icc (0 : ℝ) 1) := by
      have hHs : ContinuousOn (fun s : ℝ => H s t) (Set.Icc (0 : ℝ) 1) :=
        (hH_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      exact c.continuousOn_symm.comp hHs fun s hs => hball_target (hH_ball s hs t ht)
    exact hmap_cont.preimage_isClosed_of_isClosed isClosed_Icc hK_closed
  -- S_good is relatively open in [0, 1] by generalized_tube_lemma
  have hS_open_rel : ∀ s₀ ∈ S_good, ∃ U_s : Set ℝ, IsOpen U_s ∧ s₀ ∈ U_s ∧
      U_s ∩ Set.Icc (0 : ℝ) 1 ⊆ S_good := by
    intro s₀ hs₀
    let W : Set (ℝ × ℝ) := (Function.uncurry H) ⁻¹' cp.target
    have hW_open : IsOpen W := cp.open_target.preimage hH_cont
    have h_sub_W : ({s₀} : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ W := by
      rintro ⟨s, t⟩ ⟨hs_eq, ht⟩
      dsimp at hs_eq ht
      rw [Set.mem_singleton_iff] at hs_eq
      rw [hs_eq]
      exact ⟨hball_target (hH_ball s₀ hs₀.1 t ht), hs₀.2 t ht⟩
    obtain ⟨U_s, U_t, hUs_open, _, hs₀_Us, hIcc_Ut, hprod_sub⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hW_open h_sub_W
    refine ⟨U_s, hUs_open, hs₀_Us (Set.mem_singleton s₀), ?_⟩
    intro s ⟨hsU, hsIcc⟩
    refine ⟨hsIcc, fun t ht => ?_⟩
    have hmem : (s, t) ∈ W := hprod_sub ⟨hsU, hIcc_Ut ht⟩
    exact hmem.2
  -- Connectedness of [0, 1] forces S_good = [0, 1]
  have h0_mem : (0 : ℝ) ∈ S_good := ⟨⟨le_rfl, zero_le_one⟩, hH_base⟩
  by_contra hnot_all
  push Not at hnot_all
  rcases hnot_all with ⟨s₁, hs₁_Icc, hnot_mem⟩
  have hs₁_not : s₁ ∉ S_good := fun hs => by
    rcases hnot_mem with ⟨t₁, ht₁, hnot⟩
    exact hnot (hs.2 t₁ ht₁)
  -- Take s_star = sInf (Set.Icc 0 1 \ S_good)
  let B_bad : Set ℝ := Set.Icc (0 : ℝ) 1 \ S_good
  have hB_nonempty : B_bad.Nonempty := ⟨s₁, hs₁_Icc, hs₁_not⟩
  have hB_bdd : BddBelow B_bad := ⟨0, fun s hs => hs.1.1⟩
  let s_star : ℝ := sInf B_bad
  have hs_star_Icc : s_star ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_csInf hB_nonempty fun s hs => hs.1.1,
      (csInf_le hB_bdd ⟨hs₁_Icc, hs₁_not⟩).trans hs₁_Icc.2⟩
  -- Every s ∈ [0, s_star) lies in S_good
  have h_below_good : ∀ s ∈ Set.Ico (0 : ℝ) s_star, s ∈ S_good := by
    intro s ⟨hs0, hss⟩
    by_contra hs_not
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, hss.le.trans hs_star_Icc.2⟩
    exact not_lt_of_ge (csInf_le hB_bdd ⟨hs_Icc, hs_not⟩) hss
  -- Since S_good is closed and 0 ∈ S_good, s_star ∈ S_good!
  have hs_star_good : s_star ∈ S_good := by
    by_cases h0_eq : s_star = 0
    · rwa [h0_eq]
    · have h0_lt : 0 < s_star := lt_of_le_of_ne hs_star_Icc.1 (Ne.symm h0_eq)
      rw [← hS_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      let s_try : ℝ := max 0 (s_star - ε / 2)
      have hs_try : s_try ∈ Set.Ico (0 : ℝ) s_star := by
        refine ⟨le_max_left _ _, max_lt h0_lt (by linarith)⟩
      refine ⟨s_try, h_below_good s_try hs_try, ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_try.2)]
      have : s_star - ε / 2 ≤ s_try := le_max_right _ _
      linarith
  -- By relative openness of S_good around s_star, [s_star, s_star + η) ∩ [0, 1] ⊆ S_good,
  -- contradicting s_star = sInf B_bad!
  obtain ⟨U_s, hUs_open, hs_Us, hUs_sub⟩ := hS_open_rel s_star hs_star_good
  obtain ⟨η, hη_pos, hball_Us⟩ := Metric.isOpen_iff.mp hUs_open s_star hs_Us
  obtain ⟨s_bad, hs_bad_mem, hs_bad_lt⟩ := (csInf_lt_iff hB_bdd hB_nonempty).mp
    (lt_add_of_pos_right s_star hη_pos)
  have hs_bad_ge : s_star ≤ s_bad := csInf_le hB_bdd hs_bad_mem
  have hs_bad_ball : s_bad ∈ Metric.ball s_star η := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_bad_ge)]
    linarith
  exact hs_bad_mem.2 (hUs_sub ⟨hball_Us hs_bad_ball, hs_bad_mem.1⟩)

/-! ### 4. Smoothed Three-Point Cone Curves and First-Exit `2`-Lipschitz Boundary Graphs -/

/-- Smooth ramp `(s + √(s² + δ²) - δ) / 2` approximating `max 0 s` within `δ / 2` and taking `0 ↦ 0`
with derivative in `[0, 1]` everywhere. -/
def smoothRamp4 (δ : ℝ) (s : ℝ) : ℝ :=
  (s + √(s ^ 2 + δ ^ 2) - δ) / 2

lemma smoothRamp4_zero {δ : ℝ} (hδ : 0 < δ) : smoothRamp4 δ 0 = 0 := by
  unfold smoothRamp4
  simp [Real.sqrt_sq hδ.le]

lemma contDiff_smoothRamp4 {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothRamp4 δ) := by
  unfold smoothRamp4
  have hrad : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => √(s ^ 2 + δ ^ 2)) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    have hpos : s ^ 2 + δ ^ 2 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos hδ))
    exact (((contDiff_id.pow 2).add contDiff_const).contDiffAt).sqrt hpos
  exact ((contDiff_id.add hrad).sub contDiff_const).div_const 2

lemma hasDerivAt_smoothRamp4 {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (smoothRamp4 δ) ((1 + s / √(s ^ 2 + δ ^ 2)) / 2) s := by
  unfold smoothRamp4
  have hpos : s ^ 2 + δ ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2 + δ ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (δ ^ 2)
  have hsqrt : HasDerivAt (fun x : ℝ => √(x ^ 2 + δ ^ 2))
      ((2 * s) / (2 * √(s ^ 2 + δ ^ 2))) s := hsq.sqrt hpos
  have hsimp : (2 * s) / (2 * √(s ^ 2 + δ ^ 2)) = s / √(s ^ 2 + δ ^ 2) := by
    have hrt_pos : 0 < √(s ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hrt_pos.ne']
  rw [hsimp] at hsqrt
  exact (((hasDerivAt_id s).add hsqrt).sub_const δ).div_const 2

lemma deriv_smoothRamp4_mem_Icc {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    deriv (smoothRamp4 δ) s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [(hasDerivAt_smoothRamp4 hδ s).deriv]
  have hrt_pos : 0 < √(s ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs_le : |s| ≤ √(s ^ 2 + δ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])
  have h1 : -√(s ^ 2 + δ ^ 2) ≤ s ∧ s ≤ √(s ^ 2 + δ ^ 2) := abs_le.mp habs_le
  have hdiv_ge : -1 ≤ s / √(s ^ 2 + δ ^ 2) := by
    rw [le_div_iff₀ hrt_pos]
    linarith [h1.1]
  have hdiv_le : s / √(s ^ 2 + δ ^ 2) ≤ 1 := by
    rw [div_le_iff₀ hrt_pos]
    linarith [h1.2]
  exact ⟨by linarith, by linarith⟩

lemma abs_smoothRamp4_nonpos {δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ 0) :
    |smoothRamp4 δ s| ≤ δ / 2 := by
  unfold smoothRamp4
  have hlow : -s ≤ √(s ^ 2 + δ ^ 2) := by
    have : (-s) ^ 2 ≤ s ^ 2 + δ ^ 2 := by nlinarith [sq_nonneg δ]
    rw [← Real.sqrt_sq (by linarith : 0 ≤ -s)]
    exact Real.sqrt_le_sqrt this
  have hhigh : √(s ^ 2 + δ ^ 2) ≤ δ - s := by
    have : s ^ 2 + δ ^ 2 ≤ (δ - s) ^ 2 := by nlinarith
    calc √(s ^ 2 + δ ^ 2) ≤ √((δ - s) ^ 2) := Real.sqrt_le_sqrt this
      _ = δ - s := Real.sqrt_sq (by linarith)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

lemma abs_smoothRamp4_sub_nonneg {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    |smoothRamp4 δ s - s| ≤ δ / 2 := by
  unfold smoothRamp4
  have hlow : s ≤ √(s ^ 2 + δ ^ 2) := by
    have hle : s ^ 2 ≤ s ^ 2 + δ ^ 2 := le_add_of_nonneg_right (sq_nonneg δ)
    calc s = √(s ^ 2) := (Real.sqrt_sq hs).symm
      _ ≤ √(s ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt hle
  have hhigh : √(s ^ 2 + δ ^ 2) ≤ s + δ := by
    have : s ^ 2 + δ ^ 2 ≤ (s + δ) ^ 2 := by nlinarith
    calc √(s ^ 2 + δ ^ 2) ≤ √((s + δ) ^ 2) := Real.sqrt_le_sqrt this
      _ = s + δ := Real.sqrt_sq (by linarith)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

lemma exists_bound_deriv_smoothTransition4 :
    ∃ M_st : ℝ, 1 ≤ M_st ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M_st := by
  have hd_cont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hd_cont.continuousOn
  refine ⟨max 1 M₀, le_max_left 1 M₀, fun x => ?_⟩
  by_cases hx0 : x < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_gt' (0 : ℝ) |>.mem_nhds hx0] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const, abs_zero]
    linarith [le_max_left 1 M₀]
  · by_cases hx1 : 1 < x
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_lt' (1 : ℝ) |>.mem_nhds hx1] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const, abs_zero]
      linarith [le_max_left 1 M₀]
    · push Not at hx0 hx1
      have hbd := hM₀ x ⟨hx0, hx1⟩
      rw [Real.norm_eq_abs] at hbd
      exact hbd.trans (le_max_right 1 M₀)

/-- Two-segment piecewise-linear spatial broken line through `(t₀, y'₀)`, `(t₁, y'₁)`, `(t₂, y'₂)`. -/
def brokenSpatialLine4 (t₀ t₁ t₂ : ℝ) (y'₀ y'₁ y'₂ : Vec3) (t : ℝ) : Vec3 :=
  if t ≤ t₁ then
    y'₁ + ((t - t₁) / (t₁ - t₀)) • (y'₁ - y'₀)
  else
    y'₁ + ((t - t₁) / (t₂ - t₁)) • (y'₂ - y'₁)

/-- Given three times `t₀ < t₁ < t₂` and spatial points `y'₀, y'₁, y'₂` whose two secant slopes are
bounded by `5 / 8`, and any tolerance `ε_tol > 0`, there exists a smooth curve `σ : ℝ → Vec3`
passing exactly through `(t₀, y'₀)`, `(t₁, y'₁)`, and `(t₂, y'₂)` with `‖deriv σ t‖ ≤ 3 / 4` and
`‖σ t - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t‖ < ε_tol` for all `t ∈ ℝ`. -/
lemma exists_threePoint_spatial_curve4
    {t₀ t₁ t₂ ε_tol : ℝ} {y'₀ y'₁ y'₂ : Vec3}
    (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂) (hε_tol : 0 < ε_tol)
    (hsl₁ : ‖y'₁ - y'₀‖ ≤ (5 / 8 : ℝ) * (t₁ - t₀))
    (hsl₂ : ‖y'₂ - y'₁‖ ≤ (5 / 8 : ℝ) * (t₂ - t₁)) :
    ∃ σ : ℝ → Vec3,
      ContDiff ℝ (⊤ : ℕ∞) σ ∧
      σ t₀ = y'₀ ∧ σ t₁ = y'₁ ∧ σ t₂ = y'₂ ∧
      (∀ t : ℝ, ‖deriv σ t‖ ≤ 3 / 4) ∧
      (∀ t : ℝ, ‖σ t - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t‖ < ε_tol) := by
  obtain ⟨M_st, hM_ge1, hM_st⟩ := exists_bound_deriv_smoothTransition4
  have hΔ₁ : 0 < t₁ - t₀ := sub_pos.mpr ht₀₁
  have hΔ₂ : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
  let w₁ : Vec3 := (t₁ - t₀)⁻¹ • (y'₁ - y'₀)
  let w₂ : Vec3 := (t₂ - t₁)⁻¹ • (y'₂ - y'₁)
  have hw₁_norm : ‖w₁‖ ≤ 5 / 8 := by
    dsimp [w₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΔ₁), inv_mul_le_iff₀ hΔ₁]
    linarith
  have hw₂_norm : ‖w₂‖ ≤ 5 / 8 := by
    dsimp [w₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΔ₂), inv_mul_le_iff₀ hΔ₂]
    linarith
  have hw_diff : ‖w₂ - w₁‖ ≤ 2 := by
    calc ‖w₂ - w₁‖ ≤ ‖w₂‖ + ‖w₁‖ := norm_sub_le _ _
      _ ≤ 5 / 8 + 5 / 8 := add_le_add hw₂_norm hw₁_norm
      _ ≤ 2 := by norm_num
  let δ : ℝ := min (ε_tol / 3)
    (min ((t₁ - t₀) / (32 * M_st)) ((t₂ - t₁) / (32 * M_st)))
  have hM_pos : 0 < 32 * M_st := by linarith
  have hδ_pos : 0 < δ := by
    refine lt_min (by positivity) (lt_min ?_ ?_)
    · exact div_pos hΔ₁ hM_pos
    · exact div_pos hΔ₂ hM_pos
  have hδ_tol : 2 * δ < ε_tol := by
    have : δ ≤ ε_tol / 3 := min_le_left _ _
    linarith
  have hδ_d1 : (2 * M_st / (t₁ - t₀)) * δ ≤ 1 / 16 := by
    have hle : δ ≤ (t₁ - t₀) / (32 * M_st) :=
      (min_le_right _ _).trans (min_le_left _ _)
    calc (2 * M_st / (t₁ - t₀)) * δ
        ≤ (2 * M_st / (t₁ - t₀)) * ((t₁ - t₀) / (32 * M_st)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / 16 := by field_simp [hΔ₁.ne', (by linarith : M_st ≠ 0)]; ring
  have hδ_d2 : (2 * M_st / (t₂ - t₁)) * δ ≤ 1 / 16 := by
    have hle : δ ≤ (t₂ - t₁) / (32 * M_st) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc (2 * M_st / (t₂ - t₁)) * δ
        ≤ (2 * M_st / (t₂ - t₁)) * ((t₂ - t₁) / (32 * M_st)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / 16 := by field_simp [hΔ₂.ne', (by linarith : M_st ≠ 0)]; ring
  let h_base : ℝ → Vec3 := fun t =>
    y'₁ + (t - t₁) • w₁ + (smoothRamp4 δ (t - t₁)) • (w₂ - w₁)
  let e₀ : Vec3 := y'₀ - h_base t₀
  let e₂ : Vec3 := y'₂ - h_base t₂
  let φ₀ : ℝ → ℝ := fun t =>
    1 - Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀))
  let φ₂ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))
  let σ : ℝ → Vec3 := fun t => h_base t + φ₀ t • e₀ + φ₂ t • e₂
  -- Base approximation to brokenSpatialLine4
  have hh_approx : ∀ t : ℝ, ‖h_base t - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t‖ ≤ δ := by
    intro t
    dsimp [h_base, brokenSpatialLine4]
    split_ifs with hle
    · have heq : ((t - t₁) / (t₁ - t₀)) • (y'₁ - y'₀) = (t - t₁) • w₁ := by
        dsimp [w₁]
        rw [smul_smul, div_eq_mul_inv]
      rw [heq]
      have hsub : y'₁ + (t - t₁) • w₁ + smoothRamp4 δ (t - t₁) • (w₂ - w₁) -
          (y'₁ + (t - t₁) • w₁) = smoothRamp4 δ (t - t₁) • (w₂ - w₁) := by abel
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have hramp := abs_smoothRamp4_nonpos hδ_pos (sub_nonpos.mpr hle)
      nlinarith [norm_nonneg (w₂ - w₁)]
    · push Not at hle
      have heq : ((t - t₁) / (t₂ - t₁)) • (y'₂ - y'₁) = (t - t₁) • w₂ := by
        dsimp [w₂]
        rw [smul_smul, div_eq_mul_inv]
      rw [heq]
      have hsub : y'₁ + (t - t₁) • w₁ + smoothRamp4 δ (t - t₁) • (w₂ - w₁) -
          (y'₁ + (t - t₁) • w₂) = (smoothRamp4 δ (t - t₁) - (t - t₁)) • (w₂ - w₁) := by
        ext i
        simp
        ring
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have hramp := abs_smoothRamp4_sub_nonneg hδ_pos (sub_nonneg.mpr hle.le)
      nlinarith [norm_nonneg (w₂ - w₁)]
  have he₀_norm : ‖e₀‖ ≤ δ := by
    have hL₀ : brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t₀ = y'₀ := by
      dsimp [brokenSpatialLine4]
      simp only [ht₀₁.le, ↓reduceIte]
      have : (t₀ - t₁) / (t₁ - t₀) = -1 := by field_simp [hΔ₁.ne']; ring
      rw [this, neg_one_smul]
      abel
    have h1 := hh_approx t₀
    rw [hL₀, norm_sub_rev] at h1
    exact h1
  have he₂_norm : ‖e₂‖ ≤ δ := by
    have hL₂ : brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t₂ = y'₂ := by
      dsimp [brokenSpatialLine4]
      simp only [not_le.mpr ht₁₂, ↓reduceIte, div_self hΔ₂.ne', one_smul]
      abel
    have h1 := hh_approx t₂
    rw [hL₂, norm_sub_rev] at h1
    exact h1
  -- Smoothness of σ
  have hφ₀_smooth : ContDiff ℝ (⊤ : ℕ∞) φ₀ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hφ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) φ₂ :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h_base :=
    (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)).add
      (((contDiff_smoothRamp4 hδ_pos).comp (contDiff_id.sub contDiff_const)).smul contDiff_const)
  have hσ_smooth : ContDiff ℝ (⊤ : ℕ∞) σ :=
    (hh_smooth.add (hφ₀_smooth.smul contDiff_const)).add (hφ₂_smooth.smul contDiff_const)
  -- Values of φ₀ and φ₂ at t₀, t₁, t₂ and on half-lines
  have hφ₀_t₀ : φ₀ t₀ = 1 := by
    dsimp [φ₀]
    simp [Real.smoothTransition.zero]
  have hφ₀_zero_ge : ∀ t : ℝ, (t₀ + t₁) / 2 ≤ t → φ₀ t = 0 := by
    intro t ht
    dsimp [φ₀]
    have h1 : 1 ≤ (2 / (t₁ - t₀)) * (t - t₀) := by
      have hm1 : (2 / (t₁ - t₀)) * ((t₁ - t₀) / 2) ≤ (2 / (t₁ - t₀)) * (t - t₀) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hm2 : (2 / (t₁ - t₀)) * ((t₁ - t₀) / 2) = 1 := by field_simp [hΔ₁.ne']
      linarith
    rw [Real.smoothTransition.one_of_one_le h1, sub_self]
  have hφ₂_zero_le : ∀ t : ℝ, t ≤ (t₁ + t₂) / 2 → φ₂ t = 0 := by
    intro t ht
    dsimp [φ₂]
    have h0 : (2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact Real.smoothTransition.zero_of_nonpos h0
  have hφ₂_t₂ : φ₂ t₂ = 1 := by
    dsimp [φ₂]
    have h1 : (2 / (t₂ - t₁)) * (t₂ - (t₁ + t₂) / 2) = 1 := by
      field_simp [hΔ₂.ne']
      ring
    rw [h1, Real.smoothTransition.one]
  refine ⟨σ, hσ_smooth, ?_, ?_, ?_, ?_, ?_⟩
  · -- σ t₀ = y'₀
    dsimp [σ]
    rw [hφ₀_t₀, hφ₂_zero_le t₀ (by linarith), one_smul, zero_smul, add_zero]
    dsimp [e₀]
    abel
  · -- σ t₁ = y'₁
    dsimp [σ]
    rw [hφ₀_zero_ge t₁ (by linarith), hφ₂_zero_le t₁ (by linarith),
      zero_smul, zero_smul, add_zero, add_zero]
    dsimp [h_base]
    rw [sub_self, zero_smul, smoothRamp4_zero hδ_pos, zero_smul, add_zero, add_zero]
  · -- σ t₂ = y'₂
    dsimp [σ]
    rw [hφ₀_zero_ge t₂ (by linarith), hφ₂_t₂, zero_smul, one_smul, add_zero]
    dsimp [e₂]
    abel
  · -- ‖deriv σ t‖ ≤ 3 / 4
    intro t
    let θ : ℝ := deriv (smoothRamp4 δ) (t - t₁)
    have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := deriv_smoothRamp4_mem_Icc hδ_pos (t - t₁)
    have hdh : HasDerivAt h_base (w₁ + θ • (w₂ - w₁)) t := by
      have h1 : HasDerivAt (fun x : ℝ => (x - t₁) • w₁) w₁ t := by
        have h1' := ((hasDerivAt_id t).sub_const t₁).smul_const w₁
        rwa [one_smul] at h1'
      have h2 : HasDerivAt (fun x : ℝ => smoothRamp4 δ (x - t₁)) θ t := by
        have hr : HasDerivAt (smoothRamp4 δ) θ (t - t₁) := by
          dsimp [θ]
          exact ((contDiff_smoothRamp4 hδ_pos).differentiable (by simp) (t - t₁)).hasDerivAt
        have h2' := hr.comp t ((hasDerivAt_id t).sub_const t₁)
        rw [mul_one] at h2'
        exact h2'
      have h3 : HasDerivAt (fun x : ℝ => smoothRamp4 δ (x - t₁) • (w₂ - w₁))
          (θ • (w₂ - w₁)) t := h2.smul_const (w₂ - w₁)
      exact (h1.const_add y'₁).add h3
    have hdφ₀ : HasDerivAt φ₀
        (-((2 / (t₁ - t₀)) * deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)))) t := by
      have hlin : HasDerivAt (fun x : ℝ => (2 / (t₁ - t₀)) * (x - t₀)) (2 / (t₁ - t₀)) t := by
        have hl' := ((hasDerivAt_id t).sub_const t₀).const_mul (2 / (t₁ - t₀))
        rwa [mul_one] at hl'
      have hst : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)))
          ((2 / (t₁ - t₀)) * (t - t₀)) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      have hcomp := hst.comp t hlin
      have hneg := (hasDerivAt_const t (1 : ℝ)).sub hcomp
      have hval : 0 - deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)) * (2 / (t₁ - t₀)) =
          -((2 / (t₁ - t₀)) * deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀))) := by ring
      rw [hval] at hneg
      exact hneg
    have hdφ₂ : HasDerivAt φ₂
        ((2 / (t₂ - t₁)) *
          deriv Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))) t := by
      have hlin : HasDerivAt (fun x : ℝ => (2 / (t₂ - t₁)) * (x - (t₁ + t₂) / 2))
          (2 / (t₂ - t₁)) t := by
        have hl' := ((hasDerivAt_id t).sub_const ((t₁ + t₂) / 2)).const_mul (2 / (t₂ - t₁))
        rwa [mul_one] at hl'
      have hst : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2)))
          ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2)) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      have hcomp := hst.comp t hlin
      rw [mul_comm] at hcomp
      exact hcomp
    have hdσ : HasDerivAt σ
        ((w₁ + θ • (w₂ - w₁)) +
          (-((2 / (t₁ - t₀)) * deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)))) • e₀ +
          ((2 / (t₂ - t₁)) *
            deriv Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))) • e₂) t :=
      (hdh.add (hdφ₀.smul_const e₀)).add (hdφ₂.smul_const e₂)
    rw [hdσ.deriv]
    have hconv_eq : w₁ + θ • (w₂ - w₁) = (1 - θ) • w₁ + θ • w₂ := by
      ext i
      simp
      ring
    have hconv_norm : ‖w₁ + θ • (w₂ - w₁)‖ ≤ 5 / 8 := by
      rw [hconv_eq]
      have hn1 : ‖(1 - θ) • w₁‖ = (1 - θ) * ‖w₁‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hθ.2])]
      have hn2 : ‖θ • w₂‖ = θ * ‖w₂‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
      calc ‖(1 - θ) • w₁ + θ • w₂‖
          ≤ ‖(1 - θ) • w₁‖ + ‖θ • w₂‖ := norm_add_le _ _
        _ = (1 - θ) * ‖w₁‖ + θ * ‖w₂‖ := by rw [hn1, hn2]
        _ ≤ (1 - θ) * (5 / 8) + θ * (5 / 8) :=
          add_le_add (mul_le_mul_of_nonneg_left hw₁_norm (by linarith [hθ.2]))
            (mul_le_mul_of_nonneg_left hw₂_norm hθ.1)
        _ = 5 / 8 := by ring
    have hb1 : ‖(-((2 / (t₁ - t₀)) *
        deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)))) • e₀‖ ≤ 1 / 16 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 / (t₁ - t₀))]
      have hst_bd := hM_st ((2 / (t₁ - t₀)) * (t - t₀))
      calc (2 / (t₁ - t₀)) * |deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀))| * ‖e₀‖
          ≤ (2 / (t₁ - t₀)) * M_st * δ := by
            have h1 : (2 / (t₁ - t₀)) *
                |deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀))| ≤
                (2 / (t₁ - t₀)) * M_st :=
              mul_le_mul_of_nonneg_left hst_bd (by positivity)
            exact mul_le_mul h1 he₀_norm (norm_nonneg _) (by positivity)
        _ = (2 * M_st / (t₁ - t₀)) * δ := by ring
        _ ≤ 1 / 16 := hδ_d1
    have hb2 : ‖((2 / (t₂ - t₁)) *
        deriv Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))) • e₂‖ ≤ 1 / 16 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 / (t₂ - t₁))]
      have hst_bd := hM_st ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))
      calc (2 / (t₂ - t₁)) *
            |deriv Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))| * ‖e₂‖
          ≤ (2 / (t₂ - t₁)) * M_st * δ := by
            have h1 : (2 / (t₂ - t₁)) *
                |deriv Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))| ≤
                (2 / (t₂ - t₁)) * M_st :=
              mul_le_mul_of_nonneg_left hst_bd (by positivity)
            exact mul_le_mul h1 he₂_norm (norm_nonneg _) (by positivity)
        _ = (2 * M_st / (t₂ - t₁)) * δ := by ring
        _ ≤ 1 / 16 := hδ_d2
    calc ‖(w₁ + θ • (w₂ - w₁)) +
          (-((2 / (t₁ - t₀)) * deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)))) • e₀ +
          ((2 / (t₂ - t₁)) *
            deriv Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))) • e₂‖
        ≤ ‖(w₁ + θ • (w₂ - w₁)) +
            (-((2 / (t₁ - t₀)) * deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)))) • e₀‖ +
          ‖((2 / (t₂ - t₁)) *
            deriv Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))) • e₂‖ :=
          norm_add_le _ _
      _ ≤ ‖w₁ + θ • (w₂ - w₁)‖ +
          ‖(-((2 / (t₁ - t₀)) * deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)))) • e₀‖ +
          ‖((2 / (t₂ - t₁)) *
            deriv Real.smoothTransition ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))) • e₂‖ := by
          linarith [norm_add_le (w₁ + θ • (w₂ - w₁))
            ((-((2 / (t₁ - t₀)) * deriv Real.smoothTransition ((2 / (t₁ - t₀)) * (t - t₀)))) • e₀)]
      _ ≤ 5 / 8 + 1 / 16 + 1 / 16 := by linarith
      _ = 3 / 4 := by norm_num
  · -- ‖σ t - brokenSpatialLine4 ... t‖ < ε_tol
    intro t
    have hφ₀_bd : |φ₀ t| ≤ 1 := by
      dsimp [φ₀]
      rw [abs_le]
      exact ⟨by linarith [Real.smoothTransition.le_one ((2 / (t₁ - t₀)) * (t - t₀))],
        by linarith [Real.smoothTransition.nonneg ((2 / (t₁ - t₀)) * (t - t₀))]⟩
    have hφ₂_bd : |φ₂ t| ≤ 1 := by
      dsimp [φ₂]
      rw [abs_le]
      exact ⟨by linarith [Real.smoothTransition.nonneg ((2 / (t₂ - t₁)) * (t - (t₁ + t₂) / 2))],
        Real.smoothTransition.le_one _⟩
    by_cases hle : t ≤ t₁
    · have hz2 : φ₂ t = 0 := hφ₂_zero_le t (by linarith)
      dsimp [σ]
      rw [hz2, zero_smul, add_zero]
      have hsplit : h_base t + φ₀ t • e₀ - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t =
          (h_base t - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t) + φ₀ t • e₀ := by abel
      rw [hsplit]
      have h1 : ‖φ₀ t • e₀‖ ≤ δ := by
        rw [norm_smul, Real.norm_eq_abs]
        nlinarith [norm_nonneg e₀, he₀_norm, hφ₀_bd]
      calc ‖(h_base t - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t) + φ₀ t • e₀‖
          ≤ ‖h_base t - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t‖ + ‖φ₀ t • e₀‖ := norm_add_le _ _
        _ ≤ δ + δ := add_le_add (hh_approx t) h1
        _ < ε_tol := by linarith
    · push Not at hle
      have hz0 : φ₀ t = 0 := hφ₀_zero_ge t (by linarith)
      dsimp [σ]
      rw [hz0, zero_smul, add_zero]
      have hsplit : h_base t + φ₂ t • e₂ - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t =
          (h_base t - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t) + φ₂ t • e₂ := by abel
      rw [hsplit]
      have h1 : ‖φ₂ t • e₂‖ ≤ δ := by
        rw [norm_smul, Real.norm_eq_abs]
        nlinarith [norm_nonneg e₂, he₂_norm, hφ₂_bd]
      calc ‖(h_base t - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t) + φ₂ t • e₂‖
          ≤ ‖h_base t - brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t‖ + ‖φ₂ t • e₂‖ := norm_add_le _ _
        _ ≤ δ + δ := add_le_add (hh_approx t) h1
        _ < ε_tol := by linarith

/-- McShane extension of a `2`-Lipschitz function on `closedBall (0 : Vec3) r` (`0 < r`) to a
globally `2`-Lipschitz function `f : Vec3 → ℝ` agreeing with `f₀` on `closedBall 0 r`. -/
lemma exists_mcshane_extension_vec3
    {r : ℝ} (hr : 0 < r) {f₀ : Vec3 → ℝ}
    (hf₀ : ∀ x ∈ Metric.closedBall (0 : Vec3) r, ∀ y ∈ Metric.closedBall (0 : Vec3) r,
      |f₀ x - f₀ y| ≤ 2 * ‖x - y‖) :
    ∃ f : Vec3 → ℝ,
      LipschitzWith 2 f ∧
      ∀ x ∈ Metric.closedBall (0 : Vec3) r, f x = f₀ x := by
  let K : Set Vec3 := Metric.closedBall (0 : Vec3) r
  have hK_comp : IsCompact K := isCompact_closedBall (0 : Vec3) r
  have h0_K : (0 : Vec3) ∈ K := Metric.mem_closedBall_self hr.le
  have hK_ne : K.Nonempty := ⟨0, h0_K⟩
  have hf₀_cont : ContinuousOn f₀ K := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / 3, by positivity, fun y hy hxy => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    rw [dist_eq_norm, norm_sub_rev] at hxy
    have hlip := hf₀ x hx y hy
    linarith
  let f : Vec3 → ℝ := fun y => sInf ((fun z : Vec3 => f₀ z + 2 * dist y z) '' K)
  have h_attains : ∀ y : Vec3, ∃ z₀ ∈ K,
      f y = f₀ z₀ + 2 * dist y z₀ ∧
      ∀ z ∈ K, f y ≤ f₀ z + 2 * dist y z := by
    intro y
    let g_y : Vec3 → ℝ := fun z => f₀ z + 2 * dist y z
    have hg_cont : ContinuousOn g_y K :=
      hf₀_cont.add (continuousOn_const.mul (continuous_const.dist continuous_id).continuousOn)
    obtain ⟨z₀, hz₀_K, hz₀_min⟩ := hK_comp.exists_isMinOn hK_ne hg_cont
    have himg_comp : IsCompact (g_y '' K) := hK_comp.image_of_continuousOn hg_cont
    have hbdd : BddBelow (g_y '' K) := himg_comp.bddBelow
    have hle : ∀ z ∈ K, f y ≤ g_y z := fun z hz => csInf_le hbdd ⟨z, hz, rfl⟩
    have hge : g_y z₀ ≤ f y := by
      apply le_csInf (hK_ne.image g_y)
      rintro _ ⟨z, hz, rfl⟩
      exact hz₀_min hz
    exact ⟨z₀, hz₀_K, le_antisymm (hle z₀ hz₀_K) hge, hle⟩
  refine ⟨f, LipschitzWith.of_dist_le_mul fun x y => ?_, fun x hx => ?_⟩
  · obtain ⟨zy, hzy_K, hfy_eq, _⟩ := h_attains y
    obtain ⟨zx, hzx_K, hfx_eq, _⟩ := h_attains x
    have hxy1 : f x ≤ f y + 2 * dist x y := by
      have h1 : f x ≤ f₀ zy + 2 * dist x zy := (h_attains x).choose_spec.2.2 zy hzy_K
      have htri : dist x zy ≤ dist x y + dist y zy := dist_triangle x y zy
      linarith
    have hxy2 : f y ≤ f x + 2 * dist x y := by
      have h1 : f y ≤ f₀ zx + 2 * dist y zx := (h_attains y).choose_spec.2.2 zx hzx_K
      have htri : dist y zx ≤ dist y x + dist x zx := dist_triangle y x zx
      rw [dist_comm y x] at htri
      linarith
    rw [Real.dist_eq, abs_le]
    simp only [NNReal.coe_ofNat]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨zx, hzx_K, hfx_eq, hfx_le⟩ := h_attains x
    have hupper : f x ≤ f₀ x := by
      have := hfx_le x hx
      simpa [dist_self] using this
    have hlower : f₀ x ≤ f x := by
      have hlip := hf₀ x hx zx hzx_K
      rw [dist_eq_norm] at hfx_eq
      have : f₀ x - f₀ zx ≤ 2 * ‖x - zx‖ := (abs_le.mp hlip).2
      linarith
    exact le_antisymm hupper hlower

lemma norm_joinTimeSpatial4_le (y₀ : ℝ) (y' : Vec3) :
    ‖joinTimeSpatial4 y₀ y'‖ ≤ |y₀| + ‖y'‖ := by
  have hnn : 0 ≤ |y₀| + ‖y'‖ := add_nonneg (abs_nonneg y₀) (norm_nonneg y')
  rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq (norm_nonneg (joinTimeSpatial4 y₀ y'))]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq]
  have hsp : ‖y'‖ ^ 2 = (y' 0) ^ 2 + (y' 1) ^ 2 + (y' 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp only [Fin.sum_univ_four, joinTimeSpatial4_zero, Real.norm_eq_abs, sq_abs]
  have hs0 : joinTimeSpatial4 y₀ y' 1 = y' 0 := rfl
  have hs1 : joinTimeSpatial4 y₀ y' 2 = y' 1 := rfl
  have hs2 : joinTimeSpatial4 y₀ y' 3 = y' 2 := rfl
  rw [hs0, hs1, hs2]
  have hprod : 0 ≤ |y₀| * ‖y'‖ := mul_nonneg (abs_nonneg y₀) (norm_nonneg y')
  nlinarith [sq_abs y₀]

lemma abs_apply_le_norm4 (y : Vec4) (a : Fin 4) : |y a| ≤ ‖y‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg y)]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq]
  have hsingle : (y a) ^ 2 ≤ ∑ i : Fin 4, ‖y i‖ ^ 2 := by
    have h1 : ‖y a‖ ^ 2 ≤ ∑ i : Fin 4, ‖y i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖y i‖) (Finset.mem_univ a)
    simpa [Real.norm_eq_abs, sq_abs] using h1
  exact hsingle

lemma norm_spatialProj4_le (y : Vec4) : ‖spatialProj4 y‖ ≤ ‖y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq (norm_nonneg (spatialProj4 y))]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, spatialProj4_apply, Real.norm_eq_abs, sq_abs]
  have h1 : y (Fin.succ 0) = y 1 := rfl
  have h2 : y (Fin.succ 1) = y 2 := rfl
  have h3 : y (Fin.succ 2) = y 3 := rfl
  rw [h1, h2, h3]
  nlinarith [sq_nonneg (y 0)]

lemma spatialProj4_linear (a b : ℝ) (u v : Vec4) :
    spatialProj4 (a • u + b • v) = a • spatialProj4 u + b • spatialProj4 v := by
  ext i
  simp [spatialProj4]

/-- Linear homotopy between two smooth slope-`3/4` curves `β₀, α₁ : ℝ → Vec4` in `ball 0 R₀` with
matching endpoints `c (ι x₀)` and `c (ι x₁)`: if `β₀ ([0, 1]) ⊆ c.symm ⁻¹' range ι`, then
`α₁ ([0, 1]) ⊆ c.symm ⁻¹' range ι`. -/
lemma linear_cone_homotopy_mem_range4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    (h_diam : HasCompactCausalDiamonds4 g T)
    {c : OpenPartialHomeomorph M_ext Vec4} (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    {R₀ : ℝ} (hR₀_pos : 0 < R₀) (hball_target : Metric.ball (0 : Vec4) R₀ ⊆ c.target)
    (hM_near : ∀ y ∈ Metric.ball (0 : Vec4) R₀, ∀ a b : Fin 4,
      |cMetricInChart4 g_ext c y a b - minkowskiInvMat4 a b| ≤ 1 / 500)
    {x₀ x₁ : M} (hx₀ : ι x₀ ∈ c.source) (hx₁ : ι x₁ ∈ c.source)
    (hT_x₀ : g_ext.form (ι x₀) (mfderiv I₄ I₄ ι x₀ (T.vec x₀))
      (AtlasChart.field c (basisVec4 0) (ι x₀)) < 0)
    {β₀ α₁ : ℝ → Vec4}
    (hβ₀_smooth : ContDiff ℝ (⊤ : ℕ∞) β₀) (hα₁_smooth : ContDiff ℝ (⊤ : ℕ∞) α₁)
    (hβ₀_0 : β₀ 0 = c (ι x₀)) (hβ₀_1 : β₀ 1 = c (ι x₁))
    (hα₁_0 : α₁ 0 = c (ι x₀)) (hα₁_1 : α₁ 1 = c (ι x₁))
    (hβ₀_ball : ∀ u ∈ Set.Icc (0 : ℝ) 1, β₀ u ∈ Metric.ball (0 : Vec4) R₀)
    (hα₁_ball : ∀ u ∈ Set.Icc (0 : ℝ) 1, α₁ u ∈ Metric.ball (0 : Vec4) R₀)
    (hβ₀_range : ∀ u ∈ Set.Icc (0 : ℝ) 1, c.symm (β₀ u) ∈ Set.range ι)
    (hβ₀_cone : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 < (deriv β₀ u) 0 ∧ ‖spatialProj4 (deriv β₀ u)‖ ≤ (3 / 4 : ℝ) * (deriv β₀ u) 0)
    (hα₁_cone : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 < (deriv α₁ u) 0 ∧ ‖spatialProj4 (deriv α₁ u)‖ ≤ (3 / 4 : ℝ) * (deriv α₁ u) 0) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, c.symm (α₁ u) ∈ Set.range ι := by
  let H : ℝ → ℝ → Vec4 := fun s u => (1 - s) • β₀ u + s • α₁ u
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (1 - p.1) • β₀ p.2) :=
      (contDiff_const.sub contDiff_fst).smul (hβ₀_smooth.comp contDiff_snd)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 • α₁ p.2) :=
      contDiff_fst.smul (hα₁_smooth.comp contDiff_snd)
    exact h1.add h2
  have hH_deriv : ∀ s u : ℝ, deriv (H s) u = (1 - s) • deriv β₀ u + s • deriv α₁ u := by
    intro s u
    have hd0 : HasDerivAt β₀ (deriv β₀ u) u :=
      (hβ₀_smooth.differentiable (by simp) u).hasDerivAt
    have hd1 : HasDerivAt α₁ (deriv α₁ u) u :=
      (hα₁_smooth.differentiable (by simp) u).hasDerivAt
    exact ((hd0.const_smul (1 - s)).add (hd1.const_smul s)).deriv
  have hH_all := homotopy_stays_in_range_of_compactDiamonds4 h_ext h_diam hc hball_target hM_near
    hx₀ hx₁ hT_x₀ hH_smooth
    (fun s hs u hu => by
      rw [Metric.mem_ball, dist_zero_right]
      have hb0 : ‖β₀ u‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hβ₀_ball u hu
      have hb1 : ‖α₁ u‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hα₁_ball u hu
      have _ := hR₀_pos
      calc ‖(1 - s) • β₀ u + s • α₁ u‖
          ≤ ‖(1 - s) • β₀ u‖ + ‖s • α₁ u‖ := norm_add_le _ _
        _ = (1 - s) * ‖β₀ u‖ + s * ‖α₁ u‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
        _ < (1 - s) * R₀ + s * R₀ := by
          by_cases hs0 : s = 0
          · subst hs0; linarith
          · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
            have h1 : (1 - s) * ‖β₀ u‖ ≤ (1 - s) * R₀ :=
              mul_le_mul_of_nonneg_left hb0.le (by linarith [hs.2])
            have h2 : s * ‖α₁ u‖ < s * R₀ := mul_lt_mul_of_pos_left hb1 hs_pos
            linarith
        _ = R₀ := by ring)
    (fun s _ => by
      dsimp [H]; rw [hβ₀_0, hα₁_0]; ext a; simp; ring)
    (fun s _ => by
      dsimp [H]; rw [hβ₀_1, hα₁_1]; ext a; simp; ring)
    (fun u hu => by
      have : H 0 u = β₀ u := by dsimp [H]; simp
      rw [this]; exact hβ₀_range u hu)
    (fun s hs u hu => by
      rw [hH_deriv s u]
      obtain ⟨hc0_0, hc0_sp⟩ := hβ₀_cone u hu
      obtain ⟨hc1_0, hc1_sp⟩ := hα₁_cone u hu
      refine ⟨?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases hs0 : s = 0
        · subst hs0; linarith
        · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          have h1 : 0 ≤ (1 - s) * (deriv β₀ u) 0 :=
            mul_nonneg (by linarith [hs.2]) hc0_0.le
          have h2 : 0 < s * (deriv α₁ u) 0 := mul_pos hs_pos hc1_0
          linarith
      · rw [spatialProj4_linear]
        have hn0 : ‖(1 - s) • spatialProj4 (deriv β₀ u)‖ =
            (1 - s) * ‖spatialProj4 (deriv β₀ u)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
        have hn1 : ‖s • spatialProj4 (deriv α₁ u)‖ =
            s * ‖spatialProj4 (deriv α₁ u)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        calc ‖(1 - s) • spatialProj4 (deriv β₀ u) + s • spatialProj4 (deriv α₁ u)‖
            ≤ ‖(1 - s) • spatialProj4 (deriv β₀ u)‖ + ‖s • spatialProj4 (deriv α₁ u)‖ :=
              norm_add_le _ _
          _ = (1 - s) * ‖spatialProj4 (deriv β₀ u)‖ + s * ‖spatialProj4 (deriv α₁ u)‖ := by
              rw [hn0, hn1]
          _ ≤ (1 - s) * ((3 / 4 : ℝ) * (deriv β₀ u) 0) + s * ((3 / 4 : ℝ) * (deriv α₁ u) 0) :=
              add_le_add (mul_le_mul_of_nonneg_left hc0_sp (by linarith [hs.2]))
                (mul_le_mul_of_nonneg_left hc1_sp hs.1)
          _ = (3 / 4 : ℝ) * (((1 - s) • deriv β₀ u + s • deriv α₁ u) 0) := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  intro u hu
  have h1 := hH_all 1 ⟨zero_le_one, le_rfl⟩ u hu
  have heq : H 1 u = α₁ u := by dsimp [H]; simp
  rwa [heq] at h1

/-- Affine unit-interval reparametrization `u ↦ joinTimeSpatial4 (t₀ + u (t₂ - t₀)) (σ (...))` of a
smooth spatial curve `σ : ℝ → Vec3` with `‖deriv σ t‖ ≤ 3 / 4`. -/
lemma reparam_spatial_curve_on_unit4
    {t₀ t₂ : ℝ} (ht : t₀ < t₂) {σ : ℝ → Vec3}
    (hσ_smooth : ContDiff ℝ (⊤ : ℕ∞) σ)
    (hσ_slope : ∀ t : ℝ, ‖deriv σ t‖ ≤ 3 / 4) :
    ∃ α : ℝ → Vec4,
      (∀ u : ℝ, α u = joinTimeSpatial4 (t₀ + u * (t₂ - t₀)) (σ (t₀ + u * (t₂ - t₀)))) ∧
      ContDiff ℝ (⊤ : ℕ∞) α ∧
      α 0 = joinTimeSpatial4 t₀ (σ t₀) ∧
      α 1 = joinTimeSpatial4 t₂ (σ t₂) ∧
      (∀ t₁ ∈ Set.Icc t₀ t₂,
        (t₁ - t₀) / (t₂ - t₀) ∈ Set.Icc (0 : ℝ) 1 ∧
          α ((t₁ - t₀) / (t₂ - t₀)) = joinTimeSpatial4 t₁ (σ t₁)) ∧
      (∀ u : ℝ,
        0 < (deriv α u) 0 ∧
          ‖spatialProj4 (deriv α u)‖ ≤ (3 / 4 : ℝ) * (deriv α u) 0) := by
  have hΔ : 0 < t₂ - t₀ := sub_pos.mpr ht
  let τ : ℝ → ℝ := fun u => t₀ + u * (t₂ - t₀)
  have hτ_smooth : ContDiff ℝ (⊤ : ℕ∞) τ :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  let α : ℝ → Vec4 := fun u => joinTimeSpatial4 (τ u) (σ (τ u))
  have hα_eq : α = fun u => joinTimeSpatialCLE4 (τ u, σ (τ u)) := rfl
  have hα_smooth : ContDiff ℝ (⊤ : ℕ∞) α := by
    rw [hα_eq]
    exact joinTimeSpatialCLE4.contDiff.comp (hτ_smooth.prodMk (hσ_smooth.comp hτ_smooth))
  refine ⟨α, fun _ => rfl, hα_smooth, ?_, ?_, ?_, ?_⟩
  · dsimp [α, τ]; simp
  · dsimp [α, τ]
    have : t₀ + 1 * (t₂ - t₀) = t₂ := by ring
    rw [this]
  · intro t₁ ht₁
    refine ⟨⟨div_nonneg (sub_nonneg.mpr ht₁.1) hΔ.le,
      (div_le_one hΔ).mpr (by linarith [ht₁.2])⟩, ?_⟩
    dsimp [α, τ]
    have : t₀ + ((t₁ - t₀) / (t₂ - t₀)) * (t₂ - t₀) = t₁ := by
      field_simp [hΔ.ne']
      ring
    rw [this]
  · intro u
    have hdτ : HasDerivAt τ (t₂ - t₀) u := by
      have h1 : HasDerivAt (fun x => t₀ + x * (t₂ - t₀)) (0 + 1 * (t₂ - t₀)) u :=
        (hasDerivAt_const u t₀).add ((hasDerivAt_id u).mul_const (t₂ - t₀))
      rw [zero_add, one_mul] at h1
      exact h1
    have hdσ : HasDerivAt (fun x => σ (τ x)) ((t₂ - t₀) • deriv σ (τ u)) u := by
      have hs : HasDerivAt σ (deriv σ (τ u)) (τ u) :=
        (hσ_smooth.differentiable (by simp) (τ u)).hasDerivAt
      exact hs.scomp u hdτ
    have hd_pair : HasDerivAt (fun x => (τ x, σ (τ x)))
        (t₂ - t₀, (t₂ - t₀) • deriv σ (τ u)) u := hdτ.prodMk hdσ
    have hdα : HasDerivAt α
        (joinTimeSpatial4 (t₂ - t₀) ((t₂ - t₀) • deriv σ (τ u))) u := by
      rw [hα_eq]
      exact (joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4).hasFDerivAt.comp_hasDerivAt u hd_pair
    rw [hdα.deriv, joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4]
    refine ⟨hΔ, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hΔ, mul_comm (t₂ - t₀)]
    exact mul_le_mul_of_nonneg_right (hσ_slope (τ u)) hΔ.le

/-- Adapted `(1 / 500)`-nearly-Minkowski boundary chart and first-exit `2`-Lipschitz boundary graph
`y₀ = f(y')` at a future timelike boundary point `p_ext ∈ futureBoundary4 g T g_ext ι`. -/
structure FirstExitGraphChart4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation4 g)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) (p_ext : M_ext) where
  c : OpenPartialHomeomorph M_ext Vec4
  hc_atlas : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext
  R₀ : ℝ
  r : ℝ
  τ₀ : ℝ
  f : Vec3 → ℝ
  x_def : M
  hp_src : p_ext ∈ c.source
  hc_zero : c p_ext = 0
  hR₀_pos : 0 < R₀
  hr_pos : 0 < r
  hτ₀_pos : 0 < τ₀
  hf_zero : f 0 = 0
  hf_lip : LipschitzWith 2 f
  hball_target : Metric.ball (0 : Vec4) R₀ ⊆ c.target
  hmetric_zero : cMetricInChart4 g_ext c 0 = minkowskiInvMat4
  hM_near : ∀ y ∈ Metric.ball (0 : Vec4) R₀, ∀ a b : Fin 4,
    |cMetricInChart4 g_ext c y a b - minkowskiInvMat4 a b| ≤ 1 / 500
  hMinv_near : ∀ y ∈ Metric.ball (0 : Vec4) R₀, ∀ a b : Fin 4,
    |(cMetricInChart4 g_ext c y)⁻¹ a b - minkowskiInvMat4 a b| ≤ 1 / 500
  hM_det : ∀ y ∈ Metric.ball (0 : Vec4) R₀, (cMetricInChart4 g_ext c y).det ≠ 0
  hK_ball : closedUnderGraphCollar4 f r (2 * τ₀) ⊆ Metric.ball (0 : Vec4) R₀
  hU_range : underGraphCollar4 f r (2 * τ₀) ⊆ c.symm ⁻¹' Set.range ι
  hgraph_exit : ∀ y' ∈ Metric.closedBall (0 : Vec3) r,
    joinTimeSpatial4 (f y') y' ∈ Metric.ball (0 : Vec4) R₀ ∧
      c.symm (joinTimeSpatial4 (f y') y') ∉ Set.range ι
  hT_collar : ∀ x : M, ι x ∈ c.source → c (ι x) ∈ underGraphCollar4 f r (2 * τ₀) →
    g_ext.form (ι x) (mfderiv I₄ I₄ ι x (T.vec x))
      (AtlasChart.field c (basisVec4 0) (ι x)) < 0

lemma norm_brokenSpatialLine4_le
    {t₀ t₁ t₂ : ℝ} {y'₀ y'₁ y'₂ : Vec3} {B : ℝ}
    (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂)
    (hy₀ : ‖y'₀‖ ≤ B) (hy₁ : ‖y'₁‖ ≤ B) (hy₂ : ‖y'₂‖ ≤ B)
    {t : ℝ} (ht_lo : t₀ ≤ t) (ht_hi : t ≤ t₂) :
    ‖brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂ t‖ ≤ 3 * B := by
  have _ : 0 ≤ B := (norm_nonneg y'₀).trans hy₀
  dsimp [brokenSpatialLine4]
  split_ifs with hle
  · have hΔ : 0 < t₁ - t₀ := sub_pos.mpr ht₀₁
    have habs : |(t - t₁) / (t₁ - t₀)| ≤ 1 := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hΔ]; linarith
      · rw [div_le_iff₀ hΔ]; linarith
    have hdiff : ‖y'₁ - y'₀‖ ≤ B + B := (norm_sub_le _ _).trans (add_le_add hy₁ hy₀)
    have hsmul : ‖((t - t₁) / (t₁ - t₀)) • (y'₁ - y'₀)‖ ≤ 1 * (B + B) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul habs hdiff (norm_nonneg _) zero_le_one
    linarith [(norm_add_le y'₁ (((t - t₁) / (t₁ - t₀)) • (y'₁ - y'₀))).trans (add_le_add hy₁ hsmul)]
  · push Not at hle
    have hΔ : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
    have habs : |(t - t₁) / (t₂ - t₁)| ≤ 1 := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hΔ]; linarith
      · rw [div_le_iff₀ hΔ]; linarith
    have hdiff : ‖y'₂ - y'₁‖ ≤ B + B := (norm_sub_le _ _).trans (add_le_add hy₂ hy₁)
    have hsmul : ‖((t - t₁) / (t₂ - t₁)) • (y'₂ - y'₁)‖ ≤ 1 * (B + B) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul habs hdiff (norm_nonneg _) zero_le_one
    linarith [(norm_add_le y'₁ (((t - t₁) / (t₂ - t₁)) • (y'₂ - y'₁))).trans (add_le_add hy₁ hsmul)]

set_option maxHeartbeats 800000 in
/-- **Existence of the First-Exit `2`-Lipschitz Boundary Graph Chart (`exists_firstExitGraphChart4`):**
At any future timelike boundary point `p_ext ∈ futureBoundary4 g T g_ext ι` of a proper `C⁰`
Lorentzian extension `ι : (M, g) ↪ (M_ext, g_ext)` when `(M, g, T)` has compact smooth causal
diamonds, there exists an adapted `(1 / 500)`-nearly-Minkowski smooth chart `c` around `p_ext`
(`c p_ext = 0`) and a global `2`-Lipschitz graph `f : Vec3 → ℝ` (`f 0 = 0`) such that the open
under-graph collar `underGraphCollar4 f r (2 * τ₀)` lies inside `c.symm ⁻¹' range ι` while every
graph point `(f(y'), y')` over `closedBall 0 r` exits `range ι`. -/
theorem exists_firstExitGraphChart4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    (h_diam : HasCompactCausalDiamonds4 g T)
    {p_ext : M_ext} (hp_ext : p_ext ∈ futureBoundary4 g T g_ext ι) :
    Nonempty (FirstExitGraphChart4 g T g_ext ι p_ext) := by
  rcases hp_ext with ⟨hp_not_range, γ, hγ_smooth, hγ1, hγ_time, hγ_fut⟩
  obtain ⟨c, hc_atlas, R₀, c_vel, hp1_src, hc1_zero, hR₀_pos, hc_vel_pos,
      hball_target, hmetric_zero, hderiv_γ, hM_near, hMinv_near, hM_det⟩ :=
    exists_nearlyMinkowskiBoundaryChart4 g_ext hγ_smooth (hγ_time 1 ⟨zero_le_one, le_rfl⟩)
  have hp_src : p_ext ∈ c.source := hγ1 ▸ hp1_src
  have hc_zero : c p_ext = 0 := hγ1 ▸ hc1_zero
  -- Open neighborhood of s = 1 on which γ s ∈ c.source and c ∘ γ is C^∞
  have h1_nhds_src : γ ⁻¹' c.source ∈ 𝓝 (1 : ℝ) :=
    (c.open_source.preimage hγ_smooth.continuous).mem_nhds hp1_src
  obtain ⟨δ₁, hδ₁_pos, hball_src⟩ := Metric.mem_nhds_iff.mp h1_nhds_src
  let F : ℝ → Vec4 := c ∘ γ
  have hF_zero1 : F 1 = 0 := hc1_zero
  have hF_cdAt : ∀ s ∈ Metric.ball (1 : ℝ) δ₁, ContDiffAt ℝ (⊤ : ℕ∞) F s := by
    intro s hs
    have hcm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ F s :=
      (contMDiffAt_of_mem_maximalAtlas hc_atlas (hball_src hs)).comp s hγ_smooth.contMDiffAt
    exact contMDiffAt_iff_contDiffAt.mp hcm
  have hF_cdOn : ContDiffOn ℝ (⊤ : ℕ∞) F (Metric.ball (1 : ℝ) δ₁) :=
    fun s hs => (hF_cdAt s hs).contDiffWithinAt
  have hdF_contOn : ContinuousOn (deriv F) (Metric.ball (1 : ℝ) δ₁) :=
    (hF_cdOn.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuousOn_deriv_of_isOpen
      Metric.isOpen_ball le_rfl
  have hdF_1 : deriv F 1 = c_vel • basisVec4 0 := hderiv_γ.deriv
  have hdF_cont1 : ContinuousAt (deriv F) 1 :=
    hdF_contOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁_pos))
  have hF_cont1 : ContinuousAt F 1 := (hF_cdAt 1 (Metric.mem_ball_self hδ₁_pos)).continuousAt
  -- Pick δ_s ∈ (0, min (1/2) (δ₁/2)) so F s ∈ ball 0 (R₀/4) and ‖deriv F s - c_vel e₀‖ ≤ c_vel / 32
  have hnhds_stem : ∀ᶠ s in 𝓝 (1 : ℝ),
      F s ∈ Metric.ball (0 : Vec4) (R₀ / 4) ∧
      ‖deriv F s - c_vel • basisVec4 0‖ < c_vel / 32 := by
    refine Filter.eventually_and.mpr ⟨?_, ?_⟩
    · have hball : Metric.ball (0 : Vec4) (R₀ / 4) ∈ 𝓝 (F 1) := by
        rw [hF_zero1]
        exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))
      exact hF_cont1.eventually hball
    · have hlt := Metric.tendsto_nhds.mp hdF_cont1 (c_vel / 32) (by positivity)
      filter_upwards [hlt] with s hs
      simpa [dist_eq_norm, hdF_1] using hs
  obtain ⟨δ₂, hδ₂_pos, hδ₂_prop⟩ := Metric.eventually_nhds_iff_ball.mp hnhds_stem
  let δ_s : ℝ := min (1 / 2) (min (δ₁ / 2) (δ₂ / 2))
  have hδ_s_pos : 0 < δ_s :=
    lt_min (by norm_num) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hδ_s_lt1 : δ_s ≤ 1 / 2 := min_le_left _ _
  have h_in_balls : ∀ s : ℝ, |s - 1| < 3 * δ_s / 2 →
      s ∈ Metric.ball (1 : ℝ) δ₁ ∧ s ∈ Metric.ball (1 : ℝ) δ₂ := by
    intro s hs
    have hle1 : δ_s ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 : δ_s ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]; linarith
    · rw [Metric.mem_ball, Real.dist_eq]; linarith
  -- Derivative & MVT estimates on Ioo (1 - 3 δ_s / 2) (1 + 3 δ_s / 2)
  let I_stem : Set ℝ := Set.Icc (1 - δ_s) 1
  have hstem_sub1 : ∀ s : ℝ, |s - 1| ≤ 5 * δ_s / 4 →
      s ∈ Metric.ball (1 : ℝ) δ₁ ∧
      F s ∈ Metric.ball (0 : Vec4) (R₀ / 4) ∧
      (31 / 32 : ℝ) * c_vel ≤ (deriv F s) 0 ∧
      (deriv F s) 0 ≤ (33 / 32 : ℝ) * c_vel ∧
      ‖spatialProj4 (deriv F s)‖ ≤ (1 / 32 : ℝ) * c_vel := by
    intro s hs
    have hlt : |s - 1| < 3 * δ_s / 2 := by linarith
    obtain ⟨hb1, hb2⟩ := h_in_balls s hlt
    obtain ⟨hF_b, hd_b⟩ := hδ₂_prop s hb2
    have hd0 : |(deriv F s) 0 - c_vel| ≤ c_vel / 32 := by
      have h1 : |((deriv F s - c_vel • basisVec4 0) 0)| ≤ ‖deriv F s - c_vel • basisVec4 0‖ :=
        abs_apply_le_norm4 _ 0
      have h2 : (deriv F s - c_vel • basisVec4 0) 0 = (deriv F s) 0 - c_vel := by
        simp [basisVec4_apply]
      rw [h2] at h1
      linarith
    have hd_sp : ‖spatialProj4 (deriv F s)‖ ≤ (1 / 32 : ℝ) * c_vel := by
      have h1 : spatialProj4 (deriv F s - c_vel • basisVec4 0) = spatialProj4 (deriv F s) := by
        ext i
        simp [spatialProj4, basisVec4_apply]
      rw [← h1]
      exact (norm_spatialProj4_le _).trans (by linarith)
    have habs0 := abs_le.mp hd0
    exact ⟨hb1, hF_b, by linarith, by linarith, hd_sp⟩
  -- MVT bounds for F s on [1 - δ_s, 1)
  have hstem_mvt : ∀ s ∈ Set.Ico (1 - δ_s) 1,
      (31 / 32 : ℝ) * c_vel * (1 - s) ≤ -(F s 0) ∧
      -(F s 0) ≤ (33 / 32 : ℝ) * c_vel * (1 - s) ∧
      ‖spatialProj4 (F s)‖ ≤ (1 / 31 : ℝ) * (-(F s 0)) := by
    intro s ⟨hs_lo, hs_hi⟩
    let F₀ : ℝ → ℝ := fun τ => F τ 0
    let L₀ : Vec4 →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ Vec3).comp (joinTimeSpatialCLE4.symm : Vec4 →L[ℝ] ℝ × Vec3)
    have hL₀_apply : ∀ v : Vec4, L₀ v = v 0 := fun _ => rfl
    have hF₀_diff : ∀ τ ∈ Set.Icc s 1, HasDerivAt F₀ ((deriv F τ) 0) τ := by
      intro τ hτ
      have habs : |τ - 1| ≤ 5 * δ_s / 4 := by
        rw [abs_le]; refine ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hdF : HasDerivAt F (deriv F τ) τ :=
        ((hF_cdAt τ (hstem_sub1 τ habs).1).differentiableAt (by simp)).hasDerivAt
      have heq_fn : F₀ = L₀ ∘ F := rfl
      rw [heq_fn, ← hL₀_apply (deriv F τ)]
      exact L₀.hasFDerivAt.comp_hasDerivAt τ hdF
    have hF₀_cont : ContinuousOn F₀ (Set.Icc s 1) :=
      fun τ hτ => (hF₀_diff τ hτ).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope F₀ (fun τ => (deriv F τ) 0) hs_hi
      hF₀_cont fun τ hτ => hF₀_diff τ ⟨hτ.1.le, hτ.2.le⟩
    have hξ_abs : |ξ - 1| ≤ 5 * δ_s / 4 := by
      rw [abs_le]; refine ⟨by linarith [hξ_Ioo.1], by linarith [hξ_Ioo.2]⟩
    obtain ⟨_, _, hξ_lo, hξ_hi, _⟩ := hstem_sub1 ξ hξ_abs
    have hF₀_1 : F₀ 1 = 0 := by dsimp [F₀]; rw [hF_zero1]; simp
    rw [hF₀_1, zero_sub] at hξ_eq
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_hi
    have hF_val : -(F s 0) = (deriv F ξ) 0 * (1 - s) := by
      dsimp [F₀] at hξ_eq
      rw [eq_div_iff h1s_pos.ne'] at hξ_eq
      linarith
    have hmvt_lo : (31 / 32 : ℝ) * c_vel * (1 - s) ≤ -(F s 0) := by
      rw [hF_val]
      exact mul_le_mul_of_nonneg_right hξ_lo h1s_pos.le
    have hmvt_hi : -(F s 0) ≤ (33 / 32 : ℝ) * c_vel * (1 - s) := by
      rw [hF_val]
      exact mul_le_mul_of_nonneg_right hξ_hi h1s_pos.le
    -- Spatial MVT bound via norm_image_sub_le_of_norm_hasDerivWithin_le
    let F_sp : ℝ → Vec3 := fun τ => spatialProj4 (F τ)
    let L_sp : Vec4 →L[ℝ] Vec3 :=
      (ContinuousLinearMap.snd ℝ ℝ Vec3).comp (joinTimeSpatialCLE4.symm : Vec4 →L[ℝ] ℝ × Vec3)
    have hL_sp_apply : ∀ v : Vec4, L_sp v = spatialProj4 v := fun _ => rfl
    have hFsp_diff : ∀ τ ∈ Set.Icc s 1, HasDerivAt F_sp (spatialProj4 (deriv F τ)) τ := by
      intro τ hτ
      have habs : |τ - 1| ≤ 5 * δ_s / 4 := by
        rw [abs_le]; refine ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hdF : HasDerivAt F (deriv F τ) τ :=
        ((hF_cdAt τ (hstem_sub1 τ habs).1).differentiableAt (by simp)).hasDerivAt
      have heq_fn : F_sp = L_sp ∘ F := rfl
      rw [heq_fn, ← hL_sp_apply (deriv F τ)]
      exact L_sp.hasFDerivAt.comp_hasDerivAt τ hdF
    have hsp_mvt : ‖F_sp 1 - F_sp s‖ ≤ ((1 / 32 : ℝ) * c_vel) * |1 - s| := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ hτ => (hFsp_diff τ hτ).hasDerivWithinAt)
        (fun τ hτ => ?_) (convex_Icc s 1) (Set.left_mem_Icc.mpr hs_hi.le)
        (Set.right_mem_Icc.mpr hs_hi.le)
      have habs : |τ - 1| ≤ 5 * δ_s / 4 := by
        rw [abs_le]; refine ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      exact (hstem_sub1 τ habs).2.2.2.2
    rw [abs_of_pos h1s_pos] at hsp_mvt
    have hFsp_1 : F_sp 1 = 0 := by
      dsimp [F_sp]; rw [hF_zero1]; ext i; simp [spatialProj4]
    rw [hFsp_1, zero_sub, norm_neg] at hsp_mvt
    have hsp_bound : ‖spatialProj4 (F s)‖ ≤ (1 / 31 : ℝ) * (-(F s 0)) := by
      dsimp [F_sp] at hsp_mvt
      linarith
    exact ⟨hmvt_lo, hmvt_hi, hsp_bound⟩
  -- Time-orientation along the stem: for every s ∈ [1 - δ_s, 1), choose x_stem s : M with
  -- ι (x_stem s) = γ s and g_ext(dι(T(x_stem s)), ∂_{y₀}) < 0
  have hstem_x : ∀ s ∈ Set.Ico (1 - δ_s) 1, ∃ x : M,
      ι x = γ s ∧
      ι x ∈ c.source ∧
      c (ι x) = F s ∧
      g_ext.form (ι x) (mfderiv I₄ I₄ ι x (T.vec x))
        (AtlasChart.field c (basisVec4 0) (ι x)) < 0 := by
    intro s hs
    have hs_Ico01 : s ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hs.1, hδ_s_lt1], hs.2⟩
    obtain ⟨x, hx_eq, hx_fut⟩ := hγ_fut s hs_Ico01
    have habs : |s - 1| ≤ 5 * δ_s / 4 := by
      rw [abs_le]; refine ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨hs_b1, hFs_ball, hd0_lo, _, hd_sp⟩ := hstem_sub1 s habs
    have hx_src : ι x ∈ c.source := by rw [hx_eq]; exact hball_src hs_b1
    have hc_ιx : c (ι x) = F s := by rw [hx_eq]; rfl
    have hFs_c : F s ∈ c.target := hball_target (Metric.ball_subset_ball (by linarith) hFs_ball)
    have hsymm_Fs : c.symm (F s) = ι x := by rw [← hc_ιx, c.left_inv hx_src]
    have hγs_src : γ s ∈ c.source := hx_eq ▸ hx_src
    have hvel_γ_at : curveVelocity4 γ s = AtlasChart.field c (deriv F s) (γ s) := by
      obtain ⟨Jc, hJc⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc_atlas hγs_src
      apply Jc.injective
      change Jc.toContinuousLinearMap (curveVelocity4 γ s) =
        Jc.toContinuousLinearMap (AtlasChart.field c (deriv F s) (γ s))
      rw [hJc]
      unfold mvfderiv
      simp only [ContinuousLinearMap.comp_apply]
      congr 1
      rw [AtlasChart.push_field c hc_atlas (deriv F s) hγs_src]
      have hc_md : MDifferentiableAt I₄ I₄ c (γ s) :=
        (contMDiffAt_of_mem_maximalAtlas hc_atlas hγs_src).mdifferentiableAt (by simp)
      have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ γ s :=
        hγ_smooth.contMDiffAt.mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp s hc_md hγ_md
      have h1 : mfderiv I₄ I₄ c (γ s) (curveVelocity4 γ s) =
          mfderiv 𝓘(ℝ, ℝ) I₄ F s (1 : ℝ) := by
        dsimp [curveVelocity4, F]
        rw [hcomp]
        rfl
      rw [h1, mfderiv_eq_fderiv]
      exact (((hF_cdAt s hs_b1).differentiableAt (by simp)).hasFDerivAt.hasDerivAt).deriv.symm
    have hvel_γ : curveVelocity4 γ s = AtlasChart.field c (deriv F s) (ι x) := by
      rw [hvel_γ_at, ← hx_eq]
    have hd0_pos : 0 < (deriv F s) 0 := by linarith
    have hd_cone : ‖spatialProj4 (deriv F s)‖ ≤ (3 / 4 : ℝ) * (deriv F s) 0 := by linarith
    obtain ⟨hM00, hM_pair, _⟩ := nearlyMinkowski_cone_timelike4
      (hM_near (F s) (Metric.ball_subset_ball (by linarith) hFs_ball)) hd0_pos hd_cone
    have hT_time : g_ext.form (ι x) (mfderiv I₄ I₄ ι x (T.vec x))
        (mfderiv I₄ I₄ ι x (T.vec x)) < 0 := by
      rw [h_ext.isometry]; exact T.timelike x
    have hv_time : g_ext.form (ι x) (curveVelocity4 γ s) (curveVelocity4 γ s) < 0 := by
      rw [hx_eq]; exact hγ_time s ⟨hs_Ico01.1, hs_Ico01.2.le⟩
    have he0_time : g_ext.form (ι x) (AtlasChart.field c (basisVec4 0) (ι x))
        (AtlasChart.field c (basisVec4 0) (ι x)) < 0 := by
      rw [← hsymm_Fs, cMetricInChart4_form_field4 g_ext c hFs_c]
      simpa [Fin.sum_univ_four, basisVec4_apply] using hM00
    have hve0 : g_ext.form (ι x) (curveVelocity4 γ s)
        (AtlasChart.field c (basisVec4 0) (ι x)) < 0 := by
      rw [g_ext.symmetric, hvel_γ, ← hsymm_Fs, cMetricInChart4_form_field4 g_ext c hFs_c]
      simpa [Fin.sum_univ_four, basisVec4_apply] using hM_pair
    exact ⟨x, hx_eq, hx_src, hc_ιx,
      continuousMetric_timelike_same_cone g_ext hT_time hv_time he0_time hx_fut hve0⟩
  -- Smooth clamped stem reparametrization between any s_a < s_b in [1 - δ_s, 1)
  have hstem_curve : ∀ {s_a s_b : ℝ}, 1 - δ_s ≤ s_a → s_a < s_b → s_b < 1 →
      ∃ β₀ : ℝ → Vec4,
        ContDiff ℝ (⊤ : ℕ∞) β₀ ∧
        β₀ 0 = F s_a ∧ β₀ 1 = F s_b ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, β₀ u ∈ Metric.ball (0 : Vec4) R₀) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, c.symm (β₀ u) ∈ Set.range ι) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1,
          0 < (deriv β₀ u) 0 ∧
            ‖spatialProj4 (deriv β₀ u)‖ ≤ (3 / 4 : ℝ) * (deriv β₀ u) 0) := by
    intro s_a s_b hsa hsab hsb
    have hΔs : 0 < s_b - s_a := sub_pos.mpr hsab
    let δ_u : ℝ := min (1 / 8) ((δ_s / 8) / (s_b - s_a))
    have hδ_u_pos : 0 < δ_u := lt_min (by norm_num) (div_pos (by positivity) hΔs)
    have hδ_u_prod : δ_u * (s_b - s_a) ≤ δ_s / 8 := by
      have hle : δ_u ≤ (δ_s / 8) / (s_b - s_a) := min_le_right _ _
      calc δ_u * (s_b - s_a) ≤ ((δ_s / 8) / (s_b - s_a)) * (s_b - s_a) :=
            mul_le_mul_of_nonneg_right hle hΔs.le
        _ = δ_s / 8 := div_mul_cancel₀ _ hΔs.ne'
    let σ_s : ℝ → ℝ := fun u => s_a + smoothClampInterval4 δ_u u * (s_b - s_a)
    have hσ_s_smooth : ContDiff ℝ (⊤ : ℕ∞) σ_s :=
      contDiff_const.add ((contDiff_smoothClampInterval4 δ_u).mul contDiff_const)
    have hσ_s_abs : ∀ u : ℝ, |σ_s u - 1| ≤ 5 * δ_s / 4 := by
      intro u
      have hm := smoothClampInterval4_mem_Icc hδ_u_pos u
      have hlo : 1 - 5 * δ_s / 4 ≤ σ_s u := by
        dsimp [σ_s]
        have : -δ_u * (s_b - s_a) ≤ smoothClampInterval4 δ_u u * (s_b - s_a) :=
          mul_le_mul_of_nonneg_right hm.1 hΔs.le
        linarith
      have hhi : σ_s u ≤ 1 + 5 * δ_s / 4 := by
        dsimp [σ_s]
        have : smoothClampInterval4 δ_u u * (s_b - s_a) ≤ (1 + δ_u) * (s_b - s_a) :=
          mul_le_mul_of_nonneg_right hm.2 hΔs.le
        linarith
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    let β₀ : ℝ → Vec4 := fun u => F (σ_s u)
    have hβ₀_smooth : ContDiff ℝ (⊤ : ℕ∞) β₀ := by
      rw [contDiff_iff_contDiffAt]
      intro u
      exact (hF_cdAt (σ_s u) (hstem_sub1 (σ_s u) (hσ_s_abs u)).1).comp u hσ_s_smooth.contDiffAt
    have hβ₀_on_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        β₀ u = F (s_a + u * (s_b - s_a)) ∧
        deriv β₀ u = (s_b - s_a) • deriv F (s_a + u * (s_b - s_a)) := by
      intro u hu
      have hu_in : u ∈ Set.Icc (-δ_u / 2) (1 + δ_u / 2) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hval : β₀ u = F (s_a + u * (s_b - s_a)) := by
        dsimp [β₀, σ_s]
        rw [smoothClampInterval4_eq_self hδ_u_pos hu_in]
      have hev : β₀ =ᶠ[𝓝 u] fun τ => F (s_a + τ * (s_b - s_a)) := by
        have hnhds : Set.Ioo (-δ_u / 2) (1 + δ_u / 2) ∈ 𝓝 u :=
          isOpen_Ioo.mem_nhds ⟨by linarith [hu.1], by linarith [hu.2]⟩
        filter_upwards [hnhds] with τ hτ
        dsimp [β₀, σ_s]
        rw [smoothClampInterval4_eq_self hδ_u_pos ⟨hτ.1.le, hτ.2.le⟩]
      have habs_u : |(s_a + u * (s_b - s_a)) - 1| ≤ 5 * δ_s / 4 := by
        rw [abs_le]
        have h1 : 0 ≤ u * (s_b - s_a) := mul_nonneg hu.1 hΔs.le
        have h2 : u * (s_b - s_a) ≤ s_b - s_a := mul_le_of_le_one_left hΔs.le hu.2
        exact ⟨by linarith, by linarith⟩
      have hdF_u : HasDerivAt F (deriv F (s_a + u * (s_b - s_a))) (s_a + u * (s_b - s_a)) :=
        ((hF_cdAt _ (hstem_sub1 _ habs_u).1).differentiableAt (by simp)).hasDerivAt
      have hd_lin : HasDerivAt (fun τ : ℝ => s_a + τ * (s_b - s_a)) (s_b - s_a) u := by
        have h1 : HasDerivAt (fun τ : ℝ => s_a + τ * (s_b - s_a)) (0 + 1 * (s_b - s_a)) u :=
          (hasDerivAt_const u s_a).add ((hasDerivAt_id u).mul_const (s_b - s_a))
        rw [zero_add, one_mul] at h1
        exact h1
      have hd_comp : HasDerivAt (fun τ : ℝ => F (s_a + τ * (s_b - s_a)))
          ((s_b - s_a) • deriv F (s_a + u * (s_b - s_a))) u :=
        hdF_u.scomp u hd_lin
      rw [hev.deriv_eq, hd_comp.deriv]
      exact ⟨hval, rfl⟩
    refine ⟨β₀, hβ₀_smooth, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hβ₀_on_Icc 0 ⟨le_rfl, zero_le_one⟩).1]; simp
    · rw [(hβ₀_on_Icc 1 ⟨zero_le_one, le_rfl⟩).1]
      have : s_a + 1 * (s_b - s_a) = s_b := by ring
      rw [this]
    · intro u hu
      exact Metric.ball_subset_ball (by linarith)
        (hstem_sub1 (σ_s u) (hσ_s_abs u)).2.1
    · intro u hu
      rw [(hβ₀_on_Icc u hu).1]
      let s_u : ℝ := s_a + u * (s_b - s_a)
      have hsu_Ico : s_u ∈ Set.Ico (1 - δ_s) 1 := by
        dsimp [s_u]
        have h1 : 0 ≤ u * (s_b - s_a) := mul_nonneg hu.1 hΔs.le
        have h2 : u * (s_b - s_a) ≤ s_b - s_a := mul_le_of_le_one_left hΔs.le hu.2
        exact ⟨by linarith, by linarith⟩
      obtain ⟨x_u, _, hx_src, hc_xu, _⟩ := hstem_x s_u hsu_Ico
      rw [← hc_xu, c.left_inv hx_src]
      exact ⟨x_u, rfl⟩
    · intro u hu
      rw [(hβ₀_on_Icc u hu).2]
      let s_u : ℝ := s_a + u * (s_b - s_a)
      have habs_u : |s_u - 1| ≤ 5 * δ_s / 4 := by
        dsimp [s_u]; rw [abs_le]
        have h1 : 0 ≤ u * (s_b - s_a) := mul_nonneg hu.1 hΔs.le
        have h2 : u * (s_b - s_a) ≤ s_b - s_a := mul_le_of_le_one_left hΔs.le hu.2
        exact ⟨by linarith, by linarith⟩
      obtain ⟨_, _, hd0_lo, _, hd_sp⟩ := hstem_sub1 s_u habs_u
      have hd0_pos : 0 < (deriv F s_u) 0 := by linarith
      refine ⟨by simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_pos hΔs hd0_pos, ?_⟩
      have hsp_smul : spatialProj4 ((s_b - s_a) • deriv F s_u) =
          (s_b - s_a) • spatialProj4 (deriv F s_u) := by
        ext i; simp [spatialProj4]
      rw [hsp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hΔs]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hcone_u : ‖spatialProj4 (deriv F s_u)‖ ≤ (3 / 4 : ℝ) * (deriv F s_u) 0 := by linarith
      calc (s_b - s_a) * ‖spatialProj4 (deriv F s_u)‖
          ≤ (s_b - s_a) * ((3 / 4 : ℝ) * (deriv F s_u) 0) :=
            mul_le_mul_of_nonneg_left hcone_u hΔs.le
        _ = (3 / 4 : ℝ) * ((s_b - s_a) * (deriv F s_u) 0) := by ring
  -- Set s_anc = 1 - δ_s, h₀ = -(F s_anc 0) / 4 > 0, and choose s_base ∈ (s_anc, 1) with F s_base 0 = -h₀
  let s_anc : ℝ := 1 - δ_s
  have hs_anc_Ico : s_anc ∈ Set.Ico (1 - δ_s) 1 := ⟨le_rfl, by linarith⟩
  obtain ⟨hmvt_anc_lo, _, hmvt_anc_sp⟩ := hstem_mvt s_anc hs_anc_Ico
  have hF_anc_neg : F s_anc 0 < 0 := by
    have h1s : 1 - s_anc = δ_s := by dsimp [s_anc]; ring
    have : 0 < (31 / 32 : ℝ) * c_vel * (1 - s_anc) := by rw [h1s]; positivity
    linarith
  let h₀ : ℝ := -(F s_anc 0) / 4
  have hh₀_pos : 0 < h₀ := by dsimp [h₀]; linarith
  have hh₀_lt_R₀ : 4 * h₀ < R₀ / 4 := by
    have hball_anc := (hstem_sub1 s_anc (by dsimp [s_anc]; rw [abs_le]; constructor <;> linarith)).2.1
    rw [Metric.mem_ball, dist_zero_right] at hball_anc
    have habs0 : |F s_anc 0| ≤ ‖F s_anc‖ := abs_apply_le_norm4 (F s_anc) 0
    rw [abs_of_neg hF_anc_neg] at habs0
    dsimp [h₀]
    linarith
  have hanc_0 : F s_anc 0 = -4 * h₀ := by dsimp [h₀]; ring
  have hanc_sp : ‖spatialProj4 (F s_anc)‖ ≤ (4 / 31 : ℝ) * h₀ := by
    have : -(F s_anc 0) = 4 * h₀ := by linarith
    linarith
  -- Choose s_base ∈ (s_anc, 1) with F s_base 0 = -h₀ by Intermediate Value Theorem
  have hex_s_base : ∃ s_base ∈ Set.Ioo s_anc 1, F s_base 0 = -h₀ := by
    have hcont0 : ContinuousOn (fun s => F s 0) (Set.Icc s_anc 1) := by
      refine ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp_continuousOn ?_)
      refine hF_cdOn.continuousOn.mono fun s hs => ?_
      have habs : |s - 1| ≤ 5 * δ_s / 4 := by
        rw [abs_le]; exact ⟨by dsimp [s_anc] at hs; linarith [hs.1], by linarith [hs.2]⟩
      exact (hstem_sub1 s habs).1
    have h1_0 : F 1 0 = 0 := by rw [hF_zero1]; simp
    have hmem : -h₀ ∈ (fun s => F s 0) '' Set.Icc s_anc 1 := by
      apply isPreconnected_Icc.intermediate_value (f := fun s => F s 0)
        ⟨le_rfl, hs_anc_Ico.2.le⟩ ⟨hs_anc_Ico.2.le, le_rfl⟩ hcont0
      rw [hanc_0, h1_0]
      exact ⟨by linarith, by linarith⟩
    rcases hmem with ⟨s_b, hs_b, hFs_b⟩
    dsimp at hFs_b
    have hne_anc : s_b ≠ s_anc := by
      intro heq; rw [heq, hanc_0] at hFs_b; linarith
    have hne_1 : s_b ≠ 1 := by
      intro heq; rw [heq, h1_0] at hFs_b; linarith
    exact ⟨s_b, ⟨lt_of_le_of_ne hs_b.1 (Ne.symm hne_anc), lt_of_le_of_ne hs_b.2 hne_1⟩, hFs_b⟩
  obtain ⟨s_base, hs_base_Ioo, hbase_0⟩ := hex_s_base
  have hs_base_Ico : s_base ∈ Set.Ico (1 - δ_s) 1 := ⟨hs_base_Ioo.1.le, hs_base_Ioo.2⟩
  have hbase_sp : ‖spatialProj4 (F s_base)‖ ≤ (1 / 31 : ℝ) * h₀ := by
    have hm := (hstem_mvt s_base hs_base_Ico).2.2
    rwa [hbase_0, neg_neg] at hm
  obtain ⟨x_anc, _, hx_anc_src, hc_x_anc, hT_x_anc⟩ := hstem_x s_anc hs_anc_Ico
  obtain ⟨x_base, _, hx_base_src, hc_x_base, hT_x_base⟩ := hstem_x s_base hs_base_Ico
  -- STEP A: Every (z₀, z') with -h₀ ≤ z₀ < 0, ‖z'‖ ≤ h₀ / 8, and 2 * ‖z'‖ < -z₀ lies in c.symm ⁻¹' range ι
  have h_stepA : ∀ (z₀ : ℝ) (z' : Vec3),
      -h₀ ≤ z₀ → z₀ < 0 → ‖z'‖ ≤ h₀ / 8 → 2 * ‖z'‖ < -z₀ →
      joinTimeSpatial4 z₀ z' ∈ Metric.ball (0 : Vec4) R₀ ∧
        c.symm (joinTimeSpatial4 z₀ z') ∈ Set.range ι := by
    intro z₀ z' hz₀_lo hz₀_hi hz'_bd hcone_z
    have hz_ball : joinTimeSpatial4 z₀ z' ∈ Metric.ball (0 : Vec4) R₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖joinTimeSpatial4 z₀ z'‖ ≤ |z₀| + ‖z'‖ := norm_joinTimeSpatial4_le z₀ z'
        _ = -z₀ + ‖z'‖ := by rw [abs_of_neg hz₀_hi]
        _ ≤ h₀ + h₀ / 8 := by linarith
        _ < R₀ := by linarith
    refine ⟨hz_ball, ?_⟩
    -- Pick s_top ∈ (s_anc, 1) close to 1 so h_top = -(F s_top 0) < min ((-z₀ - 2 ‖z'‖) / 4) (-z₀ / 2)
    let gap : ℝ := -z₀ - 2 * ‖z'‖
    have hgap_pos : 0 < gap := by dsimp [gap]; linarith
    let η_top : ℝ := min (gap / 4) (-z₀ / 2)
    have hη_top_pos : 0 < η_top := lt_min (by positivity) (by linarith)
    let s_top : ℝ := max ((s_anc + 1) / 2) (1 - η_top / (2 * c_vel))
    have hs_top_Ioo : s_top ∈ Set.Ioo s_anc 1 := by
      refine ⟨lt_of_lt_of_le (by linarith [hs_anc_Ico.2]) (le_max_left _ _),
        max_lt (by linarith [hs_anc_Ico.2]) (by linarith [div_pos hη_top_pos (by positivity : 0 < 2 * c_vel)])⟩
    have hs_top_Ico : s_top ∈ Set.Ico (1 - δ_s) 1 := ⟨hs_top_Ioo.1.le, hs_top_Ioo.2⟩
    obtain ⟨hmvt_top_lo, hmvt_top_hi, hmvt_top_sp⟩ := hstem_mvt s_top hs_top_Ico
    let t_top : ℝ := F s_top 0
    have ht_top_neg : t_top < 0 := by
      have : 0 < (31 / 32 : ℝ) * c_vel * (1 - s_top) := by
        have : 0 < 1 - s_top := sub_pos.mpr hs_top_Ioo.2
        positivity
      dsimp [t_top]; linarith
    have ht_top_small : -t_top < η_top := by
      have h1s : 1 - s_top ≤ η_top / (2 * c_vel) := by
        have : 1 - η_top / (2 * c_vel) ≤ s_top := le_max_right _ _
        linarith
      calc -t_top ≤ (33 / 32 : ℝ) * c_vel * (1 - s_top) := hmvt_top_hi
        _ ≤ (33 / 32 : ℝ) * c_vel * (η_top / (2 * c_vel)) :=
          mul_le_mul_of_nonneg_left h1s (by positivity)
        _ = (33 / 64 : ℝ) * η_top := by field_simp [hc_vel_pos.ne']; ring
        _ < η_top := by linarith
    have htop_gt_z₀ : z₀ < t_top := by
      have : -t_top < -z₀ / 2 := ht_top_small.trans_le (min_le_right _ _)
      linarith
    have hanc_lt_z₀ : -4 * h₀ < z₀ := by linarith
    -- Slopes for 3-point curve (-4 h₀, y'_anc) → (z₀, z') → (t_top, y'_top)
    have hsl1 : ‖z' - spatialProj4 (F s_anc)‖ ≤ (5 / 8 : ℝ) * (z₀ - (-4 * h₀)) := by
      calc ‖z' - spatialProj4 (F s_anc)‖
          ≤ ‖z'‖ + ‖spatialProj4 (F s_anc)‖ := norm_sub_le _ _
        _ ≤ h₀ / 8 + (4 / 31 : ℝ) * h₀ := add_le_add hz'_bd hanc_sp
        _ ≤ (5 / 8 : ℝ) * (z₀ - (-4 * h₀)) := by linarith
    have hsl2 : ‖spatialProj4 (F s_top) - z'‖ ≤ (5 / 8 : ℝ) * (t_top - z₀) := by
      have h1 : -t_top < gap / 4 := ht_top_small.trans_le (min_le_left _ _)
      have h2 : ‖spatialProj4 (F s_top)‖ ≤ (1 / 31 : ℝ) * (-t_top) := hmvt_top_sp
      calc ‖spatialProj4 (F s_top) - z'‖
          ≤ ‖spatialProj4 (F s_top)‖ + ‖z'‖ := norm_sub_le _ _
        _ ≤ (1 / 31 : ℝ) * (-t_top) + ‖z'‖ := add_le_add h2 le_rfl
        _ ≤ (5 / 8 : ℝ) * (t_top - z₀) := by dsimp [gap] at h1; linarith
    obtain ⟨σ, hσ_smooth, hσ₀, hσ₁, hσ₂, hσ_slope, hσ_approx⟩ :=
      exists_threePoint_spatial_curve4 hanc_lt_z₀ htop_gt_z₀ (by positivity : 0 < h₀) hsl1 hsl2
    obtain ⟨α₁, hα₁_def, hα₁_smooth, hα₁_0, hα₁_1, hα₁_mid, hα₁_cone⟩ :=
      reparam_spatial_curve_on_unit4 (hanc_lt_z₀.trans htop_gt_z₀) hσ_smooth hσ_slope
    obtain ⟨x_top, _, hx_top_src, hc_x_top, _⟩ := hstem_x s_top hs_top_Ico
    obtain ⟨β₀, hβ₀_smooth, hβ₀_0, hβ₀_1, hβ₀_ball, hβ₀_range, hβ₀_cone⟩ :=
      hstem_curve hs_anc_Ico.1 hs_top_Ioo.1 hs_top_Ioo.2
    have hα₁_0_eq : α₁ 0 = c (ι x_anc) := by
      rw [hα₁_0, hσ₀, hc_x_anc, ← hanc_0, joinTimeSpatial4_spatialProj4]
    have hα₁_1_eq : α₁ 1 = c (ι x_top) := by
      rw [hα₁_1, hσ₂, hc_x_top]; dsimp [t_top]; rw [joinTimeSpatial4_spatialProj4]
    have hβ₀_0_eq : β₀ 0 = c (ι x_anc) := by rw [hβ₀_0, hc_x_anc]
    have hβ₀_1_eq : β₀ 1 = c (ι x_top) := by rw [hβ₀_1, hc_x_top]
    have hα₁_ball : ∀ u ∈ Set.Icc (0 : ℝ) 1, α₁ u ∈ Metric.ball (0 : Vec4) R₀ := by
      intro u hu
      let t_u : ℝ := -4 * h₀ + u * (t_top - (-4 * h₀))
      have htu_lo : -4 * h₀ ≤ t_u := by
        dsimp [t_u]
        have : 0 ≤ u * (t_top - (-4 * h₀)) := mul_nonneg hu.1 (by linarith)
        linarith
      have htu_hi : t_u ≤ 0 := by
        dsimp [t_u]
        have : u * (t_top - (-4 * h₀)) ≤ t_top - (-4 * h₀) :=
          mul_le_of_le_one_left (by linarith) hu.2
        linarith
      have htu_le_top : t_u ≤ t_top := by
        dsimp [t_u]
        have : u * (t_top - (-4 * h₀)) ≤ t_top - (-4 * h₀) :=
          mul_le_of_le_one_left (by linarith) hu.2
        linarith
      have hsp_top : ‖spatialProj4 (F s_top)‖ ≤ h₀ / 3 := by
        have : -t_top < -z₀ / 2 := ht_top_small.trans_le (min_le_right _ _)
        linarith
      have hL_norm : ‖brokenSpatialLine4 (-4 * h₀) z₀ t_top
          (spatialProj4 (F s_anc)) z' (spatialProj4 (F s_top)) t_u‖ ≤ h₀ := by
        refine (norm_brokenSpatialLine4_le (B := h₀ / 3) hanc_lt_z₀ htop_gt_z₀
          ?_ ?_ hsp_top htu_lo htu_le_top).trans (by linarith)
        · linarith
        · linarith
      have hσ_norm : ‖σ t_u‖ ≤ 2 * h₀ := by
        have hap := hσ_approx t_u
        have htri : ‖σ t_u‖ ≤ ‖σ t_u - brokenSpatialLine4 (-4 * h₀) z₀ t_top
            (spatialProj4 (F s_anc)) z' (spatialProj4 (F s_top)) t_u‖ +
            ‖brokenSpatialLine4 (-4 * h₀) z₀ t_top (spatialProj4 (F s_anc)) z'
              (spatialProj4 (F s_top)) t_u‖ := by
          simpa only [sub_add_cancel] using norm_add_le
            (σ t_u - brokenSpatialLine4 (-4 * h₀) z₀ t_top
              (spatialProj4 (F s_anc)) z' (spatialProj4 (F s_top)) t_u)
            (brokenSpatialLine4 (-4 * h₀) z₀ t_top
              (spatialProj4 (F s_anc)) z' (spatialProj4 (F s_top)) t_u)
        linarith
      rw [hα₁_def u, Metric.mem_ball, dist_zero_right]
      calc ‖joinTimeSpatial4 t_u (σ t_u)‖ ≤ |t_u| + ‖σ t_u‖ := norm_joinTimeSpatial4_le _ _
        _ ≤ 4 * h₀ + 2 * h₀ := by
          have : |t_u| ≤ 4 * h₀ := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
          linarith
        _ < R₀ := by linarith
    have hall := linear_cone_homotopy_mem_range4 h_ext h_diam hc_atlas hR₀_pos hball_target
      hM_near hx_anc_src hx_top_src hT_x_anc hβ₀_smooth hα₁_smooth hβ₀_0_eq hβ₀_1_eq
      hα₁_0_eq hα₁_1_eq hβ₀_ball hα₁_ball hβ₀_range hβ₀_cone (fun u _ => hα₁_cone u)
    obtain ⟨hu_mid, hval_mid⟩ := hα₁_mid z₀ ⟨hanc_lt_z₀.le, htop_gt_z₀.le⟩
    have hmem_mid := hall _ hu_mid
    rwa [hval_mid, hσ₁] at hmem_mid
  -- STEP B: Set r = h₀ / 64, τ₀ = h₀ / 64. Any vertical segment [-h₀/4, T] × {y'₂} inside range ι
  -- prevents any point (z₀, y'₁) with z₀ + 2 ‖y'₂ - y'₁‖ < T from exiting range ι!
  let r : ℝ := h₀ / 64
  let τ₀ : ℝ := h₀ / 64
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hτ₀_pos : 0 < τ₀ := by dsimp [τ₀]; positivity
  have h_stepB : ∀ (z₀ T_hi : ℝ) (y'₁ y'₂ : Vec3),
      -h₀ / 8 ≤ z₀ → z₀ ≤ h₀ / 8 → -h₀ / 8 ≤ T_hi → T_hi ≤ h₀ / 8 →
      ‖y'₁‖ ≤ r → ‖y'₂‖ ≤ r →
      z₀ + 2 * ‖y'₂ - y'₁‖ < T_hi →
      (∀ t ∈ Set.Icc (-h₀ / 4) T_hi, c.symm (joinTimeSpatial4 t y'₂) ∈ Set.range ι) →
      c.symm (joinTimeSpatial4 z₀ y'₁) ∈ Set.range ι := by
    intro z₀ T_hi y'₁ y'₂ hz₀_lo hz₀_hi hT_lo hT_hi hy'₁ hy'₂ hcone_T hseg_in
    -- First build smooth base curve β₀ : [0, 1] → ball 0 R₀ inside c.symm ⁻¹' range ι from
    -- q_base = (-h₀, y'_base) through (-h₀ / 4, y'₂) to (T_hi, y'₂)!
    let cp_b := pullbackChart4 h_ext c hc_atlas x_base
    have hseg_compact : IsCompact ((fun t : ℝ => joinTimeSpatial4 t y'₂) '' Set.Icc (-h₀ / 4) T_hi) :=
      isCompact_Icc.image (continuous_joinTimeSpatial4.comp (continuous_id.prodMk continuous_const))
    have hseg_sub_cp : ((fun t : ℝ => joinTimeSpatial4 t y'₂) '' Set.Icc (-h₀ / 4) T_hi) ⊆
        cp_b.target := by
      rintro _ ⟨t, ht, rfl⟩
      have htb : joinTimeSpatial4 t y'₂ ∈ Metric.ball (0 : Vec4) R₀ := by
        rw [Metric.mem_ball, dist_zero_right]
        have habs_t : |t| ≤ h₀ / 4 := by rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        calc ‖joinTimeSpatial4 t y'₂‖ ≤ |t| + ‖y'₂‖ := norm_joinTimeSpatial4_le _ _
          _ ≤ h₀ / 4 + h₀ / 64 := by dsimp [r] at hy'₂; linarith
          _ < R₀ := by linarith
      exact ⟨hball_target htb, hseg_in t ht⟩
    obtain ⟨ε_seg, hε_seg_pos, hε_seg_sub⟩ :=
      hseg_compact.exists_thickening_subset_open cp_b.open_target hseg_sub_cp
    let ε_tol0 : ℝ := min (ε_seg / 2) (h₀ / 64)
    have hε_tol0_pos : 0 < ε_tol0 := lt_min (half_pos hε_seg_pos) (by positivity)
    have ht0_b : -h₀ < -h₀ / 4 := by linarith
    have ht1_b : -h₀ / 4 < T_hi := by linarith
    have hsl1_b : ‖y'₂ - spatialProj4 (F s_base)‖ ≤ (5 / 8 : ℝ) * (-h₀ / 4 - (-h₀)) := by
      calc ‖y'₂ - spatialProj4 (F s_base)‖
          ≤ ‖y'₂‖ + ‖spatialProj4 (F s_base)‖ := norm_sub_le _ _
        _ ≤ h₀ / 64 + (1 / 31 : ℝ) * h₀ := by dsimp [r] at hy'₂; linarith
        _ ≤ (5 / 8 : ℝ) * (-h₀ / 4 - (-h₀)) := by linarith
    have hsl2_b : ‖y'₂ - y'₂‖ ≤ (5 / 8 : ℝ) * (T_hi - (-h₀ / 4)) := by
      rw [sub_self, norm_zero]; positivity
    obtain ⟨σ_b, hσ_b_smooth, hσ_b0, _, hσ_b2, hσ_b_slope, hσ_b_approx⟩ :=
      exists_threePoint_spatial_curve4 ht0_b ht1_b hε_tol0_pos hsl1_b hsl2_b
    obtain ⟨β₀, hβ₀_def, hβ₀_smooth, hβ₀_0, hβ₀_1, _, hβ₀_cone⟩ :=
      reparam_spatial_curve_on_unit4 (ht0_b.trans ht1_b) hσ_b_smooth hσ_b_slope
    -- Check β₀ ([0, 1]) ⊆ ball 0 R₀ and c.symm ⁻¹' range ι
    have hβ₀_in : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        β₀ u ∈ Metric.ball (0 : Vec4) R₀ ∧ c.symm (β₀ u) ∈ Set.range ι := by
      intro u hu
      rw [hβ₀_def u]
      let t_u : ℝ := -h₀ + u * (T_hi - (-h₀))
      have htu_lo : -h₀ ≤ t_u := by
        dsimp [t_u]
        have : 0 ≤ u * (T_hi - (-h₀)) := mul_nonneg hu.1 (by linarith)
        linarith
      have htu_hi : t_u ≤ T_hi := by
        dsimp [t_u]
        have : u * (T_hi - (-h₀)) ≤ T_hi - (-h₀) :=
          mul_le_of_le_one_left (by linarith) hu.2
        linarith
      by_cases hmid : t_u ≤ -h₀ / 4
      · -- On [-h₀, -h₀ / 4], apply h_stepA!
        have hL_bd : ‖brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi
            (spatialProj4 (F s_base)) y'₂ y'₂ t_u‖ ≤ h₀ / 10 := by
          refine (norm_brokenSpatialLine4_le (B := h₀ / 30) ht0_b ht1_b
            ?_ ?_ ?_ htu_lo htu_hi).trans (by linarith)
          · linarith
          · dsimp [r] at hy'₂; linarith
          · dsimp [r] at hy'₂; linarith
        have hσ_lt : ‖σ_b t_u‖ < h₀ / 8 := by
          have hap : ‖σ_b t_u - brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi
              (spatialProj4 (F s_base)) y'₂ y'₂ t_u‖ < h₀ / 64 :=
            (hσ_b_approx t_u).trans_le (min_le_right _ _)
          have htri : ‖σ_b t_u‖ ≤ ‖σ_b t_u - brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi
              (spatialProj4 (F s_base)) y'₂ y'₂ t_u‖ +
              ‖brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi
                (spatialProj4 (F s_base)) y'₂ y'₂ t_u‖ := by
            simpa only [sub_add_cancel] using norm_add_le
              (σ_b t_u - brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi
                (spatialProj4 (F s_base)) y'₂ y'₂ t_u)
              (brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi
                (spatialProj4 (F s_base)) y'₂ y'₂ t_u)
          linarith
        exact h_stepA t_u (σ_b t_u) htu_lo (by linarith) hσ_lt.le (by linarith)
      · -- On (-h₀ / 4, T_hi], brokenSpatialLine4 = y'₂ and σ_b t_u is within ε_seg / 2 of y'₂!
        push Not at hmid
        have hL_eq : brokenSpatialLine4 (-h₀) (-h₀ / 4) T_hi
            (spatialProj4 (F s_base)) y'₂ y'₂ t_u = y'₂ := by
          dsimp [brokenSpatialLine4]
          simp only [not_le.mpr hmid, ↓reduceIte, sub_self, smul_zero, add_zero]
        have hap : ‖σ_b t_u - y'₂‖ < ε_seg / 2 := by
          have h1 := hσ_b_approx t_u
          rw [hL_eq] at h1
          exact h1.trans_le (min_le_left _ _)
        have hball_u : joinTimeSpatial4 t_u (σ_b t_u) ∈ Metric.ball (0 : Vec4) R₀ := by
          rw [Metric.mem_ball, dist_zero_right]
          have hσ_norm : ‖σ_b t_u‖ ≤ h₀ / 64 + h₀ / 64 := by
            have h1 : ‖σ_b t_u - y'₂‖ < h₀ / 64 := by
              have h0 := hσ_b_approx t_u; rw [hL_eq] at h0
              exact h0.trans_le (min_le_right _ _)
            have htri : ‖σ_b t_u‖ ≤ ‖σ_b t_u - y'₂‖ + ‖y'₂‖ := by
              simpa only [sub_add_cancel] using norm_add_le (σ_b t_u - y'₂) y'₂
            dsimp [r] at hy'₂; linarith
          have habs_tu : |t_u| ≤ h₀ / 4 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
          calc ‖joinTimeSpatial4 t_u (σ_b t_u)‖ ≤ |t_u| + ‖σ_b t_u‖ := norm_joinTimeSpatial4_le _ _
            _ < R₀ := by linarith
        have hthick : joinTimeSpatial4 t_u (σ_b t_u) ∈ Metric.thickening ε_seg
            ((fun t : ℝ => joinTimeSpatial4 t y'₂) '' Set.Icc (-h₀ / 4) T_hi) := by
          rw [Metric.mem_thickening_iff]
          refine ⟨joinTimeSpatial4 t_u y'₂, ⟨t_u, ⟨hmid.le, htu_hi⟩, rfl⟩, ?_⟩
          rw [dist_eq_norm]
          have hdiff : joinTimeSpatial4 t_u (σ_b t_u) - joinTimeSpatial4 t_u y'₂ =
              joinTimeSpatial4 0 (σ_b t_u - y'₂) := by
            ext a; fin_cases a <;> simp [joinTimeSpatial4, mkVec4]
          rw [hdiff]
          calc ‖joinTimeSpatial4 0 (σ_b t_u - y'₂)‖
              ≤ |0| + ‖σ_b t_u - y'₂‖ := norm_joinTimeSpatial4_le _ _
            _ < ε_seg := by rw [abs_zero]; linarith
        exact ⟨hball_u, (hε_seg_sub hthick).2⟩
    -- Obtain endpoint x_Thi ∈ M with ι x_Thi = c.symm (joinTimeSpatial4 T_hi y'₂)
    have hThi_ball : joinTimeSpatial4 T_hi y'₂ ∈ Metric.ball (0 : Vec4) R₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      have habs : |T_hi| ≤ h₀ / 8 := by rw [abs_le]; exact ⟨by linarith [hT_lo], hT_hi⟩
      calc ‖joinTimeSpatial4 T_hi y'₂‖ ≤ |T_hi| + ‖y'₂‖ := norm_joinTimeSpatial4_le _ _
        _ < R₀ := by dsimp [r] at hy'₂; linarith
    obtain ⟨x_Thi, hx_Thi_eq⟩ := hseg_in T_hi ⟨by linarith, le_rfl⟩
    have hx_Thi_src : ι x_Thi ∈ c.source := by
      rw [hx_Thi_eq]; exact c.map_target (hball_target hThi_ball)
    have hc_x_Thi : c (ι x_Thi) = joinTimeSpatial4 T_hi y'₂ := by
      rw [hx_Thi_eq, c.right_inv (hball_target hThi_ball)]
    -- Now build 3-point target curve α₁ from q_base through (z₀, y'₁) to (T_hi, y'₂)!
    have ht0_a : -h₀ < z₀ := by linarith
    have ht1_a : z₀ < T_hi := by linarith [norm_nonneg (y'₂ - y'₁)]
    have hsl1_a : ‖y'₁ - spatialProj4 (F s_base)‖ ≤ (5 / 8 : ℝ) * (z₀ - (-h₀)) := by
      calc ‖y'₁ - spatialProj4 (F s_base)‖
          ≤ ‖y'₁‖ + ‖spatialProj4 (F s_base)‖ := norm_sub_le _ _
        _ ≤ h₀ / 64 + (1 / 31 : ℝ) * h₀ := by dsimp [r] at hy'₁; linarith
        _ ≤ (5 / 8 : ℝ) * (z₀ - (-h₀)) := by linarith
    have hsl2_a : ‖y'₂ - y'₁‖ ≤ (5 / 8 : ℝ) * (T_hi - z₀) := by linarith
    obtain ⟨σ_a, hσ_a_smooth, hσ_a0, hσ_a1, hσ_a2, hσ_a_slope, hσ_a_approx⟩ :=
      exists_threePoint_spatial_curve4 ht0_a ht1_a (by positivity : 0 < h₀) hsl1_a hsl2_a
    obtain ⟨α₁, hα₁_def, hα₁_smooth, hα₁_0, hα₁_1, hα₁_mid, hα₁_cone⟩ :=
      reparam_spatial_curve_on_unit4 (ht0_a.trans ht1_a) hσ_a_smooth hσ_a_slope
    have hβ₀_0_eq : β₀ 0 = c (ι x_base) := by
      rw [hβ₀_0, hσ_b0, hc_x_base, ← hbase_0, joinTimeSpatial4_spatialProj4]
    have hβ₀_1_eq : β₀ 1 = c (ι x_Thi) := by rw [hβ₀_1, hσ_b2, hc_x_Thi]
    have hα₁_0_eq : α₁ 0 = c (ι x_base) := by
      rw [hα₁_0, hσ_a0, hc_x_base, ← hbase_0, joinTimeSpatial4_spatialProj4]
    have hα₁_1_eq : α₁ 1 = c (ι x_Thi) := by rw [hα₁_1, hσ_a2, hc_x_Thi]
    have hα₁_ball : ∀ u ∈ Set.Icc (0 : ℝ) 1, α₁ u ∈ Metric.ball (0 : Vec4) R₀ := by
      intro u hu
      rw [hα₁_def u]
      let t_u : ℝ := -h₀ + u * (T_hi - (-h₀))
      have htu_lo : -h₀ ≤ t_u := by
        dsimp [t_u]
        have : 0 ≤ u * (T_hi - (-h₀)) := mul_nonneg hu.1 (by linarith)
        linarith
      have htu_hi : t_u ≤ T_hi := by
        dsimp [t_u]
        have : u * (T_hi - (-h₀)) ≤ T_hi - (-h₀) :=
          mul_le_of_le_one_left (by linarith) hu.2
        linarith
      have hL_bd : ‖brokenSpatialLine4 (-h₀) z₀ T_hi
          (spatialProj4 (F s_base)) y'₁ y'₂ t_u‖ ≤ h₀ := by
        refine (norm_brokenSpatialLine4_le (B := h₀ / 30) ht0_a ht1_a
          ?_ ?_ ?_ htu_lo htu_hi).trans (by linarith)
        · linarith
        · dsimp [r] at hy'₁; linarith
        · dsimp [r] at hy'₂; linarith
      have hσ_bd : ‖σ_a t_u‖ ≤ 2 * h₀ := by
        have hap := hσ_a_approx t_u
        have htri : ‖σ_a t_u‖ ≤ ‖σ_a t_u - brokenSpatialLine4 (-h₀) z₀ T_hi
            (spatialProj4 (F s_base)) y'₁ y'₂ t_u‖ +
            ‖brokenSpatialLine4 (-h₀) z₀ T_hi
              (spatialProj4 (F s_base)) y'₁ y'₂ t_u‖ := by
          simpa only [sub_add_cancel] using norm_add_le
            (σ_a t_u - brokenSpatialLine4 (-h₀) z₀ T_hi
              (spatialProj4 (F s_base)) y'₁ y'₂ t_u)
            (brokenSpatialLine4 (-h₀) z₀ T_hi
              (spatialProj4 (F s_base)) y'₁ y'₂ t_u)
        linarith
      rw [Metric.mem_ball, dist_zero_right]
      have habs_tu : |t_u| ≤ h₀ := by rw [abs_le]; exact ⟨htu_lo, by linarith⟩
      calc ‖joinTimeSpatial4 t_u (σ_a t_u)‖ ≤ |t_u| + ‖σ_a t_u‖ := norm_joinTimeSpatial4_le _ _
        _ ≤ h₀ + 2 * h₀ := by linarith
        _ < R₀ := by linarith
    have hall := linear_cone_homotopy_mem_range4 h_ext h_diam hc_atlas hR₀_pos hball_target
      hM_near hx_base_src hx_Thi_src hT_x_base hβ₀_smooth hα₁_smooth hβ₀_0_eq hβ₀_1_eq
      hα₁_0_eq hα₁_1_eq (fun u hu => (hβ₀_in u hu).1) hα₁_ball (fun u hu => (hβ₀_in u hu).2)
      (fun u _ => hβ₀_cone u) (fun u _ => hα₁_cone u)
    obtain ⟨hu_mid, hval_mid⟩ := hα₁_mid z₀ ⟨ht0_a.le, ht1_a.le⟩
    have hmem_mid := hall _ hu_mid
    rwa [hval_mid, hσ_a1] at hmem_mid
  -- Define first-exit set E(y') and f₀(y') = sInf (E y') on closedBall (0 : Vec3) r
  let cp₀ := pullbackChart4 h_ext c hc_atlas x_base
  let E : Vec3 → Set ℝ := fun y' =>
    {t ∈ Set.Icc (-h₀ / 4) (h₀ / 8) | c.symm (joinTimeSpatial4 t y') ∉ Set.range ι}
  let f₀ : Vec3 → ℝ := fun y' => sInf (E y')
  have hc_symm_zero_not : c.symm 0 ∉ Set.range ι := by
    rw [← hc_zero, c.left_inv hp_src]; exact hp_not_range
  have hE_props : ∀ y' ∈ Metric.closedBall (0 : Vec3) r,
      IsCompact (E y') ∧ (E y').Nonempty ∧
      f₀ y' ∈ E y' ∧
      -2 * ‖y'‖ ≤ f₀ y' ∧ f₀ y' ≤ 2 * ‖y'‖ ∧
      ∀ t ∈ Set.Ico (-h₀ / 4) (f₀ y'), c.symm (joinTimeSpatial4 t y') ∈ Set.range ι := by
    intro y' hy'
    have hy'_norm : ‖y'‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hy'
    have hline_ball : ∀ t ∈ Set.Icc (-h₀ / 4) (h₀ / 8),
        joinTimeSpatial4 t y' ∈ Metric.ball (0 : Vec4) R₀ := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right]
      have habs : |t| ≤ h₀ / 4 := by rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      calc ‖joinTimeSpatial4 t y'‖ ≤ |t| + ‖y'‖ := norm_joinTimeSpatial4_le _ _
        _ < R₀ := by dsimp [r] at hy'_norm; linarith
    have hE_eq_compl : E y' =
        Set.Icc (-h₀ / 4) (h₀ / 8) \
          ((fun t : ℝ => joinTimeSpatial4 t y') ⁻¹' cp₀.target) := by
      ext t
      simp only [E, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_preimage]
      constructor
      · intro ⟨ht, hnot⟩
        exact ⟨ht, fun hcp => hnot hcp.2⟩
      · intro ⟨ht, hnot_cp⟩
        exact ⟨ht, fun hmem => hnot_cp ⟨hball_target (hline_ball t ht), hmem⟩⟩
    have hE_closed : IsClosed (E y') := by
      rw [hE_eq_compl]
      exact isClosed_Icc.sdiff
        (cp₀.open_target.preimage (continuous_joinTimeSpatial4.comp
          (continuous_id.prodMk continuous_const)))
    have hE_comp : IsCompact (E y') := isCompact_Icc.of_isClosed_subset hE_closed fun _ ht => ht.1
    -- Any T_hi ∈ (2 ‖y'‖, h₀ / 8] intersects E y' (otherwise P₁ = (0, 0) contradicts h_stepB!)
    have hE_hit_le : ∀ T_hi : ℝ, 2 * ‖y'‖ < T_hi → T_hi ≤ h₀ / 8 →
        ∃ t ∈ E y', t ≤ T_hi := by
      intro T_hi hT_gt hT_le
      by_contra hno
      push Not at hno
      have hseg : ∀ t ∈ Set.Icc (-h₀ / 4) T_hi,
          c.symm (joinTimeSpatial4 t y') ∈ Set.range ι := by
        intro t ht
        by_contra hnot
        have ht_E : t ∈ E y' := ⟨⟨ht.1, ht.2.trans hT_le⟩, hnot⟩
        exact not_lt_of_ge ht.2 (hno t ht_E)
      have h0_in := h_stepB 0 T_hi 0 y' (by linarith) (by linarith)
        (by linarith [norm_nonneg y']) hT_le (by rw [norm_zero]; exact hr_pos.le) hy'_norm
        (by simpa using hT_gt) hseg
      have hj0 : joinTimeSpatial4 0 0 = 0 := by ext a; fin_cases a <;> simp [joinTimeSpatial4, mkVec4]
      rw [hj0] at h0_in
      exact hc_symm_zero_not h0_in
    have h2y_lt : 2 * ‖y'‖ < h₀ / 8 := by dsimp [r] at hy'_norm; linarith
    obtain ⟨t_ex, ht_ex_E, _⟩ := hE_hit_le (h₀ / 8) h2y_lt le_rfl
    have hE_ne : (E y').Nonempty := ⟨t_ex, ht_ex_E⟩
    have hf₀_mem : f₀ y' ∈ E y' := hE_closed.csInf_mem hE_ne hE_comp.bddBelow
    -- Lower bound -2 ‖y'‖ ≤ f₀ y' from Step A
    have hf₀_lo : -2 * ‖y'‖ ≤ f₀ y' := by
      apply le_csInf hE_ne
      intro t ⟨ht_Icc, ht_not⟩
      by_contra hlt
      push Not at hlt
      have ht_in := (h_stepA t y' (by linarith [ht_Icc.1]) (by linarith [norm_nonneg y'])
        (by dsimp [r] at hy'_norm; linarith) (by linarith)).2
      exact ht_not ht_in
    -- Upper bound f₀ y' ≤ 2 ‖y'‖
    have hf₀_hi : f₀ y' ≤ 2 * ‖y'‖ := by
      by_contra hgt
      push Not at hgt
      let T_mid : ℝ := min (h₀ / 8) ((2 * ‖y'‖ + f₀ y') / 2)
      obtain ⟨t_hit, ht_hit_E, ht_hit_le⟩ := hE_hit_le T_mid
        (lt_min h2y_lt (by linarith)) (min_le_left _ _)
      have hf₀_le_hit : f₀ y' ≤ t_hit := csInf_le hE_comp.bddBelow ht_hit_E
      have : T_mid ≤ (2 * ‖y'‖ + f₀ y') / 2 := min_le_right _ _
      linarith
    have hbelow_in : ∀ t ∈ Set.Ico (-h₀ / 4) (f₀ y'),
        c.symm (joinTimeSpatial4 t y') ∈ Set.range ι := by
      intro t ⟨ht1, ht2⟩
      by_contra hnot
      have ht_E : t ∈ E y' := ⟨⟨ht1, ht2.le.trans hf₀_mem.1.2⟩, hnot⟩
      exact not_lt_of_ge (csInf_le hE_comp.bddBelow ht_E) ht2
    exact ⟨hE_comp, hE_ne, hf₀_mem, hf₀_lo, hf₀_hi, hbelow_in⟩
  -- f₀ 0 = 0
  have hf₀_zero : f₀ 0 = 0 := by
    obtain ⟨_, _, _, hlo, hhi, _⟩ := hE_props 0 (Metric.mem_closedBall_self hr_pos.le)
    rw [norm_zero, mul_zero] at hlo hhi
    linarith
  -- 2-Lipschitz bound on closedBall (0 : Vec3) r via Step B
  have hf₀_lip : ∀ y'₁ ∈ Metric.closedBall (0 : Vec3) r,
      ∀ y'₂ ∈ Metric.closedBall (0 : Vec3) r,
      |f₀ y'₁ - f₀ y'₂| ≤ 2 * ‖y'₁ - y'₂‖ := by
    have hone_side : ∀ y'₁ ∈ Metric.closedBall (0 : Vec3) r,
        ∀ y'₂ ∈ Metric.closedBall (0 : Vec3) r,
        f₀ y'₂ - f₀ y'₁ ≤ 2 * ‖y'₂ - y'₁‖ := by
      intro y'₁ hy'₁ y'₂ hy'₂
      by_contra hgt
      push Not at hgt
      have hy'₁_n : ‖y'₁‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hy'₁
      have hy'₂_n : ‖y'₂‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hy'₂
      obtain ⟨_, _, hf₁_E, hf₁_lo, hf₁_hi, _⟩ := hE_props y'₁ hy'₁
      obtain ⟨_, _, hf₂_E, hf₂_lo, hf₂_hi, hf₂_below⟩ := hE_props y'₂ hy'₂
      let T_mid : ℝ := (f₀ y'₂ + (f₀ y'₁ + 2 * ‖y'₂ - y'₁‖)) / 2
      have hT_gt : f₀ y'₁ + 2 * ‖y'₂ - y'₁‖ < T_mid := by dsimp [T_mid]; linarith
      have hT_lt_f2 : T_mid < f₀ y'₂ := by dsimp [T_mid]; linarith
      have hf₁_bds : -h₀ / 8 ≤ f₀ y'₁ ∧ f₀ y'₁ ≤ h₀ / 8 := by
        dsimp [r] at hy'₁_n; exact ⟨by linarith, by linarith⟩
      have hf₂_bds : -h₀ / 8 ≤ f₀ y'₂ ∧ f₀ y'₂ ≤ h₀ / 8 := by
        dsimp [r] at hy'₂_n; exact ⟨by linarith, by linarith⟩
      have hT_bds : -h₀ / 8 ≤ T_mid ∧ T_mid ≤ h₀ / 8 := by
        refine ⟨by linarith [norm_nonneg (y'₂ - y'₁)], by linarith⟩
      have hseg : ∀ t ∈ Set.Icc (-h₀ / 4) T_mid,
          c.symm (joinTimeSpatial4 t y'₂) ∈ Set.range ι :=
        fun t ht => hf₂_below t ⟨ht.1, ht.2.trans_lt hT_lt_f2⟩
      have h_in := h_stepB (f₀ y'₁) T_mid y'₁ y'₂ hf₁_bds.1 hf₁_bds.2 hT_bds.1 hT_bds.2
        hy'₁_n hy'₂_n hT_gt hseg
      exact hf₁_E.2 h_in
    intro y'₁ hy'₁ y'₂ hy'₂
    rw [abs_le]
    have h1 := hone_side y'₁ hy'₁ y'₂ hy'₂
    have h2 := hone_side y'₂ hy'₂ y'₁ hy'₁
    rw [norm_sub_rev y'₂ y'₁] at h1
    exact ⟨by linarith, by linarith⟩
  -- Extend f₀ to global 2-Lipschitz f : Vec3 → ℝ
  obtain ⟨f, hf_lip, hf_eq⟩ := exists_mcshane_extension_vec3 hr_pos hf₀_lip
  have hf_zero : f 0 = 0 := by
    rw [hf_eq 0 (Metric.mem_closedBall_self hr_pos.le), hf₀_zero]
  -- Collar inclusions
  have hK_ball : closedUnderGraphCollar4 f r (2 * τ₀) ⊆ Metric.ball (0 : Vec4) R₀ := by
    intro y hy
    rcases hy with ⟨hy'_ball, hy₀_lo, hy₀_hi⟩
    have hy'_n : ‖spatialProj4 y‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy'_ball
    have hf_bd : |f (spatialProj4 y)| ≤ 2 * r := by
      rw [hf_eq _ hy'_ball]
      obtain ⟨_, _, _, hlo, hhi, _⟩ := hE_props _ hy'_ball
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have habs_y0 : |y 0| ≤ 4 * r := by
      have : r = τ₀ := rfl
      rw [abs_le] at hf_bd ⊢
      exact ⟨by linarith, by linarith⟩
    rw [Metric.mem_ball, dist_zero_right, ← joinTimeSpatial4_spatialProj4 y]
    calc ‖joinTimeSpatial4 (y 0) (spatialProj4 y)‖
        ≤ |y 0| + ‖spatialProj4 y‖ := norm_joinTimeSpatial4_le _ _
      _ ≤ 5 * r := by linarith
      _ < R₀ := by dsimp [r]; linarith
  have hU_range : underGraphCollar4 f r (2 * τ₀) ⊆ c.symm ⁻¹' Set.range ι := by
    intro y hy
    rcases hy with ⟨hy'_ball, hy₀_lo, hy₀_hi⟩
    have hy'_cb : spatialProj4 y ∈ Metric.closedBall (0 : Vec3) r :=
      Metric.ball_subset_closedBall hy'_ball
    have hy'_n : ‖spatialProj4 y‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy'_cb
    rw [hf_eq _ hy'_cb] at hy₀_lo hy₀_hi
    obtain ⟨_, _, _, hf_lo, _, hbelow_in⟩ := hE_props (spatialProj4 y) hy'_cb
    have hy₀_ge : -h₀ / 4 ≤ y 0 := by
      dsimp [r, τ₀] at hy'_n hy₀_lo hf_lo
      linarith
    have hmem := hbelow_in (y 0) ⟨hy₀_ge, hy₀_hi⟩
    rwa [joinTimeSpatial4_spatialProj4 y] at hmem
  have hgraph_exit : ∀ y' ∈ Metric.closedBall (0 : Vec3) r,
      joinTimeSpatial4 (f y') y' ∈ Metric.ball (0 : Vec4) R₀ ∧
        c.symm (joinTimeSpatial4 (f y') y') ∉ Set.range ι := by
    intro y' hy'
    have hy'_n : ‖y'‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hy'
    obtain ⟨_, _, hf_E, hf_lo, hf_hi, _⟩ := hE_props y' hy'
    rw [hf_eq y' hy']
    refine ⟨?_, hf_E.2⟩
    rw [Metric.mem_ball, dist_zero_right]
    have habs_f : |f₀ y'| ≤ 2 * r := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
    calc ‖joinTimeSpatial4 (f₀ y') y'‖ ≤ |f₀ y'| + ‖y'‖ := norm_joinTimeSpatial4_le _ _
      _ ≤ 3 * r := by linarith
      _ < R₀ := by dsimp [r]; linarith
  -- Global time-orientation sign g_ext(dι(T(x)), ∂_{y₀}) < 0 on underGraphCollar4 f r (2 * τ₀)
  have hT_collar : ∀ x : M, ι x ∈ c.source → c (ι x) ∈ underGraphCollar4 f r (2 * τ₀) →
      g_ext.form (ι x) (mfderiv I₄ I₄ ι x (T.vec x))
        (AtlasChart.field c (basisVec4 0) (ι x)) < 0 := by
    -- Pick a stem point s_col ∈ (1 - δ_s, 1) close to 1 so F s_col ∈ underGraphCollar4 f r (2 * τ₀)
    let s_col : ℝ := max s_base (1 - τ₀ / (4 * c_vel))
    have hs_col_Ioo : s_col ∈ Set.Ioo (1 - δ_s) 1 := by
      refine ⟨lt_of_lt_of_le hs_base_Ioo.1 (le_max_left _ _),
        max_lt hs_base_Ioo.2 (by linarith [div_pos hτ₀_pos (by positivity : 0 < 4 * c_vel)])⟩
    have hs_col_Ico : s_col ∈ Set.Ico (1 - δ_s) 1 := ⟨hs_col_Ioo.1.le, hs_col_Ioo.2⟩
    obtain ⟨hm_col_lo, hm_col_hi, hm_col_sp⟩ := hstem_mvt s_col hs_col_Ico
    have hF_col_neg : F s_col 0 < 0 := by
      have : 0 < (31 / 32 : ℝ) * c_vel * (1 - s_col) := by
        have : 0 < 1 - s_col := sub_pos.mpr hs_col_Ioo.2
        positivity
      linarith
    have hF_col_small : -(F s_col 0) ≤ τ₀ / 2 := by
      have h1s : 1 - s_col ≤ τ₀ / (4 * c_vel) := by
        have : 1 - τ₀ / (4 * c_vel) ≤ s_col := le_max_right _ _
        linarith
      calc -(F s_col 0) ≤ (33 / 32 : ℝ) * c_vel * (1 - s_col) := hm_col_hi
        _ ≤ (33 / 32 : ℝ) * c_vel * (τ₀ / (4 * c_vel)) :=
          mul_le_mul_of_nonneg_left h1s (by positivity)
        _ = (33 / 128 : ℝ) * τ₀ := by field_simp [hc_vel_pos.ne']; ring
        _ ≤ τ₀ / 2 := by linarith
    have hF_col_in_U : F s_col ∈ underGraphCollar4 f r (2 * τ₀) := by
      have hsp_lt_r : ‖spatialProj4 (F s_col)‖ < r := by
        have : τ₀ = r := rfl
        linarith
      have hsp_cb : spatialProj4 (F s_col) ∈ Metric.closedBall (0 : Vec3) r := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hsp_lt_r.le
      obtain ⟨_, _, _, hf_lo, hf_hi, _⟩ := hE_props (spatialProj4 (F s_col)) hsp_cb
      refine ⟨by simpa [dist_zero_right] using hsp_lt_r, ?_, ?_⟩
      · rw [hf_eq _ hsp_cb]; linarith
      · rw [hf_eq _ hsp_cb]; linarith
    obtain ⟨x_col, _, hx_col_src, hc_x_col, hT_x_col⟩ := hstem_x s_col hs_col_Ico
    -- Connect F s_col to c (ι x) in underGraphCollar4 f r (2 * τ₀) via shear coordinates
    intro x hx_src hy_U
    let cp := pullbackChart4 h_ext c hc_atlas x_col
    have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
      pullbackChart4_mem_maximalAtlas h_ext c hc_atlas x_col
    let y₀_a : Vec4 := F s_col
    let y₀_b : Vec4 := c (ι x)
    let s_a : ℝ := f (spatialProj4 y₀_a) - y₀_a 0
    let s_b : ℝ := f (spatialProj4 y₀_b) - y₀_b 0
    let z'_a : Vec3 := spatialProj4 y₀_a
    let z'_b : Vec3 := spatialProj4 y₀_b
    have hsa_Ioo : s_a ∈ Set.Ioo 0 (2 * τ₀) := by
      rcases hF_col_in_U with ⟨_, h1, h2⟩
      exact ⟨by dsimp [s_a, y₀_a]; linarith, by dsimp [s_a, y₀_a]; linarith⟩
    have hsb_Ioo : s_b ∈ Set.Ioo 0 (2 * τ₀) := by
      rcases hy_U with ⟨_, h1, h2⟩
      exact ⟨by dsimp [s_b, y₀_b]; linarith, by dsimp [s_b, y₀_b]; linarith⟩
    have hza_ball : ‖z'_a‖ < r := by
      simpa [Metric.mem_ball, dist_zero_right] using hF_col_in_U.1
    have hzb_ball : ‖z'_b‖ < r := by
      simpa [Metric.mem_ball, dist_zero_right] using hy_U.1
    let γ_y : ℝ → Vec4 := fun lam =>
      let z' := (1 - lam) • z'_a + lam • z'_b
      let s_l := (1 - lam) * s_a + lam * s_b
      joinTimeSpatial4 (f z' - s_l) z'
    have hγ_y_cont : Continuous γ_y := by
      have hz_cont : Continuous (fun lam : ℝ => (1 - lam) • z'_a + lam • z'_b) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hsl_cont : Continuous (fun lam : ℝ => (1 - lam) * s_a + lam * s_b) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      exact continuous_joinTimeSpatial4.comp
        (((hf_lip.continuous.comp hz_cont).sub hsl_cont).prodMk hz_cont)
    have hγ_y_in_U : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        γ_y lam ∈ underGraphCollar4 f r (2 * τ₀) := by
      intro lam hlam
      let z' := (1 - lam) • z'_a + lam • z'_b
      let s_l := (1 - lam) * s_a + lam * s_b
      have hz'_lt : ‖z'‖ < r := by
        calc ‖(1 - lam) • z'_a + lam • z'_b‖
            ≤ ‖(1 - lam) • z'_a‖ + ‖lam • z'_b‖ := norm_add_le _ _
          _ = (1 - lam) * ‖z'_a‖ + lam * ‖z'_b‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [hlam.2]), abs_of_nonneg hlam.1]
          _ < (1 - lam) * r + lam * r := by
            by_cases hl0 : lam = 0
            · subst hl0; linarith
            · have hpos : 0 < lam := lt_of_le_of_ne hlam.1 (Ne.symm hl0)
              have h1 : (1 - lam) * ‖z'_a‖ ≤ (1 - lam) * r :=
                mul_le_mul_of_nonneg_left hza_ball.le (by linarith [hlam.2])
              have h2 : lam * ‖z'_b‖ < lam * r := mul_lt_mul_of_pos_left hzb_ball hpos
              linarith
          _ = r := by ring
      have hsl_Ioo : s_l ∈ Set.Ioo 0 (2 * τ₀) := by
        dsimp [s_l]
        by_cases hl0 : lam = 0
        · subst hl0; simpa using hsa_Ioo
        · have hpos : 0 < lam := lt_of_le_of_ne hlam.1 (Ne.symm hl0)
          refine ⟨?_, ?_⟩
          · have h1 : 0 ≤ (1 - lam) * s_a := mul_nonneg (by linarith [hlam.2]) hsa_Ioo.1.le
            have h2 : 0 < lam * s_b := mul_pos hpos hsb_Ioo.1
            linarith
          · have h1 : (1 - lam) * s_a ≤ (1 - lam) * (2 * τ₀) :=
              mul_le_mul_of_nonneg_left hsa_Ioo.2.le (by linarith [hlam.2])
            have h2 : lam * s_b < lam * (2 * τ₀) := mul_lt_mul_of_pos_left hsb_Ioo.2 hpos
            linarith
      refine ⟨?_, ?_, ?_⟩
      · simp only [γ_y, spatialProj4_joinTimeSpatial4, dist_zero_right]
        exact hz'_lt
      · simp only [γ_y, spatialProj4_joinTimeSpatial4, joinTimeSpatial4_zero]
        linarith [hsl_Ioo.2]
      · simp only [γ_y, spatialProj4_joinTimeSpatial4, joinTimeSpatial4_zero]
        linarith [hsl_Ioo.1]
    have hγ_y_cp : ∀ lam ∈ Set.Icc (0 : ℝ) 1, γ_y lam ∈ cp.target := fun lam hlam =>
      ⟨hball_target (hK_ball (underGraphCollar4_subset_closed f r (2 * τ₀) (hγ_y_in_U lam hlam))),
        hU_range (hγ_y_in_U lam hlam)⟩
    let β_m : ℝ → M := fun lam => cp.symm (γ_y lam)
    have hβ_m_cont : ContinuousOn β_m (Set.Icc (0 : ℝ) 1) :=
      cp.continuousOn_symm.comp hγ_y_cont.continuousOn hγ_y_cp
    have hβ_m_0 : β_m 0 = x_col := by
      apply h_ext.injective
      rw [pullbackChart4_symm_ι h_ext c hc_atlas x_col (hγ_y_cp 0 ⟨le_rfl, zero_le_one⟩)]
      have h0 : γ_y 0 = F s_col := by
        dsimp [γ_y, z'_a, s_a, y₀_a]
        simp [joinTimeSpatial4_spatialProj4]
      rw [h0, ← hc_x_col, c.left_inv hx_col_src]
    have hβ_m_1 : β_m 1 = x := by
      apply h_ext.injective
      rw [pullbackChart4_symm_ι h_ext c hc_atlas x_col (hγ_y_cp 1 ⟨zero_le_one, le_rfl⟩)]
      have h1 : γ_y 1 = c (ι x) := by
        dsimp [γ_y, z'_b, s_b, y₀_b]
        simp [joinTimeSpatial4_spatialProj4]
      rw [h1, c.left_inv hx_src]
    let φ : ℝ → ℝ := fun lam =>
      g_ext.form (ι (β_m lam)) (mfderiv I₄ I₄ ι (β_m lam) (T.vec (β_m lam)))
        (AtlasChart.field c (basisVec4 0) (ι (β_m lam)))
    have hφ_contOn : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
      let v_T : ℝ → Vec4 := fun lam => mvfderiv I₄ cp (β_m lam) (T.vec (β_m lam))
      have hvT_cont : ContinuousOn v_T (Set.Icc (0 : ℝ) 1) := by
        intro lam hlam
        have hbm_src : β_m lam ∈ cp.source := cp.map_target (hγ_y_cp lam hlam)
        let secT : M → TangentBundle I₄ M := fun q => TotalSpace.mk' Vec4 q (T.vec q)
        have htm_cont : ContinuousAt (tangentMap I₄ I₄ cp) (secT (β_m lam)) :=
          ((contMDiffAt_of_mem_maximalAtlas hcp hbm_src).contMDiffAt_tangentMap
            (m := 0) (by simp)).continuousAt
        have hsnd_cont : Continuous (fun z : TangentBundle I₄ Vec4 => z.2) :=
          (contMDiff_snd_tangentBundle_modelSpace (n := 1) Vec4 I₄).continuous
        have hvT_eq : v_T = fun τ => (tangentMap I₄ I₄ cp (secT (β_m τ))).2 := by ext τ; rfl
        rw [hvT_eq]
        exact (hsnd_cont.continuousAt.comp (htm_cont.comp T.continuous_vec.continuousAt)).comp_continuousWithinAt
          (hβ_m_cont lam hlam)
      have hφ_eq : Set.EqOn φ
          (fun lam => ∑ a : Fin 4, cMetricInChart4 g_ext c (γ_y lam) a 0 * v_T lam a)
          (Set.Icc (0 : ℝ) 1) := by
        intro lam hlam
        have hbm_src : β_m lam ∈ cp.source := cp.map_target (hγ_y_cp lam hlam)
        have hι_eq : ι (β_m lam) = c.symm (γ_y lam) :=
          pullbackChart4_symm_ι h_ext c hc_atlas x_col (hγ_y_cp lam hlam)
        have hT_frame : T.vec (β_m lam) = AtlasChart.field cp (v_T lam) (β_m lam) :=
          (AtlasConnection.frame_velocity cp hcp (β_m lam) hbm_src (T.vec (β_m lam))).symm
        have hpush_T : mfderiv I₄ I₄ ι (β_m lam) (T.vec (β_m lam)) =
            AtlasChart.field c (v_T lam) (c.symm (γ_y lam)) := by
          rw [hT_frame, mfderiv_ι_field_pullbackChart4 h_ext c hc_atlas x_col hbm_src (v_T lam),
            hι_eq]
        dsimp [φ]
        rw [hpush_T]
        conv_lhs => rw [hι_eq]
        rw [cMetricInChart4_form_field4 g_ext c (hγ_y_cp lam hlam).1 (v_T lam) (basisVec4 0)]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [basisVec4_apply]
      refine (continuousOn_finsetSum Finset.univ fun a _ => ?_).congr hφ_eq
      have hMa0 : ContinuousOn (fun lam => cMetricInChart4 g_ext c (γ_y lam) a 0)
          (Set.Icc (0 : ℝ) 1) :=
        (cMetricInChart4_continuousOn g_ext c hc_atlas a 0).comp hγ_y_cont.continuousOn
          fun lam hlam => (hγ_y_cp lam hlam).1
      exact hMa0.mul ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) a).comp_continuousOn hvT_cont)
    have hφ_ne : ∀ lam ∈ Set.Icc (0 : ℝ) 1, φ lam ≠ 0 := by
      intro lam hlam hzero
      have hT_time : g_ext.form (ι (β_m lam)) (mfderiv I₄ I₄ ι (β_m lam) (T.vec (β_m lam)))
          (mfderiv I₄ I₄ ι (β_m lam) (T.vec (β_m lam))) < 0 := by
        rw [h_ext.isometry]; exact T.timelike (β_m lam)
      have hι_eq : ι (β_m lam) = c.symm (γ_y lam) :=
        pullbackChart4_symm_ι h_ext c hc_atlas x_col (hγ_y_cp lam hlam)
      have he0_time : g_ext.form (ι (β_m lam)) (AtlasChart.field c (basisVec4 0) (ι (β_m lam)))
          (AtlasChart.field c (basisVec4 0) (ι (β_m lam))) < 0 := by
        rw [hι_eq, cMetricInChart4_form_field4 g_ext c (hγ_y_cp lam hlam).1 (basisVec4 0) (basisVec4 0)]
        have hball_l : γ_y lam ∈ Metric.ball (0 : Vec4) R₀ :=
          hK_ball (underGraphCollar4_subset_closed f r (2 * τ₀) (hγ_y_in_U lam hlam))
        have h0 := (abs_le.mp (hM_near (γ_y lam) hball_l 0 0)).2
        have hmink : minkowskiInvMat4 0 0 = -1 := by simp [minkowskiInvMat4]
        have hM00 : cMetricInChart4 g_ext c (γ_y lam) 0 0 < 0 := by linarith
        simpa [Fin.sum_univ_four, basisVec4_apply] using hM00
      have he0_ne : AtlasChart.field c (basisVec4 0) (ι (β_m lam)) ≠ 0 := by
        intro hz; simp [hz] at he0_time
      have hpos := continuousMetric_positive_perpendicular g_ext hT_time he0_ne hzero
      linarith
    have hφ0 : φ 0 < 0 := by dsimp [φ]; rwa [hβ_m_0]
    by_contra hnot_neg
    push Not at hnot_neg
    have hφ1_pos : 0 < φ 1 := by
      have hle1 : 0 ≤ φ 1 := by dsimp [φ]; rwa [hβ_m_1]
      exact lt_of_le_of_ne hle1 (hφ_ne 1 ⟨zero_le_one, le_rfl⟩).symm
    have hmem0 : (0 : ℝ) ∈ φ '' Set.Icc (0 : ℝ) 1 :=
      isPreconnected_Icc.intermediate_value ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        hφ_contOn ⟨hφ0.le, hφ1_pos.le⟩
    rcases hmem0 with ⟨lam, hlam, hφ_lam⟩
    exact hφ_ne lam hlam hφ_lam
  exact ⟨⟨c, hc_atlas, R₀, r, τ₀, f, x_base, hp_src, hc_zero, hR₀_pos, hr_pos, hτ₀_pos,
    hf_zero, hf_lip, hball_target, hmetric_zero, hM_near, hMinv_near, hM_det,
    hK_ball, hU_range, hgraph_exit, hT_collar⟩⟩

end TruthMines.StrongCosmicCensorship